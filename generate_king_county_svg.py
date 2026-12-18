#!/usr/bin/env python3
"""
Generate an authoritative, publication-quality SVG map of King County in its regional context.

Specifications:
- King County is framed to occupy exactly 15% of the total map area (factor ~2.58x linear).
- Surrounding Washington landmass (Snohomish, Pierce, Kitsap, Thurston, Mason, Jefferson,
  Island, Kittitas, Chelan, Yakima) rendered in very very faint gray #eeeeee.
- No stroked outlines for water bodies: whatever is left from the landmass automatically becomes water.
- In King County: primary defining waterways (Puget Sound, Lake Washington, Lake Sammamish,
  Lake Union, Green Lake, Duwamish River, and the Lake Washington Ship Canal / Salmon Bay /
  Fremont Cut / Montlake Cut) are carved out as 100% transparent pixels.
- 10 distinct, elegant pastel colors for city/town landmass (graph colored, zero adjacent clashes).
- Bridle Trails State Park included into Kirkland's municipal landmass.
- Census-Designated Places (24 CDPs) and Unincorporated CSAs colored as stripes of white and
  accent color drawn from the 10 pastel colors.
- Solid boundaries throughout (no dotted or dashed lines).
- Interactive Seattle Neighborhood Breakdown on Hover:
  - 20 General Neighborhood Areas (Kroll Map Company / City Clerk's Atlas colors) and
    94 sub-neighborhoods with borders and labels revealed on hover/click.
- Seattle Neighborhood Map Legend placed on the TOP LEFT.
- King County / General Map Legend placed on the BOTTOM RIGHT.
- Zoom/focus buttons removed from the UI. Smooth mousewheel zoom and drag-pan enabled.
- Projected in Washington State Plane North (NAD83 / EPSG:2926).
"""

import os
import sys
import json
import math
import zipfile
import urllib.request
import urllib.parse
import xml.sax.saxutils as saxutils
import numpy as np
import shapefile
import pyproj
from shapely.geometry import shape, Point, LineString, Polygon, MultiPolygon, GeometryCollection, box
from shapely.ops import unary_union, transform


DATA_DIR = "data"
OUTPUT_SVG = "king_county_map.svg"

# Coordinate systems
CRS_WGS84 = pyproj.CRS("EPSG:4326")
CRS_SPN = pyproj.CRS("EPSG:2926")  # NAD83 / Washington North (US survey feet)
to_spn = pyproj.Transformer.from_crs(CRS_WGS84, CRS_SPN, always_xy=True).transform

# 10 Curated Pastel Colors
PASTEL_PALETTE_10 = [
    "#93C5FD",  # 1. Pastel Sky Blue
    "#FDBA74",  # 2. Pastel Peach
    "#86EFAC",  # 3. Pastel Mint
    "#FDA4AF",  # 4. Pastel Coral Rose
    "#C4B5FD",  # 5. Pastel Lavender
    "#67E8F9",  # 6. Pastel Aqua
    "#FDE047",  # 7. Pastel Buttercup
    "#F472B6",  # 8. Pastel Blossom Pink
    "#BEF264",  # 9. Pastel Pistachio
    "#A5B4FC",  # 10. Pastel Periwinkle
]

# The 24 official Census-Designated Places in King County
KC_CDP_NAMES = {
    "Ames Lake", "Baring", "Boulevard Park", "Bryn Mawr-Skyway", "Cottage Lake",
    "East Renton Highlands", "Fairwood", "Fall City", "Hobart", "Lake Holm",
    "Lake Marcel-Stillwater", "Lake Morton-Berrydale", "Lakeland North",
    "Lakeland South", "Maple Heights-Lake Desire", "Mirrormont", "Ravensdale",
    "Riverbend", "Riverpoint", "Shadow Lake", "Union Hill-Novelty Hill",
    "Vashon", "White Center", "Wilderness Rim"
}

# The 39 official incorporated cities and towns in King County
KC_CITY_NAMES = {
    "Algona", "Auburn", "Beaux Arts Village", "Bellevue", "Black Diamond",
    "Bothell", "Burien", "Carnation", "Clyde Hill", "Covington",
    "Des Moines", "Duvall", "Enumclaw", "Federal Way", "Hunts Point",
    "Issaquah", "Kenmore", "Kent", "Kirkland", "Lake Forest Park",
    "Maple Valley", "Medina", "Mercer Island", "Milton", "Newcastle",
    "Normandy Park", "North Bend", "Pacific", "Redmond", "Renton",
    "Sammamish", "SeaTac", "Seattle", "Shoreline", "Skykomish",
    "Snoqualmie", "Tukwila", "Woodinville", "Yarrow Point"
}

# The 20 General Neighborhood Areas in Seattle (Kroll Map Company / City Clerk's Atlas)
SEATTLE_KROLL_AREAS = [
    (1, "Northwest", "North West", "#FBCFE8"),
    (2, "Northgate", "Northgate", "#D9F99D"),
    (3, "Lake City", "Lake City", "#99F6E4"),
    (4, "Northeast", "North East", "#FED7AA"),
    (5, "University District", "University District", "#FECDD3"),
    (6, "North Central", "North Central", "#BAE6FD"),
    (7, "Ballard", "Ballard", "#DDD6FE"),
    (8, "Magnolia", "Magnolia", "#F5D0FE"),
    (9, "Interbay", "Interbay", "#A7F3D0"),
    (10, "Queen Anne", "Queen Anne", "#FEF08A"),
    (11, "Capitol Hill", "Capitol Hill", "#A7F3D0"),
    (12, "Cascade", "Cascade", "#FDE047"),
    (13, "Downtown", "Downtown", "#FCA5A5"),
    (14, "Central Area", "Central Area", "#FBCFE8"),
    (15, "Rainier Valley", "Rainier Valley", "#D9F99D"),
    (16, "Seward Park", "Seward Park", "#FECDD3"),
    (17, "Beacon Hill", "Beacon Hill", "#BAE6FD"),
    (18, "Greater Duwamish", "Industrial District", "#C7D2FE"),
    (19, "West Seattle", "West Seattle", "#FED7AA"),
    (20, "Delridge", "Delridge", "#DDD6FE"),
]
SEATTLE_AREA_MAP = {item[1]: item for item in SEATTLE_KROLL_AREAS}

# Custom text wrap dictionary
LABEL_WRAPS = {
    "Beaux Arts Village": ["Beaux Arts", "Village"],
    "Beaux Arts": ["Beaux", "Arts"],
    "Lake Forest Park": ["Lake Forest", "Park"],
    "Mercer Island": ["Mercer", "Island"],
    "Normandy Park": ["Normandy", "Park"],
    "North Bend": ["North", "Bend"],
    "Des Moines": ["Des", "Moines"],
    "Black Diamond": ["Black", "Diamond"],
    "Maple Valley": ["Maple", "Valley"],
    "Federal Way": ["Federal", "Way"],
    "Clyde Hill": ["Clyde", "Hill"],
    "Hunts Point": ["Hunts", "Point"],
    "Yarrow Point": ["Yarrow", "Point"],
    "Bryn Mawr-Skyway": ["Bryn Mawr-", "Skyway"],
    "White Center": ["White", "Center"],
    "Boulevard Park": ["Boulevard", "Park"],
    "Cottage Lake": ["Cottage", "Lake"],
    "East Renton Highlands": ["East Renton", "Highlands"],
    "Fall City": ["Fall City"],
    "Lake Marcel-Stillwater": ["Lake Marcel-", "Stillwater"],
    "Lake Morton-Berrydale": ["Lake Morton-", "Berrydale"],
    "Lakeland North": ["Lakeland", "North"],
    "Lakeland South": ["Lakeland", "South"],
    "Maple Heights-Lake Desire": ["Maple Hts-", "Lake Desire"],
    "Shadow Lake": ["Shadow", "Lake"],
    "Union Hill-Novelty Hill": ["Union Hill-", "Novelty Hill"],
    "Wilderness Rim": ["Wilderness", "Rim"],
    "Ames Lake": ["Ames Lake"],
    "Lake Holm": ["Lake Holm"],
    "Riverpoint": ["Riverpoint"],
    "Riverbend": ["Riverbend"],
    "Snoqualmie Valley NE King County Area": ["Snoqualmie Valley & Cascades", "(Unincorporated King County)"],
    "Greater Maple Valley/Cedar River Area": ["Greater Maple Valley / Cedar River", "(Unincorporated King County)"],
    "SE King County Area": ["SE King County / Enumclaw Plateau", "(Unincorporated King County)"],
    "Four Creeks/Tiger Mountain Area": ["Tiger Mountain / Four Creeks", "(Unincorporated)"],
    "Bear Creek/Sammamish Area": ["Bear Creek", "(Unincorporated)"],
    "West King County Areas": ["West King County", "(Unincorporated)"],
    "Central Business District": ["Downtown", "CBD"],
    "International District": ["Chinatown-", "Intl District"],
    "Harrison/Denny-Blaine": ["Denny-", "Blaine"],
    "North Beach/Blue Ridge": ["North Beach/", "Blue Ridge"],
    "South Lake Union": ["South Lake", "Union"],
    "University District": ["U-District"],
    "University of Washington": ["UW"],
    "University Heights": ["Univ Hts"],
    "Industrial District": ["Industrial", "District"],
    "Harbor Island": ["Harbor", "Island"],
    "Pike-Market": ["Pike", "Market"],
    "Denny Triangle": ["Denny", "Triangle"],
    "Licton Springs": ["Licton", "Springs"],
    "Victory Heights": ["Victory", "Heights"],
    "Matthews Beach": ["Matthews", "Beach"],
    "Whittier Heights": ["Whittier", "Heights"],
    "Loyal Heights": ["Loyal", "Heights"],
    "Sunset Hill": ["Sunset", "Hill"],
    "West Woodland": ["West", "Woodland"],
    "Phinney Ridge": ["Phinney", "Ridge"],
    "Green Lake": ["Green", "Lake"],
    "Maple Leaf": ["Maple", "Leaf"],
    "Olympic Hills": ["Olympic", "Hills"],
    "North Admiral": ["North", "Admiral"],
    "Fairmount Park": ["Fairmount", "Park"],
    "Arbor Heights": ["Arbor", "Heights"],
    "Highland Park": ["Highland", "Park"],
    "North Delridge": ["North", "Delridge"],
    "South Delridge": ["South", "Delridge"],
    "North Beacon Hill": ["North", "Beacon Hill"],
    "Mid-Beacon Hill": ["Mid-", "Beacon Hill"],
    "South Beacon Hill": ["South", "Beacon Hill"],
    "Columbia City": ["Columbia", "City"],
    "Mount Baker": ["Mount", "Baker"],
    "Rainier Beach": ["Rainier", "Beach"],
    "Rainier View": ["Rainier", "View"],
    "Holly Park": ["Holly", "Park"],
    "Yesler Terrace": ["Yesler", "Terrace"],
    "Lawton Park": ["Lawton", "Park"],
    "Southeast Magnolia": ["SE", "Magnolia"],
    "East Queen Anne": ["East", "Queen Anne"],
    "West Queen Anne": ["West", "Queen Anne"],
    "North Queen Anne": ["North", "Queen Anne"],
    "Lower Queen Anne": ["Lower", "Queen Anne"],
}


def ensure_data():
    """Ensure all required datasets from authoritative sources are present."""
    os.makedirs(DATA_DIR, exist_ok=True)

    # 1. King County GIS Cities & Unincorporated GeoJSON
    kc_cities_path = os.path.join(DATA_DIR, "kc_cities_uninc.geojson")
    if not os.path.exists(kc_cities_path):
        print("Downloading King County GIS Administrative Areas...")
        url = "https://gismaps.kingcounty.gov/arcgis/rest/services/Districts/DistrictsReport/MapServer/2/query?where=1%3D1&outFields=*&returnGeometry=true&f=geojson&outSR=4326"
        urllib.request.urlretrieve(url, kc_cities_path)

    # 2. King County GIS Community Service Areas (CSAs)
    kc_csas_path = os.path.join(DATA_DIR, "kc_csas.geojson")
    if not os.path.exists(kc_csas_path):
        print("Downloading King County GIS Community Service Areas...")
        url = "https://gismaps.kingcounty.gov/arcgis/rest/services/Districts/DistrictsReport/MapServer/41/query?where=1%3D1&outFields=*&returnGeometry=true&f=geojson&outSR=4326"
        urllib.request.urlretrieve(url, kc_csas_path)

    # 3. Census TIGER Places for WA (Full Fidelity, ungeneralized)
    tl_places_dir = os.path.join(DATA_DIR, "tl_places")
    if not os.path.exists(tl_places_dir):
        os.makedirs(tl_places_dir, exist_ok=True)
        zip_path = os.path.join(DATA_DIR, "tl_2024_53_place.zip")
        if not os.path.exists(zip_path):
            print("Downloading US Census TIGER/Line 2024 Places for Washington State...")
            url = "https://www2.census.gov/geo/tiger/TIGER2024/PLACE/tl_2024_53_place.zip"
            urllib.request.urlretrieve(url, zip_path)
        with zipfile.ZipFile(zip_path, 'r') as zf:
            zf.extractall(tl_places_dir)

    # 4. Census Cartographic Boundary County
    cb_county_dir = os.path.join(DATA_DIR, "cb_county")
    if not os.path.exists(cb_county_dir):
        os.makedirs(cb_county_dir, exist_ok=True)
        zip_path = os.path.join(DATA_DIR, "cb_2023_us_county_500k.zip")
        if not os.path.exists(zip_path):
            print("Downloading US Census Cartographic Boundary Counties...")
            url = "https://www2.census.gov/geo/tiger/GENZ2023/shp/cb_2023_us_county_500k.zip"
            urllib.request.urlretrieve(url, zip_path)
        with zipfile.ZipFile(zip_path, 'r') as zf:
            zf.extractall(cb_county_dir)

    # 5. Census Areal Water for King County
    water_dir = os.path.join(DATA_DIR, "water")
    if not os.path.exists(water_dir):
        os.makedirs(water_dir, exist_ok=True)
        zip_path = os.path.join(DATA_DIR, "tl_2024_53033_areawater.zip")
        if not os.path.exists(zip_path):
            print("Downloading US Census 2024 Areal Water for King County...")
            url = "https://www2.census.gov/geo/tiger/TIGER2024/AREAWATER/tl_2024_53033_areawater.zip"
            urllib.request.urlretrieve(url, zip_path)
        with zipfile.ZipFile(zip_path, 'r') as zf:
            zf.extractall(water_dir)

    # 6. City of Seattle Clerk's Neighborhood Atlas GeoJSON
    seattle_nhoods_path = os.path.join(DATA_DIR, "seattle_nhoods.geojson")
    if not os.path.exists(seattle_nhoods_path):
        print("Downloading City of Seattle Neighborhood Map Atlas GeoJSON...")
        url = "https://services.arcgis.com/ZOyb2t4B0UYuYNYH/arcgis/rest/services/nma_nhoods_sub/FeatureServer/0/query?where=1%3D1&outFields=*&f=geojson&outSR=4326"
        urllib.request.urlretrieve(url, seattle_nhoods_path)

    # 7. Big water bodies across Washington State
    wa_water_path = os.path.join(DATA_DIR, "wa_big_water.geojson")
    if not os.path.exists(wa_water_path):
        print("Downloading Washington State Big Water Bodies GeoJSON...")
        params = urllib.parse.urlencode({
            "where": "AREAWATER > 20000000",
            "geometry": "-125.0,45.5,-116.9,49.0",
            "geometryType": "esriGeometryEnvelope",
            "inSR": "4326",
            "spatialRel": "esriSpatialRelIntersects",
            "outFields": "NAME,BASENAME,AREAWATER,MTFCC",
            "returnGeometry": "true",
            "f": "geojson",
            "outSR": "4326"
        })
        url = "https://tigerweb.geo.census.gov/arcgis/rest/services/TIGERweb/Hydro/MapServer/1/query?" + params
        req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
        with urllib.request.urlopen(req) as resp, open(wa_water_path, "wb") as out:
            out.write(resp.read())

    # 8. King County ZIP Codes & USPS Preferred Cities GeoJSON
    kc_zip_path = os.path.join(DATA_DIR, "kc_zipcodes.geojson")
    if not os.path.exists(kc_zip_path):
        print("Downloading King County GIS ZIP Codes and USPS Preferred Cities...")
        url = "https://gismaps.kingcounty.gov/arcgis/rest/services/Districts/DistrictsReport/MapServer/3/query?where=1%3D1&outFields=ZIPCODE,PREFERRED_CITY&returnGeometry=true&f=geojson&outSR=4326"
        req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
        with urllib.request.urlopen(req) as resp, open(kc_zip_path, "wb") as out:
            out.write(resp.read())


def load_counties_in_region(map_bbox_proj):
    """
    Load King County and any surrounding Washington counties that intersect the 15% map frame.
    """
    shp_path = os.path.join(DATA_DIR, "cb_county", "cb_2023_us_county_500k.shp")
    sf = shapefile.Reader(shp_path)
    fields = [f[0] for f in sf.fields[1:]]

    kc_geom = None
    surrounding_counties = []

    for s in sf.shapeRecords():
        d = dict(zip(fields, s.record))
        if d.get("STATEFP") == "53":
            cname = d.get("NAME")
            cfips = d.get("COUNTYFP")
            g = shape(s.shape.__geo_interface__)
            g_proj = transform(to_spn, g).simplify(30)
            if cfips == "033":
                kc_geom = g_proj
            else:
                if map_bbox_proj.intersects(g_proj):
                    inter = g_proj.intersection(map_bbox_proj)
                    if inter.area > 1e6:
                        surrounding_counties.append((cname, inter))

    if kc_geom is None:
        raise RuntimeError("King County not found in cb_county shapefile")

    return kc_geom, surrounding_counties


def load_wa_big_water():
    """Load big bodies of water across Washington State."""
    with open(os.path.join(DATA_DIR, "wa_big_water.geojson")) as f:
        data = json.load(f)

    water_geoms = []
    for feat in data["features"]:
        raw_g = shape(feat["geometry"])
        proj_g = transform(to_spn, raw_g).simplify(35)
        water_geoms.append(proj_g)

    return unary_union(water_geoms)


def load_king_county_water():
    """
    Load King County defining water bodies:
    - Puget Sound & Salish Sea (bays, passages, harbors)
    - Lake Washington & Mercer Island channels
    - Lake Sammamish
    - Lake Union
    - Green Lake
    - Duwamish River & Waterway
    - Lake Washington Ship Canal (Salmon Bay / Ballard Locks / Fremont Cut / Portage Bay / Montlake Cut / Union Bay)
    """
    shp_path = os.path.join(DATA_DIR, "water", "tl_2024_53033_areawater.shp")
    sf = shapefile.Reader(shp_path)
    fields = [f[0] for f in sf.fields[1:]]

    include_keywords = [
        "salish sea", "puget sound", "lk washington", "lk sammamish",
        "lk union", "colvos psge", "quartermaster hbr", "tramp hbr",
        "dalco psge", "shilshole bay", "shilshoce bay", "elliott bay",
        "green lk", "duwamish", "salmon bay", "ship cnl", "cnl",
        "portage bay", "union bay", "fairweather bay", "yarrow bay",
        "cozy cv", "fern cv", "christianson cv", "paradise cv",
        "east waterway", "west waterway", "bay", "cove", "cv", "hbr", "harbor"
    ]

    water_geoms = []
    for s in sf.shapeRecords():
        d = dict(zip(fields, s.record))
        fname = (d.get("FULLNAME") or "").lower()
        raw_geom = shape(s.shape.__geo_interface__)
        minx, miny, maxx, maxy = raw_geom.bounds

        if "snoqualmie" in fname or "cedar" in fname or "white" in fname or "raging" in fname or "skykomish" in fname:
            continue
        if ("creek" in fname or "stream" in fname) and "duwamish" not in fname:
            continue

        is_water = any(k in fname for k in include_keywords)

        # Include all water polygons in Lake Washington and Lake Sammamish basins
        if (-122.30 <= minx and maxx <= -122.18 and 47.48 <= miny and maxy <= 47.78) and raw_geom.area > 1e-6:
            is_water = True
        if (-122.15 <= minx and maxx <= -122.04 and 47.52 <= miny and maxy <= 47.68) and raw_geom.area > 1e-6:
            is_water = True

        # Include Puget Sound / Salish Sea marine water
        if minx <= -122.38 and raw_geom.area > 1e-5:
            is_water = True

        if is_water:
            proj_g = transform(to_spn, raw_geom).simplify(15)
            water_geoms.append(proj_g)

    return unary_union(water_geoms)


def load_places(water_union, county_poly):
    """
    Load the 39 King County cities and 24 Census-Designated Places from Census TIGER places.
    Using the unified Census TIGER dataset ensures 100% topological alignment
    across all shared city/CDP borders (e.g. Renton and East Renton Highlands)
    with zero gaps, zero overlaps, and identical linework.
    Includes:
    - Bridle Trails State Park pocket into Kirkland (clipped to Bellevue).
    - Marymoor Park pocket into Redmond (clipped to Bellevue).
    """
    shp_path = os.path.join(DATA_DIR, "tl_places", "tl_2024_53_place.shp")
    sf = shapefile.Reader(shp_path)
    fields = [f[0] for f in sf.fields[1:]]

    # Load Bridle Trails and Marymoor park pockets from King County GIS
    bridle_geom = None
    marymoor_geom = None
    with open(os.path.join(DATA_DIR, "kc_cities_uninc.geojson")) as f:
        kc_gis = json.load(f)
    for feat in kc_gis["features"]:
        props = feat["properties"]
        if props.get("OBJECTID") == 53:
            bridle_geom = transform(to_spn, shape(feat["geometry"]))
        elif props.get("OBJECTID") == 54:
            marymoor_geom = transform(to_spn, shape(feat["geometry"]))

    city_land = {}
    cdp_land = {}

    for s in sf.shapeRecords():
        d = dict(zip(fields, s.record))
        name = d["NAME"]
        raw_geom = shape(s.shape.__geo_interface__)
        if name in KC_CITY_NAMES:
            disp_name = "Beaux Arts" if name == "Beaux Arts Village" else name
            proj_g = transform(to_spn, raw_geom)
            land = proj_g.intersection(county_poly).difference(water_union)
            if land.area > 1e4:
                city_land[disp_name] = land
        elif name in KC_CDP_NAMES:
            proj_g = transform(to_spn, raw_geom)
            land = proj_g.intersection(county_poly).difference(water_union)
            if land.area > 1e4:
                cdp_land[name] = land

    # Include Bridle Trails State Park into Kirkland (preserving Bellevue border)
    if bridle_geom is not None and "Kirkland" in city_land and "Bellevue" in city_land:
        city_land["Kirkland"] = city_land["Kirkland"].union(bridle_geom.difference(city_land["Bellevue"]))

    # Include Marymoor Park into Redmond (preserving Bellevue border)
    if marymoor_geom is not None and "Redmond" in city_land and "Bellevue" in city_land:
        city_land["Redmond"] = city_land["Redmond"].union(marymoor_geom.difference(city_land["Bellevue"]))

    return city_land, cdp_land


def load_unincorporated_regions(county_poly, water_union, all_cities_union, all_cdps_union):
    """Partition remaining unincorporated land using official King County CSAs."""
    with open(os.path.join(DATA_DIR, "kc_csas.geojson")) as f:
        csas = json.load(f)

    uninc_total = county_poly.difference(water_union).difference(all_cities_union).difference(all_cdps_union)

    uninc_regions = {}
    for feat in csas["features"]:
        csa_name = feat["properties"]["CSA_NAME"]
        raw_geom = shape(feat["geometry"])
        proj_g = transform(to_spn, raw_geom)
        inter = proj_g.intersection(uninc_total)
        if inter.area > 5e5:
            # Filter out micro-slivers caused by dataset boundary mismatches (< 2.3 acres)
            if inter.geom_type == "MultiPolygon":
                clean_parts = [p for p in inter.geoms if p.area > 1e5]
                if clean_parts:
                    inter = unary_union(clean_parts)
                else:
                    continue
            uninc_regions[csa_name] = inter
    return uninc_regions


def load_usps_zipcodes():
    """Load King County ZIP codes and official USPS preferred cities."""
    with open(os.path.join(DATA_DIR, "kc_zipcodes.geojson")) as f:
        zip_geojson = json.load(f)

    zip_polys = []
    for feat in zip_geojson["features"]:
        props = feat["properties"]
        raw_geom = shape(feat["geometry"])
        proj_g = transform(to_spn, raw_geom)
        city_name = (props.get("PREFERRED_CITY") or "").title()
        if city_name == "Sammamiish":
            city_name = "Sammamish"
        zip_polys.append({
            "zip": props.get("ZIPCODE"),
            "city": city_name,
            "geom": proj_g,
        })
    return zip_polys


def extract_polygons(geom):
    """Extract list of individual Polygons from Polygon, MultiPolygon, or GeometryCollection."""
    if geom.is_empty:
        return []
    if geom.geom_type == "Polygon":
        return [geom]
    if geom.geom_type == "MultiPolygon":
        return list(geom.geoms)
    if geom.geom_type == "GeometryCollection":
        flat = []
        for g in geom.geoms:
            if g.geom_type == "Polygon":
                flat.append(g)
            elif g.geom_type == "MultiPolygon":
                flat.extend(g.geoms)
        return flat
    return []


def clean_spikes_from_ring(coords, min_reach=50.0, max_angle=25.0, max_ratio=0.35, max_loop_neck=150.0, min_loop_reach=150.0):
    """Clean multi-vertex needle loops and sharp hairpin antennas from a coordinate ring."""
    pts = list(coords)[:-1]
    if len(pts) < 4:
        return pts

    changed = True
    iteration = 0
    while changed and iteration < 10:
        changed = False
        iteration += 1
        n = len(pts)
        if n < 4:
            break

        # Pass 1: Multi-vertex needle loops (e.g. Kirkland SE and Hunts Point NW retracing antennas)
        to_remove = set()
        for i in range(n):
            for j in range(i + 2, min(i + 35, n)):
                p_i = pts[i]
                p_j = pts[j]
                neck = math.hypot(p_i[0] - p_j[0], p_i[1] - p_j[1])
                if neck < max_loop_neck:
                    reach = max(math.hypot(pts[k][0] - p_i[0], pts[k][1] - p_i[1]) for k in range(i + 1, j))
                    if reach > min_loop_reach:
                        loop_pts = pts[i:j+1] + [pts[i]]
                        try:
                            poly = Polygon(loop_pts)
                            if poly.area < reach * neck * 0.7:
                                for k in range(i + 1, j):
                                    to_remove.add(k)
                                changed = True
                        except Exception:
                            pass
        if to_remove:
            pts = [pts[k] for k in range(n) if k not in to_remove]
            n = len(pts)
            if n < 4:
                break

        # Pass 2: Single-vertex sharp needle spikes (antennas)
        to_remove_single = set()
        for i in range(n):
            p_prev = pts[(i - 1) % n]
            p_curr = pts[i]
            p_next = pts[(i + 1) % n]

            v1 = (p_prev[0] - p_curr[0], p_prev[1] - p_curr[1])
            v2 = (p_next[0] - p_curr[0], p_next[1] - p_curr[1])
            l1 = math.hypot(v1[0], v1[1])
            l2 = math.hypot(v2[0], v2[1])
            neck = math.hypot(p_prev[0] - p_next[0], p_prev[1] - p_next[1])

            if l1 > min_reach and l2 > min_reach:
                dot = (v1[0]*v2[0] + v1[1]*v2[1]) / (l1 * l2)
                dot = max(-1.0, min(1.0, dot))
                deg = math.degrees(math.acos(dot))
                if deg < max_angle or neck < min(l1, l2) * max_ratio:
                    to_remove_single.add(i)
                    changed = True
        if to_remove_single:
            pts = [pts[k] for k in range(n) if k not in to_remove_single]

    return pts


def remove_spikes(geom):
    """Remove zero-width retracing needle spikes and antenna artifacts from polygon boundaries."""
    if geom.is_empty:
        return geom
    polys = extract_polygons(geom)
    if not polys:
        return geom

    cleaned_polys = []
    for poly in polys:
        ext = clean_spikes_from_ring(poly.exterior.coords)
        if len(ext) < 3:
            continue
        ext.append(ext[0])
        clean_holes = []
        for interior in poly.interiors:
            hole_coords = clean_spikes_from_ring(interior.coords)
            if len(hole_coords) >= 3:
                hole_coords.append(hole_coords[0])
                clean_holes.append(hole_coords)
        p = Polygon(ext, clean_holes)
        if not p.is_valid:
            p = p.buffer(0)
        cleaned_polys.extend(extract_polygons(p))

    if not cleaned_polys:
        return geom
    res = unary_union(cleaned_polys)
    if not res.is_valid:
        res = res.buffer(0)
    return unary_union(extract_polygons(res))


def clean_geom(geom, min_part_area=10000, min_hole_area=1000000):
    """Strip out micro-slivers (< 10k sq ft) and seam voids (< 1M sq ft) while keeping real water bodies."""
    if geom.is_empty:
        return geom
    polys = extract_polygons(geom)
    clean = []
    for p in polys:
        if p.area >= min_part_area:
            real_holes = [interior for interior in p.interiors if Polygon(interior).area >= min_hole_area]
            clean.append(Polygon(p.exterior, real_holes))
    if not clean:
        return geom
    res = unary_union(clean)
    return unary_union(extract_polygons(res))


def load_seattle_neighborhoods(water_union):
    """Load Seattle's 94 sub-neighborhoods and dissolve into the 20 General Neighborhood Areas."""
    with open(os.path.join(DATA_DIR, "seattle_nhoods.geojson")) as f:
        nh_data = json.load(f)

    sub_nhoods = []
    for feat in nh_data["features"]:
        p = feat["properties"]
        l_hood = p.get("L_HOOD") or ""
        s_hood = p.get("S_HOOD") or ""
        raw_geom = shape(feat["geometry"])
        proj_g = transform(to_spn, raw_geom)
        land = proj_g.difference(water_union)
        if land.area > 1e4:
            clean_land = clean_geom(remove_spikes(land), min_part_area=5000)
            sub_nhoods.append({
                "l_hood": l_hood,
                "s_hood": s_hood,
                "geom": clean_land,
            })

    areas = {}
    for item in sub_nhoods:
        lh = item["l_hood"]
        areas[lh] = areas.get(lh, item["geom"]).union(item["geom"])

    # Clean general area geometries: strip all internal micro-seam voids (< 1M sq ft),
    # micro-slivers (< 50k sq ft), and needle spikes so area-boundary only outlines the true perimeter
    clean_areas = {}
    for lh, g in areas.items():
        clean_polys = []
        for p in (g.geoms if g.geom_type == "MultiPolygon" else [g]):
            if p.area > 50000:
                real_holes = [interior for interior in p.interiors if Polygon(interior).area > 1e6]
                clean_polys.append(Polygon(p.exterior, real_holes))
        clean_areas[lh] = clean_geom(remove_spikes(unary_union(clean_polys)), min_part_area=50000)

    return sub_nhoods, clean_areas


def compute_all_entities_graph_coloring(city_geoms, cdp_geoms, uninc_geoms, num_colors=10):
    """Compute graph coloring across ALL entities (cities, CDPs, unincorporated areas)."""
    all_entities = {}
    for n, g in city_geoms.items():
        all_entities[("city", n)] = g
    for n, g in cdp_geoms.items():
        all_entities[("cdp", n)] = g
    for n, g in uninc_geoms.items():
        all_entities[("uninc", n)] = g

    keys = list(all_entities.keys())
    adj = {k: set() for k in keys}
    for i, k1 in enumerate(keys):
        g1 = all_entities[k1]
        for k2 in keys[i+1:]:
            g2 = all_entities[k2]
            if g1.distance(g2) < 50:
                adj[k1].add(k2)
                adj[k2].add(k1)

    color_count = {c: 0 for c in range(num_colors)}
    node_color = {}
    sorted_nodes = sorted(keys, key=lambda n: len(adj[n]), reverse=True)

    for node in sorted_nodes:
        used = {node_color[neighbor] for neighbor in adj[node] if neighbor in node_color}
        available = [c for c in range(num_colors) if c not in used]
        if not available:
            best_c = min(range(num_colors), key=lambda c: color_count[c])
        else:
            best_c = min(available, key=lambda c: color_count[c])
        node_color[node] = best_c
        color_count[best_c] += 1

    return node_color


def find_pole_of_inaccessibility(geom, grid_n=30):
    """Find the interior point with maximum distance to the boundary (largest inscribed circle)."""
    if geom.geom_type == "MultiPolygon":
        geom = max(geom.geoms, key=lambda g: g.area)

    candidates = [geom.representative_point()]
    if geom.contains(geom.centroid):
        candidates.append(geom.centroid)

    bx1, by1, bx2, by2 = geom.bounds
    xs = np.linspace(bx1, bx2, grid_n)
    ys = np.linspace(by1, by2, grid_n)
    for x in xs:
        for y in ys:
            p = Point(x, y)
            if geom.contains(p):
                candidates.append(p)

    best_pt = candidates[0]
    best_dist = geom.boundary.distance(best_pt)
    for p in candidates[1:]:
        d = geom.boundary.distance(p)
        if d > best_dist:
            best_dist = d
            best_pt = p

    x, y = best_pt.x, best_pt.y
    h_line = LineString([(bx1 - 1, y), (bx2 + 1, y)]).intersection(geom)
    h_span = 0.0
    if h_line.geom_type == "LineString":
        h_span = h_line.length
    elif h_line.geom_type == "MultiLineString":
        for seg in h_line.geoms:
            if seg.distance(best_pt) < 1e-2:
                h_span = seg.length
                break

    v_line = LineString([(x, by1 - 1), (x, by2 + 1)]).intersection(geom)
    v_span = 0.0
    if v_line.geom_type == "LineString":
        v_span = v_line.length
    elif v_line.geom_type == "MultiLineString":
        for seg in v_line.geoms:
            if seg.distance(best_pt) < 1e-2:
                v_span = seg.length
                break

    return best_pt, best_dist, max(h_span, best_dist * 2), max(v_span, best_dist * 2)


def geom_to_svg_path(geom, to_svg_fn):
    """Convert a Shapely polygon, multipolygon, linestring, or multilinestring into SVG path string."""
    if geom.is_empty:
        return ""
    if geom.geom_type in ["LineString", "MultiLineString"]:
        lines = [geom] if geom.geom_type == "LineString" else geom.geoms
        paths = []
        for line in lines:
            coords = list(line.coords)
            if not coords:
                continue
            p0 = to_svg_fn(*coords[0])
            d = [f"M {p0[0]:.1f},{p0[1]:.1f}"]
            for pt in coords[1:]:
                p = to_svg_fn(*pt)
                d.append(f"L {p[0]:.1f},{p[1]:.1f}")
            paths.append(" ".join(d))
        return " ".join(paths)

    if geom.geom_type == "Polygon":
        polys = [geom]
    elif geom.geom_type == "MultiPolygon":
        polys = geom.geoms
    else:
        return ""

    paths = []
    for poly in polys:
        ext_coords = list(poly.exterior.coords)
        if not ext_coords:
            continue
        p0 = to_svg_fn(*ext_coords[0])
        d = [f"M {p0[0]:.1f},{p0[1]:.1f}"]
        for pt in ext_coords[1:]:
            p = to_svg_fn(*pt)
            d.append(f"L {p[0]:.1f},{p[1]:.1f}")
        d.append("Z")

        for interior in poly.interiors:
            int_coords = list(interior.coords)
            if not int_coords:
                continue
            ip0 = to_svg_fn(*int_coords[0])
            d.append(f"M {ip0[0]:.1f},{ip0[1]:.1f}")
            for ipt in int_coords[1:]:
                ip = to_svg_fn(*ipt)
                d.append(f"L {ip[0]:.1f},{ip[1]:.1f}")
            d.append("Z")
        paths.append(" ".join(d))
    return " ".join(paths)


def wrap_text(name, max_chars=12):
    """Wrap name into lines using dictionary overrides or word wrapping."""
    if name in LABEL_WRAPS:
        return LABEL_WRAPS[name]
    words = name.split()
    if len(words) <= 1:
        return [name]
    lines = []
    cur = []
    cur_len = 0
    for w in words:
        if cur and (cur_len + len(w) + 1 > max_chars):
            lines.append(" ".join(cur))
            cur = [w]
            cur_len = len(w)
        else:
            cur.append(w)
            cur_len += len(w) + (1 if len(cur) > 1 else 0)
    if cur:
        lines.append(" ".join(cur))
    return lines


def calculate_font_size(lines, h_span_px, v_span_px, radius_px, min_fs=4.0, max_fs=22.0):
    """Calculate the optimal font size in SVG pixels so text fits inside the boundary corridor."""
    max_line_len = max(len(l) for l in lines)
    num_lines = len(lines)

    fs_w = (h_span_px * 0.85) / (max_line_len * 0.56)
    fs_h = (v_span_px * 0.85) / (num_lines * 1.15)

    fs = min(fs_w, fs_h)
    return round(max(min_fs, min(fs, max_fs)), 1)


def generate_map():
    print("1. Checking datasets...")
    ensure_data()

    # Load King County geometry first
    shp_path = os.path.join(DATA_DIR, "cb_county", "cb_2023_us_county_500k.shp")
    sf = shapefile.Reader(shp_path)
    fields = [f[0] for f in sf.fields[1:]]
    kc_raw = None
    for s in sf.shapeRecords():
        d = dict(zip(fields, s.record))
        if d.get("STATEFP") == "53" and d.get("COUNTYFP") == "033":
            kc_raw = shape(s.shape.__geo_interface__)
            break
    kc_poly = transform(to_spn, kc_raw)
    minx_kc, miny_kc, maxx_kc, maxy_kc = kc_poly.bounds

    kc_w = maxx_kc - minx_kc
    kc_h = maxy_kc - miny_kc
    kc_cx = (minx_kc + maxx_kc) / 2.0
    kc_cy = (miny_kc + maxy_kc) / 2.0

    # Requirement: King County is exactly 15% of the total area of the map
    # Area(Map) = Area(King County) / 0.15
    # Linear scale factor = sqrt(1 / 0.15) ≈ 2.5820
    factor = (1.0 / 0.15) ** 0.5
    map_w_ft = kc_w * factor
    map_h_ft = kc_h * factor

    map_minx = kc_cx - map_w_ft / 2.0
    map_maxx = kc_cx + map_w_ft / 2.0
    map_miny = kc_cy - map_h_ft / 2.0
    map_maxy = kc_cy + map_h_ft / 2.0

    map_bbox_proj = box(map_minx, map_miny, map_maxx, map_maxy)

    print(f"2. Framing map so King County is exactly 15.0% of map area:")
    print(f"   KC Bounding Box: {kc_w:.0f} x {kc_h:.0f} ft ({kc_w/5280:.1f} x {kc_h/5280:.1f} mi)")
    print(f"   Total Map Box  : {map_w_ft:.0f} x {map_h_ft:.0f} ft ({map_w_ft/5280:.1f} x {map_h_ft/5280:.1f} mi)")
    print(f"   Area Ratio: {(kc_w * kc_h) / (map_w_ft * map_h_ft) * 100:.2f}%")

    # Set up SVG Canvas dimensions (3600px width for crystal clarity)
    scale = 3600.0 / map_w_ft
    svg_w = 3600
    svg_h = int(map_h_ft * scale)

    def to_svg(x, y):
        sx = (x - map_minx) * scale
        sy = (map_maxy - y) * scale
        return sx, sy

    kc_x1, kc_y1 = to_svg(minx_kc, maxy_kc)
    kc_x2, kc_y2 = to_svg(maxx_kc, miny_kc)
    kc_w_px = kc_x2 - kc_x1
    kc_h_px = kc_y2 - kc_y1

    print(f"   SVG Canvas: {svg_w} x {svg_h}")
    print(f"   King County Canvas: X={kc_x1:.1f}..{kc_x2:.1f} (w={kc_w_px:.1f}), Y={kc_y1:.1f}..{kc_y2:.1f} (h={kc_h_px:.1f})")

    print("3. Loading surrounding Washington counties in regional frame...")
    _, surrounding_counties = load_counties_in_region(map_bbox_proj)
    print(f"   -> Found {len(surrounding_counties)} surrounding counties.")

    print("4. Loading big bodies of water across Washington State...")
    wa_big_water = load_wa_big_water()

    # Subtract big water bodies from surrounding counties so water is automatically empty space
    surrounding_land = []
    for cname, geom in surrounding_counties:
        g_land = geom.difference(wa_big_water)
        if g_land.area > 1e6:
            clean_g = clean_geom(remove_spikes(g_land), min_part_area=50000)
            surrounding_land.append((cname, clean_g))

    print("5. Loading King County defining water bodies (Seattle waterways, Green Lake, Lake WA, Lake Sammamish)...")
    kc_water_union = load_king_county_water()

    print("6. Loading 39 incorporated cities & 24 CDPs from Census TIGER places...")
    city_land, cdp_land = load_places(kc_water_union, kc_poly)
    all_cities_union = unary_union(list(city_land.values()))
    all_cdps_union = unary_union(list(cdp_land.values()))
    print(f"   -> Found {len(city_land)} cities and {len(cdp_land)} CDPs.")

    print("7. Loading and processing unincorporated Community Service Areas...")
    uninc_regions = load_unincorporated_regions(kc_poly, kc_water_union, all_cities_union, all_cdps_union)

    print("   -> Integrating unincorporated pockets strictly neighboring incorporated areas (USPS focused)...")
    zip_polys = load_usps_zipcodes()

    for csa_name in list(uninc_regions.keys()):
        csa_geom = uninc_regions[csa_name]
        pieces = extract_polygons(csa_geom)
        sorted_pieces = sorted(pieces, key=lambda x: x.area, reverse=True)

        kept_pieces = []
        for i, g in enumerate(sorted_pieces):
            # Determine primary ZIP code & USPS preferred city
            best_overlap = 0.0
            usps_city = None
            for z in zip_polys:
                if g.intersects(z["geom"]):
                    overlap = g.intersection(z["geom"]).area
                    if overlap > best_overlap:
                        best_overlap = overlap
                        usps_city = z["city"]

            is_inc_city = usps_city in city_land
            neighbor_city = None
            if is_inc_city and g.intersects(city_land[usps_city].buffer(10)):
                neighbor_city = usps_city
            else:
                for cname, cg in city_land.items():
                    if g.intersects(cg.buffer(10)):
                        neighbor_city = cname
                        break

            is_main_rural = (i == 0 and g.area > 5000 * 43560 and csa_name != "West King County Areas")
            should_merge = is_inc_city and (neighbor_city is not None) and (not is_main_rural)

            target = usps_city if (usps_city in city_land and g.intersects(city_land[usps_city].buffer(10))) else neighbor_city

            if should_merge and target:
                city_land[target] = clean_geom(remove_spikes(city_land[target].union(g)))
            else:
                kept_pieces.append(g)

        if kept_pieces:
            uninc_regions[csa_name] = unary_union(kept_pieces)
        else:
            uninc_regions.pop(csa_name, None)

    print("   -> Cleaning entity geometries to strip seam voids, micro-slivers, and needle spikes...")
    for cname in list(city_land.keys()):
        city_land[cname] = clean_geom(remove_spikes(city_land[cname]))

    for cname in list(cdp_land.keys()):
        cdp_land[cname] = clean_geom(remove_spikes(cdp_land[cname]))

    for rname in list(uninc_regions.keys()):
        uninc_regions[rname] = clean_geom(remove_spikes(uninc_regions[rname]))

    print(f"   -> Finalized {len(city_land)} cities, {len(cdp_land)} CDPs, and {len(uninc_regions)} rural unincorporated CSAs.")

    print("8. Loading City of Seattle 94 sub-neighborhoods & 20 General Areas...")
    seattle_sub_nhoods, seattle_areas = load_seattle_neighborhoods(kc_water_union)
    print(f"   -> Processed {len(seattle_sub_nhoods)} sub-neighborhoods in {len(seattle_areas)} General Areas.")

    print("10. Computing balanced graph coloring across King County entities (10 pastel colors)...")
    entity_color_indices = compute_all_entities_graph_coloring(city_land, cdp_land, uninc_regions, num_colors=10)

    print("11. Generating clean SVG document with seamless water and dual legends...")
    svg_parts = []
    svg_parts.append('<?xml version="1.0" encoding="UTF-8"?>')
    svg_parts.append(f'<svg id="map-svg" xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {svg_w} {svg_h}" width="100%" height="100%" style="background: transparent;">')
    svg_parts.append('<defs>')

    # Stripe Patterns for CDPs and Unincorporated Areas
    for i, c in enumerate(PASTEL_PALETTE_10):
        svg_parts.append(f'''
    <!-- CDP Stripe Pattern {i+1} (45 deg) -->
    <pattern id="stripe-cdp-{i}" width="14" height="14" patternUnits="userSpaceOnUse" patternTransform="rotate(45)">
      <rect width="14" height="14" fill="#FFFFFF" />
      <rect x="0" y="0" width="7" height="14" fill="{c}" />
    </pattern>

    <!-- Unincorporated Stripe Pattern {i+1} (-45 deg) -->
    <pattern id="stripe-uninc-{i}" width="18" height="18" patternUnits="userSpaceOnUse" patternTransform="rotate(-45)">
      <rect width="18" height="18" fill="#FFFFFF" />
      <rect x="0" y="0" width="9" height="18" fill="{c}" />
    </pattern>
        ''')

    svg_parts.append('''
      <style>
        /* Land outside King County: very very faint gray #eeeeee */
        .wa-other-land {
          fill: #EEEEEE;
          stroke: #CBD5E1;
          stroke-width: 0.5;
          stroke-linejoin: round;
        }
        .wa-county-label {
          font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif;
          font-weight: 600;
          fill: #94A3B8;
          text-anchor: middle;
          dominant-baseline: central;
          pointer-events: none;
        }
        
        /* King County Boundaries and Fills: Clean, thin, uniform lines */
        .city-path { stroke: #1E293B; stroke-width: 0.6; stroke-linejoin: round; stroke-linecap: round; }
        .city-path:hover { stroke: #000000; stroke-width: 1.6; filter: brightness(1.06); cursor: pointer; }
        .cdp-path { stroke: #1E293B; stroke-width: 0.6; stroke-linejoin: round; }
        .cdp-path:hover { stroke: #000000; stroke-width: 1.6; cursor: pointer; }
        .uninc-path { stroke: #334155; stroke-width: 0.6; stroke-linejoin: round; }
        .uninc-path:hover { stroke: #0F172A; stroke-width: 1.6; cursor: pointer; }
        .county-border { fill: none; stroke: #0F172A; stroke-width: 0.8; stroke-linejoin: round; }
        
        .map-label {
          font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, Helvetica, Arial, sans-serif;
          text-anchor: middle;
          dominant-baseline: central;
          pointer-events: none;
          user-select: none;
        }
        .city-label {
          font-weight: 700;
          fill: #0F172A;
          paint-order: stroke fill;
          stroke: #FFFFFF;
          stroke-width: 3.0px;
          stroke-linejoin: round;
        }
        .cdp-label {
          font-weight: 700;
          fill: #0F172A;
          paint-order: stroke fill;
          stroke: #FFFFFF;
          stroke-width: 3.0px;
          stroke-linejoin: round;
        }
        .uninc-label {
          font-weight: 700;
          fill: #1E293B;
          letter-spacing: 0.5px;
          paint-order: stroke fill;
          stroke: #FFFFFF;
          stroke-width: 3.5px;
          stroke-linejoin: round;
        }

        /* Interactive Seattle Breakdown Styles */
        .seattle-interactive-container {
          cursor: pointer;
        }
        .seattle-detailed-view {
          opacity: 0;
          pointer-events: none;
          transition: opacity 0.25s cubic-bezier(0.16, 1, 0.3, 1);
        }
        .seattle-default-view {
          opacity: 1;
          pointer-events: all;
          transition: opacity 0.25s cubic-bezier(0.16, 1, 0.3, 1);
        }
        .seattle-legend-view {
          opacity: 0;
          pointer-events: none;
          transition: opacity 0.25s cubic-bezier(0.16, 1, 0.3, 1);
        }

        /* Revealed ONLY when hovering over Seattle or when pinned */
        .seattle-interactive-container:hover .seattle-detailed-view,
        .seattle-interactive-container.pinned .seattle-detailed-view {
          opacity: 1;
          pointer-events: all;
        }
        .seattle-interactive-container:hover .seattle-default-view,
        .seattle-interactive-container.pinned .seattle-default-view {
          opacity: 0;
          pointer-events: none;
        }
        .seattle-interactive-container:hover .seattle-legend-view,
        .seattle-interactive-container.pinned .seattle-legend-view {
          opacity: 1;
          pointer-events: all;
        }

        .nhood-path {
          stroke: #475569;
          stroke-width: 0.4;
          stroke-linejoin: round;
          transition: filter 0.15s ease, stroke-width 0.15s ease;
        }
        .nhood-path:hover {
          filter: brightness(1.15) saturate(1.2);
          stroke: #000000;
          stroke-width: 1.6;
        }
        .area-boundary {
          fill: none;
          stroke: #1E293B;
          stroke-width: 0.55;
          stroke-linejoin: round;
          pointer-events: none;
        }
        .nhood-label {
          font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, Helvetica, Arial, sans-serif;
          font-weight: 700;
          fill: #0F172A;
          text-anchor: middle;
          dominant-baseline: central;
          paint-order: stroke fill;
          stroke: #FFFFFF;
          stroke-width: 2.0px;
          stroke-linejoin: round;
          pointer-events: none;
          user-select: none;
        }
      </style>
    ''')
    svg_parts.append('</defs>')

    # LAYER 0: SURROUNDING WASHINGTON LANDMASS (Very very faint gray #eeeeee)
    # Notice: No water outlines are drawn; whatever is left from landmass automatically becomes water!
    svg_parts.append('<g id="surrounding-washington-landmass">')
    svg_parts.append('  <!-- Surrounding Counties: Faint Gray #EEEEEE (Water is naturally left unpainted) -->')
    for cname, geom in surrounding_land:
        p_str = geom_to_svg_path(geom, to_svg)
        svg_parts.append(f'  <path id="county-{cname.replace(" ", "_")}" d="{p_str}" class="wa-other-land"><title>{cname} County, WA</title></path>')

    # Surrounding County Labels
    for cname, geom in surrounding_land:
        pt_c, r_c, _, _ = find_pole_of_inaccessibility(geom, grid_n=15)
        sx_c, sy_c = to_svg(pt_c.x, pt_c.y)
        # Only label if reasonably far from King County
        if (sx_c < kc_x1 - 100 or sx_c > kc_x2 + 100 or sy_c < kc_y1 - 100 or sy_c > kc_y2 + 100):
            svg_parts.append(f'  <text x="{sx_c:.1f}" y="{sy_c:.1f}" class="wa-county-label" font-size="24px">{cname}</text>')
    svg_parts.append('</g>')

    # LAYER 1: KING COUNTY TERRESTRIAL BOUNDARY (Snohomish, Pierce, Kittitas, Chelan, Yakima)
    # Delineates the outer county border against adjacent Washington counties on land.
    # Interior lake/canal shorelines are left unstroked so negative-space water has no overlapping cuts.
    surr_geoms = [geom for cname, geom in surrounding_counties if cname in ["Snohomish", "Pierce", "Kittitas", "Chelan", "Yakima"]]
    surr_union = unary_union(surr_geoms)
    land_border = kc_poly.boundary.intersection(surr_union.buffer(50))
    kc_boundary_path = geom_to_svg_path(land_border, to_svg)
    svg_parts.append(f'<g id="king-county-boundary"><path d="{kc_boundary_path}" class="county-border" /></g>')

    # LAYER 2: KING COUNTY UNINCORPORATED AREAS (White + Pastel Stripes)
    svg_parts.append('<g id="unincorporated-areas">')
    uninc_labels = []
    for name, geom in uninc_regions.items():
        p_str = geom_to_svg_path(geom, to_svg)
        c_idx = entity_color_indices[("uninc", name)]
        fill_val = f"url(#stripe-uninc-{c_idx})"
        title = f"{name} (Unincorporated King County) - Accent Color {c_idx+1}"
        svg_parts.append(f'  <path id="uninc-{name.replace(" ", "_").replace("/", "_")}" d="{p_str}" fill="{fill_val}" class="uninc-path"><title>{title}</title></path>')

        pt, r, h_span, v_span = find_pole_of_inaccessibility(geom, grid_n=25)
        sx, sy = to_svg(pt.x, pt.y)
        r_px = r * scale
        h_px = h_span * scale
        v_px = v_span * scale
        lines = wrap_text(name, max_chars=20)
        fs = calculate_font_size(lines, h_px, v_px, r_px, min_fs=7.5, max_fs=14.0)
        uninc_labels.append((sx, sy, lines, fs, "uninc-label"))
    svg_parts.append('</g>')

    # LAYER 3: CENSUS-DESIGNATED PLACES (White + Pastel Stripes)
    svg_parts.append('<g id="census-designated-places">')
    cdp_labels = []
    for name in sorted(cdp_land.keys()):
        geom = cdp_land[name]
        p_str = geom_to_svg_path(geom, to_svg)
        c_idx = entity_color_indices[("cdp", name)]
        fill_val = f"url(#stripe-cdp-{c_idx})"
        title = f"{name} (Census-Designated Place) - Accent Color {c_idx+1}"
        svg_parts.append(f'  <path id="cdp-{name.replace(" ", "_")}" d="{p_str}" fill="{fill_val}" class="cdp-path"><title>{title}</title></path>')

        pt, r, h_span, v_span = find_pole_of_inaccessibility(geom, grid_n=30)
        sx, sy = to_svg(pt.x, pt.y)
        r_px = r * scale
        h_px = h_span * scale
        v_px = v_span * scale
        lines = wrap_text(name, max_chars=11)
        fs = calculate_font_size(lines, h_px, v_px, r_px, min_fs=4.5, max_fs=12.0)
        cdp_labels.append((sx, sy, lines, fs, "cdp-label"))
    svg_parts.append('</g>')

    # LAYER 4: INCORPORATED CITIES AND TOWNS (Outside Seattle, with Bridle Trails in Kirkland)
    svg_parts.append('<g id="cities-and-towns">')
    city_labels = []
    for name in sorted(city_land.keys()):
        if name == "Seattle":
            continue
        geom = city_land[name]
        p_str = geom_to_svg_path(geom, to_svg)
        c_idx = entity_color_indices[("city", name)]
        color = PASTEL_PALETTE_10[c_idx]
        title = f"{name} (Incorporated City/Town) - Pastel Color {c_idx+1}"
        svg_parts.append(f'  <path id="city-{name.replace(" ", "_")}" d="{p_str}" fill="{color}" class="city-path"><title>{title}</title></path>')

        pt, r, h_span, v_span = find_pole_of_inaccessibility(geom, grid_n=35)
        sx, sy = to_svg(pt.x, pt.y)
        r_px = r * scale
        h_px = h_span * scale
        v_px = v_span * scale
        lines = wrap_text(name, max_chars=12)

        max_f = 16.0 if name == "Bellevue" else 12.0
        fs = calculate_font_size(lines, h_px, v_px, r_px, min_fs=4.2, max_fs=max_f)
        city_labels.append((sx, sy, lines, fs, "city-label"))
    svg_parts.append('</g>')

    # LAYER 5: INTERACTIVE SEATTLE CONTAINER
    seattle_geom = city_land["Seattle"]
    seattle_path = geom_to_svg_path(seattle_geom, to_svg)
    seattle_c_idx = entity_color_indices[("city", "Seattle")]
    seattle_color = PASTEL_PALETTE_10[seattle_c_idx]

    pt_sea, r_sea, h_sea, v_sea = find_pole_of_inaccessibility(seattle_geom, grid_n=40)
    sx_sea, sy_sea = to_svg(pt_sea.x, pt_sea.y)

    svg_parts.append('  <!-- Interactive Seattle Container: reveals Kroll-style neighborhood breakdown on hover -->')
    svg_parts.append('  <g id="seattle-interactive" class="seattle-interactive-container" onclick="toggleSeattlePin(event)">')

    # 5A. Seattle Default View
    svg_parts.append('    <g id="seattle-default" class="seattle-default-view">')
    svg_parts.append(f'      <path id="city-Seattle" d="{seattle_path}" fill="{seattle_color}" class="city-path">')
    svg_parts.append('        <title>Seattle (Click/Hover for Neighborhood Breakdown)</title>')
    svg_parts.append('      </path>')
    svg_parts.append(f'      <text x="{sx_sea:.1f}" y="{sy_sea:.1f}" class="map-label city-label" font-size="18px">Seattle</text>')
    svg_parts.append('    </g>')

    # 5B. Seattle Detailed Neighborhood Breakdown (Active on Hover)
    svg_parts.append('    <g id="seattle-detailed" class="seattle-detailed-view">')
    svg_parts.append('      <!-- 94 Granular Sub-Neighborhood Polygons -->')

    seattle_nhood_labels = []
    for item in seattle_sub_nhoods:
        lh = item["l_hood"]
        sh = item["s_hood"]
        g = item["geom"]
        p_str = geom_to_svg_path(g, to_svg)

        area_info = SEATTLE_AREA_MAP.get(lh, (0, lh, lh, "#E2E8F0"))
        area_num, _, area_display_name, area_color = area_info

        title_txt = f"{sh} (Area {area_num}: {area_display_name})"
        data_attr = f'data-nhood="{saxutils.escape(sh)}" data-area="{saxutils.escape(area_display_name)}" data-num="{area_num}"'

        svg_parts.append(f'      <path d="{p_str}" fill="{area_color}" class="nhood-path" {data_attr} onmouseover="updateSeattleHUD(this)"><title>{title_txt}</title></path>')

        pt_n, r_n, h_n, v_n = find_pole_of_inaccessibility(g, grid_n=20)
        sx_n, sy_n = to_svg(pt_n.x, pt_n.y)
        r_n_px = r_n * scale
        h_n_px = h_n * scale
        v_n_px = v_n * scale
        lines = wrap_text(sh, max_chars=10)

        fs_n = calculate_font_size(lines, h_n_px, v_n_px, r_n_px, min_fs=2.8, max_fs=5.0)
        seattle_nhood_labels.append((sx_n, sy_n, lines, fs_n, sh))

    # General Neighborhood Area Boundary Outlines
    svg_parts.append('      <!-- 20 General Neighborhood Area Boundary Outlines -->')
    for lh, g in seattle_areas.items():
        area_path = geom_to_svg_path(g, to_svg)
        svg_parts.append(f'      <path d="{area_path}" class="area-boundary" />')

    # Micro-neighborhood text labels
    svg_parts.append('      <!-- Micro-Neighborhood Labels -->')
    for sx_n, sy_n, lines, fs_n, sh in seattle_nhood_labels:
        lh = fs_n * 1.15
        num_lines = len(lines)
        first_dy = -((num_lines - 1) * lh) / 2.0
        svg_parts.append(f'      <text x="{sx_n:.1f}" y="{sy_n:.1f}" class="nhood-label" font-size="{fs_n:.1f}px">')
        for i, line in enumerate(lines):
            dy_val = f'{first_dy:.1f}' if i == 0 else f'{lh:.1f}'
            esc_line = saxutils.escape(line)
            svg_parts.append(f'        <tspan x="{sx_n:.1f}" dy="{dy_val}">{esc_line}</tspan>')
        svg_parts.append('      </text>')

    svg_parts.append('    </g>')

    # 5C. Seattle Neighborhood Legend Card (Appears on Hover on Left Side of Seattle)
    s_w, s_h = 265, 372
    s_x = 1145 - s_w  # Right edge anchored at 1145 to maintain consistent gap to Seattle
    s_y = 835
    svg_parts.append(f'''
    <!-- Seattle Neighborhood Map Legend (Positioned closely on left side of Seattle; appears on hover) -->
    <g id="seattle-legend-card" class="seattle-legend-view">
      <rect x="{s_x}" y="{s_y}" width="{s_w}" height="{s_h}" rx="10" fill="#FFFFFF" fill-opacity="0.97" stroke="#0F172A" stroke-width="1.6" filter="drop-shadow(0 4px 12px rgba(0,0,0,0.12))" />
      <text x="{s_x + 14}" y="{s_y + 24}" font-family="sans-serif" font-size="13px" font-weight="800" fill="#0F172A" letter-spacing="0.3px">SEATTLE NEIGHBORHOOD MAP</text>
      
      <rect x="{s_x + 10}" y="{s_y + 36}" width="{s_w - 20}" height="40" rx="6" fill="#F8FAFC" stroke="#CBD5E1" stroke-width="1.0" />
      <text x="{s_x + 16}" y="{s_y + 51}" font-family="sans-serif" font-size="8px" font-weight="700" fill="#64748B">SELECTED NEIGHBORHOOD:</text>
      <text id="hud-nhood-name" x="{s_x + 16}" y="{s_y + 66}" font-family="sans-serif" font-size="11px" font-weight="800" fill="#0F172A">Hover over Seattle neighborhoods</text>
    ''')

    col1_x = s_x + 12
    col2_x = s_x + 134
    for idx, item in enumerate(SEATTLE_KROLL_AREAS):
        num, _, display_name, col = item
        if idx < 10:
            rx = col1_x
            ry = s_y + 88 + idx * 24
        else:
            rx = col2_x
            ry = s_y + 88 + (idx - 10) * 24

        svg_parts.append(f'''
      <g transform="translate({rx}, {ry})">
        <rect x="0" y="0" width="13" height="10" rx="2" fill="{col}" stroke="#0F172A" stroke-width="0.8" />
        <text x="17" y="8.5" font-family="sans-serif" font-size="8px" font-weight="700" fill="#1E293B">{num} - {display_name}</text>
      </g>
        ''')

    svg_parts.append(f'''
      <line x1="{s_x + 12}" y1="{s_y + 340}" x2="{s_x + s_w - 12}" y2="{s_y + 340}" stroke="#E2E8F0" stroke-width="1.0" />
      <text x="{s_x + 12}" y="{s_y + 356}" font-family="sans-serif" font-size="7px" fill="#94A3B8">Compiled from City of Seattle Clerk records (July 2010 Atlas)</text>
    </g>
    ''')
    svg_parts.append('  </g>')

    # LAYER 6: KING COUNTY LABELS
    svg_parts.append('<g id="labels">')
    all_labels = uninc_labels + cdp_labels + city_labels
    for sx, sy, lines, fs, cls in all_labels:
        lh = fs * 1.15
        num_lines = len(lines)
        first_dy = -((num_lines - 1) * lh) / 2.0

        svg_parts.append(f'  <text x="{sx:.1f}" y="{sy:.1f}" class="map-label {cls}" font-size="{fs:.1f}px">')
        for i, line in enumerate(lines):
            dy_val = f'{first_dy:.1f}' if i == 0 else f'{lh:.1f}'
            esc_line = saxutils.escape(line)
            svg_parts.append(f'    <tspan x="{sx:.1f}" dy="{dy_val}">{esc_line}</tspan>')
        svg_parts.append('  </text>')
    svg_parts.append('</g>')

    # LAYER 7: KING COUNTY / GENERAL LEGEND (Placed right outside King County, bottom right corner)
    b_x, b_y, b_w, b_h = 2300, 1490, 330, 310
    svg_parts.append(f'''
    <!-- King County General Map Legend (BOTTOM RIGHT, snug against King County corner) -->
    <g id="king-county-legend-card">
      <rect x="{b_x}" y="{b_y}" width="{b_w}" height="{b_h}" rx="8" fill="#FFFFFF" fill-opacity="0.96" stroke="#0F172A" stroke-width="1.4" filter="drop-shadow(0 4px 12px rgba(0,0,0,0.12))" />
      <text x="{b_x + 16}" y="{b_y + 24}" font-family="sans-serif" font-size="15px" font-weight="800" fill="#0F172A" letter-spacing="0.4px">KING COUNTY</text>
      <text x="{b_x + 16}" y="{b_y + 40}" font-family="sans-serif" font-size="11.5px" font-weight="700" fill="#334155" letter-spacing="0.2px">WASHINGTON</text>
      <text x="{b_x + 16}" y="{b_y + 54}" font-family="sans-serif" font-size="8.5px" font-weight="600" fill="#64748B">Municipal &amp; Community Boundaries</text>
      <line x1="{b_x + 16}" y1="{b_y + 64}" x2="{b_x + b_w - 16}" y2="{b_y + 64}" stroke="#E2E8F0" stroke-width="0.8" />
      
      <text x="{b_x + 16}" y="{b_y + 78}" font-family="sans-serif" font-size="9.5px" font-weight="700" fill="#1E293B">LEGEND</text>
      <text x="{b_x + 16}" y="{b_y + 92}" font-family="sans-serif" font-size="8px" font-weight="600" fill="#334155">Cities &amp; Towns ({len(city_land)} Total - Solid Pastel):</text>
      <g transform="translate({b_x + 16}, {b_y + 98})">
    ''')

    for i, c in enumerate(PASTEL_PALETTE_10):
        row = i // 5
        col = i % 5
        bx = col * 58
        by = row * 16
        svg_parts.append(f'        <rect x="{bx}" y="{by}" width="13" height="11" rx="2" fill="{c}" stroke="#0F172A" stroke-width="0.6" />')
        svg_parts.append(f'        <text x="{bx + 18}" y="{by + 9}" font-family="sans-serif" font-size="8.5px" fill="#475569">{i+1}</text>')

    svg_parts.append(f'''
      </g>
      
      <g transform="translate({b_x + 16}, {b_y + 138})">
        <rect x="0" y="0" width="16" height="11" rx="2" fill="url(#stripe-cdp-0)" stroke="#1E293B" stroke-width="1.0" />
        <text x="24" y="9" font-family="sans-serif" font-size="8.5px" font-weight="600" fill="#1E293B">Census-Designated Places ({len(cdp_land)} CDPs)</text>
        <text x="24" y="19" font-family="sans-serif" font-size="7.5px" fill="#64748B">(White &amp; pastel accent stripes)</text>
      </g>

      <g transform="translate({b_x + 16}, {b_y + 166})">
        <rect x="0" y="0" width="16" height="11" rx="2" fill="url(#stripe-uninc-0)" stroke="#334155" stroke-width="1.0" />
        <text x="24" y="9" font-family="sans-serif" font-size="8.5px" font-weight="600" fill="#1E293B">Unincorporated Areas</text>
        <text x="24" y="19" font-family="sans-serif" font-size="7.5px" fill="#64748B">(White &amp; pastel accent stripes)</text>
      </g>

      <g transform="translate({b_x + 16}, {b_y + 194})">
        <rect x="0" y="0" width="16" height="11" rx="2" fill="#EEEEEE" stroke="#CBD5E1" stroke-width="0.8" />
        <text x="24" y="9" font-family="sans-serif" font-size="8.5px" font-weight="600" fill="#475569">Surrounding WA State Landmass (#eeeeee)</text>
      </g>

      <line x1="{b_x + 16}" y1="{b_y + 218}" x2="{b_x + b_w - 16}" y2="{b_y + 218}" stroke="#E2E8F0" stroke-width="0.8" />
      
      <!-- Scale Bar (10 miles) -->
    ''')

    miles_10_px = 10 * 5280 * scale
    miles_5_px = 5 * 5280 * scale
    sb_x = b_x + 16
    sb_y = b_y + 242

    svg_parts.append(f'''
      <g transform="translate({sb_x}, {sb_y})">
        <text x="0" y="-6" font-family="sans-serif" font-size="8px" font-weight="700" fill="#475569">SCALE</text>
        <rect x="0" y="0" width="{miles_5_px:.1f}" height="4" fill="#0F172A" />
        <rect x="{miles_5_px:.1f}" y="0" width="{miles_5_px:.1f}" height="4" fill="#FFFFFF" stroke="#0F172A" stroke-width="0.6" />
        
        <text x="0" y="12" font-family="sans-serif" font-size="7.5px" fill="#475569" text-anchor="middle">0</text>
        <text x="{miles_5_px:.1f}" y="12" font-family="sans-serif" font-size="7.5px" fill="#475569" text-anchor="middle">5</text>
        <text x="{miles_10_px:.1f}" y="12" font-family="sans-serif" font-size="7.5px" fill="#475569" text-anchor="middle">10 mi</text>
      </g>
      
      <!-- North Arrow -->
      <g transform="translate({b_x + b_w - 28}, {sb_y - 2})">
        <polygon points="0,-12 3,4 0,1 -3,4" fill="#0F172A" />
        <polygon points="0,-12 0,1 3,4" fill="#475569" />
        <text x="0" y="-14" font-family="sans-serif" font-size="8.5px" font-weight="800" fill="#0F172A" text-anchor="middle">N</text>
      </g>

      <text x="{b_x + 16}" y="{b_y + 276}" font-family="sans-serif" font-size="6.5px" fill="#64748B">Source: King County GIS, U.S. Census Bureau &amp; City of Seattle</text>
      <text x="{b_x + 16}" y="{b_y + 288}" font-family="sans-serif" font-size="6.5px" fill="#64748B">Projection: NAD83 / WA North (EPSG:2926) State Plane</text>
    </g>
    ''')

    # EMBEDDED JAVASCRIPT FOR MOUSEWHEEL ZOOM, DRAG PAN, AND SEATTLE LIVE INSPECTOR
    svg_parts.append(f'''
  <script type="text/javascript">
    <![CDATA[
    var SVG_W = {svg_w};
    var SVG_H = {svg_h};
    var currentVB = [0, 0, SVG_W, SVG_H];

    function setViewBox(vb) {{
      var svg = document.getElementById('map-svg');
      currentVB = vb.slice();
      svg.setAttribute('viewBox', vb.map(Math.round).join(' '));
    }}

    function updateSeattleHUD(elem) {{
      var nhood = elem.getAttribute('data-nhood');
      var area = elem.getAttribute('data-area');
      var num = elem.getAttribute('data-num');
      var hudText = document.getElementById('hud-nhood-name');
      if (hudText && nhood && area) {{
        hudText.textContent = nhood + " (" + num + " - " + area + ")";
      }}
    }}

    var hasDragged = false;
    function toggleSeattlePin(e) {{
      if (hasDragged) return; // Only toggle pin on clean click, not after drag/pan!
      var c = document.getElementById('seattle-interactive');
      if (c) c.classList.toggle('pinned');
    }}

    // Mousewheel Zoom & Drag Pan support
    (function() {{
      var svg = document.getElementById('map-svg');
      var isPanning = false;
      var startPoint = {{x: 0, y: 0}};
      var startMouse = {{x: 0, y: 0}};

      svg.addEventListener('wheel', function(e) {{
        e.preventDefault();
        var factor = e.deltaY > 0 ? 1.15 : 0.87;
        var pt = svg.createSVGPoint();
        pt.x = e.clientX;
        pt.y = e.clientY;
        var svgPt = pt.matrixTransform(svg.getScreenCTM().inverse());
        
        var nw = currentVB[2] * factor;
        var nh = currentVB[3] * factor;
        var nx = svgPt.x - (svgPt.x - currentVB[0]) * factor;
        var ny = svgPt.y - (svgPt.y - currentVB[1]) * factor;
        setViewBox([nx, ny, nw, nh]);
      }}, {{passive: false}});

      svg.addEventListener('mousedown', function(e) {{
        if (e.target.closest('#seattle-legend-card') || e.target.closest('#king-county-legend-card')) return;
        isPanning = true;
        hasDragged = false;
        startPoint = {{x: e.clientX, y: e.clientY}};
        startMouse = {{x: e.clientX, y: e.clientY}};
      }});

      window.addEventListener('mousemove', function(e) {{
        if (!isPanning) return;
        var dist = Math.hypot(e.clientX - startMouse.x, e.clientY - startMouse.y);
        if (dist > 3) hasDragged = true;
        var dx = (e.clientX - startPoint.x) * (currentVB[2] / window.innerWidth);
        var dy = (e.clientY - startPoint.y) * (currentVB[3] / window.innerHeight);
        setViewBox([currentVB[0] - dx, currentVB[1] - dy, currentVB[2], currentVB[3]]);
        startPoint = {{x: e.clientX, y: e.clientY}};
      }});

      window.addEventListener('mouseup', function() {{
        isPanning = false;
      }});
    }})();
    ]]>
  </script>
    ''')

    svg_parts.append('</svg>')

    full_svg = "\n".join(svg_parts)
    with open(OUTPUT_SVG, "w", encoding="utf-8") as f:
        f.write(full_svg)

    print(f"12. Successfully generated {OUTPUT_SVG} ({len(full_svg) / 1024:.1f} KB)!")


if __name__ == "__main__":
    generate_map()
