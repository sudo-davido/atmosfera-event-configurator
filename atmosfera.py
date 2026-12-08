"""Atmosfera event form. Run with Python 3. No external packages required."""

import base64
import binascii
from contextlib import closing
from datetime import datetime, timedelta, timezone
from email.message import EmailMessage
from hashlib import sha256
from html import escape
from hmac import compare_digest
from http.server import BaseHTTPRequestHandler, HTTPServer
import json
import mimetypes
import os
from pathlib import Path
import re
import secrets
import smtplib
import sqlite3
import ssl
import sys
from urllib.parse import parse_qs, quote, unquote, urlsplit
from uuid import uuid4


EVENT_TYPES = ("Wedding", "Private Celebration", "Corporate", "Arts & Education")
WEDDING_TYPES = ("Ceremony only", "Reception only", "Ceremony & Reception")
FORMATS = ("Cocktail style", "Lounge dining", "Banquet Style")
FORMAT_KEYS = ("private_format", "wedding_format", "reception_format", "corporate_format")
CAPACITY = dict(billing=20, cocktail=100, seated=75, lounge_notice=68, rectangular=68, round=60)
FORMAT_DESCRIPTIONS = {
    "Cocktail style": "Standing room only. Up to 100 guests.",
    "Lounge dining": "Unassigned mixed seating and standing room. Small round tables only.",
    "Banquet Style": "Assigned seating for all guests. Rectangular tables seat up to 68, including the couple. The layouts offered depend on your guest count.",
    "Seminar": "Presentation seating for up to 75 guests.",
}
SEATING_NOTICE = "Please note, only 75 guests maximum can be seated. Any additional guests will have standing room only."
LOUNGE_NOTICE = "Please note, not all guests are guaranteed seating. Your event is over capacity for seated dining; some guests will need to wait to have a seat if they want to sit. We cannot provide additional tables."
ADD_ON_FOOD = "Your coordinator will confirm if this will be possible for your event. Additional fees may apply if not already included in package."
DROP_OFF_POLICY = "For drop-off catering, Atmosfera sets up the buffet station and serves the food. Mini hot finger food stations and passed appetizers are also possible. All food must arrive fully cooked and ready to serve. Our staff cannot handle food that arrives unprepared. Atmosfera is not responsible for food quality or freshness."
ARTS_DROP_OFF_POLICY = "All drop-off food must arrive fully cooked and ready to serve. Atmosfera staff will not set up tableware or serve food. Atmosfera is not responsible for food quality or freshness."
ARTS_GRAZING = "Grazing table from Atmosfera"
ARTS_DROP_OFF = "Drop-off catering hot appetizers"
GRAZING_SIZES = ("Small · $750 · up to 30 guests", "Medium · $1,275 · up to 45 guests", "Large · $1,750 · up to 60 guests")
GRAZING_DIETARY = "Please list any allergens, exclusions or dietary restrictions we need to be aware of. We will do our best to accommodate you. Please note that grazing tables generally include nuts, dairy, meat and gluten, with many food items touching each other. Grazing tables can be made vegetarian, and vegan & gluten-free options can be included."
ON_SITE_POLICY = "On-site caterers are responsible for being fully prepared for service, and being aware of Atmosfera's kitchen limitations. Must abide by our policies and staff instruction."
MENU_CONFIRMATION = "Menu selections are finalized with our team after reservation. Availability, dietary accommodations, premium selections and any supplements are subject to confirmation."
APPETIZERS = (
    "Crab croquettes with yucca", "Empanadas (chicken & mozzarella or chopped cheese)",
    "Fish tacos", "Tostone sliders (shrimp, pulled pork or NY strip)",
    "Mofonguitos (hanger steak, shrimp or chicken)", "Elotes", "Beef sliders",
    "Quesadillas (skirt steak, chicken or shrimp)", "Dominican pizza",
    "Dominican sushi (confirm warm service)", "Sajoma sushi (confirm warm service)",
    "Jarabacoa sushi (confirm warm service)",
    "Beer-battered wings (BBQ, sweet chili, passion fruit habanero or Buffalo)",
    "Shrimp skewers", "Fried calamari",
)
BUFFET_ENTREES = (
    "Beef · pepper steak", "Beef · beef stew", "Beef · skirt steak", "Beef · oxtails",
    "Beef · grilled ribeye", "Chicken · Parmesan", "Chicken · Francese",
    "Chicken · lemon chicken", "Chicken · cordon bleu", 
    "Chicken · teriyaki", "Chicken · fried chicken chunks", "Chicken · baked chicken",
    "Chicken · BBQ thighs", "Pork · pernil (roast pork)", "Pork · BBQ ribs",
    "Pork · fried pork chops", 
    "Pork · sautéed pork chops", "Seafood · garlic shrimp", "Seafood · pan-seared salmon",
    "Seafood · branzino", "Seafood · grilled sea bass", "Seafood · octopus salad",
    "Seafood · shrimp ceviche",
)
DINNER_ENTREES = (
    "Grilled boneless BBQ chicken thighs", "Pernil", "Grilled BBQ ribs",
    "Churrasco (skirt steak)", "Ribeye", "NY strip", "Lemon pineapple chicken",
    "Chicken cordon bleu", "Garlic shrimp", "Passion fruit-glazed salmon",
    "Tomahawk steak (separate quote may apply)", "King crab legs (separate quote may apply)",
    "Surf & turf (separate quote may apply)",
)
DINNER_SIDES = (
    "Chofan (plain, bacon, chicken, shrimp or mixed)", "Moro (pigeon peas or black beans)",
    "Paella", "Pastelón", "Mac & cheese", "Penne alla vodka", "Mashed potatoes",
    "Roasted baby potatoes", "Potato salad", "Macaroni salad", "Fried Brussels sprouts",
    "Grilled asparagus", "Grilled zucchini/squash", "Sautéed carrots",
)
PLANT_BASED = ("Guacamole mini mofongos", "Cauliflower pizza", "Basil vegan empanadas", "Berry salad (honey vinaigrette)", "Vegetable fried rice", "Falafel tacos")
DECOR_NOTICE = "As a reminder, Atmosfera does not arrange or setup any decorations, centerpieces, table runners, candles, florals or other personal touches. You are welcome to hire your own decorator or add your own decor prior to the event start time. Please plan accordingly. Atmosfera can provide table linens & table settings only."
LINEN_COLORS = ("Bright White", "Ivory", "Black", "Custom Request")
BAR_PACKAGES = {
    "No open bar": "",
    "Sip & Savor": "$25/adult. A wine-focused bar with up to four house wines, including red and white, plus soft drinks and nonalcoholic beverages.",
    "Spirits": "$35/adult. House spirits with soft drinks, fruit juices, and mixers. Wine is not included.",
    "Classic": "$45/adult. Choose two signature cocktails. The package also includes house spirits, red and white house wine, soft drinks, juices, and mixers.",
    "Indulgence": "$59/adult. Choose three signature cocktails and enjoy upgraded premium spirits, house red and white wine, soft drinks, juices, and mixers.",
    "Extravagance": "$79/adult. Choose four signature cocktails. The package includes premium spirits, an expanded wine selection, specialty liquors such as cognac and scotch, plus soft drinks, juices, and mixers.",
    "Cash bar": "Standard cocktails, wines and spirits are available. The bar spend minimum is $1,000, or $1,500 on Saturdays. The client pays the minimum upfront and it is nonrefundable.",
}
CEREMONY_BAR_PACKAGES = {
    "Sip & Savor": "$20/adult. Two hours of cocktail-hour bar service with up to four house wines, plus soft drinks and nonalcoholic beverages.",
    "Classic": "$35/adult. Two hours of cocktail-hour bar service with two signature cocktails, house spirits, red and white house wine, soft drinks, juices, and mixers.",
}
DRY_EVENT_NOTICE = "If this is a dry event, please note that guests are not allowed to bring alcohol of any kind into the building."
DINING_PLAN_NOTICE = "This is an example; final configuration will be determined by Atmosfera's team depending on your final guest count."
TIME_SLOTS = tuple(f"{hour:02}:{minute:02}" for hour in range(8, 24) for minute in (0, 30)) + ("00:00",)
BAR_ADD_ON_RATES = {"coffee_tea": 10, "mocktail_service": 15}
COCKTAIL_PACKAGES = ("Classic", "Indulgence", "Extravagance")
BYOB_NOTICE = "BYOB is subject to approval, and only soft drinks, beer & wine are permitted. Please include what you wish to bring, and your coordinator will follow up. A corkage fee applies unless you have selected a bar package."
BANQUET = {"event_format": ("Banquet Style",)}
CEREMONY_SELECTIONS = ("Approve standard arrangement", "Request outdoor ceremony", "Request custom layout")
CUSTOM_LAYOUT = "we will do our best to arrange for a custom layout. Additional fees may apply. Your coordinator will reach out to discuss options"
OUTDOOR = "Please note that outdoor ceremonies are weather dependent and may not be suitable for all events. Your coordinator will reach out to discuss best options"
ADD_ON_NOTICE = "We'll do our best to accommodate all requests and use our best judgement on how to stage the room; your coordinator will reach out if there are any issues with your request."

# Set the indoor photo filename when available. Add one row per eligible layout
# rule. Put the photo and PDF files alongside the app in a folder named media.
# Photo and PDF filenames are optional individually. Each layout needs at least one.
# For banquet layouts also set table_shape to "Round tables" or "Rectangular tables".
# Reuse id/name/assets across multiple rules for the same layout.
# For Arts & Education, use formats=[""] because clients describe their setup.
INDOOR_CEREMONY_PHOTO = "indoor-ceremony.jpg"
TERRACE_COCKTAIL_PHOTO = "terrace-cocktail.jpg"
GENERAL_FLOOR_PLAN = "general-venue-floor-plan.png"
CATERER_GUIDELINES = "caterer-guidelines.pdf"
VENDOR_AGREEMENT = "vendor-policy-agreement.pdf"
BRIDAL_LOFT_NOTICE = "The bridal suite is not available for all guests. It is intended for small groups of up to 8 people for hair, makeup and dressing."
VENDOR_SETUP_NOTICE = "Please confirm with your vendors how much time they will need for setup prior to the event. If additional time is needed than what is in your current agreement, additional fees apply."
VENDOR_PICKUP_NOTICE = "All vendors must pick up any rental items, props or decor from the event within the one-hour window following the event end time."
AV_NOTICE = "We can provide a projector connection via HDMI or AirPlay. You are responsible for your own cues and for ensuring that your devices work properly. Atmosfera is not responsible for ensuring that your media plays as intended at the time you need it."
DINING_EVENT_TYPES = ("Wedding", "Private Celebration", "Corporate")


def layout_option(id_, name, format_, minimum, maximum, *, pdf="", photo="", shape="", sweetheart=None, example=""):
    return dict(id=id_, name=name, pdf=pdf, photo=photo, example=example,
                event_types=("Wedding",) if sweetheart else DINING_EVENT_TYPES,
                formats=(format_,), min_guests=minimum, max_guests=maximum,
                table_shape=shape, sweetheart=sweetheart)


def banquet_layout(id_, name, minimum, maximum, *, pdf="", photo="", shape="Rectangular tables", sweetheart=None, example=""):
    return layout_option(id_, name, "Banquet Style", minimum, maximum, pdf=pdf, photo=photo,
                         shape=shape, sweetheart=sweetheart, example=example)


LAYOUTS = [
    layout_option("indoor-cocktail", "Indoor cocktail setup", "Cocktail style", 1, 100, photo="indoor-cocktail.jpg"),
    layout_option("lounge-1", "Lounge dining setup", "Lounge dining", 1, 75, photo="lounge-dining.jpg"),
    layout_option("seminar", "Standard seminar setup", "Seminar", 1, 99, photo="indoor-ceremony.jpg", example="Example of seated rows."),
    banquet_layout("single-row", "Single row", 1, 23, pdf="Banquet-24.pdf", photo="banquet-24.jpg", example="Example of a single-row setup."),
    banquet_layout("round", "Round tables", 24, 60, pdf="Banquet-60-round.pdf", photo="banquet-round-example.jpg", shape="Round tables", sweetheart=False),
    banquet_layout("round-s", "Round tables", 24, 62, pdf="Banquet-60-round+S.pdf", photo="banquet-round-example.jpg", shape="Round tables", sweetheart=True),
    banquet_layout("u-shape", "U-shape", 24, 44, pdf="Banquet-U-44.pdf", photo="banquet-u44.jpg", sweetheart=False),
    banquet_layout("u-shape-s", "U-shape", 24, 44, pdf="Banquet-U-44+S.pdf", photo="banquet-u44.jpg", sweetheart=True),
    banquet_layout("two-rows", "2 rectangular rows", 24, 50, pdf="Banquet-48.pdf", photo="banquet-48.jpg", sweetheart=False),
    banquet_layout("two-rows-s", "2 rectangular rows", 24, 50, pdf="Banquet-48+S.pdf", photo="banquet-48.jpg", sweetheart=True, example="Photo shows the rows without the sweetheart table."),
    banquet_layout("three-rows", "3 rectangular rows", 45, 68, photo="banquet-54-sweetheart.jpg", sweetheart=False, example="Photo shows the row arrangement with a sweetheart table."),
    banquet_layout("three-rows-s", "3 rectangular rows", 45, 60, pdf="Banquet-54+S.pdf", photo="banquet-54-sweetheart.jpg", sweetheart=True),
    banquet_layout("three-rows-large-s", "3 rectangular rows", 63, 68, pdf="Banquet-66+S.pdf", photo="banquet-64-sweetheart-example.jpg", sweetheart=True),
]


def question(key, label, kind="text", *, when=None, options=(), help_text="", count=0, download=None):
    return dict(key=key, label=label, kind=kind, when=when or {}, options=options, help=help_text, count=count, download=download)


CEREMONY = {"type": ("Wedding",), "wedding_type": ("Ceremony only", "Ceremony & Reception")}
RECEPTION = {"type": ("Wedding",), "wedding_type": ("Reception only", "Ceremony & Reception")}
CEREMONY_AND_RECEPTION = {"type": ("Wedding",), "wedding_type": ("Ceremony & Reception",)}
COCKTAIL_LAYOUT = {"event_format": ("Cocktail style",)}
VENDOR_ROLES = (
    ("planner", "Event planner"),
    ("decorator", "Decorator / florist"),
    ("music", "DJ / musicians"),
    ("photo_booth", "Photo booth"),
    ("photography", "Photographer / videographer"),
    ("furniture", "Furniture rentals"),
)
ADD_ONS = (
    ("gift_table", "Add a gift table / favors table"),
    ("dessert_table", "Add a dessert table"),
    ("cake_stand", "Add a cake stand"),
    ("vendor_area", "Assign area for vendor cart or photo booth"),
)
TERRACE_DESCRIPTION = "This is our standard cocktail style setup on the terrace. Guest access to the terrace is included with your reservation, weather permitting. The terrace closes at 10pm on weekdays and 11pm on weekends."
TERRACE_WEATHER = "Cocktail hour on the terrace is contingent on the weather. If weather doesn’t cooperate, we may move cocktail hour inside by the main bar while our team flips the room, or arrange an outdoor pavilion rental."
TERRACE_CONFIRMATION = "Confirm the terrace plan for cocktail hour, weather permitting"
PAVILION_FEE = "The outdoor pavilion is an additional $900 fee and requires at least 48 hours’ notice."
OTHER_TERRACE_EVENTS = {"type": ("Private Celebration", "Corporate")}
BUFFET = {"in_house_buffet": ("Yes",)}
DINNER = {"in_house_dinner": ("Yes",)}
BUFFET_DESSERTS = ("Coconut flan", "Tres leches")
DINNER_DESSERTS = ("Coconut flan", "Fried red velvet Oreos", "Guava & cheese empanadas", "Chocolate chip cookies", "Lava cake", "Cheesecake", "Cheesecake (vegan option)")
MENU_EXTRAS = {
    "buffet_extra_entrees": "buffet_entrees",
    "dinner_extra_entrees": "dinner_entrees",
    "buffet_extra_desserts": "buffet_dessert",
    "dinner_extra_desserts": "dinner_dessert",
}

IN_HOUSE_MENUS = [
    question("buffet_heading", "In-house buffet menu", "group", when=BUFFET),
    question("buffet_entrees", "Protein entrées · choose three", "multi", when=BUFFET, options=BUFFET_ENTREES, count=3),
    question("buffet_extra_entrees", "Additional entrées · $10 per person each", "menu_extras", when=BUFFET, options=BUFFET_ENTREES, count=len(BUFFET_ENTREES)),
    question("buffet_side", "Side · choose one", "choice", when=BUFFET, options=("Eggplant Parmesan", "Sautéed eggplant", "Mixed vegetables", "Mashed potatoes", "Pastelón", "Stewed beans", "Stewed peas", "Sweet plantains", "Elotes")),
    question("buffet_pasta", "Pasta · choose one", "choice", when=BUFFET, options=("Fettuccine Alfredo (chicken or seafood variants)", "Penne alla vodka (chicken or shrimp variants)", "Mac & cheese (chicken or shrimp variants)", "Lasagna", "Baked ziti", "Spaghetti with turkey meatballs")),
    question("buffet_rice", "Rice · choose one", "choice", when=BUFFET, options=("Moro with peas", "Moro with black beans", "Moro with red beans", "Vegetable rice", "Yellow rice", "White rice", "Seafood rice (paella)", "Spanish fried rice (chofan; chicken, shrimp or mixed variants)")),
    question("buffet_salad", "Salad · choose one", "choice", when=BUFFET, options=("Macaroni salad", "Potato salad", "Garden salad", "Caesar salad", "Greek salad")),
    question("buffet_dessert", "Optional dessert · $5 per person", "choice", when=BUFFET, options=BUFFET_DESSERTS),
    question("buffet_extra_desserts", "Additional dessert · $5 per person each", "menu_extras", when={"buffet_dessert": BUFFET_DESSERTS}, options=BUFFET_DESSERTS, count=len(BUFFET_DESSERTS)),
    question("chef_experience", "Add a chef’s experience", "check", when=BUFFET, help_text="Adds hot appetizers prepared fresh by the chef alongside the buffet."),
    question("dinner_heading", "In-house plated or family-style menu", "group", when=DINNER),
    question("dinner_appetizers", "Dinner appetizers · choose four", "multi", when=DINNER, options=(*APPETIZERS, "Shrimp ceviche (cold)", "Goat cheese salad (cold)"), count=4),
    question("dinner_appetizer_service", "How would you like the appetizers served?", "choice", when=DINNER, options=("Served at the tables", "Passed before dinner")),
    question("dinner_entrees", "Dinner entrées · choose two", "multi", when=DINNER, options=DINNER_ENTREES, count=2),
    question("dinner_extra_entrees", "Additional entrées · $10 per person each", "menu_extras", when=DINNER, options=DINNER_ENTREES, count=len(DINNER_ENTREES)),
    question("dinner_sides", "Dinner sides · choose two", "multi", when=DINNER, options=DINNER_SIDES, count=2),
    question("plant_based_request", "Would you like to request any plant-based substitutes?", "check", when=DINNER),
    question("plant_based_choices", "Plant-based substitutes · choose up to three", "dropdown_multi", when={"plant_based_request": ("Yes",)}, options=PLANT_BASED, count=3, help_text="A coordinator will reach out to discuss further."),
    question("dinner_dessert", "Dinner dessert · choose one", "choice", when=DINNER, options=DINNER_DESSERTS),
    question("dinner_extra_desserts", "Additional dessert · $5 per person each", "menu_extras", when=DINNER, options=DINNER_DESSERTS, count=len(DINNER_DESSERTS)),
    question("add_passed", "Add an in-house passed appetizer package", "check", when={"food_provider": ("In-House",), "event_format": ("Lounge dining", "Banquet Style"), "corporate_food_addons": ("No",), "in_house_dinner": ("No",)}, help_text="Includes food. Choose four appetizers below."),
    question("hot_appetizers", "Hot appetizers · choose four", "multi", when={"in_house_hot_menu": ("Yes",)}, options=APPETIZERS, count=4),
    question("menu_confirmation", "Menu confirmation", "notice", when={"in_house_menu": ("Yes",)}, help_text=MENU_CONFIRMATION),
]

QUESTIONS = {
    "Event Details": [
        question("name", "Name on the booking"),
        question("primary_email", "Primary email address", "email", help_text="We’ll send your private link here so you can finish the form or update your answers later."),
        question("date", "Event date", "date"),
        question("contact", "Day-of-Contact"),
        question("phone", "Phone number", "tel"),
        question("type", "Type of Event", "choice", options=EVENT_TYPES),
        question("wedding_type", "Wedding event", "choice", when={"type": ("Wedding",)}, options=WEDDING_TYPES),
        question("occasion", "Occasion", when={"type": ("Private Celebration", "Corporate")}),
        question("event_description", "Describe your event", when={"type": ("Arts & Education",)}),
        question("setup", "Setup Start", "time", help_text="Your package may include some setup time; additional time can be requested at an hourly rate; please check with your vendors or decorating team how much setup you will need in total"),
        question("start", "Event Start", "time", help_text="The time that guests will begin to arrive"),
        question("ceremony_start", "Ceremony start time", "time", when=CEREMONY_AND_RECEPTION),
        question("dinner_start", "Dinner start time", "time", when=CEREMONY_AND_RECEPTION),
        question("end", "Event End", "time", help_text="The time that the event fully concludes and all guests are out of the venue. Clients & vendors have a 1-hour grace period for loadout"),
        question("guests", "Expected Guest count", "number"),
    ],
    "Venue Layout": [
        question("ceremony_heading", "Ceremony", "group", when=CEREMONY),
        question("ceremony_layout", "Select ceremony layout", "choice", when=CEREMONY, options=CEREMONY_SELECTIONS),
        question("cocktail_hour_heading", "Cocktail Hour", "group", when=CEREMONY_AND_RECEPTION),
        question("terrace_setup", "Terrace setup", "notice", when=CEREMONY_AND_RECEPTION, help_text=TERRACE_DESCRIPTION),
        question("cocktail_weather", "Terrace weather plan", "notice", when=CEREMONY_AND_RECEPTION, help_text=TERRACE_WEATHER),
        question("cocktail_hour_confirm", TERRACE_CONFIRMATION, "check", when=CEREMONY_AND_RECEPTION),
        question("pavilion", "Inquire about outdoor pavilion", "check", when=CEREMONY_AND_RECEPTION),
        question("pavilion_notice", "Outdoor pavilion", "notice", when={"pavilion": ("Yes",)}, help_text=PAVILION_FEE),
        question("reception_heading", "Reception", "group", when=RECEPTION),
        question("private_format", "Event format", "choice", when={"type": ("Private Celebration",)}, options=FORMATS),
        question("wedding_format", "Event format", "choice", when={"type": ("Wedding",), "wedding_type": ("Reception only",)}, options=FORMATS),
        question("reception_format", "Reception format", "choice", when=CEREMONY_AND_RECEPTION, options=FORMATS),
        question("corporate_format", "Event format", "choice", when={"type": ("Corporate",)}, options=(*FORMATS, "Seminar")),
        question("arts_setup", "Please describe how you will need the room setup. Please note that tables & seating are limited for this event format", "long", when={"type": ("Arts & Education",)}),
        question("sweetheart", "Would you like a sweetheart table?", "yes_no", when={**RECEPTION, "seated_reception": ("Yes",)}, help_text="A separate 3' table for the couple."),
        question("lounge_ack", "I acknowledge this", "check"),
        question("layout", "Choose a floor plan", "layout"),
        question("terrace_setup_other", "Terrace setup", "notice", when={"full_wedding": ("No",)}, help_text=TERRACE_DESCRIPTION),
        question("other_terrace_weather", "Terrace weather plan", "notice", when=OTHER_TERRACE_EVENTS, help_text=TERRACE_WEATHER),
        question("other_terrace_confirm", TERRACE_CONFIRMATION, "check", when=OTHER_TERRACE_EVENTS),
        question("other_pavilion", "Inquire about outdoor pavilion", "check", when=OTHER_TERRACE_EVENTS),
        question("other_pavilion_notice", "Outdoor pavilion", "notice", when={"other_pavilion": ("Yes",)}, help_text=PAVILION_FEE),
        question("terrace_confirm", "Confirm standard terrace setup", "check", when={**COCKTAIL_LAYOUT, "wedding_type": ("Reception only",)}),
        question("terrace_custom", "Request custom terrace layout", "check", when={**COCKTAIL_LAYOUT, "full_wedding": ("No",)}),
        question("terrace_custom_info", "Custom terrace layout", "notice", when={"terrace_custom": ("Yes",)}, help_text=CUSTOM_LAYOUT),
        question("bridal_loft_included", "Bridal Loft", "fixed_check", when={"type": ("Wedding",)}, help_text=f"Included with your wedding package. {BRIDAL_LOFT_NOTICE}"),
        question("bridal_loft_addon", "Bridal Loft · $195 additional charge", "check", when={"type": ("Private Celebration",)}, help_text=BRIDAL_LOFT_NOTICE),
        *(question(key, label, "check", when={
            **({"ceremony_only": ("No",)} if key in ("cake_stand", "dessert_table") else {}),
            **({"arts_event": ("No",)} if key in ("gift_table", "cake_stand", "dessert_table") else {}),
        }) for key, label in ADD_ONS),
        question("additional_tables", "Request additional tables", "check", when={"type": ("Arts & Education",)}),
        question("table_count_heading", "How many additional tables will you need?", "group", when={"additional_tables": ("Yes",)}),
        question("rectangular_table_count", "6' rectangular tables", "number", when={"additional_tables": ("Yes",)}),
        question("round_table_count", "3' round tables", "number", when={"additional_tables": ("Yes",)}),
    ],
    "Catering": [
        question("ceremony_catering_notice", "Ceremony-only catering", "notice", when={"ceremony_only": ("Yes",)}, help_text="For ceremony-only bookings, Atmosfera’s grazing table is the only catering option we offer. You can also tell us about any additional food you plan to bring."),
        question("ceremony_grazing", "Add an Atmosfera grazing table", "check", when={"ceremony_only": ("Yes",)}),
        question("corporate_dining_catering_notice", "Catering required", "notice", when={"corporate_dining": ("Yes",)}, help_text="Lounge and banquet dining require catering. Corporate events use in-house catering."),
        question("corporate_catering", "Are you expecting to have any catering?", "yes_no", when={"type": ("Corporate",)}),
        question("food_provider", "Food provided by", "choice", when={"select_food_provider": ("Yes",)}, options=("In-House", "Other vendor")),
        question("corporate_food_explanation", "Corporate catering", "notice", when={"corporate_event": ("Yes",), "food_provider": ("In-House",)}, help_text="In-house catering is selected because it is the only catering option for corporate bookings."),
        question("vendor_service", "How will your vendor provide food?", "choice", when={"food_provider": ("Other vendor",)}, options=("Drop-off catering", "On-site chef")),
        question("dropoff_policy", "Drop-off catering", "notice", when={"vendor_service": ("Drop-off catering",)}, help_text=DROP_OFF_POLICY),
        question("on_site_policy", "Caterer guidelines", "guidelines", when={"vendor_service": ("On-site chef",)}, help_text=ON_SITE_POLICY, download=CATERER_GUIDELINES),
        question("arts_catering", "Are you expecting to have any catering?", "yes_no", when={"type": ("Arts & Education",)}, help_text="Catering is not expected for Arts & Education. Any food service must be fully self-supplied. Our staff will not set up tableware or serve food."),
        question("arts_food", "Food option", "choice", when={"arts_catering": ("Yes",)}, options=("Self-serve food table with grab-and-go food or finger foods", ARTS_GRAZING, ARTS_DROP_OFF)),
        question("arts_dropoff_policy", "Arts & Education drop-off catering", "notice", when={"arts_food": (ARTS_DROP_OFF,)}, help_text=ARTS_DROP_OFF_POLICY),
        question("cocktail_service", "Select service style (choose any that apply)", "group", when={"food_selected": ("Yes",), "event_format": ("Cocktail style",)}),
        question("cocktail_grazing", "Grazing Table", "check", when={"food_selected": ("Yes",), "event_format": ("Cocktail style",), "vendor_dropoff": ("No",)}),
        question("cocktail_hot", "Hot food station", "check", when={"food_selected": ("Yes",), "event_format": ("Cocktail style",), "corporate_event": ("No",)}),
        question("cocktail_passed", "Passed appetizers", "check", when={"food_selected": ("Yes",), "event_format": ("Cocktail style",), "corporate_event": ("No",)}),
        question("lounge_service", "Service style", "fixed", when={"food_selected": ("Yes",), "event_format": ("Lounge dining",)}, options=("Buffet style",), help_text="Lounge dining uses buffet service only, including when you bring an on-site chef."),
        question("banquet_service", "Select service style", "choice", when={"food_selected": ("Yes",), "event_format": ("Banquet Style",)}, options=("Buffet style", "Family style", "Plated service")),
        question("dropoff_service_explanation", "Buffet service", "notice", when={"event_format": ("Banquet Style",), "vendor_dropoff": ("Yes",)}, help_text="Buffet style is selected because drop-off catering can only be served as a buffet for banquet dining."),
        question("corporate_appetizers", "Add in-house appetizers", "check", when={"corporate_food_addons": ("Yes",), "food_provider": ("In-House",)}),
        question("corporate_hot_station", "Add a hot food station", "check", when={"corporate_food_addons": ("Yes",), "food_provider": ("In-House",)}),
        question("catering_company", "Catering company name", when={"external_food": ("Yes",)}),
        question("caterer_phone", "Caterer phone number", "tel", when={"external_food": ("Yes",)}),
        question("caterer_email", "Caterer email address", "email", when={"external_food": ("Yes",)}),
        question("chef_agreement_notice", "Vendor agreement email", "notice", when={"vendor_service": ("On-site chef",)}, help_text="We’ll email the Vendor Policy Agreement to this address when you submit your event details."),
        question("caterer_menu", "Menu you ordered", "long", when={"external_food": ("Yes",)}),
        question("dropoff_menu_limit", "Drop-off buffet limits", "notice", when={"vendor_dropoff": ("Yes",)}, help_text="Buffet options are limited. A maximum of 8 hot options is possible."),
        *IN_HOUSE_MENUS,
        question("ceremony_extra_food_requested", "Are you planning to bring or have any additional food delivered, such as cocktail bites or desserts?", "binary", when={"ceremony_only": ("Yes",)}),
        question("extra_food_requested", "Are you planning to have any additional food to be provided or delivered for your event from another vendor? Cocktail bites? Desserts? Late night food?", "binary", when={"outside_food_allowed": ("Yes",), "ceremony_only": ("No",)}),
        question("extra_food", "List the additional food and vendors", "long", when={"additional_food": ("Yes",)}),
        question("extra_food_fee", "Outside catering fees", "notice", when={"extra_food_requested": ("Yes",), "food_provider": ("In-House",)}, help_text="Additional fees may apply for outside catering if your package only includes in-house catering."),
        question("add_grazing", "Add a grazing table", "check", when={"food_selected": ("Yes",), "event_format": ("Lounge dining", "Banquet Style")}, help_text=ADD_ON_FOOD),
        question("grazing_size", "In-house grazing table size", "choice", when={"in_house_grazing": ("Yes",)}, options=GRAZING_SIZES),
        question("grazing_dietary", GRAZING_DIETARY, "long", when={"in_house_grazing": ("Yes",)}),
        question("passing_included", "Add passing service", "fixed_check", when={"in_house_appetizers": ("Yes",), "in_house_cocktail": ("No",), "corporate_event": ("No",)}, help_text="Selected automatically with your in-house appetizer package."),
        question("passing_service", "Add passing service", "check", when={"standard_catering": ("Yes",), "in_house_appetizers": ("No",), "in_house_cocktail": ("No",), "corporate_event": ("No",), "in_house_dinner": ("No",)}, help_text="Staff pass appetizers you provide. This service does not include food."),
        question("passing_fee", "Passing service fee", "notice", when={"passing_service": ("Yes",), "outside_passing": ("Yes",)}, help_text="An additional fee applies for passing service without in-house catering."),
        question("cake_cutting", "Add cake cutting", "check", when={"standard_catering": ("Yes",), "corporate_event": ("No",)}, help_text="Our staff will cut, plate and serve your cake to your guests. Subject to an additional fee if not already part of your package"),
    ],
    "Linens & Tableware": [
        question("decor_notice", "Decor", "notice", help_text=DECOR_NOTICE),
        question("linens", "Do you need table linens?", "yes_no", when={"automatic_linens": ("No",)}),
        question("linens_confirmed", "Table linens", "fixed", when={"automatic_linens": ("Yes",)}, options=("Atmosfera table linens",), help_text="Atmosfera linens are selected automatically for catered lounge and banquet dining."),
        question("linens_ack", "I acknowledge that any table linens needed for this event will be brought in by either myself or a vendor I hired", "check", when={"linens": ("No",)}),
        question("linen_color", "Table linen color", "choice", when={"using_linens": ("Yes",)}, options=LINEN_COLORS),
        question("linen_custom", "What color would you like for the table linens?", when={"linen_color": ("Custom Request",)}, help_text="Special color requests are $10 per linen."),
        question("lounge_tableware", "Add self-serve buffet tableware · $10 per person", "check", when={"event_format": ("Lounge dining",)}, help_text="Plates, napkins & cutlery are provided at the buffet table."),
        question("limited_in_house", "Table service", "fixed", when={**BANQUET, "banquet_service": ("Buffet style",), "food_provider": ("In-House",)}, options=("Limited table service · included",), help_text="Plates, cutlery and paper napkins are set at the tables. Staff will plate guests at the buffet line."),
        question("limited_external", "Table service", "fixed", when={**BANQUET, "banquet_service": ("Buffet style",), "food_provider": ("Other vendor",)}, options=("Limited table service · $15 per person",), help_text="Plates, cutlery and paper napkins are set at the tables. Staff will plate guests at the buffet line."),
        question("full_in_house", "Table service", "fixed", when={**BANQUET, "banquet_service": ("Plated service", "Family style"), "food_provider": ("In-House",)}, options=("Full table service · included",), help_text="Includes plates, cutlery, glassware and paper napkins. Staff serve guests and refill water and wine glasses."),
        question("full_external", "Table service", "fixed", when={**BANQUET, "banquet_service": ("Plated service", "Family style"), "food_provider": ("Other vendor",)}, options=("Full table service · $25 per person",), help_text="Includes plates, cutlery, glassware and paper napkins. Staff serve guests and refill water and wine glasses."),
        question("linen_napkins", "Add linen napkins · $1.50 per person", "check", when=BANQUET, help_text="Custom colors are $2.50 per person."),
        question("napkin_color", "Linen napkin color", "choice", when={"linen_napkins": ("Yes",)}, options=LINEN_COLORS),
        question("napkin_custom", "What color would you like for the linen napkins?", when={"napkin_color": ("Custom Request",)}, help_text="Custom-color linen napkins are $2.50 per person."),
    ],
    "Beverage experience": [
        question("alcohol", "Will alcohol be served?", "yes_no"),
        question("standard_bar_duration", "Open bar duration", "notice", when={"alcohol": ("Yes",), "ceremony_only": ("No",)}, help_text="Open bar packages include four hours of service for every adult guest."),
        question("ceremony_bar_duration", "Ceremony-only bar duration", "notice", when={"alcohol": ("Yes",), "ceremony_only": ("Yes",)}, help_text="Ceremony-only bar packages include two hours of cocktail-hour service for every adult guest."),
        question("bar_package", "Bar option", "choice", when={"alcohol": ("Yes",)}, options=tuple(BAR_PACKAGES)),
        *(question(f"bar_package_info_{index}", name, "notice", when={"bar_package": (name,), "ceremony_only": ("No",)}, help_text=description)
          for index, (name, description) in enumerate(BAR_PACKAGES.items()) if description),
        *(question(f"ceremony_bar_info_{index}", name, "notice", when={"bar_package": (name,), "ceremony_only": ("Yes",)}, help_text=description)
          for index, (name, description) in enumerate(CEREMONY_BAR_PACKAGES.items())),
        question("bar_inclusions", "Open bar inclusions", "notice", when={"open_bar_selected": ("Yes",)}, help_text="Atmosfera bartenders handle bar setup and service. Glassware, ice, drinking water, and cocktail napkins are included."),
        question("bar_toast", "Add a toast", "choice", when={"bar_package": tuple(name for name in BAR_PACKAGES if name != "No open bar")}, options=("Prosecco toast · $6 per person", "Champagne toast · $12 per person")),
        question("dry_event_ack", "I acknowledge", "check", when={"alcohol": ("No",)}, help_text=DRY_EVENT_NOTICE),
        question("cocktail_requests", "Which signature cocktails would you like?", "long", when={"bar_package": COCKTAIL_PACKAGES}, help_text="List the cocktail names you’d like for your package."),
        question("coffee_tea", "Coffee & tea", "check", help_text="$10 per person"),
        question("mocktail_service", "Mocktail service", "check", help_text="$15 per person"),
        question("mocktail_requests", "Which mocktails would you like?", "long", when={"mocktail_service": ("Yes",)}),
        question("beverages", "What nonalcoholic beverage service do you plan?", "long", when={"alcohol": ("No",)}),
        question("bring_own_beverages", "Request to bring own beverages", "check"),
        question("byob_details", "What would you like to bring?", "long", when={"bring_own_beverages": ("Yes",)}, help_text=BYOB_NOTICE),
        question("dry_byob", "Dry event beverages", "notice", when={"bring_own_beverages": ("Yes",), "alcohol": ("No",)}, help_text="For a dry event, you may request to bring soft drinks only."),
        question("outdoor_bar", "Outdoor bar", "check"),
        question("outdoor_bar_weather", "Outdoor bar availability", "notice", when={"outdoor_bar": ("Yes",)}, help_text="An outdoor bar is only possible if weather permits."),
        question("outdoor_bar_preference", "Which bar setup would you prefer?", "choice", when={"outdoor_bar": ("Yes",)}, options=("Outdoor bar instead of indoor bar", "Run both bars at the same time")),
        question("both_bars_fee", "Both bars", "notice", when={"outdoor_bar_preference": ("Run both bars at the same time",)}, help_text="Running both bars at the same time costs an additional $295."),
        question("bar", "Bar service notes", "long"),
    ],
    "Vendors": [
        question("vendor_setup", "Vendor setup time", "notice", help_text=VENDOR_SETUP_NOTICE),
        *(field for key, label in VENDOR_ROLES for field in (
            question(f"vendor_{key}", label, "check"),
            question(f"vendor_{key}_contact", f"{label} contact information", "long",
                     when={f"vendor_{key}": ("Yes",)}, help_text="Enter their name and phone number or email address."),
        )),
        question("vendor_agreement", "Vendor policy agreement", "guidelines", help_text="Please download the vendor policy agreement and send it to your vendors.", download=VENDOR_AGREEMENT),
        question("other_vendors", "Add other vendors", "check"),
        question("other_vendor_details", "Who are the other vendors and what are they providing?", "long", when={"other_vendors": ("Yes",)}, help_text="Include a name and contact information for each vendor."),
        question("delivery", "Will furniture or props be delivered?", "yes_no"),
        question("delivery_details", "What is being delivered and when?", "long", when={"delivery": ("Yes",)}),
        question("notes", "Vendor notes or special requests", "long", help_text="Tell us anything else we should know about your vendors or their requests."),
        question("vendor_pickup", "Vendor pickup", "notice", help_text=VENDOR_PICKUP_NOTICE),
    ],
    "Final Details": [
        question("av_access", "Will you need TV or projector access?", "yes_no"),
        question("av_notice", "TV or projector access", "notice", when={"av_access": ("Yes",)}, help_text=AV_NOTICE),
        question("av_service", "Add AV service · $175", "check", when={"av_access": ("Yes",)}, help_text="Atmosfera staff will be available for lighting, music and projector cues."),
        question("special_requests", "Special requests or things we should be aware of", "long"),
    ],
}

DB = Path(os.environ.get("ATMOSFERA_DB", Path(__file__).with_name("atmosfera.sqlite3")))
RENDER_URL = os.environ.get("RENDER_EXTERNAL_URL", "").rstrip("/")
PUBLIC_ORIGIN = os.environ.get("ATMOSFERA_PUBLIC_ORIGIN", "").rstrip("/")
ACCESS_PASSWORD = os.environ.get("ATMOSFERA_ACCESS_PASSWORD", "")


def vendor_agreement_path():
    """Find the agreement under its published filename or its original PDF name."""
    for folder in (Path(__file__).with_name("media"), Path(__file__).parent):
        if not folder.is_dir():
            continue
        for candidate in (VENDOR_AGREEMENT, "Vendor Policy Agreement.pdf"):
            path = folder / candidate
            if path.is_file():
                return path
    return None


def database():
    connection = sqlite3.connect(DB)
    connection.execute("""CREATE TABLE IF NOT EXISTS submissions (
        id TEXT PRIMARY KEY, created TEXT NOT NULL, answers TEXT NOT NULL,
        email TEXT NOT NULL, sent_at TEXT
    )""")
    connection.execute("""CREATE TABLE IF NOT EXISTS bookings (
        token_hash TEXT PRIMARY KEY, email TEXT NOT NULL, form TEXT NOT NULL,
        step INTEGER NOT NULL, version INTEGER NOT NULL, revision INTEGER NOT NULL,
        created TEXT NOT NULL, mail_attempt TEXT, link_sent INTEGER NOT NULL DEFAULT 0
    )""")
    connection.execute("""CREATE TABLE IF NOT EXISTS booking_submissions (
        submission_id TEXT PRIMARY KEY, booking TEXT NOT NULL, revision INTEGER NOT NULL,
        UNIQUE(booking, revision)
    )""")
    connection.execute("""CREATE TABLE IF NOT EXISTS caterer_agreements (
        booking TEXT NOT NULL, recipient TEXT NOT NULL COLLATE NOCASE,
        sent_at TEXT, PRIMARY KEY (booking, recipient)
    )""")
    return connection


ANSWER_KEYS = {field["key"] for fields in QUESTIONS.values() for field in fields}


def token_hash(token):
    if not re.fullmatch(r"[A-Za-z0-9_-]{43}", token):
        raise ValueError("This private link is invalid.")
    return sha256(token.encode()).hexdigest()


def read_booking(db, token):
    db.row_factory = sqlite3.Row
    booking = db.execute("SELECT * FROM bookings WHERE token_hash = ?", (token_hash(token),)).fetchone()
    if booking is None:
        raise ValueError("This private link could not be found.")
    return booking


def valid_email(value):
    return len(value) <= 254 and bool(re.fullmatch(r"[A-Za-z0-9._%+!$&'*=/^{}|~#?-]+@[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)+", value))


def save_booking(db, data, *, step, submitting=False):
    email = data.get("primary_email", [""])[0].strip()
    if not valid_email(email):
        raise ValueError("Enter a valid primary email address.")
    form = json.dumps({key: values for key, values in data.items() if key in ANSWER_KEYS})
    token = data.get("resume_token", [""])[0]
    if token:
        booking = read_booking(db, token)
        if booking["email"].casefold() != email.casefold():
            raise ValueError("Use the primary email address associated with this private link.")
        if data.get("draft_version", [""])[0] != str(booking["version"]):
            raise ValueError("This form was saved in another tab. Reopen your private link to load the latest answers.")
        db.execute("UPDATE bookings SET form = ?, step = ?, version = version + 1, revision = revision + ? WHERE token_hash = ?",
                   (form, step, int(submitting), booking["token_hash"]))
    else:
        token = secrets.token_urlsafe(32)
        now = datetime.now(timezone.utc)
        recent = db.execute("SELECT COUNT(*) FROM bookings WHERE created > ? AND email = ? COLLATE NOCASE",
                            ((now - timedelta(hours=1)).isoformat(), email)).fetchone()[0]
        if recent >= 3:
            raise ValueError("Several links were created for this email recently. Use the link already sent to your inbox.")
        db.execute("INSERT INTO bookings (token_hash, email, form, step, version, revision, created) VALUES (?, ?, ?, ?, 1, ?, ?)",
                   (token_hash(token), email, form, step, int(submitting), now.isoformat()))
    return token, read_booking(db, token)


def layout_available(answers):
    return bool(answers.get("type")) and answers.get("type") != "Arts & Education" and (
        answers["type"] != "Wedding" or answers.get("wedding_type") in RECEPTION["wedding_type"]
    )


def selected_format(answers):
    return next((answers[key] for key in FORMAT_KEYS if answers.get(key)), "")


def has_ceremony(answers):
    return all(answers.get(key) in options for key, options in CEREMONY.items())


def ceremony_only(answers):
    return answers.get("type") == "Wedding" and answers.get("wedding_type") == "Ceremony only"


def normalize_time(value):
    match = re.fullmatch(r"(\d{1,2})(?::(\d{2}))?\s*(am|pm)?", value.strip().lower())
    if not match:
        return ""
    hour, minute, period = match.groups()
    hour = int(hour)
    if period:
        if not 1 <= hour <= 12:
            return ""
        hour = hour % 12 + (12 if period == "pm" else 0)
    time = f"{hour:02}:{minute or '00'}"
    return time if time in TIME_SLOTS else ""


def schedule_issue(answers):
    def at(key):
        value = answers.get(key)
        return TIME_SLOTS.index(value) if value in TIME_SLOTS else None

    setup, start, ceremony, dinner, end = map(at, ("setup", "start", "ceremony_start", "dinner_start", "end"))
    if setup is not None and start is not None and setup >= start:
        return "Setup Start must be before Event Start."
    if ceremony is not None and start is not None and ceremony < start:
        return "Ceremony start time must be at or after Event Start."
    if ceremony is not None and dinner is not None and ceremony >= dinner:
        return "Ceremony start time must be before Dinner start time."
    if end is not None and (
        (start is not None and end <= start)
        or any(time is not None and end < time for time in (setup, ceremony, dinner))
    ):
        return "Event End must be after Event Start and cannot be earlier than any other event time."
    return ""


def catering_conditions(answers):
    arts = answers.get("type") == "Arts & Education"
    corporate = answers.get("type") == "Corporate"
    corporate_catering = answers.get("corporate_catering") == "Yes"
    only_ceremony = ceremony_only(answers)
    provider = answers.get("food_provider")
    event_format = selected_format(answers)
    in_house = provider == "In-House"
    automatic_linens = bool(provider) and event_format in ("Lounge dining", "Banquet Style")
    buffet = in_house and (event_format == "Lounge dining" or answers.get("banquet_service") == "Buffet style")
    dinner = in_house and answers.get("banquet_service") in ("Family style", "Plated service")
    appetizers = in_house and any(answers.get(key) == "Yes" for key in (
        "chef_experience", "cocktail_passed", "add_passed"
    ))
    return {
        "arts_event": "Yes" if arts else "No",
        "corporate_event": "Yes" if corporate else "No",
        "corporate_dining": "Yes" if corporate and event_format in ("Lounge dining", "Banquet Style") else "No",
        "corporate_food_addons": "Yes" if corporate and event_format in ("Seminar", "Cocktail style", "Lounge dining") else "No",
        "standard_catering": "No" if arts or only_ceremony else "Yes",
        "select_food_provider": "Yes" if not arts and not only_ceremony and (not corporate or corporate_catering) else "No",
        "ceremony_only": "Yes" if only_ceremony else "No",
        "seated_reception": "No" if event_format == "Cocktail style" else "Yes",
        "in_house_cocktail": "Yes" if in_house and event_format == "Cocktail style" else "No",
        "in_house_hot_menu": "Yes" if appetizers or (in_house and any(
            answers.get(key) == "Yes" for key in ("cocktail_hot", "corporate_appetizers", "corporate_hot_station")
        )) else "No",
        "additional_food": answers.get("ceremony_extra_food_requested" if only_ceremony else "extra_food_requested", ""),
        "open_bar_selected": "Yes" if answers.get("bar_package") in BAR_PACKAGES.keys() - {"No open bar", "Cash bar"} else "No",
        "outside_food_allowed": "Yes" if (not arts or answers.get("arts_catering") == "Yes") and (
            not corporate or corporate_catering
        ) else "No",
        "event_format": event_format,
        "full_wedding": "Yes" if all(answers.get(key) in options for key, options in CEREMONY_AND_RECEPTION.items()) else "No",
        "automatic_linens": "Yes" if automatic_linens else "No",
        "using_linens": "Yes" if automatic_linens or answers.get("linens") == "Yes" else "No",
        "in_house_buffet": "Yes" if buffet else "No",
        "in_house_dinner": "Yes" if dinner else "No",
        "outside_passing": "No" if in_house else "Yes",
        "in_house_appetizers": "Yes" if appetizers else "No",
        "in_house_menu": "Yes" if buffet or dinner or appetizers else "No",
        "food_selected": "Yes" if provider and not arts else "No",
        "vendor_dropoff": "Yes" if answers.get("vendor_service") == "Drop-off catering" else "No",
        "external_food": "Yes" if provider == "Other vendor" or answers.get("arts_food") == ARTS_DROP_OFF else "No",
        "in_house_grazing": "Yes" if (
            answers.get("ceremony_grazing") == "Yes" or answers.get("arts_food") == ARTS_GRAZING or answers.get("add_grazing") == "Yes"
            or (provider == "In-House" and answers.get("cocktail_grazing") == "Yes")
        ) else "No",
    }


REQUIRED_FIELDS = {
    *(field["key"] for field in QUESTIONS["Event Details"]),
    "ceremony_layout", "cocktail_hour_confirm", "other_terrace_confirm", "private_format", "wedding_format",
    "reception_format", "corporate_format", "sweetheart", "arts_setup", "lounge_ack",
    "corporate_catering", "vendor_service", "arts_food", "banquet_service", "dinner_appetizer_service", "catering_company",
    "caterer_phone", "caterer_email", "caterer_menu", "grazing_size",
    "buffet_side", "buffet_pasta", "buffet_rice", "buffet_salad", "dinner_dessert", "extra_food_requested", "ceremony_extra_food_requested", "extra_food",
    "linens", "linens_ack", "linen_color", "linen_custom", "napkin_color", "napkin_custom",
    "bar_package", "cocktail_requests", "byob_details", "dry_event_ack", "outdoor_bar_preference",
    "other_vendor_details", *(f"vendor_{key}_contact" for key, _ in VENDOR_ROLES),
}


def catering_options(key, options, answers):
    if key == "bar_package" and ceremony_only(answers):
        return tuple(CEREMONY_BAR_PACKAGES)
    if key == "food_provider" and answers.get("type") == "Corporate":
        return ("In-House",)
    if key == "banquet_service":
        if answers.get("vendor_service") == "Drop-off catering":
            return ("Buffet style",)
        guests = answers.get("guests")
        if answers.get("banquet_tables") != "Round tables" and not (guests and int(guests) < 50):
            return ("Buffet style", "Plated service")
    return options


def capacity_state(answers):
    guests = int(answers["guests"]) if answers.get("guests") else None
    event_format = selected_format(answers)
    catered = bool(answers.get("food_provider")) or answers.get("arts_catering") == "Yes" or answers.get("ceremony_grazing") == "Yes"
    ceremony = has_ceremony(answers)
    standing = guests is not None and guests > CAPACITY["seated"] and (ceremony or event_format == "Seminar")
    lounge = event_format == "Lounge dining"
    acknowledge = lounge and guests is not None and CAPACITY["lounge_notice"] < guests <= CAPACITY["seated"]
    errors = []
    if answers.get("additional_tables") == "Yes" and not any(
        int(answers.get(key) or 0) > 0 for key in ("rectangular_table_count", "round_table_count")
    ):
        errors.append("Enter a quantity for at least one type of additional table.")
    if guests is not None:
        if guests > CAPACITY["cocktail"]:
            errors.append("The venue can accommodate a maximum of 100 guests.")
        elif catered and guests > CAPACITY["seated"]:
            errors.append("Catered events can have up to 75 guests.")
        elif event_format == "Banquet Style" and guests > CAPACITY["rectangular"]:
            errors.append("Banquet seating can accommodate up to 68 guests, including the couple.")
        elif lounge and guests > CAPACITY["seated"]:
            errors.append("Lounge dining can accommodate up to 75 guests.")
        elif guests > CAPACITY["seated"] and event_format != "Cocktail style" and (
            guests == CAPACITY["cocktail"] or not standing
        ):
            errors.append("This guest count requires a cocktail-style event.")
    if acknowledge and answers.get("lounge_ack") != "Yes":
        errors.append("Acknowledge the Lounge dining seating notice in Venue Layout.")
    return errors, acknowledge


def eligible_layouts(answers):
    if not layout_available(answers) or not answers.get("guests"):
        return {}
    event_format = selected_format(answers)
    if answers["type"] != "Arts & Education" and not event_format:
        return {}
    guests = int(answers["guests"])
    return {row["id"]: row for row in LAYOUTS if (
        answers["type"] in row["event_types"] and event_format in row["formats"]
        and row["min_guests"] <= guests <= row["max_guests"]
        and (row["sweetheart"] is None or row["sweetheart"] == (answers.get("sweetheart") == "Yes"))
    )}


def collect(form):
    sections = {}
    accepted = {}
    for section, questions in QUESTIONS.items():
        answers = {}
        for field in questions:
            key, label, kind = (field[prop] for prop in ("key", "label", "kind"))
            context = {**accepted, **catering_conditions(accepted)}
            if any(context.get(parent) not in allowed for parent, allowed in field["when"].items()):
                continue
            if kind in ("notice", "group", "guidelines"):
                continue
            if kind == "layout" and not layout_available(accepted):
                continue
            if key == "lounge_ack" and not capacity_state(accepted)[1]:
                continue
            if kind in ("multi", "dropdown_multi", "menu_extras"):
                selections = form.get(key, [])
                count = field["count"]
                minimum = {"dropdown_multi": 1, "menu_extras": 0}.get(kind, count)
                if kind == "menu_extras":
                    if set(selections).intersection(form.get(MENU_EXTRAS[key], [])):
                        raise ValueError("Choose additional dishes that are not already on your menu.")
                    if not selections:
                        continue
                if not minimum <= len(selections) <= count or len(set(selections)) != len(selections) or any(
                    selection not in field["options"] for selection in selections
                ):
                    amount = f"between {minimum} and {count}" if minimum != count else f"exactly {count}"
                    raise ValueError(f"Choose {amount} options for “{label}”.")
                answers[label] = "; ".join(selections)
                continue
            if kind == "fixed":
                value = field["options"][0]
            elif kind == "fixed_check":
                value = "Yes"
            else:
                value = form.get(key, [""])[0].strip()
            if key == "layout" and value == "lounge-2":
                value = "lounge-1"
            if key == "food_provider" and not value and accepted.get("type") == "Corporate":
                value = "In-House"
            if key == "banquet_service" and not value and accepted.get("vendor_service") == "Drop-off catering":
                value = "Buffet style"
            if kind == "time" and value:
                value = normalize_time(value)
                if not value:
                    raise ValueError(f"Enter a half-hour time from 8:00 AM to midnight for “{label}”.")
            options = {"yes_no": ("Yes", "No"), "binary": ("Yes", "No"), "check": ("Yes",), "time": TIME_SLOTS}.get(kind, field["options"])
            options = catering_options(key, options, accepted)
            if len(value) > 3000 or (value and options and value not in options):
                raise ValueError("Please check your answers and try again.")
            if kind == "layout" and not value:
                raise ValueError("Choose a floor plan or request a custom layout.")
            if key == "corporate_catering" and value != "Yes" and selected_format(accepted) in ("Lounge dining", "Banquet Style"):
                raise ValueError("Lounge and banquet dining require in-house catering for corporate events.")
            if key == "food_provider" and not value and selected_format(accepted) in ("Lounge dining", "Banquet Style"):
                raise ValueError("Select who will provide food for lounge or banquet dining.")
            if key in REQUIRED_FIELDS and not value:
                raise ValueError(f"Complete this question: “{label}”.")
            if kind == "email" and value and not valid_email(value):
                raise ValueError(f"Enter a valid email address for “{label}”.")
            if value and kind == "number" and not re.fullmatch(r"[0-9]{1,9}", value):
                raise ValueError("Guest counts must be whole numbers of zero or more.")
            accepted[key] = value
            if value:
                if key == "terrace_custom" and accepted.get("terrace_confirm"):
                    raise ValueError("Choose either the standard terrace setup or a custom layout.")
                if kind == "layout" and value != "Request custom layout":
                    row = eligible_layouts(accepted).get(value)
                    if row is None:
                        raise ValueError("The selected floor plan is unavailable for these event details.")
                    if row.get("table_shape"):
                        accepted["banquet_tables"] = row["table_shape"]
                    value = row["name"]
                    if row["pdf"] or row["photo"]:
                        value += f" ({row['pdf'] or row['photo']})"
                if key in BAR_ADD_ON_RATES:
                    rate = 5 if context["open_bar_selected"] == "Yes" else BAR_ADD_ON_RATES[key]
                    value = f"{value} (${rate} per person)"
                answers[label] = value
        if answers:
            sections[section] = answers
        if section == "Event Details" and (issue := schedule_issue(accepted)):
            raise ValueError(issue)
    errors, _ = capacity_state(accepted)
    if errors:
        raise ValueError(errors[0])
    if not sections:
        raise ValueError("Enter at least one answer before submitting.")
    return sections


def email_body(identifier, created, sections, revision=1, booking_reference=""):
    title = "Updated submission" if revision > 1 else "Atmosfera event details"
    lines = [title, f"Submission {identifier}", f"Received {created}"]
    if booking_reference:
        lines.extend([f"Booking reference {booking_reference}", f"Version {revision}"])
    for section, answers in sections.items():
        lines.extend(["", section])
        lines.extend(f"{label}: {value}" for label, value in answers.items())
    return "\n".join(lines)


def mail_settings():
    return tuple(os.environ.get(f"ATMOSFERA_{key}") for key in
                 ("SMTP_HOST", "SMTP_USER", "SMTP_PASSWORD", "EMAIL_FROM"))


def send_mail(recipient, subject, body, *, pdf_attachment=None):
    host, user, password, sender = mail_settings()
    port = int(os.environ.get("ATMOSFERA_SMTP_PORT", "587"))
    with smtplib.SMTP(host, port, timeout=8) as smtp:
        smtp.starttls(context=ssl.create_default_context())
        smtp.login(user, password)
        message = EmailMessage()
        message["From"] = sender
        message["To"] = recipient
        message["Subject"] = subject
        message.set_content(body)
        if pdf_attachment:
            message.add_attachment(pdf_attachment.read_bytes(), maintype="application", subtype="pdf",
                                   filename=pdf_attachment.name)
        smtp.send_message(message)


def send_booking_link(booking, link):
    if booking["link_sent"]:
        return True
    if not all(mail_settings()):
        return False
    now = datetime.now(timezone.utc)
    with closing(database()) as db, db:
        db.execute("BEGIN IMMEDIATE")
        pending = db.execute("SELECT link_sent, mail_attempt FROM bookings WHERE token_hash = ?",
                             (booking["token_hash"],)).fetchone()
        if pending[0]:
            return True
        if pending[1] and pending[1] > (now - timedelta(minutes=5)).isoformat():
            return False
        recent = db.execute("SELECT COUNT(*) FROM bookings WHERE mail_attempt > ?",
                            ((now - timedelta(hours=1)).isoformat(),)).fetchone()[0]
        if recent >= 100:
            return False
        db.execute("UPDATE bookings SET mail_attempt = ? WHERE token_hash = ?", (now.isoformat(), booking["token_hash"]))
    send_mail(booking["email"], "Your private Atmosfera event form link",
              f"Use this private link to finish your Atmosfera event form or update your answers later.\n\n{link}\n\nIf you did not request this link, you can ignore this message.")
    with closing(database()) as db, db:
        db.execute("UPDATE bookings SET link_sent = 1 WHERE token_hash = ?", (booking["token_hash"],))
    return True


def send_coordination_messages(recipient):
    while True:
        with closing(database()) as db, db:
            db.execute("BEGIN IMMEDIATE")
            pending = db.execute("""SELECT s.id, s.email, b.revision FROM submissions s
                                    LEFT JOIN booking_submissions b ON b.submission_id = s.id
                                    WHERE s.sent_at IS NULL ORDER BY s.created LIMIT 1""").fetchone()
            if not pending:
                return
            identifier, body, revision = pending
            subject = "Updated submission" if revision and revision > 1 else "Atmosfera event submission"
            send_mail(recipient, f"{subject} {identifier[:8]}", body)
            db.execute("UPDATE submissions SET sent_at = ? WHERE id = ?",
                       (datetime.now(timezone.utc).isoformat(), identifier))


def queue_caterer_agreement(db, booking, sections):
    catering = sections.get("Catering", {})
    recipient = catering.get("Caterer email address", "") if catering.get("How will your vendor provide food?") == "On-site chef" else ""
    db.execute("DELETE FROM caterer_agreements WHERE booking = ? AND sent_at IS NULL AND recipient <> ?",
               (booking, recipient))
    if recipient:
        db.execute("INSERT OR IGNORE INTO caterer_agreements (booking, recipient) VALUES (?, ?)",
                   (booking, recipient))


def send_caterer_agreements():
    agreement = vendor_agreement_path()
    with closing(database()) as db:
        pending = db.execute("SELECT booking, recipient FROM caterer_agreements WHERE sent_at IS NULL").fetchall()
    if not pending:
        return
    if agreement is None:
        print("Caterer agreement email pending: vendor policy PDF is missing.", file=sys.stderr, flush=True)
        return
    for booking, recipient in pending:
        try:
            with closing(database()) as db, db:
                db.execute("BEGIN IMMEDIATE")
                if not db.execute("SELECT 1 FROM caterer_agreements WHERE booking = ? AND recipient = ? AND sent_at IS NULL",
                                  (booking, recipient)).fetchone():
                    continue
                send_mail(recipient, "Atmosfera Vendor Policy Agreement",
                          "Hello,\n\nYou were listed as the on-site caterer for an upcoming event at Atmosfera. Please review the attached Vendor Policy Agreement before the event.\n\nThank you,\nAtmosfera",
                          pdf_attachment=agreement)
                db.execute("UPDATE caterer_agreements SET sent_at = ? WHERE booking = ? AND recipient = ?",
                           (datetime.now(timezone.utc).isoformat(), booking, recipient))
        except (OSError, smtplib.SMTPException, ValueError) as error:
            print(f"Caterer agreement email pending: {type(error).__name__}.", file=sys.stderr, flush=True)


def send_pending():
    if not all(mail_settings()):
        return False
    recipient = os.environ.get("ATMOSFERA_EMAIL_TO")
    try:
        if recipient:
            send_coordination_messages(recipient)
    finally:
        send_caterer_agreements()
    return bool(recipient)


def render_form():
    fields = []
    for index, (section, questions) in enumerate(QUESTIONS.items()):
        fields.append(f'<fieldset class="step" data-title="{escape(section)}" {"hidden" if index else ""}><legend>{escape(section)}</legend>')
        if section == "Venue Layout":
            plan_url = escape(media_url(GENERAL_FLOOR_PLAN), quote=True)
            fields.append(f'<p><button type="button" class="secondary" id="general-plan" data-preview="{plan_url}">View general venue floor plan</button></p>')
            fields.append("<p>Atmosfera staff will setup the venue according to your selected event format and guest count, and we'll use our best discretion to make final configurations. For custom tailored setups, additional consultation is required.</p>")
            fields.append('<p>Photos and floor plans show example setups. Your final configuration may vary.</p>')
        for field in questions:
            key, label, kind = (field[prop] for prop in ("key", "label", "kind"))
            conditions = escape(json.dumps(field["when"]), quote=True)
            if key == "contact":
                fields.append('<div class="contact-row">')
            if key == "ceremony_layout" and INDOOR_CEREMONY_PHOTO:
                photo = escape(media_url(INDOOR_CEREMONY_PHOTO), quote=True)
                fields.append(f'<figure data-when="{conditions}"><img src="{photo}" alt="Chairs arranged in rows for an indoor ceremony"><figcaption>Standard indoor ceremony arrangement</figcaption></figure>')
            if key in ("terrace_setup", "terrace_setup_other"):
                photo = Path(__file__).with_name("media") / TERRACE_COCKTAIL_PHOTO
                if photo.is_file():
                    src = escape(media_url(TERRACE_COCKTAIL_PHOTO), quote=True)
                    fields.append(f'<div data-when="{conditions}" hidden><img src="{src}" alt="Standard cocktail style setup on the terrace"></div>')
            if kind in ("notice", "group", "guidelines"):
                if kind == "guidelines":
                    filename = field["download"]
                    is_vendor_agreement = filename in (CATERER_GUIDELINES, VENDOR_AGREEMENT)
                    guidelines = vendor_agreement_path() if is_vendor_agreement else Path(__file__).with_name("media") / filename
                    if is_vendor_agreement:
                        filename = VENDOR_AGREEMENT
                    document_name = escape(label.lower())
                    link = (f'<a href="{escape(media_url(filename), quote=True)}" download>Download {document_name} (PDF)</a>'
                            if guidelines and guidelines.is_file() else f'<p>The {document_name} PDF will be available here once added.</p>')
                    notice_class = "notice vendor-agreement" if key == "vendor_agreement" else "notice"
                    fields.append(f'<div class="{notice_class}" data-when="{conditions}" hidden><p>{escape(field["help"])}</p>{link}</div>')
                    continue
                content = field["help"] if kind == "notice" else label
                tag = "p" if kind == "notice" else "h2"
                fields.append(f'<{tag} class="{kind}" data-when="{conditions}" hidden>{escape(content)}</{tag}>')
                continue
            if kind in ("multi", "dropdown_multi", "menu_extras"):
                items = []
                for index, option in enumerate(field["options"]):
                    option_id = f"{key}-{index}"
                    items.append(f'<label class="menu-option" for="{option_id}"><input type="checkbox" id="{option_id}" name="{key}" value="{escape(option, quote=True)}">{escape(option)}</label>')
                choices = "".join(items)
                minimum = field["count"]
                help_text = ""
                if kind == "dropdown_multi":
                    minimum = 1
                    choices = f'<details><summary>Select plant-based options</summary>{choices}</details>'
                    help_text = f'<p class="notice">{escape(field["help"])}</p>'
                elif kind == "menu_extras":
                    minimum = 0
                    choices = f'<details><summary>Choose optional additions</summary>{choices}</details>'
                fields.append(f'<fieldset class="field menu-options" data-key="{key}" data-when="{conditions}" data-count="{field["count"]}" data-min="{minimum}" aria-describedby="{key}-status"><legend>{escape(label)}</legend><small id="{key}-status" aria-live="polite"></small>{choices}{help_text}</fieldset>')
                continue
            if kind == "binary":
                fields.append(f'<fieldset class="field binary" data-key="{key}" data-when="{conditions}"><legend>{escape(label)} *</legend><label><input required type="radio" name="{key}" value="Yes"> Yes</label><label><input required type="radio" name="{key}" value="No"> No</label></fieldset>')
                continue
            if kind == "time":
                choices = "".join(
                    f'<option value="{slot}">{int(slot[:2]) % 12 or 12}:{slot[3:]} {"AM" if int(slot[:2]) < 12 else "PM"}{" (midnight)" if slot == "00:00" else ""}</option>'
                    for slot in TIME_SLOTS
                )
                control = (f'<div class="time-controls"><input type="text" name="{key}" id="{key}" placeholder="e.g. 6:30 PM" autocomplete="off">'
                           f'<select data-time-picker="{key}" aria-label="Choose {escape(label, quote=True)}"><option value="">Choose a time</option>{choices}</select></div>')
            elif kind in ("yes_no", "choice", "layout"):
                options = ("Yes", "No") if kind == "yes_no" else field["options"]
                choices = "".join(f'<option value="{escape(value, quote=True)}">{escape(value)}</option>' for value in options)
                control = f'<select name="{key}" id="{key}"><option value="">Choose</option>{choices}</select>'
            elif kind == "long":
                control = f'<textarea id="{key}" name="{key}" maxlength="3000" rows="4"></textarea>'
            elif kind in ("check", "fixed_check"):
                fixed = ' checked disabled data-fixed' if kind == "fixed_check" else ""
                control = f'<input id="{key}" name="{key}" type="checkbox" value="Yes"{fixed}>'
            elif kind == "fixed":
                control = f'<input id="{key}" name="{key}" value="{escape(field["options"][0], quote=True)}" readonly>'
            else:
                extra = ' min="0" max="999999999" step="1"' if kind == "number" else ""
                control = f'<input id="{key}" name="{key}" type="{kind}"{extra}>'
            if key in REQUIRED_FIELDS:
                control = control.replace(f'id="{key}"', f'id="{key}" required')
            help_text = ""
            if field["help"]:
                help_text = f'<small id="{key}-help">{escape(field["help"])}</small>'
                control = control.replace(f'id="{key}"', f'id="{key}" aria-describedby="{key}-help"')
            if key in REQUIRED_FIELDS:
                label += " *"
            style = "check" if kind == "fixed_check" else kind
            fields.append(f'<div class="field {style}" data-when="{conditions}" data-key="{key}"><label for="{key}">{escape(label)}</label>{help_text}{control}</div>')
            if key == "phone":
                fields.append('</div>')
            if key == "alcohol":
                fields.append('<p><button type="button" class="secondary" id="bar-info">More about bar service</button></p>')
            if key == "guests":
                fields.append('<p id="billing-notice" class="notice" hidden aria-live="polite"></p>')
            if key == "corporate_format":
                fields.append('<p id="format-capacity-notice" class="notice" hidden aria-live="polite"></p>')
                fields.append('<ul id="format-descriptions" hidden></ul>')
            if key == "ceremony_layout":
                fields.append('<p id="seating-notice" class="notice" hidden aria-live="polite"></p>')
            if key == "lounge_ack":
                fields.insert(len(fields) - 1, '<p id="lounge-notice" class="notice" hidden aria-live="polite"></p>')
            if key == "ceremony_layout":
                fields.append('<p class="notice" id="ceremony-notice" hidden aria-live="polite"></p>')
            if key == "layout":
                fields.append('<p id="layout-status" aria-live="polite"></p><div id="layout-media"></div><p class="notice" id="layout-notice" hidden aria-live="polite"></p>')
        if section == "Venue Layout":
            fields.append(f'<p class="notice" id="addons-notice" hidden aria-live="polite">{escape(ADD_ON_NOTICE)}</p>')
        fields.append('<p class="notice step-error" hidden role="alert"></p>')
        fields.append("</fieldset>")
    config = json.dumps(dict(
        layouts=[dict(row, photo_url=media_url(row["photo"]) if row["photo"] else "",
                      preview_url=media_url(plan_preview(row["pdf"])) if row["pdf"] else "") for row in LAYOUTS],
        outdoor=OUTDOOR, custom=CUSTOM_LAYOUT, addons=[key for key, _ in ADD_ONS],
        capacity=CAPACITY, format_keys=FORMAT_KEYS, descriptions=FORMAT_DESCRIPTIONS,
        seated_notice=SEATING_NOTICE, lounge_notice=LOUNGE_NOTICE,
        arts_grazing=ARTS_GRAZING, arts_dropoff=ARTS_DROP_OFF,
        dining_plan_notice=DINING_PLAN_NOTICE,
        time_slots=TIME_SLOTS, ceremony_bar_packages=list(CEREMONY_BAR_PACKAGES),
        bar_add_on_rates=BAR_ADD_ON_RATES,
        menu_extras=MENU_EXTRAS,
    )).replace("<", "\\u003c")
    local_note = "" if RENDER_URL or PUBLIC_ORIGIN else "<p>Local test form. Use sample answers.</p>"
    return f"""<p id="progress" aria-live="polite"></p>
    <h1 id="step-title" tabindex="-1">Event Details</h1>{local_note}
    <p class="required-note" id="required-note">Fields marked * are required.</p>
    <noscript><p>Enable JavaScript to use the step-by-step form.</p></noscript>
    <form method="post" action="/" novalidate><input type="hidden" name="id" value="{uuid4().hex}">
    <input type="hidden" name="resume_token"><input type="hidden" name="draft_version">
    {''.join(fields)}
    <section class="step" data-title="Review" hidden>
      <p>Review your answers and use Edit to update any section.</p><div id="review-answers"></div>
    </section>
    <nav aria-label="Form steps">
      <button type="button" id="back" hidden>Back</button>
      <button type="button" id="next">Next</button>
      <button type="button" id="return-review" hidden>Return to review</button>
      <button type="submit" id="submit" hidden>Submit event details</button>
    </nav>
    <div id="draft-tools" aria-label="Save options">
      <button type="button" id="save-draft" class="secondary">Save and finish later</button>
      <button type="button" id="copy-draft-link" class="secondary" disabled>Copy private link</button>
    </div>
    <p id="draft-status" role="status" aria-live="polite" hidden></p>
    </form>
    <dialog id="draft-saved" aria-labelledby="draft-saved-title">
      <h2 id="draft-saved-title">Answers have been saved.</h2>
      <p>You may return to this form anytime to continue editing.</p>
      <form method="dialog"><button autofocus>Continue editing</button></form>
    </dialog>
    <dialog id="plan-lightbox" aria-labelledby="plan-lightbox-title">
      <div class="lightbox-header">
        <h2 id="plan-lightbox-title"></h2>
        <button type="button" id="plan-zoom" class="secondary" aria-pressed="false">Zoom in</button>
        <form method="dialog"><button autofocus>Close</button></form>
      </div>
      <p id="plan-caption" hidden></p>
      <div id="plan-image-frame"><img id="plan-image" alt=""></div>
    </dialog>
    <dialog id="bar-summary" aria-labelledby="bar-summary-title">
      <div class="lightbox-header">
        <h2 id="bar-summary-title">Bar service at Atmosfera</h2>
        <form method="dialog"><button autofocus>Close</button></form>
      </div>
      <ul>
        <li><span id="bar-summary-duration"></span> The bar closes 30 minutes before the event ends, with last call 15 minutes before closing.</li>
        <li>Popular cocktails include margaritas, palomas, espresso martinis, and old fashioneds. Ask your coordinator about custom requests.</li>
        <li id="bar-summary-cash">{escape(BAR_PACKAGES["Cash bar"])}</li>
        <li>Only Atmosfera staff serve from the bar. Shots and straight pours are unavailable. Outside beverages require approval.</li>
      </ul>
    </dialog>
    <script type="application/json" id="form-config">{config}</script><script>{FORM_SCRIPT}</script>"""


def media_url(filename):
    return "/media/" + quote(filename, safe="")


def plan_preview(pdf):
    return f"{Path(pdf).stem}-preview.png"


FORM_SCRIPT = """
const config = JSON.parse(document.querySelector('#form-config').textContent);
const form = document.querySelector('main > form');
const steps = [...form.querySelectorAll('.step')];
const reviewIndex = steps.length - 1;
const back = document.querySelector('#back');
const next = document.querySelector('#next');
const submit = document.querySelector('#submit');
const returnReview = document.querySelector('#return-review');
const saveDraft = document.querySelector('#save-draft');
const draftStatus = document.querySelector('#draft-status');
const copyDraftLink = document.querySelector('#copy-draft-link');
const layout = form.elements.layout;
const custom = 'Request custom layout';
let step = 0;
let editing = false;
let savingDraft = false;
let privateLink = '';

function draftMessage(message) {
  draftStatus.textContent = message;
  draftStatus.hidden = !message;
}

async function draftRequest(action, data) {
  const response = await fetch('/draft/' + action, {method: 'POST', body: data});
  const result = await response.json();
  if (!response.ok) throw new Error(result.error || 'The form could not be saved. Please try again.');
  return result;
}

function connectDraft(token, result) {
  form.elements.resume_token.value = token;
  form.elements.draft_version.value = String(result.version);
  form.elements.primary_email.readOnly = true;
  submit.textContent = result.revision ? 'Submit updated details' : 'Submit event details';
  privateLink = window.location.origin + '/#resume=' + token;
  copyDraftLink.disabled = false;
}

saveDraft.onclick = async () => {
  const email = form.elements.primary_email;
  if (!email.validity.valid || !email.value.trim()) {
    openStep(0);
    email.reportValidity();
    return;
  }
  savingDraft = true;
  saveDraft.disabled = true;
  submit.disabled = true;
  const data = new URLSearchParams(new FormData(form));
  data.set('draft_step', String(step));
  draftMessage('Saving your progress…');
  try {
    const result = await draftRequest('save', data);
    connectDraft(result.token, result);
    window.history.replaceState(null, '', privateLink);
    draftMessage(result.emailed ? '' : 'We couldn’t email your private link. Use Copy private link to keep it.');
    document.querySelector('#draft-saved').showModal();
  } catch (error) {
    draftMessage(error.message || 'Your progress couldn’t be saved. Please try again.');
  } finally {
    savingDraft = false;
    saveDraft.disabled = false;
    submit.disabled = false;
  }
};

copyDraftLink.onclick = async () => {
  try {
    await navigator.clipboard.writeText(privateLink);
    draftMessage('Private link copied.');
  } catch {
    draftMessage('Clipboard access was blocked. Allow clipboard access in your browser and try again.');
  }
};

function restoreAnswers(answers) {
  for (const input of form.querySelectorAll('[name]')) {
    const saved = answers[input.name];
    if (!saved || input === layout || input.name === 'banquet_service') continue;
    if (input.type === 'checkbox' || input.type === 'radio') {
      if (!input.hasAttribute('data-fixed')) input.checked = saved.includes(input.value);
    } else if (!input.readOnly) {
      input.value = saved[0];
    }
  }
  if (answers.type?.[0] === 'Corporate' && !answers.corporate_catering && answers.food_provider?.[0] === 'In-House') {
    form.elements.corporate_catering.value = 'Yes';
  }
  if (['Private Celebration', 'Corporate'].includes(answers.type?.[0]) && answers.terrace_confirm?.[0] === 'Yes') {
    form.elements.other_terrace_confirm.checked = true;
  }
  update();
  const savedLayout = answers.layout?.[0] || '';
  layout.value = savedLayout === 'lounge-2' ? 'lounge-1' : savedLayout;
  update();
  if (answers.banquet_service) form.elements.banquet_service.value = answers.banquet_service[0];
  update();
}

async function resumeDraft() {
  const token = new URLSearchParams(window.location.hash.slice(1)).get('resume');
  if (!token) return;
  form.inert = true;
  try {
    const result = await draftRequest('open', new URLSearchParams({resume_token: token}));
    restoreAnswers(result.answers);
    connectDraft(token, result);
    openStep(Math.min(result.step, reviewIndex));
    draftMessage(result.revision
      ? 'You can edit your saved answers here. Coordination is notified when you submit updated details.'
      : 'Your saved answers are ready to continue.');
  } catch (error) {
    draftMessage(error.message || 'The private link couldn’t be opened. Please try again.');
    draftStatus.scrollIntoView({block: 'nearest'});
  } finally {
    form.inert = false;
  }
}
const lightbox = document.querySelector('#plan-lightbox');
const planImage = document.querySelector('#plan-image');
const planFrame = document.querySelector('#plan-image-frame');
const planZoom = document.querySelector('#plan-zoom');

function setPlanZoom(zoomed) {
  planFrame.classList.toggle('zoomed', zoomed);
  planZoom.textContent = zoomed ? 'Zoom out' : 'Zoom in';
  planZoom.setAttribute('aria-pressed', String(zoomed));
  planFrame.scrollTo(0, 0);
}

function showPlan(src, title, caption = '') {
  document.querySelector('#plan-lightbox-title').textContent = title;
  planImage.src = src;
  planImage.alt = title;
  const captionNode = document.querySelector('#plan-caption');
  captionNode.textContent = caption;
  captionNode.hidden = !caption;
  setPlanZoom(false);
  lightbox.showModal();
}

planZoom.onclick = () => setPlanZoom(planZoom.getAttribute('aria-pressed') !== 'true');
lightbox.onclick = event => {
  if (event.target === lightbox) lightbox.close();
};
const generalPlan = document.querySelector('#general-plan');
generalPlan.onclick = () => showPlan(generalPlan.dataset.preview, 'General venue floor plan');
document.querySelector('#bar-info').onclick = () => {
  const ceremonyOnly = isCeremonyOnly();
  document.querySelector('#bar-summary-duration').textContent = ceremonyOnly
    ? 'Ceremony-only bar packages include two hours of cocktail-hour service.'
    : 'Open bar packages include four hours of service with Atmosfera’s bartenders.';
  document.querySelector('#bar-summary-cash').hidden = ceremonyOnly;
  document.querySelector('#bar-summary').showModal();
};
const capacity = config.capacity;
const venueIndex = steps.findIndex(panel => panel.dataset.title === 'Venue Layout');
const cateringIndex = steps.findIndex(panel => panel.dataset.title === 'Catering');

function value(key) {
  const input = form.elements[key];
  if (input instanceof RadioNodeList) return [...input].find(option => !option.disabled && option.checked)?.value || '';
  if (input.hasAttribute('data-fixed')) return input.closest('.field').hidden ? '' : input.value;
  if (input.disabled || (input.type === 'checkbox' && !input.checked)) return '';
  return input.value.trim();
}

function showNotice(id, message) {
  const notice = document.getElementById(id);
  notice.textContent = message;
  notice.hidden = !message;
}

function conditionValue(key) {
  const type = value('type');
  const corporate = type === 'Corporate';
  const corporateCatering = value('corporate_catering') === 'Yes';
  const ceremonyOnly = isCeremonyOnly();
  const provider = value('food_provider');
  const artsFood = value('arts_food');
  const format = config.format_keys.map(value).find(Boolean) || '';
  const inHouse = provider === 'In-House';
  const automaticLinens = Boolean(provider) && ['Lounge dining', 'Banquet Style'].includes(format);
  const buffet = inHouse && (format === 'Lounge dining' || value('banquet_service') === 'Buffet style');
  const dinner = inHouse && ['Family style', 'Plated service'].includes(value('banquet_service'));
  const appetizers = inHouse && ['chef_experience', 'cocktail_passed', 'add_passed'].some(value);
  const derived = {
    arts_event: type === 'Arts & Education' ? 'Yes' : 'No',
    corporate_event: corporate ? 'Yes' : 'No',
    corporate_dining: corporate && ['Lounge dining', 'Banquet Style'].includes(format) ? 'Yes' : 'No',
    corporate_food_addons: corporate && ['Seminar', 'Cocktail style', 'Lounge dining'].includes(format) ? 'Yes' : 'No',
    standard_catering: type === 'Arts & Education' || ceremonyOnly ? 'No' : 'Yes',
    select_food_provider: type !== 'Arts & Education' && !ceremonyOnly && (!corporate || corporateCatering) ? 'Yes' : 'No',
    ceremony_only: ceremonyOnly ? 'Yes' : 'No',
    seated_reception: format === 'Cocktail style' ? 'No' : 'Yes',
    in_house_cocktail: inHouse && format === 'Cocktail style' ? 'Yes' : 'No',
    in_house_hot_menu: appetizers || (inHouse && ['cocktail_hot', 'corporate_appetizers', 'corporate_hot_station'].some(value)) ? 'Yes' : 'No',
    additional_food: value(ceremonyOnly ? 'ceremony_extra_food_requested' : 'extra_food_requested'),
    open_bar_selected: ['Sip & Savor', 'Spirits', 'Classic', 'Indulgence', 'Extravagance'].includes(value('bar_package')) ? 'Yes' : 'No',
    outside_food_allowed: (type !== 'Arts & Education' || value('arts_catering') === 'Yes') &&
      (!corporate || corporateCatering) ? 'Yes' : 'No',
    event_format: format,
    full_wedding: type === 'Wedding' && value('wedding_type') === 'Ceremony & Reception' ? 'Yes' : 'No',
    automatic_linens: automaticLinens ? 'Yes' : 'No',
    using_linens: automaticLinens || value('linens') === 'Yes' ? 'Yes' : 'No',
    in_house_buffet: buffet ? 'Yes' : 'No',
    in_house_dinner: dinner ? 'Yes' : 'No',
    outside_passing: inHouse ? 'No' : 'Yes',
    in_house_appetizers: appetizers ? 'Yes' : 'No',
    in_house_menu: buffet || dinner || appetizers ? 'Yes' : 'No',
    food_selected: provider && type !== 'Arts & Education' ? 'Yes' : 'No',
    vendor_dropoff: value('vendor_service') === 'Drop-off catering' ? 'Yes' : 'No',
    external_food: provider === 'Other vendor' || artsFood === config.arts_dropoff ? 'Yes' : 'No',
    in_house_grazing: value('ceremony_grazing') || artsFood === config.arts_grazing || value('add_grazing') ||
      (provider === 'In-House' && value('cocktail_grazing')) ? 'Yes' : 'No',
  };
  return Object.hasOwn(derived, key) ? derived[key] : value(key);
}

function updateCateringChoices(key) {
  if (key === 'bar_package') {
    const control = form.elements[key];
    for (const option of control.options) {
      option.disabled = option.hidden = isCeremonyOnly() && Boolean(option.value) &&
        !config.ceremony_bar_packages.includes(option.value);
      if (option.disabled && option.selected) control.value = '';
    }
    return;
  }
  if (key !== 'food_provider' && key !== 'banquet_service') return;
  const control = form.elements[key];
  const dropoff = value('vendor_service') === 'Drop-off catering';
  const guests = value('guests');
  const selectedPlan = config.layouts.find(row => row.id === layout.value);
  const family = !dropoff &&
    (selectedPlan?.table_shape === 'Round tables' || (guests && Number(guests) < 50));
  for (const option of control.options) {
    const unavailable = key === 'food_provider'
      ? value('type') === 'Corporate' && option.value === 'Other vendor'
      : (option.value === 'Family style' && !family) || (option.value === 'Plated service' && dropoff);
    option.hidden = unavailable;
    option.disabled = unavailable;
    if (unavailable && option.selected) control.value = '';
  }
  if (key === 'food_provider' && !control.disabled && value('type') === 'Corporate') control.value = 'In-House';
  if (key === 'banquet_service') {
    if (dropoff && !control.disabled) {
      control.value = 'Buffet style';
      control.dataset.autoBuffet = 'true';
    } else if (control.dataset.autoBuffet) {
      control.value = '';
      delete control.dataset.autoBuffet;
    }
  }
}

function isCeremonyOnly() {
  return value('type') === 'Wedding' && value('wedding_type') === 'Ceremony only';
}

function normalizeTime(raw) {
  const match = /^([0-9]{1,2})(?::([0-9]{2}))?[ ]*(am|pm)?$/i.exec(raw.trim());
  if (!match) return '';
  let hour = Number(match[1]);
  if (match[3]) {
    if (hour < 1 || hour > 12) return '';
    hour = hour % 12 + (match[3].toLowerCase() === 'pm' ? 12 : 0);
  }
  return String(hour).padStart(2, '0') + ':' + (match[2] || '00');
}

function scheduleIssue() {
  const times = ['setup', 'start', 'ceremony_start', 'dinner_start', 'end'].map(value);
  const slots = times.map(time => config.time_slots.indexOf(normalizeTime(time)));
  if (slots.some((slot, index) => slot < 0 && times[index])) {
    return 'Enter times on the hour or half hour, from 8:00 AM to midnight.';
  }
  const [setup, start, ceremony, dinner, end] = slots;
  if (setup >= 0 && start >= 0 && setup >= start) return 'Setup Start must be before Event Start.';
  if (ceremony >= 0 && start >= 0 && ceremony < start) return 'Ceremony start time must be at or after Event Start.';
  if (ceremony >= 0 && dinner >= 0 && ceremony >= dinner) return 'Ceremony start time must be before Dinner start time.';
  if (end >= 0 && ((start >= 0 && end <= start) || [setup, ceremony, dinner].some(time => end < time))) {
    return 'Event End must be after Event Start and cannot be earlier than any other event time.';
  }
  return '';
}

function hasCeremony() {
  return value('type') === 'Wedding' && ['Ceremony only', 'Ceremony & Reception'].includes(value('wedding_type'));
}

function capacityState() {
  const type = value('type');
  const wedding = value('wedding_type');
  const count = value('guests');
  const guests = /^[0-9]{1,9}$/.test(count) ? Number(count) : null;
  const format = config.format_keys.map(value).find(Boolean) || '';
  const catered = Boolean(value('food_provider')) || value('arts_catering') === 'Yes' || value('ceremony_grazing') === 'Yes';
  const lounge = format === 'Lounge dining';
  const standing = guests !== null && guests > capacity.seated && (format === 'Seminar' || hasCeremony());
  const acknowledge = lounge && guests !== null && guests > capacity.lounge_notice && guests <= capacity.seated;
  const layoutAvailable = Boolean(type) && type !== 'Arts & Education' && (type !== 'Wedding' || ['Reception only', 'Ceremony & Reception'].includes(wedding));
  return {type, guests, format, catered, lounge, standing, acknowledge, layoutAvailable};
}

function formatCapacityIssue(guests, format) {
  if (guests === null) return '';
  if (format === 'Banquet Style' && guests > capacity.rectangular) {
    return 'Banquet seating can accommodate up to ' + capacity.rectangular + ' guests, including the couple.';
  }
  if (format === 'Lounge dining' && guests > capacity.seated) {
    return 'Lounge dining can accommodate up to ' + capacity.seated + ' guests.';
  }
  if (guests > capacity.seated && format !== 'Cocktail style' &&
      (guests === capacity.cocktail || !(format === 'Seminar' || hasCeremony()))) {
    return 'This guest count requires a cocktail-style event.';
  }
  return '';
}

function updateFormatChoices(control) {
  const count = value('guests');
  const guests = /^[0-9]{1,9}$/.test(count) ? Number(count) : null;
  for (const option of control.options) {
    const issue = option.value ? formatCapacityIssue(guests, option.value) : '';
    option.dataset.capacityIssue = issue;
    option.disabled = Boolean(issue);
    if (option.disabled && option.selected) control.value = '';
  }
}

function capacityError(state, includeAcknowledgment = true) {
  if (value('additional_tables') && !['rectangular_table_count', 'round_table_count'].some(key => Number(value(key)) > 0)) {
    return 'Enter a quantity for at least one type of additional table.';
  }
  const {guests, format, catered, acknowledge} = state;
  if (guests !== null) {
    if (guests > capacity.cocktail) return 'The venue can accommodate a maximum of 100 guests.';
    if (catered && guests > capacity.seated) return 'Catered events can have up to 75 guests.';
    const issue = formatCapacityIssue(guests, format);
    if (issue) return issue;
  }
  if (includeAcknowledgment && acknowledge && !value('lounge_ack')) return 'Acknowledge the Lounge dining seating notice in Venue Layout.';
  return '';
}

function updateCapacity() {
  const state = capacityState();
  const {type, guests, format, standing, acknowledge} = state;
  const descriptions = document.querySelector('#format-descriptions');
  const availableFormats = config.format_keys.map(key => form.elements[key]).find(input => !input.disabled);
  const reasons = availableFormats
    ? [...new Set([...availableFormats.options].map(option => option.dataset.capacityIssue).filter(Boolean))]
    : [];
  showNotice('format-capacity-notice', reasons.join(' '));
  descriptions.replaceChildren();
  if (availableFormats) {
    for (const option of availableFormats.options) {
      if (!option.value || option.disabled) continue;
      const item = document.createElement('li');
      item.textContent = option.value + ' — ' + config.descriptions[option.value];
      descriptions.append(item);
    }
  }
  descriptions.hidden = !availableFormats;
  const ack = form.elements.lounge_ack;
  ack.disabled = !acknowledge;
  if (!acknowledge) ack.checked = false;
  ack.closest('.field').hidden = !acknowledge;
  showNotice('lounge-notice', acknowledge ? config.lounge_notice : '');
  showNotice('seating-notice', standing ? config.seated_notice : '');
  showNotice('billing-notice', guests !== null && guests < capacity.billing &&
    ['Wedding', 'Private Celebration'].includes(type)
    ? 'You can have fewer than 20 guests. Any per-person charges are billed for a minimum of 20 guests.' : '');
  return state;
}

function updateLayout(state) {
  const {type, guests, format, layoutAvailable: available} = state;
  layout.disabled = !available;
  layout.closest('.field').hidden = !available;
  const status = document.querySelector('#layout-status');
  const media = document.querySelector('#layout-media');
  const selected = layout.value;
  const ready = guests !== null && Boolean(format) &&
    !capacityError(state, false);
  const eligible = new Map();
  if (available && ready) {
    for (const row of config.layouts) {
      if (row.event_types.includes(type) && row.formats.includes(format) &&
          guests >= row.min_guests && guests <= row.max_guests &&
          (row.sweetheart === null || row.sweetheart === (value('sweetheart') === 'Yes'))) {
        eligible.set(row.id, row);
      }
    }
  }
  layout.replaceChildren(new Option('Choose', ''));
  media.replaceChildren();
  for (const row of eligible.values()) {
    const title = row.name;
    layout.add(new Option(title, row.id));
    const card = document.createElement('article');
    const heading = document.createElement('h3');
    heading.textContent = title;
    card.append(heading);
    if (row.photo_url) {
      const photo = document.createElement('img');
      photo.src = row.photo_url;
      photo.alt = row.example || row.name;
      photo.loading = 'lazy';
      card.append(photo);
    }
    if (row.example) {
      const caption = document.createElement('small');
      caption.textContent = row.example;
      card.append(caption);
    }
    const diningNotice = ['Lounge dining', 'Banquet Style'].includes(format) ? config.dining_plan_notice : '';
    if (diningNotice) {
      const note = document.createElement('small');
      note.textContent = diningNotice;
      card.append(note);
    }
    const previewSource = row.preview_url || (diningNotice ? row.photo_url : '');
    if (previewSource) {
      const preview = document.createElement('button');
      preview.type = 'button';
      preview.className = 'secondary';
      preview.textContent = row.preview_url ? 'View floor plan' : 'View layout example';
      preview.setAttribute('aria-label', 'View floor plan: ' + row.name);
      preview.onclick = () => showPlan(previewSource, row.name, diningNotice);
      card.append(preview);
    }
    card.hidden = row.id !== selected;
    media.append(card);
  }
  const cocktail = format === 'Cocktail style';
  layout.add(new Option(custom, custom));
  layout.value = available && (selected === custom || eligible.has(selected)) ? selected : '';
  layout.required = available;
  layout.labels[0].textContent = layout.required ? 'Choose a floor plan *' : 'Choose a floor plan';
  status.hidden = !available || eligible.size > 0 || cocktail;
  status.textContent = ready
    ? 'No floor plans are available for these event details yet.'
    : 'Enter the guest count and complete any event format question to see available floor plans.';
  showNotice('layout-notice', value('layout') === custom ? config.custom : '');
}

function update() {
  const format = config.format_keys.map(value).find(Boolean) || '';
  const dining = ['Lounge dining', 'Banquet Style'].includes(format);
  const corporateDining = value('type') === 'Corporate' && dining;
  const corporateCatering = form.elements.corporate_catering;
  const noCatering = [...corporateCatering.options].find(option => option.value === 'No');
  noCatering.disabled = corporateDining;
  if (corporateDining && corporateCatering.value === 'No') corporateCatering.value = '';
  const foodProvider = form.elements.food_provider;
  foodProvider.required = dining;
  foodProvider.labels[0].textContent = dining ? 'Food provided by *' : 'Food provided by';
  for (const group of form.querySelectorAll('[data-when]')) {
    const shown = Object.entries(JSON.parse(group.dataset.when))
      .every(([key, allowed]) => allowed.includes(conditionValue(key)));
    group.hidden = !shown;
    const inputs = [...group.querySelectorAll('input, select, textarea')];
    const count = Number(group.dataset.count);
    const primary = config.menu_extras[group.dataset.key];
    const alreadyChosen = primary ? new Set(new FormData(form).getAll(primary)) : new Set();
    for (const input of inputs) {
      if (alreadyChosen.has(input.value)) input.checked = false;
    }
    const checked = count ? inputs.filter(input => input.checked).length : 0;
    for (const input of inputs) {
      input.disabled = !shown || input.hasAttribute('data-fixed') || alreadyChosen.has(input.value) || (count && checked >= count && !input.checked);
    }
    if (count) group.querySelector('small').textContent = Number(group.dataset.min) === count
      ? checked + ' of ' + count + ' selected'
      : checked + ' selected' + (primary ? '' : ' (up to ' + count + ')');
    if (config.format_keys.includes(group.dataset.key)) updateFormatChoices(inputs[0]);
    updateCateringChoices(group.dataset.key);
  }
  updateLayout(updateCapacity());
  updateCateringChoices('banquet_service');
  for (const key of Object.keys(config.bar_add_on_rates)) {
    document.getElementById(key + '-help').textContent = '$' + beverageRate(key) + ' per person';
  }
  const ceremony = value('ceremony_layout');
  showNotice('ceremony-notice', ceremony === 'Request outdoor ceremony' ? config.outdoor :
    ceremony === custom ? config.custom : '');
  document.querySelector('#addons-notice').hidden = !config.addons.some(value);
}

function beverageRate(key) {
  return conditionValue('open_bar_selected') === 'Yes' ? 5 : config.bar_add_on_rates[key];
}

function renderReview() {
  const container = document.querySelector('#review-answers');
  container.replaceChildren();
  steps.slice(0, reviewIndex).forEach((panel, index) => {
    const group = document.createElement('section');
    const heading = document.createElement('h2');
    heading.textContent = panel.dataset.title;
    const edit = document.createElement('button');
    edit.type = 'button';
    edit.className = 'secondary';
    edit.textContent = 'Edit';
    edit.setAttribute('aria-label', 'Edit ' + panel.dataset.title);
    edit.onclick = () => { editing = true; openStep(index); };
    const list = document.createElement('dl');
    for (const field of panel.querySelectorAll('.field')) {
      const key = field.dataset.key;
      if (field.hidden) continue;
      const selections = field.dataset.count
        ? [...field.querySelectorAll('input:checked')].map(input => input.value).join('; ')
        : value(key);
      if (!selections) continue;
      const term = document.createElement('dt');
      const detail = document.createElement('dd');
      term.textContent = field.querySelector('legend, label').textContent.replace(/ \\*$/, '');
      detail.textContent = key === 'layout' ? layout.selectedOptions[0].textContent : selections;
      if (Object.hasOwn(config.bar_add_on_rates, key)) detail.textContent += ' ($' + beverageRate(key) + ' per person)';
      list.append(term, detail);
    }
    if (!list.children.length) {
      const empty = document.createElement('p');
      empty.textContent = 'No answers entered.';
      group.append(heading, edit, empty);
    } else {
      group.append(heading, edit, list);
    }
    container.append(group);
  });
}

function openStep(index, focus = true) {
  step = index;
  if (step === reviewIndex) {
    editing = false;
    renderReview();
  }
  steps.forEach((panel, position) => { panel.hidden = position !== step; });
  const title = document.querySelector('#step-title');
  title.textContent = steps[step].dataset.title;
  document.querySelector('#progress').textContent = 'Step ' + (step + 1) + ' of ' + steps.length;
  back.hidden = step === 0 || editing;
  next.hidden = step === reviewIndex || editing;
  submit.hidden = step !== reviewIndex;
  returnReview.hidden = !editing;
  if (focus) {
    title.focus();
    window.scrollTo(0, 0);
  }
}

function validate(panel) {
  return [...panel.querySelectorAll('input, select, textarea')].every(input => {
    if (input.disabled) return true;
    input.setCustomValidity(input.required && !input.value.trim() ? 'Complete this field to continue.' : '');
    return input.reportValidity();
  });
}

function menuIssue(panel) {
  for (const group of panel.querySelectorAll('[data-count]:not([hidden])')) {
    const selected = group.querySelectorAll('input:checked').length;
    const minimum = Number(group.dataset.min);
    const maximum = Number(group.dataset.count);
    if (selected < minimum || selected > maximum) {
      if (minimum !== maximum) return 'Choose between ' + minimum + ' and ' + maximum + ' plant-based options.';
      return group.querySelector('legend').textContent + '. Select all required choices to continue.';
    }
  }
  return '';
}

function showStepError(index, message) {
  const error = steps[index].querySelector('.step-error');
  if (!error) return;
  error.textContent = message;
  error.hidden = !message;
}

function validateStep() {
  if (!validate(steps[step])) return false;
  const state = capacityState();
  let issue = '';
  if (step === 0) issue = scheduleIssue() || (state.guests > capacity.cocktail ? capacityError(state) : '');
  if (step === venueIndex || step === cateringIndex) issue = capacityError(state);
  issue ||= menuIssue(steps[step]);
  showStepError(step, issue);
  return !issue;
}

form.addEventListener('input', event => {
  const changed = event.target;
  changed.setCustomValidity('');
  if (changed.dataset.timePicker && changed.value) {
    const time = form.elements[changed.dataset.timePicker];
    time.value = changed.selectedOptions[0].textContent.replace(' (midnight)', '');
    time.setCustomValidity('');
    changed.value = '';
  }
  if (changed.name === 'terrace_confirm' && changed.checked) {
    form.elements.terrace_custom.checked = false;
  }
  if (changed.name === 'terrace_custom' && changed.checked) {
    form.elements.terrace_confirm.checked = false;
  }
  if (event.target.matches('select, input[type="number"], input[type="checkbox"], input[type="radio"]')) {
    update();
    showStepError(step, '');
  }
});
back.onclick = () => openStep(step - 1);
next.onclick = () => { if (validateStep()) openStep(step + 1); };
returnReview.onclick = () => { if (validate(steps[step])) openStep(reviewIndex); };
form.addEventListener('submit', event => {
  if (savingDraft || step !== reviewIndex) {
    event.preventDefault();
    return;
  }
  const scheduleError = scheduleIssue();
  if (scheduleError) {
    event.preventDefault();
    editing = true;
    openStep(0);
    showStepError(0, scheduleError);
    return;
  }
  const invalid = steps.findIndex(panel => panel.querySelector(':invalid'));
  if (invalid !== -1) {
    event.preventDefault();
    editing = true;
    openStep(invalid);
    validate(steps[invalid]);
    return;
  }
  const incompleteMenu = menuIssue(steps[cateringIndex]);
  if (incompleteMenu) {
    event.preventDefault();
    editing = true;
    openStep(cateringIndex);
    showStepError(cateringIndex, incompleteMenu);
    return;
  }
  const issue = capacityError(capacityState());
  if (issue) {
    event.preventDefault();
    editing = true;
    openStep(venueIndex);
    showStepError(venueIndex, issue);
    return;
  }
  submit.disabled = true;
});
update();
openStep(0, false);
resumeDraft();
"""


class FormHandler(BaseHTTPRequestHandler):
    def json_response(self, data, status=200):
        body = json.dumps(data).encode()
        self.send_response(status)
        self.send_header("Content-Type", "application/json")
        self.send_header("Cache-Control", "no-store")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def page(self, content, status=200):
        body = f"""<!doctype html><html lang="en"><meta charset="utf-8">
        <meta name="viewport" content="width=device-width, initial-scale=1">
        <title>Atmosfera | Event details</title><style>
        body{{background:#f8f7f3;color:#252420;font:1rem/1.55 system-ui,sans-serif;margin:0}}
        main{{max-width:58rem;margin:auto;padding:2rem clamp(1rem,4vw,3rem) 4rem}}
        header{{font-family:Georgia,serif;font-size:1.4rem;letter-spacing:.12em;border-bottom:1px solid #d6d0c4;padding-bottom:1.4rem}}
        h1{{font:clamp(2.3rem,7vw,4.2rem)/1.05 Georgia,serif;letter-spacing:-.035em;margin:.35em 0 .2em}}
        .required-note{{color:#605b50;font-size:.9rem;margin:.5rem 0 1.4rem}}
        fieldset{{background:#fffdfa;border:1px solid #d6d0c4;border-radius:.45rem;margin:1.5rem 0;padding:clamp(1rem,4vw,2.25rem);min-width:0}}
        .step h2.group{{margin:1.75rem 0 1rem;padding:.72rem 0 .5rem;border-top:1px solid #d6d0c4;font-size:.85rem;letter-spacing:.16em;text-transform:uppercase;color:#635842}}
        .step img{{width:100%;max-height:19rem;object-fit:cover}}
        legend{{font-weight:650;background:#fffdf8;padding:0 .4rem}}
        .step[hidden],.field[hidden],nav [hidden]{{display:none}}
        .step > legend{{position:absolute;width:1px;height:1px;overflow:hidden;clip-path:inset(50%)}}
        .menu-options{{max-height:19rem;overflow:auto}}
        .menu-option{{display:flex;align-items:center;gap:.5rem;padding:.35rem 0;font-weight:400}}
        .menu-option input{{width:1.1rem;height:1.1rem;margin:0;flex:none;accent-color:#303f32}}
        .field{{margin:0 0 1.2rem}}label{{display:block;font-weight:600}}
        small{{display:block;margin:.25rem 0;color:#535448;line-height:1.45}}
        .contact-row{{display:grid;grid-template-columns:1fr 1fr;gap:1rem}}
        @media(max-width:440px){{.contact-row{{grid-template-columns:1fr;gap:0}}}}
        input,textarea,select{{display:block;box-sizing:border-box;width:100%;font:inherit;padding:.72rem .85rem;margin-top:.35rem;border:1px solid #aea797;border-radius:.28rem;background:white;color:inherit}}
        input[type="date"]{{-webkit-appearance:none;appearance:none;min-width:0;max-width:100%;min-height:2.85rem}}
        input[type="date"]::-webkit-date-and-time-value{{min-width:0;text-align:left}}
        input[type="date"]::-webkit-datetime-edit{{min-width:0}}
        :focus-visible{{outline:2px solid #796a4e;outline-offset:3px}}
        .check{{display:flex;align-items:center;gap:.6rem;flex-wrap:wrap}}
        .check input{{width:1.1rem;height:1.1rem;order:-1;margin:0;accent-color:#303f32}}
        .check small{{flex-basis:100%;padding-left:1.7rem}}
        .notice{{border-left:4px solid #995719;background:#faebd6;padding:1rem;border-radius:.25rem}}
        .vendor-agreement{{margin-bottom:1.2rem}}
        #progress{{font-size:.9rem;margin:1.5rem 0 0;color:#535448}}
        img{{display:block;max-width:100%;max-height:22rem;border-radius:.35rem;margin-bottom:.5rem}}
        #layout-media{{max-width:36rem}}
        #layout-media article,#review-answers section{{background:#fffdf8;padding:1rem;border:1px solid #ccc4b7;border-radius:.5rem;margin-bottom:1rem}}
        #plan-lightbox,#bar-summary{{box-sizing:border-box;width:min(96vw,68rem);max-height:94vh;border:1px solid #ccc4b7;border-radius:.6rem;padding:1rem;background:#fffdf8;color:inherit}}
        #bar-summary{{max-width:36rem}}
        #draft-saved{{width:min(85vw,25rem);border:1px solid #ccc4b7;border-radius:.6rem;padding:1.25rem;background:#fffdf8;color:inherit}}
        #draft-saved::backdrop{{background:#181a17c9}}
        .time-controls{{display:grid;grid-template-columns:minmax(0,1fr) minmax(0,1fr);gap:.5rem}}
        #plan-lightbox::backdrop,#bar-summary::backdrop{{background:#181a17c9}}
        figure{{margin:0 0 1rem}} figcaption{{color:#605b50;font-size:.9rem}}
        .binary{{padding:.65rem 1rem}} .binary label{{display:inline-flex;align-items:center;gap:.35rem;margin-right:1.4rem}}
        .binary input{{width:auto;margin:0}}
        .lightbox-header{{display:flex;align-items:center;gap:.5rem;flex-wrap:wrap;margin-bottom:.75rem}}
        .lightbox-header h2{{flex:1 1 12rem;margin:0;font-size:1.25rem}}
        #plan-image-frame{{max-height:72vh;overflow:auto;background:white}}
        #plan-image{{width:auto;max-width:100%;max-height:72vh;margin:0 auto;object-fit:contain}}
        #plan-image-frame.zoomed img{{width:150%;min-width:60rem;max-width:none;max-height:none}}
        #review-answers h2{{display:inline-block;margin:0 .7rem 0 0;font-size:1.15rem}}
        nav{{display:flex;flex-wrap:wrap;gap:.6rem}}
        #draft-tools{{display:flex;flex-wrap:wrap;gap:.45rem;width:fit-content;margin-top:1.25rem;padding:.45rem;background:#f3f0e8;border:1px solid #d6d0c4;border-radius:.4rem}}
        #draft-tools button{{font-size:.85rem;padding:.42rem .72rem}}
        #draft-tools button:disabled{{opacity:.5;cursor:default}}
        button{{background:#383328;color:white;border:1px solid transparent;border-radius:.3rem;padding:.72rem 1.15rem;font:inherit;cursor:pointer}}
        .secondary,#back{{background:#f1eee6;color:#302b23;border-color:#cac2b2}}
        dd{{margin:0 0 .9rem;overflow-wrap:anywhere}}dt{{font-weight:650}}pre{{white-space:pre-wrap;overflow-wrap:anywhere}}
        </style><main><header>Atmosfera</header>{content}</main></html>""".encode()
        self.send_response(status)
        self.send_header("Content-Type", "text/html; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(body)

    def has_access(self):
        if not ACCESS_PASSWORD:
            return True
        scheme, _, token = self.headers.get("Authorization", "").partition(" ")
        if scheme.lower() == "basic":
            try:
                credentials = base64.b64decode(token, validate=True)
            except (ValueError, binascii.Error):
                credentials = b""
            if compare_digest(credentials, f"atmosfera:{ACCESS_PASSWORD}".encode()):
                return True
        self.send_response(401)
        self.send_header("WWW-Authenticate", 'Basic realm="Atmosfera event planning"')
        self.send_header("Cache-Control", "no-store")
        self.send_header("Content-Length", "0")
        self.end_headers()
        return False

    def do_GET(self):
        path = urlsplit(self.path).path
        if path == "/healthz":
            self.send_response(200)
            self.send_header("Content-Length", "0")
            self.end_headers()
            return
        if not self.has_access():
            return
        if path == "/":
            self.page(render_form())
            return
        if path.startswith("/media/"):
            filename = unquote(path.removeprefix("/media/"))
            configured = {INDOOR_CEREMONY_PHOTO, TERRACE_COCKTAIL_PHOTO, GENERAL_FLOOR_PLAN, CATERER_GUIDELINES, VENDOR_AGREEMENT, *(row[key] for row in LAYOUTS for key in ("photo", "pdf")), *(plan_preview(row["pdf"]) for row in LAYOUTS if row["pdf"])}
            media = vendor_agreement_path() if filename == VENDOR_AGREEMENT else Path(__file__).with_name("media") / filename
            allowed_types = {".pdf", ".jpg", ".jpeg", ".png", ".webp", ".gif"}
            if filename in configured and filename == Path(filename).name and media and media.suffix.lower() in allowed_types and media.is_file():
                body = media.read_bytes()
                self.send_response(200)
                self.send_header("Content-Type", mimetypes.guess_type(media.name)[0] or "application/octet-stream")
                self.send_header("Content-Length", str(len(body)))
                self.send_header("X-Content-Type-Options", "nosniff")
                self.end_headers()
                self.wfile.write(body)
                return
        self.page("<h1>Page unavailable</h1>", 404)

    def do_POST(self):
        if not self.has_access():
            return
        is_draft = self.path in ("/draft/save", "/draft/open")
        origin = self.headers.get("Origin")
        origins = {origin for origin in (RENDER_URL, PUBLIC_ORIGIN) if origin}
        if not origins:
            origins.add(f"http://{self.headers.get('Host')}")
        if (self.path != "/" and not is_draft) or origin not in origins:
            if is_draft:
                self.json_response({"error": "Open the Atmosfera form to continue."}, 403)
            else:
                self.page("<h1>Open the Atmosfera form to submit</h1>", 403)
            return
        try:
            length = int(self.headers.get("Content-Length", "0"))
            if not 0 < length <= 250_000:
                raise ValueError("Check the amount of text in your answers.")
            data = parse_qs(self.rfile.read(length).decode(), max_num_fields=200)
            if is_draft:
                self.handle_draft(data, origin)
                return
            identifier = data.get("id", [""])[0]
            if not re.fullmatch(r"[0-9a-f]{32}", identifier):
                raise ValueError("Open a fresh form and try again.")
            sections = collect(data)
            created = datetime.now(timezone.utc).isoformat()
            link = ""
            link_sent = False
            with closing(database()) as db, db:
                db.execute("BEGIN IMMEDIATE")
                duplicate = db.execute("SELECT 1 FROM submissions WHERE id = ?", (identifier,)).fetchone()
                if not duplicate:
                    token, booking = save_booking(db, data, step=len(QUESTIONS), submitting=True)
                    revision = booking["revision"]
                    reference = booking["token_hash"][:12]
                    db.execute("INSERT INTO submissions VALUES (?, ?, ?, ?, NULL)",
                               (identifier, created, json.dumps(sections),
                                email_body(identifier, created, sections, revision, reference)))
                    db.execute("INSERT INTO booking_submissions VALUES (?, ?, ?)",
                               (identifier, booking["token_hash"], revision))
                    queue_caterer_agreement(db, booking["token_hash"], sections)
            if not duplicate:
                link = f"{origin}/#resume={token}"
                link_sent = self.try_booking_link(booking, link)
        except ValueError as error:
            if is_draft:
                self.json_response({"error": str(error)}, 400)
            else:
                self.page(f"<h1>Please check the form</h1><p>{escape(str(error))}</p><p>Use your browser’s Back button to return to your answers.</p>", 400)
            return
        try:
            send_pending()
        except (OSError, smtplib.SMTPException, ValueError) as error:
            self.log_error("Coordination email still pending: %s", type(error).__name__)
        with closing(database()) as db:
            sent_at = db.execute("SELECT sent_at FROM submissions WHERE id = ?", (identifier,)).fetchone()[0]
        status = "" if sent_at else "<p>Your answers are saved. Email to coordination is pending.</p>"
        resume = ""
        if link:
            link_status = "Your private link was sent to your primary email." if link_sent else "Keep this private link to return later. We couldn’t email it right now."
            reopen = link.replace("/#resume=", "/?edit=1#resume=", 1)
            resume = f'<p>{link_status} <a href="{escape(reopen, quote=True)}">Reopen this event form</a></p>'
        self.page(
            "<h1>Submission saved</h1>"
            "<p>A coordinator will review your submission and reach out in case we have any questions. "
            "For upcoming events, please allow 1-2 business days for review. "
            "For events more than 8 weeks out, your coordinator is not assigned yet. "
            "Please reach out to us directly if you have any questions in the meantime.</p>"
            f"{status}{resume}"
        )

    def try_booking_link(self, booking, link):
        try:
            return send_booking_link(booking, link)
        except (OSError, smtplib.SMTPException, ValueError) as error:
            self.log_error("Private form link not emailed: %s", type(error).__name__)
            return False

    def handle_draft(self, data, origin):
        if self.path == "/draft/open":
            with closing(database()) as db:
                booking = read_booking(db, data.get("resume_token", [""])[0])
            self.json_response(dict(answers=json.loads(booking["form"]), step=booking["step"],
                                    version=booking["version"], revision=booking["revision"]))
            return
        step = int(data.get("draft_step", ["0"])[0])
        if not 0 <= step <= len(QUESTIONS):
            raise ValueError("Open the Atmosfera form to save your progress.")
        with closing(database()) as db, db:
            db.execute("BEGIN IMMEDIATE")
            token, booking = save_booking(db, data, step=step)
        self.json_response(dict(token=token, version=booking["version"], revision=booking["revision"],
                                emailed=self.try_booking_link(booking, f"{origin}/#resume={token}")))


if __name__ == "__main__":
    if sys.argv[1:] == ["send-pending"]:
        if not send_pending():
            sys.exit("Set the Atmosfera email settings before sending queued submissions.")
    else:
        hosted = bool(RENDER_URL or PUBLIC_ORIGIN)
        if hosted and not os.environ.get("ATMOSFERA_DB"):
            sys.exit("Set ATMOSFERA_DB to a path on the persistent disk.")
        port = int(os.environ.get("PORT", "10000") if hosted else os.environ.get("ATMOSFERA_PORT", "8765"))
        host = "0.0.0.0" if hosted else "127.0.0.1"
        database().close()
        print(f"Open {PUBLIC_ORIGIN or RENDER_URL or f'http://{host}:{port}'}/ in your browser.", flush=True)
        HTTPServer((host, port), FormHandler).serve_forever()

