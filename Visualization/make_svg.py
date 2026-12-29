#!/usr/bin/env python3
"""Writes twisted-hexagon-square.svg: the minimizer for 12 points on the three-sphere.

    python3 Visualization/make_svg.py

The picture is an animated SVG without scripts. The points c_j = (√p e^{2πij/6}, √(1-p) e^{2πij/4}) of the configuration `C*` of the theorem
lie on the torus |z|² = p, |w|² = 1-p. The picture shows this torus as a torus of revolution: the phase of the first coordinate is the angle
about the vertical axis and the phase of the second one is the angle around the tube. So the angles are true, the distances are not. The
lines join the 24 pairs of points with the inner product p/2, the largest one: they divide the torus into twelve quadrilaterals. The
rotation by 120 degrees about the axis is the map c_j -> c_{j+8} and leaves the picture invariant, so the animation stores a turn of 120
degrees and repeats it. The program uses the standard library of Python only.
"""
import math
import os

# ---- the configuration ----------------------------------------------------------------------------
def slope(p):
    return 24 / (2 - p) ** 2 + 12 / (4 - p) ** 2 - 6 / (1 + p) ** 2 - 4 / p ** 2 + 1.5 / (1 - p) ** 2

LOW, HIGH = 0.4, 0.6
for _ in range(80):
    MID = (LOW + HIGH) / 2
    LOW, HIGH = (MID, HIGH) if slope(MID) < 0 else (LOW, MID)
P = LOW
RZ, RW = math.sqrt(P), math.sqrt(1 - P)
N = 12
PHASE = [(2 * math.pi * j / 6, 2 * math.pi * j / 4) for j in range(N)]
X = [(RZ * math.cos(a), RZ * math.sin(a), RW * math.cos(b), RW * math.sin(b)) for a, b in PHASE]
ENERGY = sum(1 / math.dist(X[i], X[j]) ** 2 for i in range(N) for j in range(i))
assert abs(ENERGY - (24 / (2 - P) + 12 / (4 - P) + 6 / (1 + P) + 4 / P + 1.5 / (1 - P))) < 1e-12
EDGES = [(j, s) for j in range(N) for s in (1, -1)]          # from c_j to c_{j+1} (s = 1) or to c_{j+5} (s = -1): the phases change by (±60°, 90°)
assert all(abs(sum(a * b for a, b in zip(X[j], X[(j + (1 if s == 1 else 5)) % N])) - P / 2) < 1e-12 for j, s in EDGES)

# ---- the picture ----------------------------------------------------------------------------------
W, HEIGHT = 840, 440
CX, CY = 226, 204                        # the place of the centre of the torus in the picture
UNIT = 80.0                              # the length of a unit in the picture
RING, TUBE = 1.55, 0.7                   # the radii of the torus
ELEV = math.radians(40)                  # the elevation of the camera
STEPS = 20                               # stored positions per 120 degrees: every 6 degrees
PIECES = 8                               # a line is drawn as a polygon with this number of sides
SHIFT = math.pi / 4                      # the angle around the tube of the phase 0
BALL = 7.6                               # the radius of a point in the picture
DUR = 16                                 # the time of a turn of 120 degrees, in seconds
PAGE, INK, INK2, MUTED, HAZE = "#f9f9f7", "#0b0b0b", "#52514e", "#6f6e69", "#e3e5e9"
BLUE, GREEN = "#2a78d6", "#149a6b"       # the points over two opposite vertices of the square, and over the other two
TURNS = [math.radians(7) + j * 2 * math.pi / 3 / STEPS for j in range(STEPS + 1)]


def place(a, b, turn):
    """The place in the picture of the point of the torus with the phases a, b after a rotation, and the cosine of the angle between the
    normal of the torus and the direction to the camera (positive: the front of the torus)."""
    b += SHIFT
    r, height = RING + TUBE * math.cos(b), TUBE * math.sin(b)
    right, depth = r * math.cos(a + turn), r * math.sin(a + turn)
    front = math.cos(b) * math.sin(a + turn) * math.cos(ELEV) + math.sin(b) * math.sin(ELEV)
    return CX + UNIT * right, CY - UNIT * (height * math.cos(ELEV) - depth * math.sin(ELEV)), front


SIZE = 1.0


def num(x, digits=1):
    s = f"{x:.{digits}f}"
    if "." in s:
        s = s.rstrip("0").rstrip(".")
    return "0" if s in ("-0", "") else s


def mix(color, other, t):
    a, b = ([int(c[i:i + 2], 16) for i in (1, 3, 5)] for c in (color, other))
    return "#" + "".join(f"{round(x + (y - x) * t):02x}" for x, y in zip(a, b))


def animation(tag, attr, values, extra=""):
    return f'<{tag} attributeName="{attr}"{extra} dur="{DUR}s" repeatCount="indefinite" values="{";".join(values)}"/>'


def line(j, s):
    a, b = PHASE[j]
    ds, colors, widths = [], [], []
    for turn in TURNS:
        q = [place(a + s * k / PIECES * math.pi / 3, b + k / PIECES * math.pi / 2, turn) for k in range(PIECES + 1)]
        ds.append("M" + "L".join(f"{num(x)} {num(y)}" for x, y, _ in q))
        d = q[PIECES // 2][2] / SIZE
        colors.append(mix(INK2, HAZE, min(0.88, max(0.08, 0.5 - 0.75 * d))))
        widths.append(num(2.1 + 0.8 * d, 2))
    return (q[PIECES // 2][2], f'<path d="{ds[0]}" stroke="{colors[0]}" stroke-width="{widths[0]}">' + animation("animate", "d", ds)
            + animation("animate", "stroke", colors) + animation("animate", "stroke-width", widths) + "</path>")


def point(j):
    a, b = PHASE[j]
    q = [place(a, b, turn) for turn in TURNS]
    pos = [f"{num(x)} {num(y)}" for x, y, _ in q]
    rad = [num(BALL * (1 + 0.1 * d), 2) for _, _, d in q]
    near = [num(min(1.0, max(0.0, 0.5 + 1.1 * d)), 2) for _, _, d in q]
    g = "bg"[j % 2]
    r = animation("animate", "r", rad)
    return (f'<g transform="translate({pos[0]})">' + animation("animateTransform", "transform", pos, ' type="translate"')
            + f'<circle r="{rad[0]}" fill="url(#{g}f)">{r}</circle><circle r="{rad[0]}" fill="url(#{g})" opacity="{near[0]}">{r}'
            + animation("animate", "opacity", near) + "</circle></g>")


def gradient(name, color, haze=0.0):
    stops = [(0, mix(color, "#ffffff", 0.62)), (.45, color), (1, mix(color, "#000000", 0.38))]
    return (f'<radialGradient id="{name}" cx=".34" cy=".3" r=".8">'
            + "".join(f'<stop offset="{num(o, 2)}" stop-color="{mix(c, HAZE, haze)}"/>' for o, c in stops) + "</radialGradient>")


TX = 462                                 # the left edge of the text


def shape(y, corners, colors, first, second):
    """A row of the legend: the projection of the twelve points to one of the two coordinate planes, and two lines of text."""
    cx, r = TX + 28, 25
    at = [(cx + r * math.cos(2 * math.pi * k / corners), y - r * math.sin(2 * math.pi * k / corners)) for k in range(corners)]
    polygon = " ".join(f"{num(px)},{num(py)}" for px, py in at)
    return (f'<circle cx="{cx}" cy="{y}" r="{r}" fill="none" stroke="{INK2}" stroke-width="1.4" stroke-opacity=".35"/>'
            f'<polygon points="{polygon}" fill="{INK2}" fill-opacity=".05" stroke="{INK2}" stroke-width="1.2" stroke-opacity=".6" stroke-linejoin="round"/>'
            + "".join(f'<circle cx="{num(px)}" cy="{num(py)}" r="4.6" fill="url(#{colors[k % len(colors)]})"/>' for k, (px, py) in enumerate(at))
            + f'<text x="{TX + 70}" y="{y - 3}" font-size="14" fill="{INK2}">{first}</text>'
            f'<text x="{TX + 70}" y="{y + 15}" font-size="12.5" fill="{MUTED}">{second}</text>')


def check_loop():
    """After 120 degrees every point stands where the point j+8 stood at the beginning."""
    for j in range(N):
        u, v = place(*PHASE[j], TURNS[-1]), place(*PHASE[(j + 8) % N], TURNS[0])
        assert all(abs(x - y) < 1e-9 for x, y in zip(u, v))


def svg():
    font = "Inter,system-ui,-apple-system,'Segoe UI',Helvetica,Arial,sans-serif"
    lines = [t for _, t in sorted((line(j, s) for j, s in EDGES), key=lambda z: z[0])]
    points = [point(j) for j in sorted(range(N), key=lambda j: place(*PHASE[j], TURNS[0])[2])]
    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {HEIGHT}" width="{W}" height="{HEIGHT}" font-family="{font}" role="img" aria-labelledby="t d">',
        '<title id="t">The minimizer for 12 points on the three-sphere: a twisted product of a hexagon and a square</title>',
        '<desc id="d">Twelve points on the unit sphere of four-dimensional space, on a torus that is drawn as a torus of revolution. The points lie over the '
        'vertices of a regular hexagon in one plane and of a square in the orthogonal plane. Lines join the 24 pairs of nearest points and divide the '
        f'torus into twelve quadrilaterals. The harmonic energy {ENERGY:.4f}… of this configuration is the minimum for 12 points.</desc>',
        "<defs>", gradient("b", BLUE), gradient("g", GREEN), gradient("bf", BLUE, 0.55), gradient("gf", GREEN, 0.55),
        '<radialGradient id="shadow"><stop offset="0" stop-color="#141a2a" stop-opacity=".17"/><stop offset=".6" stop-color="#141a2a" stop-opacity=".05"/>'
        '<stop offset="1" stop-color="#141a2a" stop-opacity="0"/></radialGradient>', "</defs>",
        f'<rect x=".5" y=".5" width="{W - 1}" height="{HEIGHT - 1}" rx="14" fill="{PAGE}" stroke="{INK}" stroke-opacity=".1"/>',
        f'<ellipse cx="{CX}" cy="396" rx="150" ry="11" fill="url(#shadow)"/>',
        # the torus: in a projection without perspective its picture is the ellipse of the middle circle of the tube, thickened by the radius of the tube
        *(f'<ellipse cx="{CX}" cy="{CY}" rx="{num(UNIT * RING)}" ry="{num(UNIT * RING * math.sin(ELEV))}" fill="none" stroke="{c}" stroke-width="{num(2 * UNIT * TUBE * q)}"/>'
          for q, c in ((1.0, "#e4e7ec"), (0.86, "#e9ebef"), (0.7, "#eef0f3"), (0.5, "#f3f4f6"), (0.28, "#f7f8f9"))),
        '<g fill="none" stroke-linecap="round" stroke-linejoin="round">', *lines, "</g>", *points,
        f'<text x="{TX}" y="62" font-size="13" fill="{MUTED}">Harmonic energy of 12 points on S³</text>',
        f'<text font-size="23" font-weight="600" fill="{INK}" letter-spacing="-.35"><tspan x="{TX}" y="93">Twisted product of</tspan>'
        f'<tspan x="{TX}" y="121">a hexagon and a square</tspan></text>',
        shape(172, 6, "bg", "First plane: a regular hexagon", "two points over every vertex"),
        shape(238, 4, "bg", "Second plane: a square", "three points over every vertex"),
        f'<text font-size="12.5" fill="{MUTED}"><tspan x="{TX}" y="288">Left: the torus that contains the points, drawn as a torus</tspan>'
        f'<tspan x="{TX}" y="305">of revolution with true angles. The lines join the</tspan>'
        f'<tspan x="{TX}" y="322">24 pairs of nearest points.</tspan></text>',
        f'<line x1="{TX}" y1="336" x2="{W - 44}" y2="336" stroke="{INK}" stroke-opacity=".1"/>',
        f'<text x="{TX}" y="363" font-size="12" fill="{MUTED}">Minimal harmonic energy</text>',
        f'<text x="{TX}" y="396" font-size="27" font-weight="600" fill="{INK}" letter-spacing="-.5">{math.floor(ENERGY * 1e7) / 1e7:.7f}…</text>', "</svg>"]
    return "\n".join(parts) + "\n"


if __name__ == "__main__":
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "twisted-hexagon-square.svg")
    check_loop()
    text = svg()
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)
    print(path, len(text.encode()), "bytes")
