"""Check label bounding boxes with the Inkscape SVG renderer.

Run after regeneration: python paper/figures/check_layout.py
Uses Inkscape on PATH for bounding boxes. Without Inkscape the check is
skipped with a warning and exits 0, so it never fails silently by
accident; paper/build.sh still requires Inkscape for PDF export.
Intentional graphical overlaps (edges and regions) are not tested here;
those still need visual review.
"""
from itertools import combinations
from pathlib import Path
import csv
import shutil
import subprocess
import sys
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parent / "svg"
MARGIN = 2.0


def check(path: Path) -> list[str]:
    """Return overlapping or clipped text labels in one SVG."""
    root = ET.parse(path).getroot()
    width, height = float(root.attrib["width"]), float(root.attrib["height"])
    labels = {
        node.attrib["id"]: "".join(node.itertext())
        for node in root.findall("{http://www.w3.org/2000/svg}text")
    }
    proc = subprocess.run(
        ["inkscape", str(path), "--query-all"],
        check=True, capture_output=True, text=True,
    )
    boxes = {}
    for ident, x, y, w, h in csv.reader(proc.stdout.splitlines()):
        if ident in labels:
            boxes[ident] = tuple(map(float, (x, y, w, h)))
    errors = []
    for ident in labels.keys() - boxes.keys():
        errors.append(f"missing bounding box: {labels[ident]}")
    for ident, (x, y, w, h) in boxes.items():
        if x < 0 or y < 0 or x + w > width or y + h > height:
            errors.append(f"clipped: {labels[ident]}")
    for (i, (x, y, w, h)), (j, (X, Y, W, H)) in combinations(boxes.items(), 2):
        if min(x + w, X + W) - max(x, X) > MARGIN and min(y + h, Y + H) - max(y, Y) > MARGIN:
            errors.append(f"overlap: {labels[i]!r} / {labels[j]!r}")
    return errors


def main() -> None:
    """Report label collisions across the generated figures."""
    if shutil.which("inkscape") is None:
        print("check_layout: Inkscape not found on PATH; label layout NOT checked.",
              file=sys.stderr)
        return
    failed = False
    for path in sorted(ROOT.glob("*.svg")):
        errors = check(path)
        for error in errors:
            print(f"{path.name}: {error}")
        failed |= bool(errors)
    if failed:
        raise SystemExit(1)
    print("No overlapping or clipped text labels.")


if __name__ == "__main__":
    main()
