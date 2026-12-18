"""Render editable scene descriptions as standalone SVGs.

Run from any directory: python paper/figures/generate.py
No third-party dependencies. Edit scenes.json and style.css, then regenerate.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
def escape(value: str) -> str:
    """Escape XML text and attributes."""
    return value.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;").replace('"', "&quot;")


ITALIC = re.compile(r"[A-Za-z\u0391-\u03c9]+")


def _group(value: str, start: int) -> tuple[str, int]:
    """Return the braced group opening at value[start] and the index after it."""
    if start >= len(value) or value[start] != "{":
        raise ValueError(f"expected '{{' at {start} in {value!r}")
    depth = 0
    for index in range(start, len(value)):
        depth += {"{": 1, "}": -1}.get(value[index], 0)
        if depth == 0:
            return value[start + 1:index], index + 1
    raise ValueError(f"unbalanced braces in {value!r}")


def _leaves(value: str, upright: bool, scale: float, shift: float) -> list:
    """Parse math markup into flat (text, italic, scale, shift) runs.

    Scale and shift (in base em) are cumulative, so the output needs no nested
    tspans: Inkscape and rsvg disagree on nested baseline shifts.
    """
    runs, buffer, index = [], [], 0

    def flush():
        text = "".join(buffer)
        buffer.clear()
        if upright:
            runs.append((text, False, scale, shift))
            return
        end = 0
        for match in ITALIC.finditer(text):
            runs.append((text[end:match.start()], False, scale, shift))
            runs.append((match[0], True, scale, shift))
            end = match.end()
        runs.append((text[end:], False, scale, shift))

    while index < len(value):
        char = value[index]
        if char in "_^":
            flush()
            inner, index = _group(value, index + 1)
            sub_scale = scale * 0.75
            step = -0.25 if char == "_" else 0.4
            runs += _leaves(inner, upright, sub_scale, shift + step * sub_scale)
        elif value.startswith("\\rm{", index):
            flush()
            inner, index = _group(value, index + 3)
            runs += _leaves(inner, True, scale, shift)
        else:
            buffer.append(char)
            index += 1
    flush()
    return [run for run in runs if run[0]]


def math(value: str) -> str:
    """Render math markup: _{..}, ^{..} (nestable) and \\rm{..} for upright words.

    Letters are italic, everything else upright, as in TeX math mode.
    """
    parts = []
    for text, italic, scale, shift in _leaves(value, False, 1.0, 0.0):
        attrs = f'font-style="{"italic" if italic else "normal"}"'
        if scale != 1.0:
            attrs += f' font-size="{scale * 100:g}%" baseline-shift="{shift / scale:.3g}em"'
        parts.append(f"<tspan {attrs}>{escape(text)}</tspan>")
    return "".join(parts)


def label(value: str, classes: str) -> str:
    """Render a label. Math-class labels are wholly math; elsewhere math is $..$-delimited."""
    if "math" in classes.split():
        return math(value)
    pieces = value.split("$")
    if len(pieces) % 2 == 0:
        raise ValueError(f"unbalanced $ in {value!r}")
    if any(re.search(r"[_^]", piece) for piece in pieces[::2]):
        raise ValueError(f"subscript or superscript outside $..$ in text label {value!r}")
    return "".join(
        f'<tspan class="m">{math(piece)}</tspan>' if odd else escape(piece)
        for odd, piece in ((i % 2 == 1, piece) for i, piece in enumerate(pieces))
    )

def render(scene: dict, css: str) -> str:
    """Render one scene with the shared stylesheet."""
    width, height = scene["width"], scene["height"]
    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" viewBox="0 0 {width} {height}" role="img">',
        f'  <title>{escape(scene["description"])}</title>',
        '  <style>',
        css.rstrip(),
        '  </style>',
        f'  <rect width="{width}" height="{height}" fill="white"/>',
    ]
    for tag, attrs, *content in scene["items"]:
        attributes = " ".join(f'{key}="{escape(str(value))}"' for key, value in attrs.items())
        if tag == "text":
            # Keep spaces at tspan boundaries (e.g. around = in math); rsvg drops them otherwise.
            attributes += ' xml:space="preserve"'
        opening = f'  <{tag} {attributes}'
        lines.append(f'{opening}>{label(content[0], str(attrs.get("class", "")))}</{tag}>' if content else f'{opening}/>')
    return "\n".join([*lines, "</svg>", ""])

def _digest(path: Path) -> str:
    """Return a content fingerprint, independent of file timestamps."""
    return hashlib.sha256(path.read_bytes()).hexdigest()


def export_pdf(svg: Path, *, force: bool = False) -> bool:
    """Export a figure if its SVG or cached PDF has changed.

    Return whether rsvg-convert was invoked. Keep the previous PDF intact
    if export fails, and do not mark a failed export as current.
    """
    pdf = svg.with_suffix(".pdf")
    stamp = pdf.with_suffix(".pdf.sha256")
    source = _digest(svg)
    if not force and pdf.is_file() and stamp.is_file():
        if stamp.read_text(encoding="ascii").strip() == f"{source} {_digest(pdf)}":
            return False

    with tempfile.TemporaryDirectory(dir=pdf.parent) as directory:
        exported = Path(directory) / pdf.name
        subprocess.run(
            ["rsvg-convert", "--format=pdf", "--output", str(exported), str(svg)],
            check=True,
        )
        # Only replace a successfully exported, complete file.
        fingerprint = f"{source} {_digest(exported)}\n"
        exported.replace(pdf)
        stamp.write_text(fingerprint, encoding="ascii")
    return True


def main() -> None:
    """Regenerate figures, or verify checked-in SVGs."""
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--pdf", action="store_true",
                      help="export missing or changed vector PDFs with rsvg-convert")
    parser.add_argument("--force-pdf", action="store_true",
                        help="re-export all figures (requires --pdf)")
    args = parser.parse_args()
    if args.force_pdf and not args.pdf:
        parser.error("--force-pdf requires --pdf")
    if args.pdf and shutil.which("rsvg-convert") is None:
        parser.error("--pdf requires rsvg-convert on PATH (Debian/Ubuntu: librsvg2-bin)")
    css = (ROOT / "style.css").read_text(encoding="utf-8")
    scenes = json.loads((ROOT / "scenes.json").read_text(encoding="utf-8"))
    output = ROOT / "svg"
    output.mkdir(exist_ok=True)
    stale = []
    for name, scene in scenes.items():
        target = output / f"{name}.svg"
        expected = render(scene, css)
        if args.check:
            if not target.exists() or target.read_text(encoding="utf-8") != expected:
                stale.append(name)
        else:
            if not target.exists() or target.read_text(encoding="utf-8") != expected:
                target.write_text(expected, encoding="utf-8")
            if args.pdf:
                export_pdf(target, force=args.force_pdf)
    if stale:
        parser.exit(1, f"Stale SVGs: {', '.join(stale)}\n")

if __name__ == "__main__":
    main()
