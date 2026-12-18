#!/usr/bin/env bash
# Build the manuscript PDF (paper/main.pdf) from the checked-in sources.
#
# Steps, in order:
#   1. Verify each figure SVG matches scenes.json and style.css.
#   2. Export figure PDFs that are missing or stale (rsvg-convert).
#   3. Check figure label collisions and clipping (Inkscape; skipped with a
#      warning if Inkscape is absent).
#   4. Compile main.tex with latexmk.
#
# Usage, from any directory:
#   bash paper/build.sh              # normal build
#   bash paper/build.sh --force-pdf  # re-export every figure PDF
#
# Requirements: python3, rsvg-convert (Debian/Ubuntu: librsvg2-bin) and
# latexmk on PATH, plus the TeX packages that main.tex loads. Inkscape is
# optional and only enables the layout check. Set PYTHON to use another
# Python interpreter.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"

PYTHON="${PYTHON:-python3}"
force=()
case "${1:-}" in
  "") ;;
  --force-pdf) force=(--force-pdf) ;;
  *)
    echo "usage: bash paper/build.sh [--force-pdf]" >&2
    exit 2
    ;;
esac

for tool in "$PYTHON" rsvg-convert latexmk; do
  if ! command -v "$tool" >/dev/null 2>&1; then
    echo "build.sh: required tool not found on PATH: $tool" >&2
    exit 1
  fi
done

echo "[1/4] Checking figure SVGs against scenes.json and style.css"
if ! "$PYTHON" figures/generate.py --check; then
  echo "build.sh: SVGs are stale. Regenerate with: $PYTHON paper/figures/generate.py" >&2
  exit 1
fi

echo "[2/4] Exporting figure PDFs"
"$PYTHON" figures/generate.py --pdf "${force[@]}"

echo "[3/4] Checking figure label layout"
"$PYTHON" figures/check_layout.py

echo "[4/4] Compiling main.tex"
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex

echo "Built: $(pwd)/main.pdf"
