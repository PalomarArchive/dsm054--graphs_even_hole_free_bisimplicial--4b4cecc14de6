#!/usr/bin/env bash
# Run the Comparator check of the five headline theorems listed in
# comparator.json (Challenge.lean against Solution.lean), in paranoid mode.
#
# Usage: bash scripts/verify-comparator.sh [extra `lake comparator` arguments]
#
# Run from any directory; the script changes to the repository root itself.
# Build the modules first, as the README does: `lake build Challenge Solution`.
#
# Requirements:
#   - The `comparator` tool, invoked by `lake comparator`.
#   - A bubblewrap binary for the sandbox, given through COMPARATOR_BWRAP.
#     CI builds one with scripts/ci/install_bwrap.sh; this script inherits
#     the variable from the environment and does not set it.
#
# The config comparator.json names the challenge and solution modules, the
# theorems to compare, and the permitted axioms (propext, Quot.sound,
# Classical.choice). Extra arguments are appended after --paranoid.
# Exit status is that of `lake comparator`.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
exec lake env lake comparator --config comparator.json --paranoid "$@"
