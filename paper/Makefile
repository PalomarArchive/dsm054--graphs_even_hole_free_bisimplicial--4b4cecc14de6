PYTHON ?= python3

# Thin wrappers around paper/build.sh and the figure tools.
.PHONY: all figures check-figures
all:
	PYTHON=$(PYTHON) bash build.sh

figures:
	$(PYTHON) figures/generate.py --pdf

check-figures:
	$(PYTHON) figures/generate.py --check
	$(PYTHON) figures/check_layout.py
