"""Check incremental PDF exports without requiring rsvg-convert."""

from pathlib import Path
import subprocess

import pytest

from generate import export_pdf


def output_arg(args: list[str]) -> Path:
    """Return the file rsvg-convert is asked to write (the value after --output).

    export_pdf builds the command itself; argparse is for this script's own
    command line, not for this list. A missing --output raises ValueError, so
    the test fails loudly if the command changes.
    """
    return Path(args[args.index("--output") + 1])


@pytest.mark.parametrize("descr, change, expected", [
    ("unchanged sources", "none", False),
    ("SVG changed", "svg", True),
    ("PDF deleted", "missing_pdf", True),
    ("PDF changed", "pdf", True),
    ("cache deleted", "stamp", True),
    ("forced refresh", "force", True),
])
def test_export_pdf(
    descr: str, change: str, expected: bool, tmp_path: Path, monkeypatch
) -> None:
    svg = tmp_path / "figure.svg"
    pdf = svg.with_suffix(".pdf")
    stamp = pdf.with_suffix(".pdf.sha256")
    svg.write_text("<svg/>")
    calls = []

    def fake_run(args: list[str], *, check: bool) -> None:
        assert check
        calls.append(args)
        output_arg(args).write_bytes(f"PDF export {len(calls)}".encode())

    monkeypatch.setattr(subprocess, "run", fake_run)
    assert export_pdf(svg)
    original = pdf.read_bytes()
    mtime = pdf.stat().st_mtime_ns
    if change == "svg":
        svg.write_text("<svg>changed</svg>")
    elif change == "missing_pdf":
        pdf.unlink()
    elif change == "pdf":
        pdf.write_bytes(b"corrupt")
    elif change == "stamp":
        stamp.unlink()

    assert export_pdf(svg, force=change == "force") is expected, descr
    assert len(calls) == 1 + expected
    if not expected:
        assert pdf.read_bytes() == original
        assert pdf.stat().st_mtime_ns == mtime
    assert not export_pdf(svg)


def test_failed_export_preserves_previous_pdf(tmp_path: Path, monkeypatch) -> None:
    svg = tmp_path / "figure.svg"
    svg.write_text("<svg/>")
    pdf = svg.with_suffix(".pdf")
    stamp = pdf.with_suffix(".pdf.sha256")

    def fake_run(args: list[str], *, check: bool) -> None:
        output_arg(args).write_bytes(b"first export")

    monkeypatch.setattr(subprocess, "run", fake_run)
    assert export_pdf(svg)
    original_stamp = stamp.read_bytes()
    svg.write_text("<svg>changed</svg>")

    def fail_run(args: list[str], *, check: bool) -> None:
        output_arg(args).write_bytes(b"partial export")
        raise subprocess.CalledProcessError(1, args)

    monkeypatch.setattr(subprocess, "run", fail_run)
    with pytest.raises(subprocess.CalledProcessError):
        export_pdf(svg)
    assert pdf.read_bytes() == b"first export"
    assert stamp.read_bytes() == original_stamp
