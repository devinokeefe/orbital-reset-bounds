#!/usr/bin/env python3
"""Build a paper in a clean local directory, without shell escape (Python 3.10+)."""

import argparse
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
TITLES = {"paper": "Orbital-reset-bounds", "dlt": "Orbital-reset-bounds-LNCS"}


def run(folder, command):
    proc = subprocess.run(
        command,
        cwd=folder,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        stdin=subprocess.DEVNULL,
        check=False,
    )
    out = proc.stdout.decode("utf-8", errors="replace")
    if proc.returncode:
        print(out[-2600:], file=sys.stderr)
        raise SystemExit(f"{command[0]} returned {proc.returncode}")
    return out


def build(name, destination, keep, strict):
    tex = shutil.which("pdflatex")
    bib = shutil.which("bibtex")
    if not tex or not bib:
        raise SystemExit("Install pdfLaTeX and BibTeX first.")
    with tempfile.TemporaryDirectory(prefix="orbital-") as work:
        d = Path(work)
        for mask in ("*.tex", "*.bib", "*.bst", "*.cls", "*.sty"):
            for f in ROOT.glob(mask):
                shutil.copyfile(f, d / f.name)
        flags = [
            tex,
            "-no-shell-escape",
            "-interaction=nonstopmode",
            "-halt-on-error",
            "-file-line-error",
            name + ".tex",
        ]
        print("Typesetting", name, flush=True)
        run(d, flags)
        biblog = run(d, [bib, name])
        # A reference in an early paragraph may change line breaking on
        # later pages. Allow further passes until references settle.
        for _ in range(5):
            run(d, flags)
            log = (d / (name + ".log")).read_text(encoding="utf-8", errors="replace")
            if not any(x in log for x in ("Rerun to get", "undefined references", "Please rerun")):
                break
        warnings = [
            x
            for x in (biblog + "\n" + log).splitlines()
            if re.search(
                r"Warning--|Overfull |(?:LaTeX|Package \S+|Class \S+)(?: Font)? Warning:"
                r"|pdfTeX warning|duplicate ignored|Missing character:|destination with the same",
                x,
            )
        ]
        if keep:
            folder = keep / name
            folder.mkdir(parents=True, exist_ok=True)
            for f in d.iterdir():
                if f.is_file():
                    shutil.copyfile(f, folder / f.name)
        # LNCS v2.26 requires aliascnt even on kernels where the package
        # itself announces its retirement. Preserve and report this notice.
        issues = []
        for line in warnings:
            if name == "dlt" and line.startswith(
                "Package aliascnt Warning: The package is obsolete. Check the documentation."
            ):
                print("Class dependency notice:", line)
            else:
                print(line)
                issues.append(line)
        pages = re.search(r"Output written on .*?\((\d+) pages?", log)
        if name == "dlt":
            aux = (d / "dlt.aux").read_text(encoding="utf-8", errors="replace")

            def pageof(label):
                match = re.search(r"\\newlabel\{" + label + r"\}\{\{[^{}]*\}\{(\d+)\}", aux)
                if not match:
                    raise SystemExit(f"No page reference for {label}. Check the PDF.")
                return int(match.group(1))

            if not pages:
                raise SystemExit("Cannot read the DLT page count.")
            body = pageof("end:main")
            appendix = int(pages.group(1)) - pageof("app:extrema") + 1
            print(f"DLT 2027: body through page {body}, appendix {appendix} pages")
            if body > 12 or not 1 <= appendix <= 4:
                print("Check DLT 2027's 12-page main and 4-page proof limits.")
                issues.append("DLT page limits")
        if issues and strict:
            raise SystemExit("Resolve TeX, bibliography or page-limit checks before release.")
        destination.mkdir(parents=True, exist_ok=True)
        target = destination / (TITLES[name] + ".pdf")
        shutil.copyfile(d / (name + ".pdf"), target)
        print(target.name, f"({pages.group(1)} pages)" if pages else "", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--target", choices=(*TITLES, "all"), default="paper")
    parser.add_argument("--output", type=Path, default=ROOT.parent / "output" / "pdf")
    parser.add_argument("--keep", type=Path, help="copy build intermediates here for inspection")
    parser.add_argument(
        "--strict",
        action="store_true",
        help="enforce DLT page limits and reject warnings except the LNCS aliascnt notice",
    )
    args = parser.parse_args()
    for name in TITLES if args.target == "all" else [args.target]:
        build(name, args.output, args.keep, args.strict)


if __name__ == "__main__":
    main()
