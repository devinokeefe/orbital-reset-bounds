#!/usr/bin/env python3
"""Build and audit the Lean supplement. Python 3.10+ and the Lean toolchain.
Run --bootstrap for a fresh local checkout. No proof source is uploaded.
"""

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
INVOKED = Path.cwd()
os.chdir(HERE)
if not shutil.which("lake"):
    os.environ["PATH"] = str(Path.home() / ".elan" / "bin") + os.pathsep + os.environ["PATH"]
if not shutil.which("lake"):
    sys.exit("Install elan and the toolchain named in lean-toolchain first.")
if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8", errors="replace", line_buffering=True)
os.environ["GIT_TERMINAL_PROMPT"] = "0"
os.environ["MATHLIB_NO_CACHE_ON_UPDATE"] = "1"
if os.name == "nt":
    k = int(os.environ.get("GIT_CONFIG_COUNT", "0"))
    os.environ.update(
        {
            "GIT_CONFIG_COUNT": str(k + 1),
            f"GIT_CONFIG_KEY_{k}": "core.longpaths",
            f"GIT_CONFIG_VALUE_{k}": "true",
        }
    )

TARGETS = {
    "Orbital.Reach.drop",
    "Orbital.orbital_radius",
    "Orbital.star_radius",
    "Orbital.radius_five",
    "Orbital.reset_bound_transitive_defect_one",
    "Orbital.reset_bound_at",
    "Orbital.balanced_of_blocks",
    "Orbital.labelled_bound_blocks",
    "Orbital.labelled_bound",
    "Orbital.labelled_kernel_bound",
    "Orbital.labelled_rank_bound",
    "Orbital.labelled_cerny",
    "Orbital.Reach.cuts_bound",
    "Orbital.reset_bound_saving",
    "Orbital.labelled_saving",
    "Orbital.PointDiameter.radius",
    "Orbital.labelled_point_cerny",
    "Orbital.PointDiameter.joint",
    "Orbital.PointDiameter.fifths",
    "Orbital.Reach.weight_drop",
    "Orbital.PointDiameter.joint_star",
    "Orbital.PointDiameter.grow",
    "Orbital.labelled_fast",
}
NANODA = "7aa17cf6d5aca6a298db935f5a317076db2d1e25"
EXPECTED_LEAN = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
EXPECTED_MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
EXPECTED_AUDIT_COUNT = 209


def run(*cmd, capture=False, out=None):
    if not capture:
        if len(cmd) >= 7 and list(cmd[:3]) == ["lake", "env", "leanexport"]:
            print("+", *cmd[:7], f"<{len(cmd) - 7} audited theorems>", flush=True)
        else:
            print("+", *map(str, cmd), flush=True)
    p = subprocess.run(cmd, stdout=subprocess.PIPE if capture else out, check=True)
    if capture:
        return p.stdout.decode("utf-8", errors="replace").strip()


def snapshot():
    return hashlib.sha256(Path("lake-manifest.json").read_bytes()).digest()


def packages(bootstrap):
    man = json.loads(Path("lake-manifest.json").read_text(encoding="utf-8"))
    if man["packagesDir"] != ".lake/packages" or not any(
        x["name"] == "mathlib" and x["rev"] == EXPECTED_MATHLIB for x in man["packages"]
    ):
        sys.exit("Unexpected Lake manifest configuration.")
    for package in man["packages"]:
        name, url, rev = [package[k] for k in ("name", "url", "rev")]
        if not (
            re.fullmatch(r"[A-Za-z0-9._-]+", name)
            and name not in {".", ".."}
            and url.startswith("https://github.com/")
            and re.fullmatch("[0-9a-f]{40}", rev)
        ):
            sys.exit("Unexpected Lake manifest entry.")
        path = Path(man["packagesDir"]) / name
        if bootstrap and not path.exists():
            path.mkdir(parents=True)
            run("git", "-C", path, "init", "-q")
            run("git", "-C", path, "remote", "add", "origin", url)
        if (
            bootstrap
            and (path / ".git").exists()
            and subprocess.run(
                ["git", "-C", path, "rev-parse", "--verify", "--quiet", "HEAD"],
                stdout=subprocess.DEVNULL,
                check=False,
            ).returncode
        ):
            if run("git", "-C", path, "remote", "get-url", "origin", capture=True) != url or any(
                f.name != ".git" for f in path.iterdir()
            ):
                sys.exit(f"Unexpected partial checkout for {name}. Start with a clean copy.")
            run("git", "-C", path, "fetch", "--quiet", "--depth=1", "--no-tags", "origin", rev)
            run("git", "-C", path, "checkout", "-q", "--detach", "FETCH_HEAD")
        if not (path / ".git").exists():
            sys.exit(f"Missing dependency {name}. Run with --bootstrap in a clean directory.")
        found = run("git", "-C", path, "rev-parse", "HEAD", capture=True)
        if found != rev or run(
            "git", "-C", path, "status", "--porcelain", "--untracked-files=normal", capture=True
        ):
            sys.exit(f"Check the revision and tracked files of {name}. Expected {rev}.")
        print(name, found)


def declarations():
    names = re.findall(
        r"^#print axioms (Orbital\.\S+)$",
        Path("Audit.lean").read_text(encoding="utf-8"),
        re.MULTILINE,
    )
    if (
        len(names) != EXPECTED_AUDIT_COUNT
        or not TARGETS <= set(names)
        or len(set(names)) != len(names)
    ):
        sys.exit("Missing or repeated audit targets.")
    return names


def check_axioms(names):
    log = run("lake", "env", "lean", "Audit.lean", capture=True)
    print(log)
    found = {name: set() for name in re.findall(r"'([^']+)' does not depend on any axioms", log)}
    for name, ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log):
        found[name] = {a.strip() for a in ax.split(",")}
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    if (
        set(found) != set(names)
        or any(not v <= allowed for v in found.values())
        or set().union(*found.values()) != allowed
    ):
        sys.exit("Unexpected axiom or omitted declaration.")
    print(f"Checked the axiom lists of all {len(names)} targets.")


def external(names, checker):
    if not checker.is_file():
        sys.exit("No Nanoda executable at the given path.")
    print("Nanoda reference revision:", NANODA)
    print("Checker binary SHA-256:", hashlib.sha256(checker.read_bytes()).hexdigest())
    work = Path(".lake") / "independent"
    work.mkdir(parents=True, exist_ok=True)
    export = work / "proofs.jsonl"
    printed = work / "statements.txt"
    conf = work / "nanoda.json"
    with export.open("wb") as stream:
        run("lake", "env", "leanexport", "Saving", "Five", "Fast", "--", *names, out=stream)
    print("Export SHA-256:", hashlib.sha256(export.read_bytes()).hexdigest())
    printed.write_bytes(b"")
    cfg = {
        "export_file_path": str(export),
        "num_threads": 3,
        "nat_extension": True,
        "string_extension": True,
        "print_success_message": True,
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "unpermitted_axiom_hard_error": True,
        "unknown_pp_declar_hard_error": True,
        "pp_declars": names,
        "pp_output_path": str(printed),
    }
    conf.write_text(json.dumps(cfg, indent=2), encoding="utf-8")
    msg = run(checker, conf, capture=True)
    print(msg)
    if not re.fullmatch(r"Checked \d+ declarations with no errors", msg):
        sys.exit("Unexpected independent checker output.")
    rendered = printed.read_text(encoding="utf-8")
    outputs = re.findall(r"^theorem (Orbital\.[A-Za-z0-9._]+?)(?=\.?\{| :)", rendered, re.MULTILINE)
    if sorted(outputs) != sorted(names):
        sys.exit("Unexpected independent checker statement list.")
    print("Matched the names of", len(outputs), "independently checked targets in", printed)

    # Negative control on exactly the same export. Use a separate output
    # so it cannot change the evidence from the successful check.
    negative = work / "deny-all.json"
    neg_output = work / "deny-all.txt"
    neg_output.write_bytes(b"")
    cfg.update(permitted_axioms=[], pp_output_path=str(neg_output))
    negative.write_text(json.dumps(cfg, indent=2), encoding="utf-8")
    trial = subprocess.run([checker, negative], capture_output=True, check=False)
    report = (trial.stdout + trial.stderr).decode("utf-8", errors="replace")
    fail = re.search(r'unpermitted axiom "(propext|Quot.sound|Classical.choice)"', report)
    if not trial.returncode or not fail:
        sys.exit("The independent checker failed the negative control.")
    print("Negative control rejected the export as expected on", fail.group(1))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--bootstrap", action="store_true", help="Fetch pinned repositories and Mathlib cache."
    )
    parser.add_argument(
        "--fresh", action="store_true", help="Replay each top-level module and all its imports."
    )
    parser.add_argument(
        "--nanoda", metavar="PATH", help="Run the independent Rust checker at PATH."
    )
    args = parser.parse_args()
    digest = snapshot()
    lean = run("lean", "--version", capture=True)
    print(lean)
    if (
        "version 4.35.0," not in lean
        or EXPECTED_LEAN not in lean
        or Path("lean-toolchain").read_text(encoding="utf-8").strip() != "leanprover/lean4:v4.35.0"
    ):
        sys.exit("The running Lean compiler does not match the pinned toolchain.")
    run("lake", "--version")
    packages(args.bootstrap)
    files = sorted(Path(".").glob("*.lean"))
    for p in files:
        s = p.read_text(encoding="utf-8")
        if re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by)\b", s):
            sys.exit("Review unexpected token in " + p.name)
    if args.bootstrap:
        imports = sorted(
            {
                m
                for p in files
                for m in re.findall(
                    r"^(?:public )?import (Mathlib\.\S+)$",
                    p.read_text(encoding="utf-8"),
                    re.MULTILINE,
                )
            }
        )
        run("lake", "exe", "cache", "get", *imports)
    run("lake", "build")
    names = declarations()
    check_axioms(names)
    if args.fresh:
        for root in ("Saving", "Five", "Fast"):
            run("lake", "env", "leanchecker", "--fresh", "--verbose", root)
    if args.nanoda:
        external(names, (INVOKED / args.nanoda).resolve())
    packages(False)
    if snapshot() != digest:
        sys.exit("Unexpected change to lake-manifest.json.")
    print("Verification complete. The Lake manifest is unchanged.")


if __name__ == "__main__":
    main()
