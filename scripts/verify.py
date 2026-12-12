#!/usr/bin/env python3
"""Check the pinned sources and, after lake build, the four root axiom reports."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "verification" / "source-hashes.json"
LEAN_DIGEST = "68323DC56DE2346937A28BA52B1D7144039944A56BBA7C5F8F80C2EAA5E68C1B"
PINS = {
    "lean-toolchain": "582A63F8F9C5128067B688778C1051CF1464C3CA9D57B9325025C051C29B774A",
    "lakefile.toml": "C682BAEB03EC77A04DB84F21A06889F21DF974C206627DF0E547F01EE3C9108C",
    "lake-manifest.json": "06793ED5D75A2C46BEB60FE46D81CEC86BBEE47353A125E4F2113950A4AE5AD2",
}
PROHIBITED = re.compile(
    rb"sorry|admit|unsafe|partial|native_decide|axiom |constant |macro|elab|implemented_by|extern",
    re.IGNORECASE,
)
THEOREMS = (
    "zetaTwoNine_irrational",
    "zetaTwoNine_not_mem_range",
    "irrational_of_interpolation",
    "irrational_bernoulli_limit",
)
AXIOMS = "[propext, Classical.choice, Quot.sound]"


def check_sources():
    hashes = json.loads(MANIFEST.read_text(encoding="utf-8"))
    sources = set()
    for folder, dirs, files in os.walk(ROOT):
        dirs[:] = [d for d in dirs if d not in {".git", ".lake"}]
        for name in files:
            if name.endswith(".lean"):
                sources.add((Path(folder) / name).relative_to(ROOT).as_posix())
    difference = (sources | set(PINS)) ^ set(hashes)
    if difference:
        raise SystemExit("Inventory mismatch for " + ", ".join(sorted(difference)))
    if len(sources) != 173 or any(hashes[name] != pin for name, pin in PINS.items()):
        raise SystemExit("Unexpected source count or dependency pins")

    for name, expected in hashes.items():
        data = (ROOT / name).read_bytes()
        if name in sources and PROHIBITED.search(data):
            raise SystemExit(f"Prohibited string in {name}")
        if sha256(data).hexdigest().upper() != expected:
            raise SystemExit(f"SHA-256 mismatch for {name}")

    # The audited digest covers only Lean files, with LF separators and no final LF.
    lines = "\n".join(f"{hashes[name]}  {name}" for name in sorted(sources))
    if sha256(lines.encode("utf-8")).hexdigest().upper() != LEAN_DIGEST:
        raise SystemExit("Lean source digest mismatch")
    print(f"Verified {len(sources)} Lean sources and {len(PINS)} pin files.", flush=True)


def check_root():
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env.pop("LEAN_SRC_PATH", None)
    result = subprocess.run(
        ["lake", "env", "lean", "--trust=0", "-DwarningAsError=true", "DyadicNine.lean"],
        cwd=ROOT, env=env, stdout=subprocess.PIPE, encoding="utf-8",
    )
    print(result.stdout, end="")
    if result.returncode:
        raise SystemExit(result.returncode)
    expected = "\n".join(f"'DyadicNine.{name}' depends on axioms: {AXIOMS}" for name in THEOREMS)
    if result.stdout.split() != expected.split():
        raise SystemExit("Expected exactly four root reports with the recorded axioms")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources-only", action="store_true", help="skip the Lean invocation")
    args = parser.parse_args()
    try:
        check_sources()
        if not args.sources_only:
            check_root()
    except (OSError, ValueError) as exc:
        raise SystemExit(str(exc)) from None
