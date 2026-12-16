#!/usr/bin/env python3
"""Fetch Tau Ceti's build outputs for the pinned commit, so that no Tau Ceti module is compiled here.

Mathlib's oleans come from `lake exe cache get`; Tau Ceti publishes its own in a separate public
cache, read anonymously through Lake's built-in `lake cache` and no tool of Tau Ceti's. This script

1. reads the Tau Ceti commit from `lake-manifest.json`;
2. writes a Lake system config naming that cache (`.lake/tauceti-cache.toml`, machine-local);
3. fetches the commit's revision mappings (`lake cache get --mappings-only`);
4. restores every Tau Ceti module a file of the package imports, with its dependencies, by
   `lake --no-build build`, which refuses to compile on a miss, and fails if Lake reports having
   built a Tau Ceti module all the same.

Run it from the package's root, after `lake exe cache get`, and again whenever a file starts
importing another Tau Ceti module or the pins move. The restored outputs sit in their usual build
paths, so a plain `lake build` afterwards finds them. A miss means the commit was not published for
this toolchain, which the pins rule out (`docs/convention-formalization-project.md`
§ *Dependencies*); the script then stops, rather than letting `lake build` compile the library for
hours. Modules named as arguments are restored too:

    python3 scripts/tauceti_cache.py
    python3 scripts/tauceti_cache.py TauCeti.NumberTheory.LocalField.Herbrand.AbsoluteFiltration
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path.cwd()
if not (ROOT / "lakefile.toml").is_file():
    sys.exit("usage: python3 scripts/tauceti_cache.py [TauCeti.Module …], from the package's root")
CONFIG = ROOT / ".lake" / "tauceti-cache.toml"
SERVICE = "tauceti-public"
ENDPOINT = "https://cache.taucetiproject.org"
REPO = "TauCetiProject/TauCeti"
# Unpacking some archives needs more stack than the usual 8 MiB. Python cannot always raise its own
# limit (macOS refuses a running process), but a shell can raise it for the command it execs: up to
# 64 MiB, or the hard limit when that is lower, and the default when even that fails.
STACK = ('h=$(ulimit -Hs); case "$h" in unlimited|"") h=65536;; esac; '
         '[ "$h" -gt 65536 ] && h=65536; ulimit -s "$h" 2>/dev/null; exec "$@"')
IMPORT = re.compile(r"^\s*(?:public\s+)?import\s+(TauCeti(?:\.\S+)?)\s*$", re.M)


def pinned() -> str:
    """The Tau Ceti commit `lake-manifest.json` records."""
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    revs = [p["rev"] for p in manifest["packages"] if p["name"].strip("«»") == "TauCeti"]
    if not revs:
        sys.exit("lake-manifest.json has no TauCeti package; run `lake update` first")
    return revs[0]


def imported() -> list[str]:
    """Every Tau Ceti module a file of the package imports (`.lake/` left out)."""
    files = (p for p in ROOT.rglob("*.lean") if ".lake" not in p.relative_to(ROOT).parts)
    return sorted({m for p in files for m in IMPORT.findall(p.read_text(encoding="utf-8"))})


def run(command: list[str], env: dict[str, str], attempts: int, stack: bool = False) -> str:
    """Run a Lake command in the package, retrying a transfer failure; its output on success. With
    `stack`, under the larger stack limit `STACK` sets."""
    argv = ["sh", "-c", STACK, "sh", *command] if stack else command
    for attempt in range(1, attempts + 1):
        r = subprocess.run(argv, cwd=ROOT, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if r.returncode == 0:
            return r.stdout
        if re.search(r"no outputs found|outputs not found for revision", r.stdout):
            break  # a miss is deterministic: retrying cannot change it
        print(f"tauceti_cache: `{' '.join(command[:3])}` failed (attempt {attempt} of {attempts})", file=sys.stderr)
    sys.exit(f"tauceti_cache: `{' '.join(command)}` failed; nothing was compiled:\n{r.stdout[-3000:]}")


def main(extra: list[str]) -> int:
    rev = pinned()
    CONFIG.parent.mkdir(exist_ok=True)
    CONFIG.write_text(f'[[cache.service]]\nname = "{SERVICE}"\nkind = "s3"\n'
                      f'artifactEndpoint = "{ENDPOINT}/artifacts"\nrevisionEndpoint = "{ENDPOINT}/revisions"\n')
    env = dict(os.environ, LAKE_CONFIG=str(CONFIG), LAKE_ARTIFACT_CACHE="true", LAKE_RESTORE_ARTIFACTS="true")
    run(["lake", "cache", "get", "--service", SERVICE, "--repo", REPO, "--package", "TauCeti",
         "--rev", rev, "--mappings-only"], env, 3)
    modules = sorted(set(imported()) | set(extra))
    if not modules:
        print(f"tauceti_cache: mappings for TauCeti {rev[:10]} fetched; no file imports Tau Ceti yet")
        return 0
    log = run(["lake", "--no-build", "build", *("+" + m for m in modules)], env, 2, stack=True)
    if built := re.findall(r"Built (TauCeti\S*)", log):
        sys.exit(f"tauceti_cache: Lake compiled {len(built)} Tau Ceti module(s) instead of restoring them, e.g. {built[0]}")
    print(f"tauceti_cache: TauCeti {rev[:10]}: restored {len(modules)} imported module(s) and their dependencies")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
