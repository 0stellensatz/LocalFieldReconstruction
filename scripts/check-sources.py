"""Check the Lean files against `docs/convention-formalization-project.md`, without running Lean.

Run from the repository's root with `python3 scripts/check-sources.py`.
"""
import re
import sys
from pathlib import Path

IMPORT = re.compile(r"^(?:public )?(?:meta )?import (?:all )?(\S+)", re.M)


def main():
    failed = False

    def report(path, message):
        nonlocal failed
        failed = True
        print(f"{path}: {message}")

    for path in sorted(Path().rglob("*.lean")):
        if ".lake" in path.parts:
            continue
        if path.is_symlink():
            report(path, "is a symbolic link")
            continue
        content = path.read_text(encoding="utf-8")
        lines = content.splitlines()
        imports = IMPORT.findall(content)
        if not lines or lines[0].rstrip() != "module":
            report(path, "does not start with `module`")
        if len(lines) > 10_000:
            report(path, "has more than 10,000 lines")
        if "Challenge" in imports:
            report(path, "imports Challenge")
        if "Solution" in imports:
            report(path, "imports Solution")
        if path == Path("Challenge.lean"):
            if len(lines) > 1_000 or len(content.encode()) > 100 * 1024:
                report(path, "has more than 1,000 lines or 100 KiB")
            for name in imports:
                if name.split(".")[0] not in ("Mathlib", "TauCeti"):
                    report(path, f"imports {name}, which is neither Mathlib nor Tau Ceti")
    sys.exit(failed)


main()
