# /// script
# requires-python = ">=3.11"
# dependencies = ["pyyaml==6.0.3"]
# ///
"""Check every `formalization.yaml` against `docs/convention-formalization-project.md`.

Run from the repository's root with `uv run scripts/check-metadata.py` or `pipx run`. It checks the
root file, and each `palomar/<entry>/`, with the `comparator.json` beside it. `--template` lets the
`TEMPLATE:` placeholders stand, for the template itself.
"""
import json
import sys
from pathlib import Path

import yaml

SUBSTANTIVE = {"formalizes", "adapts", "independently-proves"}
RELATIONSHIPS = SUBSTANTIVE | {"background", "other"}
TYPES = {"paper", "book", "web discussion", "folklore", "original-proof", "other"}


def text(value):
    return isinstance(value, str) and bool(value.strip())


def texts(value, low, high=None):
    return (isinstance(value, list) and all(map(text, value)) and len(set(value)) == len(value)
            and low <= len(value) <= (high or len(value)))


def errors(data, theorem_names):
    data = data if isinstance(data, dict) else {}
    project, classes, status, review, automation = (
        data.get(key) or {} for key in ("project", "classification", "status", "review", "automation"))
    for key in ("name", "description"):
        if not text(project.get(key)):
            yield f"project.{key} is missing"
    for key in ("authors", "responsible_maintainers"):
        if not texts(project.get(key), 1):
            yield f"project.{key} must be a nonempty list of names"
    if project.get("license") != "Apache-2.0":
        yield "project.license must be Apache-2.0, as LICENSE is"
    if not texts(classes.get("arxiv"), 1, 8):
        yield "classification.arxiv must have one to eight distinct codes"
    if not texts(classes.get("msc2020") or [], 0, 8):
        yield "classification.msc2020 must have at most eight distinct codes"
    if not automation.get("methods"):
        yield "automation.methods is missing"
    if not text(review.get("status")):
        yield "review.status is missing"

    sources = data.get("sources") or []
    if not sources:
        yield "sources is missing"
    for number, source in enumerate(sources, 1):
        relationship, kind = source.get("relationship"), source.get("type")
        if not text(source.get("title")):
            yield f"source {number} has no title"
        if relationship not in RELATIONSHIPS:
            yield f"source {number}: relationship {relationship!r} is not one of {sorted(RELATIONSHIPS)}"
        if kind is not None and kind not in TYPES:
            yield f"source {number}: type {kind!r} is not one of {sorted(TYPES)}"
        if kind == "original-proof" and relationship != "other":
            yield f"source {number}: an original-proof has relationship other"
    original = any(source.get("type") == "original-proof" for source in sources)
    substantive = any(source.get("relationship") in SUBSTANTIVE for source in sources)
    if original and substantive:
        yield "sources: an original-proof cannot stand beside a source that is " + ", ".join(sorted(SUBSTANTIVE))
    if sources and not original and not substantive:
        yield "sources: one must be " + ", ".join(sorted(SUBSTANTIVE)) + ", or an original-proof"

    results = {result.get("declaration") for result in status.get("main_results") or []}
    for name in sorted(results ^ set(theorem_names), key=str):
        yield f"{name} is in only one of status.main_results and comparator.json's theorem_names"


def main():
    template = "--template" in sys.argv[1:]
    failed = False

    def report(path, message):
        nonlocal failed
        failed = True
        print(f"{path}: {message}")

    metadata = [Path("formalization.yaml"), *sorted(Path("palomar").glob("*/formalization.yaml"))]
    for path in metadata:
        content = path.read_text(encoding="utf-8")
        config = json.loads(path.with_name("comparator.json").read_text(encoding="utf-8"))
        for message in errors(yaml.safe_load(content), config["theorem_names"]):
            report(path, message)
    if not template:
        for path in [*metadata, Path("README.md")]:
            for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
                if "TEMPLATE:" in line:
                    report(f"{path}:{number}", "placeholder not filled in")
    sys.exit(failed)


main()
