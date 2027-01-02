#!/usr/bin/env bash
# Builds the API documentation of the library and the Solution into `.lake/docs/doc`, with doc-gen4
# at the tag of the toolchain. Run from the repository's root, after `lake build`.
#
# It calls doc-gen4 on each module rather than through Lake, whose `docs` facet documents every
# module imported, and so all of Mathlib. Names from Mathlib are therefore not links.
set -euo pipefail

tag=$(cut -d: -f2 lean-toolchain)
docgen=.lake/doc-gen4-$tag
out=.lake/docs
url=$(git remote get-url origin | sed -E 's#^git@([^:]+):#https://\1/#; s#\.git$##')/blob/$(git rev-parse HEAD)

[ -d "$docgen" ] || git clone -q --depth 1 --branch "$tag" https://github.com/leanprover/doc-gen4 "$docgen"
(cd "$docgen" && lake build doc-gen4)
bin=$PWD/$docgen/.lake/build/bin/doc-gen4

rm -rf "$out" && mkdir -p "$out"
"$bin" bibPrepass --build "$out" --none
# `Challenge.lean` is left out: it has no docstrings, and the names of the Solution.
git ls-files '*.lean' ':!Challenge.lean' | sed 's/\.lean$//' | while read -r path; do
  printf '%s %s\n' "${path//\//.}" "$url/$path.lean"
done > "$out/modules"
document() {
  xargs -P "$1" -L 1 sh -c 'lake env "$0" single --build "$1" "$2" api-docs.db "$3"' "$bin" "$out"
}
# The first module goes alone: processes that create the database at the same time can fail.
head -n 1 "$out/modules" | document 1
tail -n +2 "$out/modules" | document "${JOBS:-2}"
"$bin" fromDb --build "$out" "$out/api-docs.db"
