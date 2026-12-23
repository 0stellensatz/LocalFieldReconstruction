# LocalFieldReconstruction

Lean 4 statements, over [Mathlib](https://github.com/leanprover-community/mathlib4) and
[Tau Ceti](https://github.com/TauCetiProject/TauCeti), on the anabelian reconstruction of
nonarchimedean local fields.

**Status: draft.** The targets are stated; two are proved.

## Layout

- `LocalFieldReconstruction/Challenge.lean`: every target, stated over Mathlib and Tau Ceti alone,
  each `sorry`, without documentation. This is the file to read against the literature.
- `LocalFieldReconstruction/Main.lean`: the targets, documented; those not yet proved are `sorry`.
- `LocalFieldReconstruction/Basic.lean`: the definitions the targets are stated over.
- `LocalFieldReconstruction/Shifts.lean`: an arithmetic lemma, proved.
- `docs/`: the conventions the repository is written to: `convention-formalization-project.md`
  for the layout, the Challenge and Main pair, imports, naming, and building;
  `convention-documentation.md` for docstrings and citations; `convention-comments.md` for the
  prose inside a comment. Read them before changing a file here.

## Building

```bash
lake exe cache get                 # Mathlib's build outputs
python3 scripts/tauceti_cache.py   # Tau Ceti's; again when a file imports another of its modules
lake build                         # every module, the Challenge included
```

Without the first two steps, `lake build` compiles Mathlib and the Tau Ceti modules imported here
from source, which takes hours.

## Checking with Comparator

`lake comparator`, part of Lake since Lean v4.35, checks that `LocalFieldReconstruction/Main.lean`
proves exactly what `LocalFieldReconstruction/Challenge.lean` states, using no axioms beyond
`propext`, `Classical.choice`, and `Quot.sound`. Its configuration is `comparator.json`, whose
`theorem_names` lists the targets proved so far. It runs on Linux only, since it sandboxes the build
with `bwrap`:

```bash
lake comparator
```

## License

Apache-2.0, as Mathlib uses.
