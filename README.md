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
- Subjects shared by the targets, under `LocalFieldReconstruction/`:
  - `LocalField/`: local fields of characteristic `p` as Laurent series fields, `p`-bases, the
    field of constants, and field isomorphisms of local fields;
  - `AbsoluteGaloisGroup/`: subextensions of an algebraic closure and their absolute Galois groups,
    the maximal `p`-extension, Artin–Schreier extensions, and the restriction of an isomorphism of
    absolute Galois groups to a subextension;
  - `Ramification/`: upper ramification groups inside the absolute Galois group, inertia, Herbrand
    functions, and the ramification of Artin–Schreier extensions;
  - `LaurentSeries/`: Artin–Schreier rigidity of Laurent series fields, substitution charts,
    Cartier's identity and the residue of a trace;
  - `WittVector/`: Witt vectors over rings of characteristic `p` and over finite fields;
  - `WordSeries/`: word series, their topology and level ideals, and their evaluation in completed
    group algebras.
- `LocalFieldReconstruction/EqualChar/`: the proof of Abrashkin's theorem in positive
  characteristic, after Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture* (2010):
  - `Reduction.lean` and `Reduction/`: the theorem for absolute Galois groups from the one for
    maximal pro-`p` quotients;
  - `ArtinSchreier/`: Artin–Schreier theory of local fields and the arrays of endomorphisms of the
    Artin–Schreier quotient;
  - `Lifting/`: the liftings to the Witt vectors;
  - `Magnus/`: Abrashkin's algebra and the Magnus embedding (§1);
  - `Analytic/`: analytic coefficients of formal coordinates (§2);
  - `CompatibleSystem/`: compatible systems on the unramified `p`-tower (§3);
  - `RamificationIdeal/`: the explicit description of the ramification ideals, Theorem B (§4);
  - `MagnusAutomorphism/`: automorphisms of Abrashkin's algebra preserving the explicit ideals (§5);
  - `ProP/`: the theorem for maximal pro-`p` quotients (§6).
- `docs/`: the conventions the repository is written to: `convention-formalization-project.md`
  for the layout, the Challenge and Main pair, imports, naming, and building;
  `convention-documentation.md` for docstrings and citations; `convention-comments.md` for the
  prose inside a comment. Read them before changing a file here.

## Building

```bash
lake exe cache get                     # Mathlib's build outputs
lake cache get --package=TauCeti       # Tau Ceti's, once per pin
lake build                             # every module, the Challenge included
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
