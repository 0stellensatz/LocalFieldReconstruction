# LocalFieldReconstruction

Lean 4 statements, over [Mathlib](https://github.com/leanprover-community/mathlib4) and
[Tau Ceti](https://github.com/TauCetiProject/TauCeti), on the anabelian reconstruction of
nonarchimedean local fields.

**Status: draft.** The targets are stated; nine are proved, and checked by Comparator in CI (see
*Checking with Comparator*): Abrashkin's theorem, for absolute Galois groups and for maximal
pro-`p` quotients, in both characteristics; for maximal pro-`p` quotients, the theorem in either
characteristic and the isomorphism of the fields it gives; in positive characteristic, the
determination of the field by its abelianization; the strong `m`-step solvable theorem in positive
characteristic, with a loss of two levels; and, in characteristic `0`, non-isomorphic fields with a
filtered isomorphism of the abelianizations of their absolute Galois groups.

## Layout

- `Challenge.lean`: every target, stated over Mathlib and Tau Ceti alone, each `sorry`, without
  documentation. This is the file to read against the literature.
- `Solution.lean`: the targets, documented; those not yet proved are `sorry`.
- `LocalFieldReconstruction/Basic.lean`: the definitions the targets are stated over.
- Subjects shared by the targets, under `LocalFieldReconstruction/`:
  - `LocalField/`: local fields of characteristic `p` as Laurent series fields, `p`-bases, the
    field of constants, field isomorphisms of local fields, and local fields of characteristic `0`
    as finite extensions of `ℚ_[p]` inside its algebraic closure;
  - `AbsoluteGaloisGroup/`: subextensions of an algebraic closure and their absolute Galois groups,
    the maximal `p`-extension, Artin–Schreier extensions, and the restriction of an isomorphism of
    absolute Galois groups to a subextension;
  - `Ramification/`: upper ramification groups inside the absolute Galois group, inertia, Herbrand
    functions, Hasse–Arf for the abelianization, and the ramification of Artin–Schreier
    extensions;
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
  - `Solvable/`: the strong `m`-step solvable theorem, by the same method applied to the
    class-two quotients of the finite levels: their filtrations and transposes, the realization of
    their filtered automorphisms on Abrashkin's algebra, the normalizing family of the compatible
    system of the levels, its equivariance, and the gluing by compactness.
- `LocalFieldReconstruction/MixedChar/`: the proof of Abrashkin's theorem in characteristic `0`
  (§7), through the field of norms of Wintenberger, *Le corps des normes de certaines extensions
  infinies de corps locaux; applications* (1983):
  - `Characteristic.lean`: the characteristic and residue characteristic of the second field;
  - `ClassFieldTower.lean`, `ClassFieldTower/` and `Tower/`: an upper tower of `p`-extensions from
    local class field theory, its transport along the isomorphism, and its Herbrand function;
  - `NormField/`: the fields of norms of the tower inside the tilt of `ℂ_[p]`, their Galois groups
    and upper filtrations, and the lift of an isomorphism of norm fields to the base fields;
  - `RigidityCharP.lean` and `Rigidity.lean`: rigidity of the maximal `p`-extension;
  - `CyclotomicCharacter.lean`, `Tilt/`, `Untilt/` and `Descent.lean`: from an equivariant
    automorphism of the tilt back to the fields, through the cyclotomic character;
  - `ProP.lean` and `ProP/`: the theorem for maximal pro-`p` quotients;
  - `Reduction.lean` and `Reduction/`: the theorem for absolute Galois groups from it.
  - `Abelian/`: the fields `ℚ₅(√5)` and `ℚ₅(√10)`, not isomorphic, whose unit groups are
    isomorphic with their filtrations through the logarithm, so that local class field theory gives
    a filtered isomorphism of the abelianizations of their absolute Galois groups.
- `docs/`: the conventions the repository is written to: `convention-formalization-project.md`
  for the layout, the Challenge and Solution pair, imports, naming, metadata, and building;
  `convention-documentation.md` for docstrings and citations; `convention-comments.md` for the
  prose inside a comment. They are copied from
  [LeanTemplate](https://github.com/0stellensatz/LeanTemplate) and changed there. Read them before
  changing a file here.

## Building

```bash
lake exe cache get                     # Mathlib's build outputs
lake cache get --package=TauCeti       # Tau Ceti's, once per pin
lake build                             # every module, the Challenge included
```

Without the first two steps, `lake build` compiles Mathlib and the Tau Ceti modules imported here
from source, which takes hours.

For now Tau Ceti comes from a fork of its `v4.38.0-rc2` release with one proof changed, so that
Comparator's kernel check fits on a standard runner (see `lakefile.toml`). The cache holds only the
release's outputs, so `lake build` compiles the Tau Ceti modules that depend on the changed file,
about 20 of those imported here. The pin goes back to Tau Ceti itself at its first release that fixes
the proof (https://github.com/TauCetiProject/TauCeti/issues/75050).

## Checking with Comparator

`lake comparator`, part of Lake since Lean v4.35, checks that `Solution.lean` proves
exactly what `Challenge.lean` states, using no axioms beyond `propext`, `Classical.choice`, and
`Quot.sound`. Its configuration is `comparator.json`, whose `theorem_names` lists the targets proved
so far. It runs on Linux only, since it sandboxes the build with `bwrap`:

```bash
lake comparator
```

CI runs it on every push to `main` and every pull request (`.github/workflows/comparator.yml`), as a
check apart from the build (`.github/workflows/build.yml`), and has the proofs checked by the
independent kernels that come with the toolchain, con-ron and, when it has it, NanoDa, besides
Lean's own. A third workflow, `checks.yml`, checks the metadata and the Lean files against the
conventions. All can also be run by hand from the Actions tab, on any branch. Each build has the API
documentation as an artifact, `api-docs`; `scripts/build-docs.sh` builds it locally.

## License

Apache-2.0, as Mathlib uses.
