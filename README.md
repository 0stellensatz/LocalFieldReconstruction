# LocalFieldReconstruction

Lean 4 statements, over [Mathlib](https://github.com/leanprover-community/mathlib4) and
[Tau Ceti](https://github.com/TauCetiProject/TauCeti), on the anabelian reconstruction of
nonarchimedean local fields `K` from their absolute Galois groups with the ramification filtration,
and from the maximal `m`-step solvable quotients `SolvableQuotient K m` of these groups: how far the
map ηᵐ from field isomorphisms to filtered outer isomorphisms of these quotients is surjective, and
which levels determine the fields.

**Status: draft.** The targets are stated; none is proved yet.

## Scope

The repository is meant to hold anabelian reconstruction results for local fields, among them:

- On the map ηᵐ from the automorphisms `K ≃+* K` to the filtered outer automorphisms of
  `SolvableQuotient K m`:
  - Theorems:
    - η² is not surjective.
    - η³ is not surjective when `p ≠ 2`, in equal and in mixed characteristic.
    - ηᵐ is surjective for every `m ≥ 4` when `K` is a finite extension of `ℚ_[p]` with `p` odd.
  - Conjectures:
    - η³ is not surjective when `p = 2`.
    - ηᵐ is surjective for every `m ≥ 4` when `K` has positive characteristic.
- Abrashkin's theorem [Abrashkin 2010, Thm. A]: for complete discrete valuation fields `E`, `E'`
  with finite residue fields of characteristic `p`, every continuous isomorphism between the Galois
  groups of their maximal `p`-extensions that respects the upper ramification filtrations comes from
  a field isomorphism (V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1); and the corresponding statement for
  the absolute Galois groups and the separable closures, which, Abrashkin remarks without proof,
  follows easily from it [Abrashkin 2010, p.2].
- Reconstruction with a loss of two levels in equal characteristic, the counterpart of
  [Hyeon 2025, Thm. 1.5].

Of these, the non-surjectivity of η² in equal characteristic, that of η³ for `p ≠ 2`, and the
reconstruction with a loss of two levels are stated so far (*The targets*).

## Layout

- `LocalFieldReconstruction/Challenge.lean`: every target, stated over Mathlib and Tau Ceti alone,
  each `sorry`, without documentation. This is the file to read against the literature.
- `LocalFieldReconstruction/Main.lean`: the targets, documented, to be proved.
- `LocalFieldReconstruction/Basic.lean`: `SolvableQuotient K m`, its ramification filtration,
  filtered isomorphisms, inner and level-preserving automorphisms, geometric classes, the two halves
  of the bijectivity of ηᵐ, the fields `solvableField K m`, and what it means for a field
  isomorphism to realize a group isomorphism.
- `LocalFieldReconstruction/Shifts.lean`: an arithmetic lemma used in the analysis of filtered
  classes, proved.
- `docs/`: the conventions the repository is written to: `convention-formalization-project.md`
  for the layout, the Challenge and Main pair, imports, naming, and building;
  `convention-documentation.md` for docstrings and citations; `convention-comments.md` for the
  prose inside a comment. Read them before changing a file here.

## The targets

Each target states the answer to one part of a question.

- `LocalFieldReconstruction.MetabelianEqualChar`, for equicharacteristic local fields `K₀`, `K₁`:
  `not_forall_etaSurjective_and_etaInjective_two`: η², from the isomorphisms `K₀ ≃+* K₁` to the
  filtered outer isomorphisms between `SolvableQuotient K₀ 2` and `SolvableQuotient K₁ 2`, is not
  bijective for all `K₀`, `K₁`.
- `LocalFieldReconstruction.FilteredWitnessEqualChar`, for an equicharacteristic local field `K`
  with `p` odd:
  - (a) `exists_isFiltered_not_isInner_inducesIdentityAt_one`: `SolvableQuotient K 3` carries a
    filtration-preserving automorphism that is not inner and induces the identity on the
    abelianization `SolvableQuotient K 1`.
  - (c) `exists_isFiltered_not_isInner_inducesIdentityAt_two`: such an automorphism can be chosen to
    induce the identity on `SolvableQuotient K 2`.
- `LocalFieldReconstruction.FilteredWitnessMixedChar`: the same two targets, for `K` finite over
  `ℚ_[p]` with `p` odd.
- `LocalFieldReconstruction.MetabelianLossOfTwoLevels`, for equicharacteristic local fields `K₀`,
  `K₁`:
  - (b) `exists_realizes_of_isFiltered`: for every `m`, every filtered isomorphism
    `SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3)`, read at level `m + 1`, is
    realized by a field isomorphism `solvableField K₀ (m + 1) ≃+* solvableField K₁ (m + 1)` mapping
    `K₀` onto `K₁` (cf. Hyeon 2025, Thm. 1.5).
  - (b′) `eq_of_realizes_of_realizes`, `apply_algebraMap_eq_of_realizes_of_realizes`: that
    isomorphism is unique for `1 ≤ m`, and its restriction to `K₀` unique for `m = 0`.

## Building

```bash
lake exe cache get   # Mathlib's build outputs; without it Mathlib is compiled from source
lake build           # every module, `LocalFieldReconstruction/Challenge.lean` included
```

Tau Ceti publishes its build outputs in a public cache of its own, which Lake's `lake cache` can
read (`https://cache.taucetiproject.org`); without them, `lake build` compiles the Tau Ceti modules
imported here.

## Checking with Comparator

`lake comparator`, part of Lake since Lean v4.35, checks that `LocalFieldReconstruction/Main.lean`
proves exactly what `LocalFieldReconstruction/Challenge.lean` states, using no axioms beyond
`propext`, `Classical.choice`, and `Quot.sound`. Its configuration is `comparator.json`, whose
`theorem_names` lists the targets proved so far; none is yet. It runs on Linux only, since it
sandboxes the build with `bwrap`:

```bash
lake comparator
```

## License

Apache-2.0, as Mathlib uses.
