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
  - The author's results, unpublished:
    - η² is not surjective.
    - η³ is not surjective when `p ≠ 2`, in equal and in mixed characteristic.
    - ηᵐ is surjective for every `m ≥ 4` when `K` is a finite extension of ℚ_p with `p` odd.
  - The author's conjectures:
    - η³ is not surjective when `p = 2`.
    - ηᵐ is surjective for every `m ≥ 4` when `K` has positive characteristic.
- Mochizuki's theorem [Mochizuki 1997, Thm. 4.2]: for finite extensions `K`, `K'` of ℚ_p, the
  map from the field isomorphisms `K ≃+* K'` to the outer isomorphisms between the absolute Galois
  groups that respect the upper ramification groups of positive index is a bijection
  (S. Mochizuki, *A version of the Grothendieck conjecture for p-adic local fields*, Internat. J.
  Math. **8** (1997), no. 4).
- Abrashkin's theorem [Abrashkin 2010, Thm. A]: for complete discrete valuation fields `E`, `E'`
  with finite residue fields of characteristic `p`, every continuous isomorphism between the Galois
  groups of their maximal `p`-extensions that respects the upper ramification filtrations comes from
  a field isomorphism (V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1); and the corresponding statement for
  the absolute Galois groups and the separable closures, which, Abrashkin remarks without proof,
  follows easily from it [Abrashkin 2010, p.2].
- Hyeon's theorems [Hyeon 2025, Thms. 1.4, 1.5], for mixed-characteristic local fields: a filtered
  isomorphism of the metabelian quotients forces the fields to be isomorphic, and a filtered
  isomorphism at level `m + 3` is realized at level `m + 1` by a field isomorphism (S.-H. Hyeon,
  *The m-step solvable anabelian geometry of mixed-characteristic local fields*, J. Lond. Math. Soc.
  (2) **112** (2025), no. 6).
- Reconstruction with a loss of two levels in equal characteristic, the counterpart of
  [Hyeon 2025, Thm. 1.5].

Of these, Mochizuki's theorem, both forms of Abrashkin's, Hyeon's, the non-surjectivity of η², that
of η³ for `p ≠ 2`, the surjectivity of ηᵐ for `m ≥ 4` and `p` odd, and the reconstruction with a
loss of two levels are stated so far (*The targets*).

## Layout

- `LocalFieldReconstruction/Challenge.lean`: every target, stated over Mathlib and Tau Ceti alone,
  each `sorry`, without documentation. This is the file to read against the literature.
- `LocalFieldReconstruction/Main.lean`: the targets, documented, to be proved.
- `LocalFieldReconstruction/Basic.lean`: `SolvableQuotient K m`, its ramification filtration,
  filtered isomorphisms, inner and level-preserving automorphisms, geometric classes, the two halves
  of the bijectivity of ηᵐ, the fields `solvableField K m`, and what it means for a field
  isomorphism to realize a group isomorphism; and the maximal pro-`p` quotient `ProPQuotient K p`,
  its ramification filtration, and the maximal `p`-extension `pExtension K p`.
- `LocalFieldReconstruction/Shifts.lean`: an arithmetic lemma used in the analysis of filtered
  classes, proved.
- `docs/`: the conventions the repository is written to: `convention-formalization-project.md`
  for the layout, the Challenge and Main pair, imports, naming, and building;
  `convention-documentation.md` for docstrings and citations; `convention-comments.md` for the
  prose inside a comment. Read them before changing a file here.

## The targets

Each target states a published result, or the author's answer to a question of their own.

- `LocalFieldReconstruction.Galois`, on the absolute Galois groups:
  - for finite extensions `K₀`, `K₁` of ℚ_p [Mochizuki 1997, Thm. 4.2]:
    `exists_ringEquiv_eq_conjugate_of_ringChar_eq_zero`, every isomorphism of the absolute Galois
    groups respecting the upper ramification groups of positive index is induced by a continuous
    field isomorphism `K₀ ≃+* K₁`; and `eq_of_conjugate_eq_of_ringChar_eq_zero`, two field
    isomorphisms inducing the same isomorphism are equal.
  - for equicharacteristic local fields `K₀`, `K₁` of the same characteristic [Abrashkin 2010,
    p.2]: `exists_ringEquiv_eq_conjugate_of_ringChar_ne_zero`, every isomorphism of the absolute
    Galois groups respecting the upper ramification filtrations is induced by a continuous field
    isomorphism `K₀ ≃+* K₁`.
  - `exists_ringEquiv_eq_conjugate`: the two cases together, for local fields of the same
    characteristic and residue characteristic; proved from them.
- `LocalFieldReconstruction.GaloisProP`, for local fields `K₀`, `K₁` of residue characteristic `p`
  [Abrashkin 2010, Thm. A]: every isomorphism `ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p` respecting
  the upper ramification filtrations is induced by an isomorphism of the maximal `p`-extensions
  `pExtension K₀ p ≃+* pExtension K₁ p` extending a continuous field isomorphism `K₀ ≃+* K₁`:
  `exists_ringEquiv_eq_conjugate_of_ringChar_eq_zero` for `K₀` of characteristic zero
  [Abrashkin 2010, §7], `exists_ringEquiv_eq_conjugate_of_ringChar_ne_zero` for `K₀` of positive
  characteristic [Abrashkin 2010, §6], and `exists_ringEquiv_eq_conjugate`, the two together,
  proved from them.
- `LocalFieldReconstruction.MetabelianMixedChar`, for mixed-characteristic local fields `K₀`, `K₁`
  [Hyeon 2025, Thm. 1.4]: `nonempty_ringEquiv_of_isFiltered`, a filtered isomorphism
  `SolvableQuotient K₀ 2 ≃ₜ* SolvableQuotient K₁ 2` forces `K₀ ≃+* K₁` to be nonempty.
- `LocalFieldReconstruction.MetabelianLossOfTwoLevels`, for mixed-characteristic local fields
  `K₀`, `K₁` [Hyeon 2025, Thm. 1.5]: `exists_realizes_of_isFiltered_of_ringChar_eq_zero`,
  `eq_of_realizes_of_realizes_of_ringChar_eq_zero`,
  `apply_algebraMap_eq_of_realizes_of_realizes_of_ringChar_eq_zero`, the statements below for
  equicharacteristic fields, with `ringChar K = 0`.
- `LocalFieldReconstruction.EtaSurjectivity`, on ηᵐ, from the continuous automorphisms of a
  nonarchimedean local field `K` to the filtered outer automorphisms of `SolvableQuotient K m`:
  - `not_etaSurjective_two`: η² is not surjective, for every `K`; this answers the question left
    open in [Hyeon 2025, p.5].
  - `not_etaSurjective_three`: η³ is not surjective, for every `K` of odd residue characteristic.
  - `etaSurjective_of_four_le_of_ringChar_eq_zero`, `etaSurjective_of_four_le_of_ringChar_ne_zero`:
    ηᵐ is surjective for every `m ≥ 4`, for `K` finite over ℚ_p and, as conjectured, for `K` of
    characteristic `p`, `p` odd; and `etaSurjective_of_four_le`, the two together, proved from them.
- `LocalFieldReconstruction.FilteredWitnessEqualChar`, for an equicharacteristic local field `K`
  with `p` odd:
  - `exists_isFiltered_not_isInner_inducesIdentityAt_one`: `SolvableQuotient K 3` carries a
    filtration-preserving automorphism that is not inner and induces the identity on the
    abelianization `SolvableQuotient K 1`.
  - `exists_isFiltered_not_isInner_inducesIdentityAt_two`: such an automorphism can be chosen to
    induce the identity on `SolvableQuotient K 2`.
- `LocalFieldReconstruction.FilteredWitnessMixedChar`: the same two targets, for `K` finite over
  ℚ_p with `p` odd.
- `LocalFieldReconstruction.MetabelianLossOfTwoLevels`, for equicharacteristic local fields `K₀`,
  `K₁`:
  - `exists_realizes_of_isFiltered_of_ringChar_ne_zero`: for every `m`, every filtered
    isomorphism `SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3)`, read at level
    `m + 1`, is realized by a field isomorphism
    `solvableField K₀ (m + 1) ≃+* solvableField K₁ (m + 1)` mapping `K₀` onto `K₁`
    (cf. [Hyeon 2025, Thm. 1.5]).
  - `eq_of_realizes_of_realizes_of_ringChar_ne_zero`,
    `apply_algebraMap_eq_of_realizes_of_realizes_of_ringChar_ne_zero`: that isomorphism is unique
    for `1 ≤ m`, and its restriction to `K₀` unique for `m = 0`.
  - `exists_realizes_of_isFiltered`, `eq_of_realizes_of_realizes`,
    `apply_algebraMap_eq_of_realizes_of_realizes`: these and Hyeon's together, for `K₀`, `K₁` both
    of characteristic zero or both of positive characteristic; proved from them.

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
`theorem_names` lists the targets proved so far; none is yet. It runs on Linux only, since it
sandboxes the build with `bwrap`:

```bash
lake comparator
```

## License

Apache-2.0, as Mathlib uses.
