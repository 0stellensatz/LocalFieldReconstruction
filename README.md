# ELFReconstruction

Lean 4 statements, over [Mathlib](https://github.com/leanprover-community/mathlib4) and
[Tau Ceti](https://github.com/TauCetiProject/TauCeti), of reconstruction questions for
equicharacteristic local fields `K = 𝔽_q((t))` from the maximal `m`-step solvable quotients
`G_K^{m}` of their absolute Galois groups with the ramification filtration: the equal-characteristic
counterparts of the results of S.-H. Hyeon, *The `m`-step solvable anabelian geometry of
mixed-characteristic local fields*, J. Lond. Math. Soc. (2) **112** (2025), no. 6.

**Status: draft.** The targets are stated; none is proved yet.

## Scope

The repository is meant to hold reconstruction results for local fields from their Galois groups
with the ramification filtration, among them Abrashkin's theorem [Abrashkin 2010, Thm. A]: for
complete discrete valuation fields `E`, `E'` with finite residue fields of characteristic `p`,
every continuous isomorphism `Γ_E (p) ≃ Γ_{E'} (p)` of the Galois groups of their maximal
`p`-extensions that respects the upper ramification filtrations comes from a field isomorphism
(V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck conjecture*, J. Théor.
Nombres Bordeaux **22** (2010), no. 1). It is not stated yet; the targets so far are those below.

## Layout

- `ELFReconstruction/Challenge.lean`: every target, stated over Mathlib and Tau Ceti alone, each
  `sorry`, without documentation. This is the file to read against the literature.
- `ELFReconstruction/Main.lean`: the targets, documented, to be proved.
- `ELFReconstruction/Basic.lean`: `G_K^{m}`, its ramification filtration, filtered isomorphisms,
  geometric classes, the fields `K^{m}`, and what it means for a field isomorphism to realize a
  group isomorphism.

## The targets

Each target states the answer to one part of a question.

- `ELFReconstruction.MetabelianLossOfTwoLevels`, for equicharacteristic local fields `K∘`, `K∙`:
  - (a) `not_forall_etaSurjective_and_etaInjective_two`: `η² : Isom (K∘, K∙) →
    Out_filt (G_{K∘}^{2}, G_{K∙}^{2})` is not bijective for all `K∘`, `K∙` (cf. Hyeon 2025,
    Thm. 1.4).
  - (b) `exists_realizes_of_isFiltered`: for every `m ≥ 0`, every filtered isomorphism
    `G_{K∘}^{m + 3} ≃ G_{K∙}^{m + 3}`, read at level `m + 1`, is realized by a field isomorphism
    `K∘^{m + 1} ≃ K∙^{m + 1}` mapping `K∘` onto `K∙` (cf. Hyeon 2025, Thm. 1.5).
  - (b′) `eq_of_realizes_of_realizes`, `apply_algebraMap_eq_of_realizes_of_realizes`: that
    isomorphism is unique for `m ≥ 1`, and its restriction to `K∘` unique for `m = 0`.

## Building

```bash
lake exe cache get   # Mathlib's build outputs; without it Mathlib is compiled from source
lake build           # every module, `ELFReconstruction/Challenge.lean` included
```

Tau Ceti publishes its build outputs in a public cache of its own, which Lake's `lake cache` can read
(`https://cache.taucetiproject.org`); without them, `lake build` compiles the Tau Ceti modules
imported here.

## Checking with Comparator

`lake comparator`, part of Lake since Lean v4.35, checks that `ELFReconstruction/Main.lean` proves
exactly what `ELFReconstruction/Challenge.lean` states, using no axioms beyond `propext`,
`Classical.choice`, and `Quot.sound`. Its configuration is `comparator.json`, whose
`theorem_names` lists the targets proved so far; none is yet. It runs on Linux only, since it
sandboxes the build with `bwrap`:

```bash
lake comparator
```

## License

Apache-2.0, as Mathlib uses.
