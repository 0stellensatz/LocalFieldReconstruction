# EtaSurjectivity

Lean 4 statements, over [Mathlib](https://github.com/leanprover-community/mathlib4) and
[Tau Ceti](https://github.com/TauCetiProject/TauCeti), of questions on the filtered automorphisms of
the maximal `m`-step solvable quotients `G_K^{m}` of the absolute Galois group of a nonarchimedean
local field `K`: whether such an automorphism that acts trivially on a lower quotient must be inner,
and so how far the map `η^{m}` from field isomorphisms to filtered outer isomorphisms is surjective.

**Status: draft.** The targets are stated; none is proved yet.

## Scope

The repository is meant to hold, for the map `η^{m} : Aut (K) → Out_filt (G_K^{m})`:

- Theorems:
  - `η²` is not surjective.
  - `η³` is not surjective when `p ≠ 2`, in equal and in mixed characteristic.
  - `η^{m}` is surjective for every `m ≥ 4` when `K` is a finite extension of `ℚ_p` with `p` odd.
- Conjectures:
  - `η³` is not surjective when `p = 2`.
  - `η^{m}` is surjective for every `m ≥ 4` when `K` has positive characteristic.

Of these, the non-surjectivity of `η²` in equal characteristic and that of `η³` for `p ≠ 2` are
stated so far (*The targets*).

## Layout

- `EtaSurjectivity/Challenge.lean`: every target, stated over Mathlib and Tau Ceti alone, each
  `sorry`, without documentation. This is the file to read against the literature.
- `EtaSurjectivity/Main.lean`: the targets, documented, to be proved.
- `EtaSurjectivity/Basic.lean`: `G_K^{m}`, its ramification filtration, filtered isomorphisms,
  inner and level-preserving automorphisms, geometric classes, and the two halves of the
  bijectivity of `η^{m}`.
- `EtaSurjectivity/Shifts.lean`: an arithmetic lemma used in the analysis of filtered classes,
  proved.

## The targets

Each target states the answer to one part of a question.

- `EtaSurjectivity.MetabelianEqualChar`, for equicharacteristic local fields `K∘`, `K∙`:
  `not_forall_etaSurjective_and_etaInjective_two`: `η² : Isom (K∘, K∙) →
  Out_filt (G_{K∘}^{2}, G_{K∙}^{2})` is not bijective for all `K∘`, `K∙`.
- `EtaSurjectivity.FilteredWitnessEqualChar`, for `K = 𝔽_q((t))` with `p` odd:
  - (a) `exists_isFiltered_not_isInner_inducesIdentityAt_one`: `G_K^{3}` carries a
    filtration-preserving automorphism that is not inner and induces the identity on `G_K^{ab}`.
  - (c) `exists_isFiltered_not_isInner_inducesIdentityAt_two`: such an automorphism can be chosen
    to induce the identity on `G_K^{2}`.
- `EtaSurjectivity.FilteredWitnessMixedChar`: the same two targets, for `K / ℚ_p` finite with `p`
  odd.

## Building

```bash
lake exe cache get   # Mathlib's build outputs; without it Mathlib is compiled from source
lake build           # every module, `EtaSurjectivity/Challenge.lean` included
```

Tau Ceti publishes its build outputs in a public cache of its own, which Lake's `lake cache` can read
(`https://cache.taucetiproject.org`); without them, `lake build` compiles the Tau Ceti modules
imported here.

## Checking with Comparator

`lake comparator`, part of Lake since Lean v4.35, checks that `EtaSurjectivity/Main.lean` proves
exactly what `EtaSurjectivity/Challenge.lean` states, using no axioms beyond `propext`,
`Classical.choice`, and `Quot.sound`. Its configuration is `comparator.json`, whose
`theorem_names` lists the targets proved so far; none is yet. It runs on Linux only, since it
sandboxes the build with `bwrap`:

```bash
lake comparator
```

## License

Apache-2.0, as Mathlib uses.
