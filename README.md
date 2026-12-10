# ELFReconstruction

Lean 4 statements, over [Mathlib](https://github.com/leanprover-community/mathlib4) and
[Tau Ceti](https://github.com/TauCetiProject/TauCeti), of reconstruction questions for
equicharacteristic local fields `K = 𝔽_q((t))` from the maximal `m`-step solvable quotients
`G_K^{m}` of their absolute Galois groups with the ramification filtration: the equal-characteristic
counterparts of the results of S.-H. Hyeon, *The `m`-step solvable anabelian geometry of
mixed-characteristic local fields*, J. Lond. Math. Soc. (2) **112** (2025), no. 6.

**Status: draft.** The targets are stated; none is proved yet.

## Layout

- `ELFReconstruction/Challenge.lean`: every target, stated over Mathlib and Tau Ceti alone, each
  `sorry`. This is the file to read against the literature.
- `ELFReconstruction/Main.lean`: the targets, to be proved.
- `ELFReconstruction/Basic.lean`: `G_K^{m}`, its ramification filtration, filtered isomorphisms,
  geometric classes, the fields `K^{m}`, and what it means for a field isomorphism to realize a
  group isomorphism.

## The targets

Each question part is a proposition `question_x`, with its two decided forms `question_x_yes` and
`question_x_no`; the answer is whichever is proved.

- `ELFReconstruction.MetabelianLossOfTwoLevels`, for equicharacteristic local fields `K∘`, `K∙`:
  - (a) is `η² : Isom (K∘, K∙) → Out_filt (G_{K∘}^{2}, G_{K∙}^{2})` bijective? (cf. Hyeon 2025,
    Thm. 1.4)
  - (b) for every `m ≥ 0`, is every filtered isomorphism `G_{K∘}^{m + 3} ≃ G_{K∙}^{m + 3}`, read at
    level `m + 1`, realized by a field isomorphism `K∘^{m + 1} ≃ K∙^{m + 1}` mapping `K∘` onto `K∙`?
    (cf. Hyeon 2025, Thm. 1.5)
  - (b′) is that isomorphism unique for `m ≥ 1`, and its restriction to `K∘` unique for `m = 0`?

## Building

```bash
lake exe cache get   # Mathlib's build outputs; without it Mathlib is compiled from source
lake build           # every module, `ELFReconstruction/Challenge.lean` included
```

Tau Ceti publishes its build outputs in a public cache of its own, which Lake's `lake cache` can read
(`https://cache.taucetiproject.org`); without them, `lake build` compiles the Tau Ceti modules
imported here.

## Checking with Comparator

[Comparator](https://github.com/leanprover/comparator) checks that `ELFReconstruction/Main.lean` proves exactly
what `ELFReconstruction/Challenge.lean` states, using no axioms beyond `propext`, `Classical.choice`, and
`Quot.sound`. It runs on Linux. Its configuration lists, for each question part, the decided form
`Main.lean` proves as `theorem_names`; while a part is open, both forms are `sorry` and it has none.

## License

Apache-2.0, as Mathlib uses.
