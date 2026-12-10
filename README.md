# EtaSurjectivity

Lean 4 statements, over [Mathlib](https://github.com/leanprover-community/mathlib4) and
[Tau Ceti](https://github.com/TauCetiProject/TauCeti), of questions on the filtered automorphisms of
the maximal `m`-step solvable quotients `G_K^{m}` of the absolute Galois group of a nonarchimedean
local field `K`: whether such an automorphism that acts trivially on a lower quotient must be inner,
and so how far the map `η^{m}` from field isomorphisms to filtered outer isomorphisms is surjective.

**Status: draft.** The targets are stated; none is proved yet.

## Layout

- `EtaSurjectivity/Challenge.lean`: every target, stated over Mathlib and Tau Ceti alone, each
  `sorry`. This is the file to read against the literature.
- `EtaSurjectivity/Main.lean`: the targets, to be proved.
- `EtaSurjectivity/Basic.lean`: `G_K^{m}`, its ramification filtration, and filtered, inner, and
  level-preserving automorphisms.
- `EtaSurjectivity/Shifts.lean`: an arithmetic lemma used in the analysis of filtered classes,
  proved.

## The targets

Each question part is a proposition `question_x`, with its two decided forms `question_x_yes` and
`question_x_no`; the answer is whichever is proved.

- `EtaSurjectivity.FilteredWitnessEqualChar`, for `K = 𝔽_q((t))` with `p` odd:
  - (a) does `G_K^{3}` carry a filtration-preserving automorphism that is not inner and induces the
    identity on `G_K^{ab}`?
  - (c) can it be chosen to induce the identity on `G_K^{2}`?
- `EtaSurjectivity.FilteredWitnessMixedChar`: the same two parts, for `K / ℚ_p` finite with `p` odd.

## Building

```bash
lake exe cache get   # Mathlib's build outputs; without it Mathlib is compiled from source
lake build           # every module, `EtaSurjectivity/Challenge.lean` included
```

Tau Ceti publishes its build outputs in a public cache of its own, which Lake's `lake cache` can read
(`https://cache.taucetiproject.org`); without them, `lake build` compiles the Tau Ceti modules
imported here.

## Checking with Comparator

[Comparator](https://github.com/leanprover/comparator) checks that `EtaSurjectivity/Main.lean` proves exactly
what `EtaSurjectivity/Challenge.lean` states, using no axioms beyond `propext`, `Classical.choice`, and
`Quot.sound`. It runs on Linux. Its configuration lists, for each question part, the decided form
`Main.lean` proves as `theorem_names`; while a part is open, both forms are `sorry` and it has none.

## License

Apache-2.0, as Mathlib uses.
