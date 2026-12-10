import Mathlib
import TauCeti.NumberTheory.LocalField.Herbrand.AbsoluteFiltration

/-!
# The targets

Every target of this repository, stated over Mathlib and Tau Ceti alone, each `sorry`. The
definitions are those of `EtaSurjectivity.Basic`, restated here verbatim, so that this file
imports nothing of the repository and Comparator can check `EtaSurjectivity.Main` against it.
-/

namespace EtaSurjectivity

/-- The closed `m`th derived subgroup `G_K^{[m]}` of the absolute Galois group `G_K`: the closure
of its `m`th derived subgroup. -/
noncomputable abbrev closedDerived (K : Type*) [Field K] (m : ℕ) :
    Subgroup (Field.absoluteGaloisGroup K) :=
  (Subgroup.derivedSeries (Field.absoluteGaloisGroup K) m).topologicalClosure

/-- `G_K^{[m]}` is normal, as the closure of a normal subgroup. -/
instance closedDerived_normal (K : Type*) [Field K] (m : ℕ) : (closedDerived K m).Normal :=
  haveI := Subgroup.derivedSeries_normal (Field.absoluteGaloisGroup K) m
  Subgroup.is_normal_topologicalClosure _

/-- The maximal `m`-step solvable quotient `G_K^{m} = G_K / G_K^{[m]}`, with the quotient
topology. -/
abbrev SolvableQuotient (K : Type*) [Field K] (m : ℕ) : Type _ :=
  Field.absoluteGaloisGroup K ⧸ closedDerived K m

/-- The image filtration: `G_K^{m} (v)` is the image in `G_K^{m}` of the upper ramification group
`G_K (v)`. -/
noncomputable def filtration (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (m : ℕ)
    (v : TauCeti.LocalFieldsRamification.RamificationIndexDomain) :
    Subgroup (SolvableQuotient K m) :=
  (TauCeti.localAbsoluteUpperRamificationGroup K v).map (QuotientGroup.mk' (closedDerived K m))

/-- A continuous automorphism `α` of `G_K^{m}` is filtration-preserving when
`α (G_K^{m} (v)) = G_K^{m} (v)` for every `v ≥ 0`. -/
def IsFiltered {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {m : ℕ}
    (α : SolvableQuotient K m ≃ₜ* SolvableQuotient K m) : Prop :=
  ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 ≤ (v : ℝ) →
    (filtration K m v).map (α : SolvableQuotient K m →* SolvableQuotient K m) = filtration K m v

/-- `α` is inner: conjugation by an element `g` of `G_K^{m}`. -/
def IsInner {K : Type*} [Field K] {m : ℕ}
    (α : SolvableQuotient K m ≃ₜ* SolvableQuotient K m) : Prop :=
  ∃ g : SolvableQuotient K m, ∀ x, α x = g * x * g⁻¹

/-- The automorphism that `α` of `G_K^{n}` induces on `G_K^{r}` is the identity: whenever `α`
maps the image of `σ` to that of `τ`, `σ` and `τ` have the same image in `G_K^{r}`. -/
def InducesIdentityAt {K : Type*} [Field K] {n : ℕ}
    (α : SolvableQuotient K n ≃ₜ* SolvableQuotient K n) (r : ℕ) : Prop :=
  ∀ σ τ : Field.absoluteGaloisGroup K, α (QuotientGroup.mk σ) = QuotientGroup.mk τ →
    (QuotientGroup.mk σ : SolvableQuotient K r) = QuotientGroup.mk τ

end EtaSurjectivity

/-!
# A filtered witness on `G_K^{3}` in equal characteristic

Is `ker ρ^{filt}_{3, r} ≠ 1` for `r = 1` (part (a)) and `r = 2` (part (c)), where
`ρ^{filt}_{3, r}` sends a filtration-preserving outer automorphism of `G_K^{3}` to the one it
induces on `G_K^{r}`? Each part is a proposition `question_x` with its two decided forms
`question_x_yes` and `question_x_no`; the answer is the one proved.

## Implementation notes

* `K = 𝔽_q((t))`, `p` odd, is a field with `[ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]`, `ringChar K ≠ 0` and `ringChar K ≠ 2`; then `ringChar K = p`.
* Each part is posed for every such `K`, so that `question_x_no` says the answer fails for one of
  them.
* Only parts (a) and (c) are posed. Part (b), and the clause of (c) beginning "in particular",
  are stated through a construction on the tame tower that has no Lean form here yet.
* `ker ρ^{filt}_{3, r} ≠ 1` is posed as the existence of a filtration-preserving automorphism of
  `G_K^{3}` that is not inner and induces the identity on `G_K^{r}`. For `r = 1`, an automorphism
  of the abelian `G_K^{1}` is trivial in `Out` exactly when it is the identity. For `r = 2`,
  "induces the identity" and "induces an inner automorphism" agree: an inner automorphism of
  `G_K^{2}` by `ḡ` lifts to the inner automorphism of `G_K^{3}` by a lift `g`, and composing `α`
  with its inverse keeps `α` filtered (each `G_K^{3} (v)` is normal) and not inner.
-/

namespace EtaSurjectivity.FilteredWitnessEqualChar

open EtaSurjectivity

/-- Part (a): is `ker ρ^{filt}_{3, 1} ≠ 1`, that is, does `G_K^{3}` carry a filtration-preserving
automorphism that is not inner and induces the identity on `G_K^{ab}`? -/
def question_a : Prop :=
  ∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K],
    ringChar K ≠ 0 → ringChar K ≠ 2 →
      ∃ α : SolvableQuotient K 3 ≃ₜ* SolvableQuotient K 3,
        IsFiltered α ∧ ¬ IsInner α ∧ InducesIdentityAt α 1

/-- Part (a), answered yes: such an automorphism exists for every equicharacteristic local field `K`
with `p` odd. -/
theorem question_a_yes : question_a :=
  sorry

/-- Part (a), answered no: for some such `K`, every such automorphism of `G_K^{3}` is inner. -/
theorem question_a_no : ¬ question_a :=
  sorry

/-- Part (c): is `ker ρ^{filt}_{3, 2} ≠ 1`, that is, can the witness of (a) be chosen to induce the
identity on `G_K^{2}`? -/
def question_c : Prop :=
  ∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K],
    ringChar K ≠ 0 → ringChar K ≠ 2 →
      ∃ α : SolvableQuotient K 3 ≃ₜ* SolvableQuotient K 3,
        IsFiltered α ∧ ¬ IsInner α ∧ InducesIdentityAt α 2

/-- Part (c), answered yes: such an automorphism exists for every equicharacteristic local field `K`
with `p` odd. -/
theorem question_c_yes : question_c :=
  sorry

/-- Part (c), answered no: for some such `K`, every such automorphism of `G_K^{3}` is inner. -/
theorem question_c_no : ¬ question_c :=
  sorry

end EtaSurjectivity.FilteredWitnessEqualChar

/-!
# A filtered witness on `G_K^{3}` in mixed characteristic

Is `ker ρ^{filt}_{3, r} ≠ 1` for `r = 1` (part (a)) and `r = 2` (part (c)), where
`ρ^{filt}_{3, r}` sends a filtration-preserving outer automorphism of `G_K^{3}` to the one it
induces on `G_K^{r}`? Each part is a proposition `question_x` with its two decided forms
`question_x_yes` and `question_x_no`; the answer is the one proved.

## Implementation notes

* `K / ℚ_p` finite, `p` odd, is a field with `[ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]`, `ringChar K = 0`, and odd residue characteristic. The residue
  field is written out as `IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K))`.
* Each part is posed for every such `K`, so that `question_x_no` says the answer fails for one of
  them.
* Only parts (a) and (c) are posed. Part (b), and the clause of (c) beginning "in particular",
  are stated through a construction on the tame tower that has no Lean form here yet.
* `ker ρ^{filt}_{3, r} ≠ 1` is posed as the existence of a filtration-preserving automorphism of
  `G_K^{3}` that is not inner and induces the identity on `G_K^{r}`. For `r = 1`, an automorphism
  of the abelian `G_K^{1}` is trivial in `Out` exactly when it is the identity. For `r = 2`,
  "induces the identity" and "induces an inner automorphism" agree: an inner automorphism of
  `G_K^{2}` by `ḡ` lifts to the inner automorphism of `G_K^{3}` by a lift `g`, and composing `α`
  with its inverse keeps `α` filtered (each `G_K^{3} (v)` is normal) and not inner.
-/

namespace EtaSurjectivity.FilteredWitnessMixedChar

open EtaSurjectivity

/-- Part (a): is `ker ρ^{filt}_{3, 1} ≠ 1`, that is, does `G_K^{3}` carry a filtration-preserving
automorphism that is not inner and induces the identity on `G_K^{ab}`? -/
def question_a : Prop :=
  ∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K],
    ringChar K = 0 →
      ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K))) ≠ 2 →
      ∃ α : SolvableQuotient K 3 ≃ₜ* SolvableQuotient K 3,
        IsFiltered α ∧ ¬ IsInner α ∧ InducesIdentityAt α 1

/-- Part (a), answered yes: such an automorphism exists for every finite `K / ℚ_p` with `p` odd. -/
theorem question_a_yes : question_a :=
  sorry

/-- Part (a), answered no: for some such `K`, every such automorphism of `G_K^{3}` is inner. -/
theorem question_a_no : ¬ question_a :=
  sorry

/-- Part (c): is `ker ρ^{filt}_{3, 2} ≠ 1`, that is, can the witness of (a) be chosen to induce the
identity on `G_K^{2}`? -/
def question_c : Prop :=
  ∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K],
    ringChar K = 0 →
      ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K))) ≠ 2 →
      ∃ α : SolvableQuotient K 3 ≃ₜ* SolvableQuotient K 3,
        IsFiltered α ∧ ¬ IsInner α ∧ InducesIdentityAt α 2

/-- Part (c), answered yes: such an automorphism exists for every finite `K / ℚ_p` with `p` odd. -/
theorem question_c_yes : question_c :=
  sorry

/-- Part (c), answered no: for some such `K`, every such automorphism of `G_K^{3}` is inner. -/
theorem question_c_no : ¬ question_c :=
  sorry

end EtaSurjectivity.FilteredWitnessMixedChar
