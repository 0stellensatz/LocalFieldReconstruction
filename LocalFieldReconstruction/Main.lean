import Mathlib
import TauCeti.NumberTheory.LocalField.Herbrand.AbsoluteFiltration
import LocalFieldReconstruction.Basic

/-!
# Metabelian geometricity in equal characteristic

For equicharacteristic local fields `K∘`, `K∙`, `η² : Isom (K∘, K∙) → Out_filt (G_{K∘}^{2},
G_{K∙}^{2})` is not bijective in general.

## Main statements

* `not_forall_etaSurjective_and_etaInjective_two`: `η²` is not bijective for all pairs of
  equicharacteristic local fields.

## Implementation notes

* An equicharacteristic local field is a field `K` with `[ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]` and `ringChar K ≠ 0`. The fields range over `Type`: every local
  field is isomorphic to one there, and every notion here is carried across a field isomorphism.
* The statement is the negation of the bijectivity of `η²` for all pairs `K∘`, `K∙`, as the
  question was posed; what fails is the surjectivity.
-/

namespace LocalFieldReconstruction.MetabelianEqualChar

open LocalFieldReconstruction

/-- `η²` is not bijective for all equicharacteristic local fields `K∘`, `K∙`. -/
theorem not_forall_etaSurjective_and_etaInjective_two :
    ¬ ∀ (K₀ K₁ : Type) [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
      [IsNonarchimedeanLocalField K₀] [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
      [IsNonarchimedeanLocalField K₁], ringChar K₀ ≠ 0 → ringChar K₁ ≠ 0 →
        EtaSurjective K₀ K₁ 2 ∧ EtaInjective K₀ K₁ 2 :=
  sorry

end LocalFieldReconstruction.MetabelianEqualChar

/-!
# A filtered witness on `G_K^{3}` in equal characteristic

For every equicharacteristic local field `K` with `p` odd, `ker ρ^{filt}_{3, r} ≠ 1` for `r = 1`
(part (a)) and `r = 2` (part (c)), where `ρ^{filt}_{3, r}` sends a filtration-preserving outer
automorphism of `G_K^{3}` to the one it induces on `G_K^{r}`.

## Main statements

* `exists_isFiltered_not_isInner_inducesIdentityAt_one`: part (a).
* `exists_isFiltered_not_isInner_inducesIdentityAt_two`: part (c).

## Implementation notes

* `K = 𝔽_q((t))`, `p` odd, is a field with `[ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]`, `ringChar K ≠ 0` and `ringChar K ≠ 2`; then `ringChar K = p`.
* Only parts (a) and (c) are stated. Part (b), and the clause of (c) beginning "in particular",
  are stated through a construction on the tame tower that has no Lean form here yet.
* `ker ρ^{filt}_{3, r} ≠ 1` is stated as the existence of a filtration-preserving automorphism of
  `G_K^{3}` that is not inner and induces the identity on `G_K^{r}`. For `r = 1`, an automorphism
  of the abelian `G_K^{1}` is trivial in `Out` exactly when it is the identity. For `r = 2`,
  "induces the identity" and "induces an inner automorphism" agree: an inner automorphism of
  `G_K^{2}` by `ḡ` lifts to the inner automorphism of `G_K^{3}` by a lift `g`, and composing `α`
  with its inverse keeps `α` filtered (each `G_K^{3} (v)` is normal) and not inner.
-/

namespace LocalFieldReconstruction.FilteredWitnessEqualChar

open LocalFieldReconstruction

/-- Part (a): `ker ρ^{filt}_{3, 1} ≠ 1`. For every equicharacteristic local field `K` with `p` odd,
`G_K^{3}` carries a filtration-preserving automorphism that is not inner and induces the identity on
`G_K^{ab}`. -/
theorem exists_isFiltered_not_isInner_inducesIdentityAt_one (K : Type) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (h₀ : ringChar K ≠ 0) (h₂ : ringChar K ≠ 2) :
    ∃ α : SolvableQuotient K 3 ≃ₜ* SolvableQuotient K 3,
      IsFiltered α ∧ ¬ IsInner α ∧ InducesIdentityAt α 1 :=
  sorry

/-- Part (c): `ker ρ^{filt}_{3, 2} ≠ 1`. For every equicharacteristic local field `K` with `p` odd,
`G_K^{3}` carries a filtration-preserving automorphism that is not inner and induces the identity on
`G_K^{2}`. -/
theorem exists_isFiltered_not_isInner_inducesIdentityAt_two (K : Type) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (h₀ : ringChar K ≠ 0) (h₂ : ringChar K ≠ 2) :
    ∃ α : SolvableQuotient K 3 ≃ₜ* SolvableQuotient K 3,
      IsFiltered α ∧ ¬ IsInner α ∧ InducesIdentityAt α 2 :=
  sorry

end LocalFieldReconstruction.FilteredWitnessEqualChar

/-!
# A filtered witness on `G_K^{3}` in mixed characteristic

For every finite `K / ℚ_p` with `p` odd, `ker ρ^{filt}_{3, r} ≠ 1` for `r = 1` (part (a)) and `r =
2` (part (c)), where `ρ^{filt}_{3, r}` sends a filtration-preserving outer automorphism of `G_K^{3}`
to the one it induces on `G_K^{r}`.

## Main statements

* `exists_isFiltered_not_isInner_inducesIdentityAt_one`: part (a).
* `exists_isFiltered_not_isInner_inducesIdentityAt_two`: part (c).

## Implementation notes

* `K / ℚ_p` finite, `p` odd, is a field with `[ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]`, `ringChar K = 0`, and odd residue characteristic. The residue
  field is written out as `IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K))`.
* Only parts (a) and (c) are stated. Part (b), and the clause of (c) beginning "in particular",
  are stated through a construction on the tame tower that has no Lean form here yet.
* `ker ρ^{filt}_{3, r} ≠ 1` is stated as the existence of a filtration-preserving automorphism of
  `G_K^{3}` that is not inner and induces the identity on `G_K^{r}`. For `r = 1`, an automorphism
  of the abelian `G_K^{1}` is trivial in `Out` exactly when it is the identity. For `r = 2`,
  "induces the identity" and "induces an inner automorphism" agree: an inner automorphism of
  `G_K^{2}` by `ḡ` lifts to the inner automorphism of `G_K^{3}` by a lift `g`, and composing `α`
  with its inverse keeps `α` filtered (each `G_K^{3} (v)` is normal) and not inner.
-/

namespace LocalFieldReconstruction.FilteredWitnessMixedChar

open LocalFieldReconstruction

/-- Part (a): `ker ρ^{filt}_{3, 1} ≠ 1`. For every finite `K / ℚ_p` with `p` odd, `G_K^{3}` carries
a filtration-preserving automorphism that is not inner and induces the identity on `G_K^{ab}`. -/
theorem exists_isFiltered_not_isInner_inducesIdentityAt_one (K : Type) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (h₀ : ringChar K = 0)
    (h₂ : ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K))) ≠ 2) :
    ∃ α : SolvableQuotient K 3 ≃ₜ* SolvableQuotient K 3,
      IsFiltered α ∧ ¬ IsInner α ∧ InducesIdentityAt α 1 :=
  sorry

/-- Part (c): `ker ρ^{filt}_{3, 2} ≠ 1`. For every finite `K / ℚ_p` with `p` odd, `G_K^{3}` carries
a filtration-preserving automorphism that is not inner and induces the identity on `G_K^{2}`. -/
theorem exists_isFiltered_not_isInner_inducesIdentityAt_two (K : Type) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (h₀ : ringChar K = 0)
    (h₂ : ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K))) ≠ 2) :
    ∃ α : SolvableQuotient K 3 ≃ₜ* SolvableQuotient K 3,
      IsFiltered α ∧ ¬ IsInner α ∧ InducesIdentityAt α 2 :=
  sorry

end LocalFieldReconstruction.FilteredWitnessMixedChar

/-!
# Reconstruction with a loss of two levels

For equicharacteristic local fields `K∘`, `K∙`, every filtered isomorphism
`G_{K∘}^{m + 3} ≃ₜ* G_{K∙}^{m + 3}` induces at level `m + 1` an isomorphism realized by a field
isomorphism `K∘^{m + 1} ≃+* K∙^{m + 1}` mapping `K∘` onto `K∙`, unique for `m ≥ 1` and unique on
`K∘` for `m = 0`: the equal-characteristic counterpart of [Hyeon 2025, Thm. 1.5][Hyeon2025].

## Main statements

* `exists_realizes_of_isFiltered`: part (b), the existence of the realizing isomorphism.
* `eq_of_realizes_of_realizes`, `apply_algebraMap_eq_of_realizes_of_realizes`: part (b), its
  uniqueness, for `m ≥ 1` and on `K∘` for `m = 0`.

## Implementation notes

* The uniqueness clause of part (b) is split in two by the value of `m`; the case `m = 0` is stated
  at level `3`, that is, with `m + 3` and `m + 1` evaluated.

## References

* [Hyeon2025] S.-H. Hyeon, *The `m`-step solvable anabelian geometry of mixed-characteristic local
  fields*, J. Lond. Math. Soc. (2) **112** (2025), no. 6.
-/

namespace LocalFieldReconstruction.MetabelianLossOfTwoLevels

open LocalFieldReconstruction

/-- Part (b), first clause: `S (m + 3, m + 1)` holds for every `m ≥ 0`. Every filtered isomorphism
`α : G_{K∘}^{m + 3} ≃ₜ* G_{K∙}^{m + 3}` has an isomorphism `θ : K∘^{m + 1} ≃+* K∙^{m + 1}` with
`θ (K∘) = K∙` realizing the isomorphism it induces at level `m + 1`. -/
theorem exists_realizes_of_isFiltered (m : ℕ) (K₀ K₁ : Type) [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] [Field K₁] [ValuativeRel K₁]
    [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁] (h₀ : ringChar K₀ ≠ 0)
    (h₁ : ringChar K₁ ≠ 0)
    (α : SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3)) (hα : IsFiltered α) :
    ∃ θ : solvableField K₀ (m + 1) ≃+* solvableField K₁ (m + 1), Realizes α θ :=
  sorry

/-- Part (b), second clause, for `m ≥ 1`: the isomorphism `θ : K∘^{m + 1} ≃+* K∙^{m + 1}`
realizing a filtered `α : G_{K∘}^{m + 3} ≃ₜ* G_{K∙}^{m + 3}` is unique. -/
theorem eq_of_realizes_of_realizes (m : ℕ) (hm : 1 ≤ m) (K₀ K₁ : Type) [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] [Field K₁] [ValuativeRel K₁]
    [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁] (h₀ : ringChar K₀ ≠ 0)
    (h₁ : ringChar K₁ ≠ 0)
    (α : SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3)) (hα : IsFiltered α)
    {θ θ' : solvableField K₀ (m + 1) ≃+* solvableField K₁ (m + 1)} (hθ : Realizes α θ)
    (hθ' : Realizes α θ') :
    θ = θ' :=
  sorry

/-- Part (b), second clause, for `m = 0`: two isomorphisms `θ, θ' : K∘^{1} ≃+* K∙^{1}` realizing
a filtered `α : G_{K∘}^{3} ≃ₜ* G_{K∙}^{3}` agree on `K∘`. -/
theorem apply_algebraMap_eq_of_realizes_of_realizes (K₀ K₁ : Type) [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] [Field K₁] [ValuativeRel K₁]
    [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁] (h₀ : ringChar K₀ ≠ 0)
    (h₁ : ringChar K₁ ≠ 0)
    (α : SolvableQuotient K₀ 3 ≃ₜ* SolvableQuotient K₁ 3) (hα : IsFiltered α)
    {θ θ' : solvableField K₀ 1 ≃+* solvableField K₁ 1} (hθ : Realizes α θ)
    (hθ' : Realizes α θ') (a : K₀) :
    θ (algebraMap K₀ _ a) = θ' (algebraMap K₀ _ a) :=
  sorry

end LocalFieldReconstruction.MetabelianLossOfTwoLevels
