import Mathlib
import TauCeti.NumberTheory.LocalField.Herbrand.AbsoluteFiltration
import ELFReconstruction.Basic

/-!
# Metabelian geometricity and reconstruction with a loss of two levels

For equicharacteristic local fields `K∘`, `K∙`: (a) `η²` is not bijective in general; (b) every
filtered isomorphism `G_{K∘}^{m + 3} ≃ₜ* G_{K∙}^{m + 3}` induces at level `m + 1` an isomorphism
realized by a field isomorphism `K∘^{m + 1} ≃+* K∙^{m + 1}` mapping `K∘` onto `K∙`, unique for
`m ≥ 1` and unique on `K∘` for `m = 0`. These are the equal-characteristic counterparts of
[Hyeon 2025, Thms. 1.4 and 1.5][Hyeon2025].

## Main statements

* `not_forall_etaSurjective_and_etaInjective_two`: part (a).
* `exists_realizes_of_isFiltered`: part (b), the existence of the realizing isomorphism.
* `eq_of_realizes_of_realizes`, `apply_algebraMap_eq_of_realizes_of_realizes`: part (b), its
  uniqueness, for `m ≥ 1` and on `K∘` for `m = 0`.

## Implementation notes

* Part (a) is stated as the negation of the question, as posed for all pairs `K∘`, `K∙`.
* The uniqueness clause of part (b) is split in two by the value of `m`; the case `m = 0` is stated
  at level `3`, that is, with `m + 3` and `m + 1` evaluated.

## References

* [Hyeon2025] S.-H. Hyeon, *The `m`-step solvable anabelian geometry of mixed-characteristic local
  fields*, J. Lond. Math. Soc. (2) **112** (2025), no. 6.
-/

namespace ELFReconstruction.MetabelianLossOfTwoLevels

open ELFReconstruction

/-- Part (a), answered no: `η²` is not bijective for all equicharacteristic local fields `K∘`,
`K∙`. -/
theorem not_forall_etaSurjective_and_etaInjective_two :
    ¬ ∀ (K₀ K₁ : Type) [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
      [IsNonarchimedeanLocalField K₀] [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
      [IsNonarchimedeanLocalField K₁], ringChar K₀ ≠ 0 → ringChar K₁ ≠ 0 →
        EtaSurjective K₀ K₁ 2 ∧ EtaInjective K₀ K₁ 2 :=
  sorry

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

end ELFReconstruction.MetabelianLossOfTwoLevels
