import Mathlib
import TauCeti.NumberTheory.LocalField.Herbrand.AbsoluteFiltration
import ELFReconstruction.Basic

/-!
# Metabelian geometricity and reconstruction with a loss of two levels

For equicharacteristic local fields `K∘`, `K∙`: (a) is `η²` bijective? (b) does every filtered
isomorphism `G_{K∘}^{m + 3} ≃ₜ* G_{K∙}^{m + 3}` induce at level `m + 1` an isomorphism realized by
a field isomorphism `K∘^{m + 1} ≃+* K∙^{m + 1}` mapping `K∘` onto `K∙`, and (b′) is that
isomorphism unique? These are the equal-characteristic counterparts of
[Hyeon 2025, Thms. 1.4 and 1.5][Hyeon2025]. Each part is a proposition `question_x` with its two
decided forms `question_x_yes` and `question_x_no`; the answer is the one proved.

## References

* [Hyeon2025] S.-H. Hyeon, *The `m`-step solvable anabelian geometry of mixed-characteristic local
  fields*, J. Lond. Math. Soc. (2) **112** (2025), no. 6.
-/

namespace ELFReconstruction.MetabelianLossOfTwoLevels

open ELFReconstruction

/-- Part (a): is `η²` bijective for all equicharacteristic local fields `K∘`, `K∙`? -/
def question_a : Prop :=
  ∀ (K₀ K₁ : Type) [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
    [IsNonarchimedeanLocalField K₁], ringChar K₀ ≠ 0 → ringChar K₁ ≠ 0 →
      EtaSurjective K₀ K₁ 2 ∧ EtaInjective K₀ K₁ 2

/-- Part (a), answered yes: `η²` is bijective for all equicharacteristic local fields. -/
theorem question_a_yes : question_a :=
  sorry

/-- Part (a), answered no: `η²` fails to be bijective for some equicharacteristic local fields. -/
theorem question_a_no : ¬ question_a :=
  sorry

/-- Part (b), first clause: does `S (m + 3, m + 1)` hold for every `m ≥ 0`, that is, does every
filtered isomorphism `α : G_{K∘}^{m + 3} ≃ₜ* G_{K∙}^{m + 3}` have an isomorphism
`θ : K∘^{m + 1} ≃+* K∙^{m + 1}` with `θ (K∘) = K∙` realizing the isomorphism it induces at level
`m + 1`? -/
def question_b : Prop :=
  ∀ (m : ℕ) (K₀ K₁ : Type) [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
    [IsNonarchimedeanLocalField K₁], ringChar K₀ ≠ 0 → ringChar K₁ ≠ 0 →
      ∀ α : SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3), IsFiltered α →
        ∃ θ : solvableField K₀ (m + 1) ≃+* solvableField K₁ (m + 1), Realizes α θ

/-- Part (b), first clause, answered yes: `S (m + 3, m + 1)` holds for every `m ≥ 0`. -/
theorem question_b_yes : question_b :=
  sorry

/-- Part (b), first clause, answered no: `S (m + 3, m + 1)` fails for some `m ≥ 0`. -/
theorem question_b_no : ¬ question_b :=
  sorry

/-- Part (b), second clause: is the realizing `θ_{m + 1}` unique when `m ≥ 1`, and its restriction
`θ₁ |_{K∘}` unique when `m = 0`? -/
def question_b' : Prop :=
  ∀ (m : ℕ) (K₀ K₁ : Type) [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
    [IsNonarchimedeanLocalField K₁], ringChar K₀ ≠ 0 → ringChar K₁ ≠ 0 →
      ∀ α : SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3), IsFiltered α →
        ∀ θ θ' : solvableField K₀ (m + 1) ≃+* solvableField K₁ (m + 1),
          Realizes α θ → Realizes α θ' →
            (1 ≤ m → θ = θ') ∧
              (m = 0 → ∀ a : K₀, θ (algebraMap K₀ _ a) = θ' (algebraMap K₀ _ a))

/-- Part (b), second clause, answered yes: `θ_{m + 1}` is unique for `m ≥ 1`, and `θ₁ |_{K∘}` is
unique for `m = 0`. -/
theorem question_b'_yes : question_b' :=
  sorry

/-- Part (b), second clause, answered no: uniqueness fails for some `m`. -/
theorem question_b'_no : ¬ question_b' :=
  sorry

end ELFReconstruction.MetabelianLossOfTwoLevels
