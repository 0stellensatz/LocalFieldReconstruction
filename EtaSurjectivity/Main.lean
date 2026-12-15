import Mathlib
import TauCeti.NumberTheory.LocalField.Herbrand.AbsoluteFiltration
import EtaSurjectivity.Basic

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

namespace EtaSurjectivity.MetabelianEqualChar

open EtaSurjectivity

/-- `η²` is not bijective for all equicharacteristic local fields `K∘`, `K∙`. -/
theorem not_forall_etaSurjective_and_etaInjective_two :
    ¬ ∀ (K₀ K₁ : Type) [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
      [IsNonarchimedeanLocalField K₀] [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
      [IsNonarchimedeanLocalField K₁], ringChar K₀ ≠ 0 → ringChar K₁ ≠ 0 →
        EtaSurjective K₀ K₁ 2 ∧ EtaInjective K₀ K₁ 2 :=
  sorry

end EtaSurjectivity.MetabelianEqualChar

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

namespace EtaSurjectivity.FilteredWitnessEqualChar

open EtaSurjectivity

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

end EtaSurjectivity.FilteredWitnessEqualChar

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

namespace EtaSurjectivity.FilteredWitnessMixedChar

open EtaSurjectivity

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

end EtaSurjectivity.FilteredWitnessMixedChar
