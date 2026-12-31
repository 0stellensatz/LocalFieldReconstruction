module

public import Mathlib
public import LocalFieldReconstruction.MixedChar.Abelian.Abelianization
public import LocalFieldReconstruction.MixedChar.Abelian.RamifiedQuadratic
public import LocalFieldReconstruction.MixedChar.Abelian.UnitGroup

/-!
# Mixed-characteristic local fields with isomorphic filtered abelianizations

The fields `ℚ₅(√5)` and `ℚ₅(√10)` are not isomorphic: an isomorphism would make `5` a square in
`ℚ₅(√10)`, and writing a square root as `a + b √10` with `a`, `b` in `ℚ₅` shows that `5` or `1/2`
would then be a square in `ℚ₅`, which neither is. Yet their unit groups are isomorphic with their
unit filtrations
(`LocalFieldReconstruction.MixedChar.RamifiedQuadratic.map_unitsTransfer_unitFiltration`), so by
local class field theory and Hasse–Arf their absolute Galois groups have isomorphic
abelianizations, with the images of the upper ramification filtrations
(`LocalFieldReconstruction.MixedChar.exists_solvableQuotient_one_isFiltered`).

## Main statements

* `LocalFieldReconstruction.MixedChar.RamifiedQuadratic.isSquare_or_isSquare_div_of_isSquare`: an
  element `c` of `ℚ_[p]` that is a square in `ℚ_[p](√(p u))` is a square, or `p u` times a square,
  in `ℚ_[p]`.
* `LocalFieldReconstruction.MixedChar.not_nonempty_ringEquiv_sqrtFive_sqrtTen`: `ℚ₅(√5)` and
  `ℚ₅(√10)` are not isomorphic.
* `LocalFieldReconstruction.MixedChar.exists_isFiltered_not_nonempty_ringEquiv`: there are
  non-isomorphic mixed-characteristic local fields with a filtered isomorphism of the
  abelianizations of their absolute Galois groups.
-/

@[expose] public section
noncomputable section

open TauCeti TauCeti.LocalFieldsRamification ValuativeRel

namespace LocalFieldReconstruction.MixedChar

namespace RamifiedQuadratic

variable (p : ℕ) [Fact p.Prime] (u : 𝒪[ℚ_[p]]ˣ)

/-- An element `c` of `ℚ_[p]` that is a square in `ℚ_[p](√(p u))` is a square in `ℚ_[p]`, or `p u`
times one: if `(a + b √(p u)) ^ 2 = c`, then `2 a b = 0`. -/
theorem isSquare_or_isSquare_div_of_isSquare {c : ℚ_[p]}
    (h : IsSquare (algebraMap ℚ_[p] (RamifiedQuadratic p u) c)) :
    IsSquare c ∨ IsSquare (c / algebraMap 𝒪[ℚ_[p]] ℚ_[p] (p * u)) := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨⟨a, b⟩, rfl⟩ := (coordEquiv p u).surjective x
  set w := algebraMap 𝒪[ℚ_[p]] ℚ_[p] (p * u) with hw_def
  rw [coordEquiv_apply, coordHom_apply] at hx
  have key : coordHom p u (c, 0) = coordHom p u (a * a + b * b * w, 2 * a * b) := by
    simp only [coordHom_apply, map_zero, zero_mul, add_zero, map_add, map_mul, map_ofNat]
    rw [hx]
    linear_combination (algebraMap ℚ_[p] (RamifiedQuadratic p u) b) ^ 2 * sqrt_sq p u
  obtain ⟨hc, hab⟩ := Prod.ext_iff.1 (coordHom_injective p u key)
  simp only at hc hab
  have hw : w ≠ 0 := fun h ↦ not_isSquare p u ⟨0, by rw [← hw_def, h, mul_zero]⟩
  rcases mul_eq_zero.1 hab.symm with h | h
  · rcases mul_eq_zero.1 h with h | h
    · norm_num at h
    · subst h
      right
      exact ⟨b, by rw [hc]; field_simp; ring⟩
  · subst h
    left
    exact ⟨a, by rw [hc]; ring⟩

end RamifiedQuadratic

/-- `5` is prime. -/
local instance factPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- `2` is not a square in `ℚ₅`: a square root would lie in `ℤ₅`, and `2` is not a square
modulo `5`. -/
theorem not_isSquare_two_padicFive : ¬ IsSquare (2 : ℚ_[5]) := by
  rintro ⟨b, hb⟩
  have h2 : ‖(2 : ℚ_[5])‖ = 1 := by
    have h := Padic.norm_intCast_lt_one_iff (p := 5) (k := 2)
    have h' := Padic.norm_int_le_one (p := 5) 2
    push_cast at h h'
    exact le_antisymm h' (not_lt.1 fun hlt ↦ by have := h.1 hlt; omega)
  have hb1 : ‖b‖ = 1 := by
    have : ‖b‖ * ‖b‖ = 1 := by rw [← norm_mul, ← hb, h2]
    nlinarith [norm_nonneg b]
  let b' : ℤ_[5] := ⟨b, hb1.le⟩
  have hb' : b' * b' = 2 := Subtype.ext (by
    rw [PadicInt.coe_mul, hb.symm]
    exact_mod_cast (PadicInt.coe_natCast (p := 5) 2).symm)
  have := congrArg PadicInt.toZMod hb'
  rw [map_mul, map_ofNat] at this
  generalize PadicInt.toZMod b' = c at this
  revert c
  decide

/-- The unit `2` of the integer ring of `ℚ₅`, so that `RamifiedQuadratic 5 unitTwo` is
`ℚ₅(√10)`. -/
def unitTwo : 𝒪[ℚ_[5]]ˣ :=
  (Padic.isUnit_two_integerRing (p := 5) (by norm_num)).unit

theorem algebraMap_natCast_mul_unitTwo :
    algebraMap 𝒪[ℚ_[5]] ℚ_[5] ((5 : ℕ) * unitTwo) = 10 := by
  rw [map_mul, map_natCast, unitTwo, IsUnit.unit_spec, map_ofNat]
  norm_num

/-- `ℚ₅(√5)` and `ℚ₅(√10)` are not isomorphic: a ring isomorphism would carry `√5` to a square
root of `5` in `ℚ₅(√10)`, so that `5` or `1/2` would be a square in `ℚ₅`. -/
theorem not_nonempty_ringEquiv_sqrtFive_sqrtTen :
    ¬ Nonempty (RamifiedQuadratic 5 1 ≃+* RamifiedQuadratic 5 unitTwo) := by
  rintro ⟨f⟩
  have h5 : IsSquare (algebraMap ℚ_[5] (RamifiedQuadratic 5 unitTwo) 5) := by
    refine ⟨f (RamifiedQuadratic.sqrt 5 1), ?_⟩
    rw [← map_mul, ← sq, RamifiedQuadratic.sqrt_sq, Units.val_one, mul_one, map_natCast,
      map_natCast, map_natCast, map_ofNat, Nat.cast_ofNat]
  rcases RamifiedQuadratic.isSquare_or_isSquare_div_of_isSquare 5 unitTwo h5 with h | h
  · exact RamifiedQuadratic.not_isSquare 5 1
      (by rwa [Units.val_one, mul_one, map_natCast, Nat.cast_ofNat])
  · rw [algebraMap_natCast_mul_unitTwo] at h
    obtain ⟨r, hr⟩ := h
    refine not_isSquare_two_padicFive ⟨2 * r, ?_⟩
    rw [show 2 * r * (2 * r) = 4 * (r * r) by ring, ← hr]
    norm_num

/-- There are non-isomorphic mixed-characteristic local fields, `ℚ₅(√5)` and `ℚ₅(√10)`, with an
isomorphism `SolvableQuotient K₀ 1 ≃ₜ* SolvableQuotient K₁ 1` carrying `solvableFiltration K₀ 1 v`
onto `solvableFiltration K₁ 1 v` for every `v ≥ 0`. -/
theorem exists_isFiltered_not_nonempty_ringEquiv :
    ∃ (K₀ K₁ : Type)
      (_ : Field K₀) (_ : ValuativeRel K₀) (_ : TopologicalSpace K₀)
      (_ : IsNonarchimedeanLocalField K₀)
      (_ : Field K₁) (_ : ValuativeRel K₁) (_ : TopologicalSpace K₁)
      (_ : IsNonarchimedeanLocalField K₁),
      ringChar K₀ = 0 ∧ ringChar K₁ = 0 ∧
        (∃ α : SolvableQuotient K₀ 1 ≃ₜ* SolvableQuotient K₁ 1,
          ∀ v : RamificationIndexDomain, 0 ≤ (v : ℝ) →
            (solvableFiltration K₀ 1 v).map (α : SolvableQuotient K₀ 1 →* SolvableQuotient K₁ 1) =
              solvableFiltration K₁ 1 v) ∧
        ¬ Nonempty (K₀ ≃+* K₁) :=
  ⟨RamifiedQuadratic 5 1, RamifiedQuadratic 5 unitTwo, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    RamifiedQuadratic.ringChar_eq_zero 5 1, RamifiedQuadratic.ringChar_eq_zero 5 unitTwo,
    exists_solvableQuotient_one_isFiltered
      (RamifiedQuadratic.unitsTransfer 1 unitTwo (by norm_num))
      (RamifiedQuadratic.map_unitsTransfer_unitFiltration 1 unitTwo (by norm_num)),
    not_nonempty_ringEquiv_sqrtFive_sqrtTen⟩

end LocalFieldReconstruction.MixedChar
