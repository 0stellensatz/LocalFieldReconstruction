module

public import LocalFieldReconstruction.LocalField.CohenStructure

/-!
# Residue fields of local fields of characteristic 2 with a cube root of unity

Artin–Schreier rigidity (`LocalFieldReconstruction.eq_refl_of_forall_exists_pow_sub_vle`) asks for
`p ≠ 2` or a residue field with more than two elements. In characteristic `2`, a local field
containing a root `r` of `X ^ 2 + X + 1` has such a residue field: `r` is a unit, since `r ^ 3 = 1`,
and its residue is a third element besides `0` and `1`, as `0 ^ 2 + 0 + 1` and `1 ^ 2 + 1 + 1` are
both `1` in characteristic `2`. A field isomorphism carries such a root to such a root, so this is
how the residue condition passes along the isomorphisms of the reduction from absolute Galois
groups to their maximal pro-`2` quotients.

## Main statements

* `LocalFieldReconstruction.two_lt_natCard_residueField_of_sq_add_add_one`: a local field of
  characteristic `2` containing a root of `X ^ 2 + X + 1` has a residue field with more than two
  elements.
-/

@[expose] public section

open ValuativeRel IsLocalRing

namespace LocalFieldReconstruction

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
/-- A root of `X ^ 2 + X + 1` in a field with a valuative relation is integral. -/
theorem valuation_le_one_of_sq_add_add_one {r : L} (hr : r ^ 2 + r + 1 = 0) :
    valuation L r ≤ 1 := by
  have h3 : r ^ 3 = 1 := by linear_combination (r - 1) * hr
  have hv : valuation L r ^ 3 = 1 := by rw [← map_pow, h3, map_one]
  by_contra h
  push Not at h
  exact (one_lt_pow₀ h three_ne_zero).ne' hv

/-- A local field of characteristic `2` containing a root of `X ^ 2 + X + 1` has a residue field
with more than two elements. -/
theorem two_lt_natCard_residueField_of_sq_add_add_one [CharP L 2] {r : L}
    (hr : r ^ 2 + r + 1 = 0) : 2 < Nat.card 𝓀[L] := by
  classical
  let r' : 𝒪[L] := ⟨r, valuation_le_one_of_sq_add_add_one hr⟩
  have hr' : r' ^ 2 + r' + 1 = 0 := Subtype.ext hr
  set s := residue 𝒪[L] r'
  have hs : s ^ 2 + s + 1 = 0 := by
    simpa [s, map_add, map_pow, map_one] using congrArg (residue 𝒪[L]) hr'
  have h2 : (2 : 𝓀[L]) = 0 := CharP.cast_eq_zero 𝓀[L] 2
  have hs0 : s ≠ 0 := by
    rintro h
    rw [h] at hs
    simp at hs
  have hs1 : s ≠ 1 := by
    rintro h
    rw [h] at hs
    have : (1 : 𝓀[L]) = 0 := by linear_combination hs - h2
    exact one_ne_zero this
  have h01 : (0 : 𝓀[L]) ≠ 1 := zero_ne_one
  let _ := Fintype.ofFinite 𝓀[L]
  rw [Nat.card_eq_fintype_card]
  have hcard : ({0, 1, s} : Finset 𝓀[L]).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hs1.symm]
    simp [h01, hs0.symm]
  have := Finset.card_le_univ ({0, 1, s} : Finset 𝓀[L])
  omega

end LocalFieldReconstruction
