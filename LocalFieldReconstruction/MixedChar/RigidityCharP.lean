module

public import Mathlib
public import LocalFieldReconstruction.AbsoluteGaloisGroup.Subextension
public import LocalFieldReconstruction.AbsoluteGaloisGroup.ArtinSchreierExtension
public import LocalFieldReconstruction.EqualChar.ProP.MuGluing

/-!
# Rigidity on the maximal `p`-extension in characteristic `p`

Let `E` be a nonarchimedean local field of characteristic `p`, and `ν` a ring automorphism of
`AlgebraicClosure E` that preserves `LocalFieldReconstruction.maximalPExtension E p` and commutes
on it with every element of `Field.absoluteGaloisGroup E`. Then `ν` is the identity on
`maximalPExtension E p`
(`LocalFieldReconstruction.MixedChar.eq_of_forall_commute_maximalPExtension_of_charP`).

Every element of `maximalPExtension E p` lies in a finite Galois extension `T` of `E` inside it
whose residue field has more than two elements
(`LocalFieldReconstruction.exists_mem_finiteGalois_rigid`). The automorphism `ν` maps `T` onto
itself, `T` being the part of the separable closure fixed by `T.fixingSubgroup`, with which `ν`
commutes. For `t` in `T` and a root `z` of `z ^ p - z = t` in `maximalPExtension E p`, every
element of `T.fixingSubgroup` moves `z` by an element of the prime field, which `ν` fixes; so
`ν z - z` is fixed by `T.fixingSubgroup`, lies in `T`, and `ν t - t` is the image of `ν z - z`
under `y ↦ y ^ p - y`. Artin–Schreier rigidity
(`LocalFieldReconstruction.eq_refl_of_forall_exists_pow_sub_vle`) then makes `ν` the identity on
`T`.

## Main definitions

* `LocalFieldReconstruction.MixedChar.restrictRingEquiv`: the restriction of `ν` to a finite
  Galois extension of `E` inside `maximalPExtension E p`.

## Main statements

* `LocalFieldReconstruction.MixedChar.eq_of_forall_commute_maximalPExtension_of_charP`: the
  rigidity statement above.
-/

@[expose] public section

namespace LocalFieldReconstruction.MixedChar

open ValuativeRel

section Restriction

variable {E : Type*} [Field E] {p : ℕ} {ν : AlgebraicClosure E ≃+* AlgebraicClosure E}

/-- If `ν` preserves `maximalPExtension E p` and commutes on it with `Field.absoluteGaloisGroup E`,
so does `ν.symm`. -/
theorem symm_commute_maximalPExtension
    (hν : ∀ x, x ∈ maximalPExtension E p ↔ ν x ∈ maximalPExtension E p)
    (hcomm : ∀ σ : Field.absoluteGaloisGroup E, ∀ x ∈ maximalPExtension E p,
      ν (galoisAut σ x) = galoisAut σ (ν x)) :
    (∀ x, x ∈ maximalPExtension E p ↔ ν.symm x ∈ maximalPExtension E p) ∧
      ∀ σ : Field.absoluteGaloisGroup E, ∀ x ∈ maximalPExtension E p,
        ν.symm (galoisAut σ x) = galoisAut σ (ν.symm x) := by
  have hν' : ∀ x, x ∈ maximalPExtension E p ↔ ν.symm x ∈ maximalPExtension E p := fun x ↦ by
    rw [hν (ν.symm x), RingEquiv.apply_symm_apply]
  refine ⟨hν', fun σ x hx ↦ ?_⟩
  rw [RingEquiv.symm_apply_eq, hcomm σ _ ((hν' x).1 hx), RingEquiv.apply_symm_apply]

/-- An automorphism `ν` preserving `maximalPExtension E p` and commuting on it with
`Field.absoluteGaloisGroup E` maps an intermediate field `T` inside `maximalPExtension E p` into
itself. -/
theorem apply_mem_of_commute_maximalPExtension
    (hν : ∀ x, x ∈ maximalPExtension E p ↔ ν x ∈ maximalPExtension E p)
    (hcomm : ∀ σ : Field.absoluteGaloisGroup E, ∀ x ∈ maximalPExtension E p,
      ν (galoisAut σ x) = galoisAut σ (ν x))
    {T : IntermediateField E (AlgebraicClosure E)} (hT : T ≤ maximalPExtension E p)
    {t : AlgebraicClosure E} (ht : t ∈ T) : ν t ∈ T := by
  refine mem_of_forall_fixingSubgroup_apply_eq
    (hT.trans (maximalPExtension_le_separableClosure E p))
    (maximalPExtension_le_separableClosure E p ((hν t).1 (hT ht))) fun τ hτ ↦ ?_
  change galoisAut τ (ν t) = ν t
  rw [← hcomm τ t (hT ht)]
  exact congrArg ν ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ t ht)

/-- The restriction of `ν` to an intermediate field `T` inside `maximalPExtension E p`, for `ν`
preserving `maximalPExtension E p` and commuting on it with `Field.absoluteGaloisGroup E`. -/
noncomputable def restrictRingEquiv
    (hν : ∀ x, x ∈ maximalPExtension E p ↔ ν x ∈ maximalPExtension E p)
    (hcomm : ∀ σ : Field.absoluteGaloisGroup E, ∀ x ∈ maximalPExtension E p,
      ν (galoisAut σ x) = galoisAut σ (ν x))
    (T : IntermediateField E (AlgebraicClosure E)) (hT : T ≤ maximalPExtension E p) : T ≃+* T where
  toFun t := ⟨ν t, apply_mem_of_commute_maximalPExtension hν hcomm hT t.property⟩
  invFun t := ⟨ν.symm t, apply_mem_of_commute_maximalPExtension
    (symm_commute_maximalPExtension hν hcomm).1 (symm_commute_maximalPExtension hν hcomm).2 hT
      t.property⟩
  left_inv t := Subtype.ext (ν.symm_apply_apply t)
  right_inv t := Subtype.ext (ν.apply_symm_apply t)
  map_mul' s t := Subtype.ext (map_mul ν (s : AlgebraicClosure E) t)
  map_add' s t := Subtype.ext (map_add ν (s : AlgebraicClosure E) t)

@[simp]
theorem coe_restrictRingEquiv_apply
    (hν : ∀ x, x ∈ maximalPExtension E p ↔ ν x ∈ maximalPExtension E p)
    (hcomm : ∀ σ : Field.absoluteGaloisGroup E, ∀ x ∈ maximalPExtension E p,
      ν (galoisAut σ x) = galoisAut σ (ν x))
    (T : IntermediateField E (AlgebraicClosure E)) (hT : T ≤ maximalPExtension E p) (t : T) :
    (restrictRingEquiv hν hcomm T hT t : AlgebraicClosure E) = ν t :=
  rfl

/-- In characteristic `p`, for `ν` preserving `maximalPExtension E p` and commuting on it with
`Field.absoluteGaloisGroup E`, and `T` an intermediate field inside `maximalPExtension E p`, the
displacement `ν t - t` of an element of `T` is `w ^ p - w` for some `w` in `T`. -/
theorem exists_apply_sub_eq_pow_sub [Fact p.Prime] [CharP E p]
    (hν : ∀ x, x ∈ maximalPExtension E p ↔ ν x ∈ maximalPExtension E p)
    (hcomm : ∀ σ : Field.absoluteGaloisGroup E, ∀ x ∈ maximalPExtension E p,
      ν (galoisAut σ x) = galoisAut σ (ν x))
    {T : IntermediateField E (AlgebraicClosure E)} (hT : T ≤ maximalPExtension E p)
    {t : AlgebraicClosure E} (ht : t ∈ T) : ∃ w ∈ T, ν t - t = w ^ p - w := by
  have hS := maximalPExtension_le_separableClosure E p
  obtain ⟨z, hz, hzt⟩ := exists_pow_sub_self_eq_of_mem_maximalPExtension (hT ht)
  refine ⟨ν z - z, mem_of_forall_fixingSubgroup_apply_eq (hT.trans hS)
    (hS (sub_mem ((hν z).1 hz) hz)) fun τ hτ ↦ ?_, ?_⟩
  · -- `τ` moves `z` by an element of the prime field, which `ν` fixes
    have hτt : galoisAut τ t = t := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ t ht
    have hpow : (galoisAut τ z - z) ^ p = galoisAut τ z - z := by
      have h := congrArg (galoisAut τ) hzt
      rw [map_sub, map_pow, hτt, ← hzt] at h
      rw [sub_pow_char]
      linear_combination h
    obtain ⟨n, hn⟩ := exists_natCast_eq_of_pow_eq_self p hpow
    change galoisAut τ (ν z - z) = ν z - z
    rw [map_sub, ← hcomm τ z hz, eq_add_of_sub_eq' hn, map_add, map_natCast]
    ring
  · rw [← hzt, map_sub, map_pow, sub_pow_char]
    ring

end Restriction

/-- **Rigidity on the maximal `p`-extension in characteristic `p`.** A ring automorphism `ν` of the
algebraic closure of a local field `E` of characteristic `p` that preserves the maximal
`p`-extension of `E` and commutes on it with every element of `Field.absoluteGaloisGroup E` is the
identity on the maximal `p`-extension. -/
theorem eq_of_forall_commute_maximalPExtension_of_charP (E : Type*) [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] (p : ℕ) [Fact p.Prime] [CharP E p]
    (ν : AlgebraicClosure E ≃+* AlgebraicClosure E)
    (hν : ∀ x, x ∈ maximalPExtension E p ↔ ν x ∈ maximalPExtension E p)
    (hcomm : ∀ σ : Field.absoluteGaloisGroup E, ∀ x ∈ maximalPExtension E p,
      ν (galoisAut σ x) = galoisAut σ (ν x)) :
    ∀ x ∈ maximalPExtension E p, ν x = x := by
  intro x hx
  -- step 1: a finite Galois extension `T` of `E` inside the maximal `p`-extension, containing `x`
  obtain ⟨T, _, _, hT, hxT, hcard⟩ := exists_mem_finiteGalois_rigid p hx
  let := TauCeti.finiteIntermediateFieldValuativeRel E (AlgebraicClosure E) T
  let := TauCeti.finiteIntermediateFieldTopology E (AlgebraicClosure E) T
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E (AlgebraicClosure E) T
  -- step 2: `ν` restricts to an automorphism of `T` moving each element by some `w ^ p - w`, which
  -- is the identity by Artin–Schreier rigidity
  have h := eq_refl_of_forall_exists_pow_sub_vle p (Or.inr hcard)
    (restrictRingEquiv hν hcomm T hT) one_ne_zero fun t ↦ by
      obtain ⟨w, hwT, hw⟩ := exists_apply_sub_eq_pow_sub hν hcomm hT t.property
      refine ⟨⟨w, hwT⟩, ?_⟩
      have h0 : restrictRingEquiv hν hcomm T hT t - t - ((⟨w, hwT⟩ : T) ^ p - ⟨w, hwT⟩) = 0 :=
        Subtype.ext (by simp [hw])
      rw [h0]
      exact zero_vle 1
  exact congrArg Subtype.val (RingEquiv.ext_iff.1 h ⟨x, hxT⟩)

end LocalFieldReconstruction.MixedChar
