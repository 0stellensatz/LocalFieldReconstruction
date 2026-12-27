module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.MagnusAutomorphism.Array

/-!
# The product formula for the arrays of automorphisms preserving the explicit ideals

Let `p` be a prime and `k` a finite field with `p ^ N0` elements, `hN : Nat.card k = p ^ N0`. For a
natural number `0 < w`, the extension of scalars to `𝕎 k` of `explicitIdeal hN w ⊔ filtration 2` is
the ideal `linearIdeal hN w` of the series that are, modulo `filtration 2`, combinations of the
generators `D hN b n` with coefficients divisible by `p ^ powIndex w b`
([Abrashkin 2010, Prop. 4.2][Abrashkin2010]): `EqualChar/MagnusAutomorphism/Array.lean` proves one
inclusion, and this file the other. So the extension of scalars `baseChange hN f.toAlgHom` of an
automorphism `f` of Abrashkin's algebra with `PreservesExplicitIdeals hN f` maps `linearIdeal hN w`
into itself. This gives the product formula for the arrays of a composite:
`residueArray hN (f.trans g) a c l` is the sum over `b ≤ c` and `m : ZMod N0` of
`residueArray hN f a b m * residueArray hN g b c (l - m) ^ p ^ m.val`. The paper states the case of
the third index `0` with `(a : ℕ) ≤ c` and `(c : ℕ) < a * p ^ N0`, in which only the terms with
`m = 0` are left, for the continuous automorphisms it calls admissible of the image modulo `p` of
the inertia subgroup in the abelianization of the Galois group of the maximal `p`-extension; the sum
with the Frobenius twists, for the third index `0`, appears in the proof
([Abrashkin 2010, Prop. 2.2][Abrashkin2010]).

## Main statements

* `LocalFieldReconstruction.linearIdeal_le_extendIdeal_explicitIdeal_sup_two`,
  `LocalFieldReconstruction.extendIdeal_explicitIdeal_sup_two_eq_linearIdeal`: `linearIdeal hN w`
  lies in the extension of scalars of `explicitIdeal hN w ⊔ filtration 2`, and is equal to it for
  `0 < w`.
* `LocalFieldReconstruction.mem_explicitIdeal_sup_two_of_extendCoeff_mem`: an element of Abrashkin's
  algebra whose extension of coefficients to `𝕎 k` lies in `linearIdeal hN w` lies in
  `explicitIdeal hN w ⊔ filtration 2`.
* `LocalFieldReconstruction.baseChange_mem_linearIdeal`: the extension of scalars of an automorphism
  preserving the explicit ideals maps `linearIdeal hN w` into itself for `0 < w`.
* `LocalFieldReconstruction.magnusArray_trans_sub_mem_wittKer`,
  `LocalFieldReconstruction.residueArray_trans`: the product formula, as a congruence modulo `p` for
  the arrays in `𝕎 k` and as an equality for their residues in `k`.

## Implementation notes

* The paper states its Prop. 4.2 for the ideals of the ramification filtration, as a consequence of
  class field theory, and uses it in the product formula without mention. Here it is proved for the
  explicit ideals, from their definition. For a series `g` of `linearIdeal hN w` and a bound `c₀`,
  the part of `g` that is linear in the `D hN b n` with `b ≤ c₀` is a finite combination of the
  `C (p ^ t) * D hN b n` with `w ≤ p ^ t * b`, which lie in the extension of scalars of
  `explicitIdeal hN w ⊔ filtration 2`; what is left of `g` lies in the level ideal of level `2` in
  the letters of level at most `c₀`. So each component of `g` lies in the closure of
  `explicitIdeal hN w ⊔ filtration 2`, which is closed, as the sum of two closed ideals of a compact
  ring.
* The inclusion of `linearIdeal hN w` holds for every `w`. The equality needs `0 < w`: the extension
  of scalars of `explicitIdeal hN 0` contains `explicitGen hN 0`, the generator
  `X MagnusLetter.zero`, which does not lie in `linearIdeal hN 0`.
* `(f.trans g) x = g (f x)`, the composite the paper writes $fg$: the array of `f.trans g` is the
  product of the array of `f`, whose rows are indexed by `a`, with the array of `g`, whose columns
  are indexed by `c`, the entries of `g` being twisted by the Frobenius.
* The sum of the product formula runs over `b ≤ c` only, where the paper sums over all `b`. The
  image of `D hN a 0` under the extension of scalars of `f` differs from its part linear in the
  `D hN b m` with `b ≤ c` by an element of `linearIdeal hN ((c : ℕ) + 1)`. The extension of scalars
  of `g` preserves this ideal, and the coefficient of its elements at the letter `DLetter.mk c l` is
  divisible by `p`.
* The two statements with a sum over `ZMod N0` take an instance `[NeZero N0]`, which `neZero_N0 hN`
  provides.
* No continuity of the automorphisms is assumed.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

namespace LocalFieldReconstruction

open TauCeti (WordSeries)
open TauCeti.WordSeries
open scoped TauCeti.WordSeries.WithPiTopology

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕎" => WittVector p

variable {k : Type*} [Field k] [Finite k] [CharP k p] {N0 : ℕ} (hN : Nat.card k = p ^ N0)

/-! ## The linear part of a series -/

section LinearPart

variable [NeZero N0]

/-- The part of the series `g` that is linear in the generators `D hN b n` with `b ≤ c₀`: the sum
over these `b` and over `n` of `C (dCoeff hN (FreeMonoid.of (DLetter.mk b n)) g) * D hN b n`. -/
def linearPart (c₀ : ℕ) (g : WordSeries (MagnusLetter p N0) (𝕎 k)) :
    WordSeries (MagnusLetter p N0) (𝕎 k) :=
  ∑ b ∈ (PrimeToPNat.finite_setOf_le p c₀).toFinset, ∑ n : ZMod N0,
    C (dCoeff hN (FreeMonoid.of (DLetter.mk b n)) g) * D hN b n

/-- If the constant coefficient of `g` and its coefficient at the letter `DLetter.zero` vanish, then
the coefficient of `g - linearPart hN c₀ g` at every word of length less than `2` in the letters of
`dLevel c₀` is `0`. -/
private theorem dCoeff_sub_linearPart {g : WordSeries (MagnusLetter p N0) (𝕎 k)}
    (h1 : dCoeff hN 1 g = 0) (h0 : dCoeff hN (FreeMonoid.of DLetter.zero) g = 0) (c₀ : ℕ)
    {u : FreeMonoid (DLetter p N0)} (hu : u.toList.length < 2)
    (hS : ∀ x ∈ u.toList, x ∈ dLevel c₀) : dCoeff hN u (g - linearPart hN c₀ g) = 0 := by
  classical
  rw [dCoeff_sub, linearPart, dCoeff_finset_sum]
  simp only [dCoeff_finset_sum, dCoeff_C_mul, dCoeff_D]
  cases u with
  | one =>
    rw [h1, zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun n _ ↦ by
      rw [ite_eq_right (FreeMonoid.one_ne_of _), mul_zero]
  | of_mul x u =>
    cases u with
    | one =>
      rw [mul_one] at hS ⊢
      rcases x with ⟨b, n⟩ | ⟨⟨⟩⟩
      · have hb : b ∈ (PrimeToPNat.finite_setOf_le p c₀).toFinset := by simpa using hS
        rw [Finset.sum_eq_single_of_mem b hb fun a _ ha ↦ Finset.sum_eq_zero fun m _ ↦ by
            rw [ite_eq_right fun h ↦ ha
              (Prod.ext_iff.1 (Sum.inl_injective (FreeMonoid.of_injective h))).1.symm, mul_zero],
          Finset.sum_eq_single_of_mem n (Finset.mem_univ _) fun m _ hm ↦ by
            rw [ite_eq_right fun h ↦ hm
              (Prod.ext_iff.1 (Sum.inl_injective (FreeMonoid.of_injective h))).2.symm, mul_zero]]
        exact sub_eq_zero.2 (by rw [ite_eq_left rfl, mul_one])
      · rw [h0, zero_sub, neg_eq_zero]
        exact Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun n _ ↦ by
          rw [ite_eq_right fun h ↦ Sum.inr_ne_inl (FreeMonoid.of_injective h), mul_zero]
    | of_mul y u => simp at hu

/-- If the constant coefficient of `g` and its coefficient at the letter `DLetter.zero` vanish, then
`g - linearPart hN c₀ g` lies in the level ideal of level `2` in the letters of level at most `c₀`
modulo any ideal `I` of `𝕎 k`. -/
private theorem sub_linearPart_mem_levelIdeal {g : WordSeries (MagnusLetter p N0) (𝕎 k)}
    (h1 : dCoeff hN 1 g = 0) (h0 : dCoeff hN (FreeMonoid.of DLetter.zero) g = 0) (c₀ : ℕ)
    (I : Ideal (𝕎 k)) : g - linearPart hN c₀ g ∈ levelIdeal (levelLetters c₀) I 2 := by
  have h : (dEquiv hN).symm (g - linearPart hN c₀ g) ∈ levelIdeal (dLevel c₀) I 2 :=
    fun u hu hS ↦ by
      have h := dCoeff_sub_linearPart hN h1 h0 c₀ hu hS
      rw [dCoeff] at h
      rw [h]
      exact zero_mem _
  rwa [← comap_dEquiv_levelIdeal hN, Ideal.mem_comap, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply] at h

/-- For `g` in `linearIdeal hN w`, the series `linearPart hN c₀ g` lies in the extension of scalars
of `explicitIdeal hN w ⊔ filtration 2`: it is a combination of the `C (p ^ t) * D hN b n` with
`w ≤ p ^ t * b`. -/
private theorem linearPart_mem_extendIdeal {w : ℕ} {g : WordSeries (MagnusLetter p N0) (𝕎 k)}
    (hg : g ∈ linearIdeal hN w) (c₀ : ℕ) :
    linearPart hN c₀ g ∈ extendIdeal hN (explicitIdeal hN (w : ℝ) ⊔ filtration 2) := by
  refine sum_mem fun b _ ↦ sum_mem fun n _ ↦ ?_
  have hc := (mem_linearIdeal.1 hg).2.2 b n
  rw [WittVector.wittKer_eq_span, Ideal.mem_span_singleton'] at hc
  obtain ⟨x, hx⟩ := hc
  rw [← hx, map_mul, mul_assoc]
  have hw : (w : ℝ) ≤ (p : ℝ) ^ powIndex (w : ℚ) b * ((b : ℕ) : ℝ) := by
    exact_mod_cast powIndex_le_iff.1 (le_refl (powIndex (w : ℚ) b))
  exact Ideal.mul_mem_left _ _ (C_p_pow_mul_D_mem hN hw n)

end LinearPart

/-! ## The extension of scalars of the explicit ideals modulo `filtration 2` -/

/-- Modulo `filtration m`, the level ideal `magnusLevelIdeal c₀ M m` lies in
`magnusLevelIdeal c₀ M n`: a series is the sum of its part of degree less than `m` and of a series
of `filtration m`. -/
private theorem magnusLevelIdeal_le_sup (c₀ M m n : ℕ) :
    (magnusLevelIdeal c₀ M m : Ideal (magnusAlgebra p N0)) ≤
      magnusLevelIdeal c₀ M n ⊔ filtration m := by
  intro f hf
  let g : magnusAlgebra p N0 := WordSeries.mk fun w ↦ if w.toList.length < m then coeff w f else 0
  refine Submodule.mem_sup.2 ⟨g, mem_magnusLevelIdeal.2 fun w _ hS ↦ ?_, f - g,
    (mem_filtration _ _).2 fun w hw ↦ ?_, add_sub_cancel g f⟩
  · rw [coeff_mk]
    split_ifs with h
    · exact mem_magnusLevelIdeal.1 hf w h hS
    · exact zero_mem _
  · rw [coeff_sub, coeff_mk, ite_eq_left hw, sub_self]

/-- `linearIdeal hN w` lies in the extension of scalars of `explicitIdeal hN w ⊔ filtration 2`, for
every natural number `w`: modulo `filtration 2`, the ideal of index `w` contains the combinations of
the `C (p ^ s) * D hN a n` with `w ≤ p ^ s * a` ([Abrashkin 2010, Prop. 4.2][Abrashkin2010]). -/
theorem linearIdeal_le_extendIdeal_explicitIdeal_sup_two (w : ℕ) :
    linearIdeal hN w ≤ extendIdeal hN (explicitIdeal hN (w : ℝ) ⊔ filtration 2) := by
  have := neZero_N0 hN
  intro g hg r
  have hcl : IsClosed ((explicitIdeal hN (w : ℝ) ⊔ filtration 2 : Ideal (magnusAlgebra p N0)) :
      Set (magnusAlgebra p N0)) := by
    rw [Submodule.coe_sup]
    exact ((isClosed_explicitIdeal hN _).isCompact.add
      (WithPiTopology.isClosed_filtration 2).isCompact).isClosed
  rw [← SetLike.mem_coe, ← hcl.closure_eq, closure_eq_iInter_sup_magnusLevelIdeal]
  simp only [Set.mem_iInter, SetLike.mem_coe]
  intro c₀ M n
  obtain ⟨h1, h0, -⟩ := mem_linearIdeal.1 hg
  have hg' : g ∈ extendIdeal hN
      ((explicitIdeal hN (w : ℝ) ⊔ filtration 2) ⊔ magnusLevelIdeal c₀ M 2) := by
    rw [extendIdeal_sup, magnusLevelIdeal_eq, extendIdeal_levelIdeal,
      ← add_sub_cancel (linearPart hN c₀ g) g]
    exact add_mem (Ideal.mem_sup_left (linearPart_mem_extendIdeal hN hg c₀))
      (Ideal.mem_sup_right (sub_linearPart_mem_levelIdeal hN h1 h0 c₀ _))
  exact sup_le le_sup_left ((magnusLevelIdeal_le_sup c₀ M 2 n).trans
    (sup_le le_sup_right (le_sup_right.trans le_sup_left))) (hg' r)

/-- For a natural number `0 < w`, the extension of scalars of `explicitIdeal hN w ⊔ filtration 2` is
`linearIdeal hN w`: modulo `filtration 2`, the elements of the ideal of index `w` are the
combinations of the `C (p ^ s) * D hN a n` with `w ≤ p ^ s * a`
([Abrashkin 2010, Prop. 4.2][Abrashkin2010]). -/
theorem extendIdeal_explicitIdeal_sup_two_eq_linearIdeal {w : ℕ} (hw : 0 < w) :
    extendIdeal hN (explicitIdeal hN (w : ℝ) ⊔ filtration 2) = linearIdeal hN w :=
  le_antisymm (extendIdeal_explicitIdeal_sup_two_le_linearIdeal hN hw)
    (linearIdeal_le_extendIdeal_explicitIdeal_sup_two hN w)

/-- An element `h` of Abrashkin's algebra whose extension of coefficients to `𝕎 k` lies in
`linearIdeal hN w` lies in `explicitIdeal hN w ⊔ filtration 2`. -/
theorem mem_explicitIdeal_sup_two_of_extendCoeff_mem {w : ℕ} {h : magnusAlgebra p N0}
    (hh : extendCoeff _ (𝕎 k) h ∈ linearIdeal hN w) :
    h ∈ explicitIdeal hN (w : ℝ) ⊔ filtration 2 := by
  rw [← comap_extendCoeff_extendIdeal hN (explicitIdeal hN (w : ℝ) ⊔ filtration 2), Ideal.mem_comap]
  exact linearIdeal_le_extendIdeal_explicitIdeal_sup_two hN w hh

/-! ## The product formula -/

variable {hN} {f g : magnusAlgebra p N0 ≃ₐ[ℤ_[p]] magnusAlgebra p N0}

/-- If `f` preserves the explicit ideals, its extension of scalars to `𝕎 k` maps `linearIdeal hN w`
into itself for `0 < w`. -/
theorem baseChange_mem_linearIdeal (hf : PreservesExplicitIdeals hN f) {w : ℕ} (hw : 0 < w)
    {x : WordSeries (MagnusLetter p N0) (𝕎 k)} (hx : x ∈ linearIdeal hN w) :
    baseChange hN f.toAlgHom x ∈ linearIdeal hN w := by
  rw [← extendIdeal_explicitIdeal_sup_two_eq_linearIdeal hN hw] at hx ⊢
  exact hf.baseChange_mem_extendIdeal_explicitIdeal_sup (Nat.cast_pos.2 hw) (by norm_num) hx

/-- If `f` and `g` preserve the explicit ideals and `N0` is not `0`, then
`magnusArray hN (f.trans g) a c l` is congruent modulo `p` to the sum over `b ≤ c` and `m` of the
products of `magnusArray hN f a b m` with the Frobenius twist `m.val` times of
`magnusArray hN g b c (l - m)`: their difference lies in `WittVector.wittKer p k 1`. The paper
writes the reduction modulo `p` of this sum for the third index `0` only, in the proof of its
product formula, which is the case `(a : ℕ) ≤ c` and `(c : ℕ) < a * p ^ N0` of the third index `0`
for continuous admissible automorphisms ([Abrashkin 2010, Prop. 2.2][Abrashkin2010]). -/
theorem magnusArray_trans_sub_mem_wittKer [NeZero N0] (hf : PreservesExplicitIdeals hN f)
    (hg : PreservesExplicitIdeals hN g) (a c : PrimeToPNat p) (l : ZMod N0) :
    magnusArray hN (f.trans g) a c l -
        ∑ b ∈ (PrimeToPNat.finite_setOf_le p (c : ℕ)).toFinset, ∑ m : ZMod N0,
          magnusArray hN f a b m * WittVector.frobenius^[m.val] (magnusArray hN g b c (l - m)) ∈
      WittVector.wittKer p k 1 := by
  have h1 := dCoeff_one_baseChange_D hf a 0
  have h0 := dCoeff_zero_baseChange_D hf a 0
  have hR : baseChange hN f.toAlgHom (D hN a 0) -
      linearPart hN c (baseChange hN f.toAlgHom (D hN a 0)) ∈ linearIdeal hN ((c : ℕ) + 1) := by
    refine mem_linearIdeal.2 ⟨dCoeff_sub_linearPart hN h1 h0 c (by simp) (by simp),
      dCoeff_sub_linearPart hN h1 h0 c (by simp) (by simp), fun b n ↦ ?_⟩
    by_cases hb : (b : ℕ) ≤ c
    · rw [dCoeff_sub_linearPart hN h1 h0 c (by simp) (by simpa using hb)]
      exact zero_mem _
    · rw [powIndex_eq_zero_iff.2 (by exact_mod_cast not_le.1 hb), WittVector.wittKer_zero]
      exact Submodule.mem_top
  have h := (mem_linearIdeal.1 (baseChange_mem_linearIdeal hg (Nat.succ_pos _) hR)).2.2 c l
  have hc : 1 ≤ powIndex (((c : ℕ) + 1 : ℕ) : ℚ) c := Nat.one_le_iff_ne_zero.2 fun hc ↦
    absurd (Nat.cast_le.1 (powIndex_eq_zero_iff.1 hc)) (Nat.not_succ_le_self _)
  have hA : dCoeff hN (FreeMonoid.of (DLetter.mk c l))
      (baseChange hN g.toAlgHom (baseChange hN f.toAlgHom (D hN a 0))) =
      magnusArray hN (f.trans g) a c l := by
    rw [magnusArray, show (f.trans g).toAlgHom = g.toAlgHom.comp f.toAlgHom from rfl,
      baseChange_comp, RingHom.comp_apply]
  have hB : dCoeff hN (FreeMonoid.of (DLetter.mk c l)) (baseChange hN g.toAlgHom
      (linearPart hN c (baseChange hN f.toAlgHom (D hN a 0)))) =
      ∑ b ∈ (PrimeToPNat.finite_setOf_le p (c : ℕ)).toFinset, ∑ m : ZMod N0,
        magnusArray hN f a b m *
          WittVector.frobenius^[m.val] (magnusArray hN g b c (l - m)) := by
    rw [linearPart, map_sum, dCoeff_finset_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_sum, dCoeff_finset_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_mul, baseChange_C, dCoeff_C_mul, dCoeff_baseChange_D hN g b c m l, magnusArray,
      magnusArray]
  rw [map_sub, dCoeff_sub, hA, hB] at h
  exact WittVector.wittKer_antitone p k hc h

/-- The product formula: if `f` and `g` preserve the explicit ideals and `N0` is not `0`, then
`residueArray hN (f.trans g) a c l` is the sum over `b ≤ c` and `m` of
`residueArray hN f a b m * residueArray hN g b c (l - m) ^ p ^ m.val`. The paper derives from this
formula its product formula for the coefficients with third index `0`
([Abrashkin 2010, Prop. 2.2][Abrashkin2010]). -/
theorem residueArray_trans [NeZero N0] (hf : PreservesExplicitIdeals hN f)
    (hg : PreservesExplicitIdeals hN g) (a c : PrimeToPNat p) (l : ZMod N0) :
    residueArray hN (f.trans g) a c l =
      ∑ b ∈ (PrimeToPNat.finite_setOf_le p (c : ℕ)).toFinset, ∑ m : ZMod N0,
        residueArray hN f a b m * residueArray hN g b c (l - m) ^ p ^ m.val := by
  have h := WittVector.mem_wittKer_one_iff.1 (magnusArray_trans_sub_mem_wittKer hf hg a c l)
  rw [← WittVector.constantCoeff_apply, map_sub, sub_eq_zero] at h
  simp only [map_sum, map_mul, WittVector.constantCoeff_apply,
    WittVector.iterate_frobenius_coeff] at h
  exact h

end LocalFieldReconstruction
