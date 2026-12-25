module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.Analytic.Normalization
public import LocalFieldReconstruction.EqualChar.MagnusAutomorphism.ArrayProduct
public import LocalFieldReconstruction.EqualChar.MagnusAutomorphism.NormalizationStep

/-!
# The residue matrix of an automorphism of Abrashkin's algebra is analytic near the diagonal

Let `p` be a prime, `k` a finite field with `p ^ N0` elements, `hN : Nat.card k = p ^ N0`, with
`3 ≤ N0`, and `f` a `ℤ_[p]`-algebra automorphism of Abrashkin's algebra that preserves the explicit
ideals, `hf : PreservesExplicitIdeals hN f`, with `residueMatrix hN f 1 1 ≠ 0`. This file shows that
there is a formal coordinate `ψ` over `k` with
`residueMatrix hN f a b = analyticCoeff ψ.toPowerSeries a b` for all natural numbers `a ≤ b` with
`b < p ^ (N0 - 3)`. The paper states that f η*, for some automorphism η of the field over `k`, has
the identity as its residue matrix in this range, at the entries prime to `p`
([Abrashkin 2010, Prop. 5.9][Abrashkin2010]), and its last section uses this to show that the
systems of automorphisms built there are locally analytic ([Abrashkin 2010, §6][Abrashkin2010]). The
form here follows from the paper's statement with the product formula.

The automorphisms η* enter only through a map `realize` from formal coordinates to automorphisms of
Abrashkin's algebra with two properties, `IsCoordinateRealization hN realize`: each `realize ψ`
preserves the explicit ideals, and its residue matrix is the matrix of analytic coefficients of `ψ`
at the entries `c ≤ b` with `b < p ^ (N0 - 2)`.

## Main definitions

* `LocalFieldReconstruction.IsCoordinateRealization`: the two properties of the automorphisms η*
  that the normalization uses.
* `LocalFieldReconstruction.IsNearDiagonalNormalization`: an automorphism `g` that preserves the
  explicit ideals, whose residue matrix is that of `f` acted on by a formal coordinate `ψ` in the
  range, with first diagonal entry `1`, and which vanishes strictly between the diagonal and its
  `r`-th diagonal.

## Main statements

* `LocalFieldReconstruction.residueMatrix_trans_of_lt`: the product formula for residue matrices,
  for the columns below `p ^ (N0 - 2)`.
* `LocalFieldReconstruction.residueMatrix_trans_eq_mulAnalyticCoeff`: its form when the second
  matrix is the matrix of analytic coefficients of a formal coordinate.
* `LocalFieldReconstruction.exists_isNearDiagonalNormalization_one`,
  `LocalFieldReconstruction.exists_isNearDiagonalNormalization_succ`,
  `LocalFieldReconstruction.exists_isNearDiagonalNormalization`: the induction on the distance to
  the diagonal, up to `p ^ (N0 - 3) - 1`.
* `LocalFieldReconstruction.exists_formalCoordinate_residueMatrix_eq`: the residue matrix of `f` is
  the matrix of analytic coefficients of a formal coordinate, at the entries `a ≤ b` with
  `b < p ^ (N0 - 3)`.
* `LocalFieldReconstruction.exists_formalCoordinate_residueMatrix_trans_eq`: the paper's statement,
  that the residue matrix of `f.trans (realize ψ)` is the identity at these entries for some `ψ`.

## Implementation notes

* The automorphism `f.trans g` applies `f` first. Its residue matrix is the product of those of `f`
  and of `g`, in that order, as for the paper's product f g. So the residue matrix of
  `f.trans (realize ψ)` is `mulAnalyticCoeff (residueMatrix hN f) ψ.toPowerSeries` in the range, and
  composing further with the automorphism of a second coordinate multiplies the coordinates, in the
  order of composition.
* The paper proves its product formula for the automorphisms it calls admissible
  ([Abrashkin 2010, Prop. 2.2][Abrashkin2010]). For the columns below `p ^ (N0 - 2)` the vanishing
  that admissibility asks is the vanishing below the twisted diagonals
  ([Abrashkin 2010, Prop. 5.6][Abrashkin2010]), which needs `residueMatrix hN f 1 1 ≠ 0`; this is
  why the product formula here is stated in that range, with that hypothesis on both factors.
* The two properties of `realize` are hypotheses. That the automorphism η* induced by an
  automorphism η of the field preserves the explicit ideals follows from the paper's Theorem B,
  which identifies the ramification ideals with the explicit ideals modulo J³
  ([Abrashkin 2010, §4.2][Abrashkin2010]), and its residue matrix is computed from η
  ([Abrashkin 2010, Prop. 2.1][Abrashkin2010]); both are supplied where the field is at hand.
  Nothing else is asked of `realize`: it need not be a homomorphism.
* The paper takes the largest `r` for which the residue matrix of `f` vanishes strictly between the
  diagonal and the `r`-th diagonal, and composes `f` with η* so as to increase it. Here this is an
  induction on `r`, from `1` to `p ^ (N0 - 3) - 1`, whose invariant is
  `IsNearDiagonalNormalization hN f r g ψ`: it records the residue matrix of `g` in terms of that of
  `f` and of `ψ`, instead of an equation between automorphisms. The paper starts with η(t) equal to
  the first diagonal entry of `f` times t; here the coordinate is the homothety by the inverse of
  that entry, which is the same up to the convention for η*.
* For `p ≠ 2` the paper normalizes the `r`-th diagonal by its Prop. 2.5, and argues that if the
  normalization does not increase `r` then the normalized entries vanish; for `p = 2` it uses its
  Prop. 2.6 ([Abrashkin 2010, Props. 2.5, 2.6][Abrashkin2010]). Here, for `p ≠ 2`, and for `p = 2`
  with `r` divisible by `4`, one elementary coordinate removes the one entry that is needed
  (`LocalFieldReconstruction.exists_mulAnalyticCoeff_elementaryCoord_eq_zero`), and the vanishing of
  the whole `r`-th diagonal follows from
  `LocalFieldReconstruction.NearDiagonalVanishes.succ_of_ne_two` and
  `LocalFieldReconstruction.NearDiagonalVanishes.succ_of_two`. For `p = 2` and `r` congruent to `2`
  modulo `4` the normalization is
  `LocalFieldReconstruction.exists_formalCoordinate_normalize_rows_one_three`. For `p = 2` and `r`
  odd nothing is to be removed.
* The paper treats separately the case `r = p ^ (N0 - 3) - 2` for `p ≠ 2`. This is not needed: the
  induction step holds for every `r` with `r + 2 ≤ p ^ (N0 - 3)`.
* For `N0 = 3` the range `b < p ^ (N0 - 3)` holds only for `b = 0`, where both sides vanish.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

open PowerSeries

namespace LocalFieldReconstruction

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Finite k] [CharP k p] {N0 : ℕ}
  {hN : Nat.card k = p ^ N0}

/-! ## The product formula in the range of the vanishing below the twisted diagonals -/

section Product

variable {f g : magnusAlgebra p N0 ≃ₐ[ℤ_[p]] magnusAlgebra p N0}

/-- Let `f` and `g` preserve the explicit ideals (`hf`, `hg`), with `3 ≤ N0` (`h3`),
`residueMatrix hN f 1 1 ≠ 0` (`hf1`) and `residueMatrix hN g 1 1 ≠ 0` (`hg1`). Then for natural
numbers `a ≤ c` (`hac`) with `c < p ^ (N0 - 2)` (`hc`), `residueMatrix hN (f.trans g) a c` is the
sum of `residueMatrix hN f a b * residueMatrix hN g b c` over the `b` from `a` to `c`. The terms of
`LocalFieldReconstruction.residueArray_trans` with a nonzero twist vanish, by the vanishing below
the twisted diagonals for `f` and for `g`
(`LocalFieldReconstruction.residueArray_eq_zero_of_lt_mul_pow`). The paper states this for its
admissible automorphisms, for `a` and `c` prime to `p` with `a ≤ c` and `c < a * p ^ N0`
([Abrashkin 2010, Prop. 2.2][Abrashkin2010]). -/
theorem residueMatrix_trans_of_lt (hf : PreservesExplicitIdeals hN f)
    (hg : PreservesExplicitIdeals hN g) (h3 : 3 ≤ N0) (hf1 : residueMatrix hN f 1 1 ≠ 0)
    (hg1 : residueMatrix hN g 1 1 ≠ 0) {a c : ℕ} (hac : a ≤ c) (hc : c < p ^ (N0 - 2)) :
    residueMatrix hN (f.trans g) a c =
      ∑ b ∈ Finset.Icc a c, residueMatrix hN f a b * residueMatrix hN g b c := by
  have hpr := (Fact.out : p.Prime)
  have := neZero_N0 hN
  by_cases ha : 0 < a ∧ ¬p ∣ a
  swap
  · have h0 : ∀ b, residueMatrix hN f a b = 0 := fun b ↦ by
      rw [residueMatrix, dite_eq_right fun h ↦ ha h.1]
    rw [residueMatrix, dite_eq_right fun h ↦ ha h.1]
    simp only [h0, zero_mul, Finset.sum_const_zero]
  by_cases hc' : 0 < c ∧ ¬p ∣ c
  swap
  · have h0 : ∀ b, residueMatrix hN g b c = 0 := fun b ↦ by
      rw [residueMatrix, dite_eq_right fun h ↦ hc' h.2]
    rw [residueMatrix, dite_eq_right fun h ↦ hc' h.2]
    simp only [h0, mul_zero, Finset.sum_const_zero]
  obtain ⟨A, rfl⟩ : ∃ A : PrimeToPNat p, (A : ℕ) = a := ⟨⟨a, ha⟩, rfl⟩
  obtain ⟨C, rfl⟩ : ∃ C : PrimeToPNat p, (C : ℕ) = c := ⟨⟨c, hc'⟩, rfl⟩
  -- only the terms with twist `0` are left
  have hterm : ∀ b : PrimeToPNat p, (b : ℕ) ≤ C → ∑ m : ZMod N0,
      residueArray hN f A b m * residueArray hN g b C (0 - m) ^ p ^ m.val =
        residueArray hN f A b 0 * residueArray hN g b C 0 := by
    intro b hbC
    refine (Finset.sum_eq_single (0 : ZMod N0) (fun m _ hm ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
    · obtain ⟨m', hm'N, hm'0, hmv⟩ : ∃ m' : ℕ, m' < N0 ∧ m' ≠ 0 ∧ (m' : ZMod N0) = -m :=
        ⟨(-m).val, ZMod.val_lt _, fun h ↦ hm (neg_eq_zero.1 ((ZMod.val_eq_zero _).1 h)),
          ZMod.natCast_zmod_val _⟩
      have hmm : m = -(m' : ZMod N0) := by rw [hmv, neg_neg]
      have hmm' : 0 - m = -((N0 - m' : ℕ) : ZMod N0) := by
        rw [Nat.cast_sub hm'N.le, ZMod.natCast_self, hmv]
        ring
      by_cases hfb : (b : ℕ) < A * p ^ m'
      · rw [hmm, residueArray_eq_zero_of_lt_mul_pow hf h3 hf1 (hbC.trans_lt hc) hm'N hfb,
          zero_mul]
      by_cases hgc : (C : ℕ) < b * p ^ (N0 - m')
      · rw [hmm', residueArray_eq_zero_of_lt_mul_pow hg h3 hg1 hc (by omega) hgc,
          zero_pow (pow_ne_zero _ hpr.ne_zero), mul_zero]
      -- otherwise `p ^ N0 ≤ C`, which is out of range
      rw [not_lt] at hfb hgc
      have h1 : p ^ N0 ≤ (A : ℕ) * p ^ m' * p ^ (N0 - m') := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hm'N.le]
        exact Nat.le_mul_of_pos_left _ A.coe_pos
      have h2 := Nat.mul_le_mul_right (p ^ (N0 - m')) hfb
      have h4 : p ^ (N0 - 2) ≤ p ^ N0 := Nat.pow_le_pow_right hpr.pos (Nat.sub_le _ _)
      exact absurd hc (not_lt.2 (h4.trans (h1.trans (h2.trans hgc))))
    · rw [sub_zero, ZMod.val_zero, pow_zero, pow_one]
  rw [residueMatrix_coe, residueArray_trans hf hg,
    Finset.sum_congr rfl fun b hb ↦ hterm b ((Set.Finite.mem_toFinset _).1 hb)]
  refine Finset.sum_bij_ne_zero (fun b _ _ ↦ (b : ℕ)) (fun b hb hne ↦ ?_)
    (fun b₁ _ _ b₂ _ _ h ↦ PrimeToPNat.ext h) (fun b hb hne ↦ ?_) (fun b _ _ ↦ ?_)
  · refine Finset.mem_Icc.2 ⟨?_, (Set.Finite.mem_toFinset _).1 hb⟩
    by_contra hlt
    exact hne (by rw [residueArray_eq_zero_of_lt hf (not_le.1 hlt), zero_mul])
  · have hb' : 0 < b ∧ ¬p ∣ b := by
      by_contra h
      exact hne (by rw [residueMatrix, dite_eq_right fun h' ↦ h h'.2, zero_mul])
    refine ⟨(⟨b, hb'⟩ : PrimeToPNat p), (Set.Finite.mem_toFinset _).2 (Finset.mem_Icc.1 hb).2,
      ?_, rfl⟩
    rwa [residueMatrix_coe hN f A ⟨b, hb'⟩, residueMatrix_coe hN g ⟨b, hb'⟩ C] at hne
  · rw [residueMatrix_coe, residueMatrix_coe]

/-- Let `f` and `g` preserve the explicit ideals (`hf`, `hg`), with `3 ≤ N0` (`h3`) and
`residueMatrix hN f 1 1 ≠ 0` (`hf1`), and let `ψ` be a formal coordinate over `k` with
`residueMatrix hN g b c = analyticCoeff ψ.toPowerSeries b c` for all `b ≤ c` with `c < p ^ (N0 - 2)`
(`hgψ`). Then `residueMatrix hN (f.trans g) a c` is
`mulAnalyticCoeff (residueMatrix hN f) ψ.toPowerSeries a c` for all natural numbers `a ≤ c` (`hac`)
with `c < p ^ (N0 - 2)` (`hc`). This is the product formula
([Abrashkin 2010, Prop. 2.2][Abrashkin2010]) for a second factor whose residue matrix is analytic.
-/
theorem residueMatrix_trans_eq_mulAnalyticCoeff (hf : PreservesExplicitIdeals hN f)
    (hg : PreservesExplicitIdeals hN g) (h3 : 3 ≤ N0) (hf1 : residueMatrix hN f 1 1 ≠ 0)
    (ψ : TauCeti.FormalCoordinate k)
    (hgψ : ∀ b c, b ≤ c → c < p ^ (N0 - 2) →
      residueMatrix hN g b c = analyticCoeff ψ.toPowerSeries b c)
    {a c : ℕ} (hac : a ≤ c) (hc : c < p ^ (N0 - 2)) :
    residueMatrix hN (f.trans g) a c =
      mulAnalyticCoeff (residueMatrix hN f) ψ.toPowerSeries a c := by
  have hg1 : residueMatrix hN g 1 1 ≠ 0 := by
    rw [hgψ 1 1 le_rfl (one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)),
      analyticCoeff_toPowerSeries_self ψ (by simp), pow_one]
    exact ψ.isUnit_coeff_one.ne_zero
  rw [residueMatrix_trans_of_lt hf hg h3 hf1 hg1 hac hc, mulAnalyticCoeff]
  exact Finset.sum_congr rfl fun b hb ↦ by rw [hgψ b c (Finset.mem_Icc.1 hb).2 hc]

end Product

/-! ## The automorphisms induced by formal coordinates -/

variable (hN) in
/-- The two properties of a map `realize` from the formal coordinates over `k` to the automorphisms
of Abrashkin's algebra that the normalization of residue matrices uses. In the application, for a
formal coordinate `ψ` over `k`, `realize ψ` is the automorphism η* induced by the automorphism η of
the field of Laurent series over `k` with η(t) = ψ(t). For η* the first property follows from the
paper's Theorem B ([Abrashkin 2010, §4.2][Abrashkin2010]), and the second from its description of η*
through η ([Abrashkin 2010, Prop. 2.1][Abrashkin2010]). -/
structure IsCoordinateRealization
    (realize : TauCeti.FormalCoordinate k → (magnusAlgebra p N0 ≃ₐ[ℤ_[p]] magnusAlgebra p N0)) :
    Prop where
  /-- Each `realize ψ` preserves the explicit ideals. -/
  preserves : ∀ ψ, PreservesExplicitIdeals hN (realize ψ)
  /-- The residue matrix of `realize ψ` is the matrix of analytic coefficients of `ψ` at the entries
  `c ≤ b` with `b < p ^ (N0 - 2)`. -/
  residueMatrix_eq : ∀ ψ (c b : ℕ), c ≤ b → b < p ^ (N0 - 2) →
    residueMatrix hN (realize ψ) c b = analyticCoeff ψ.toPowerSeries c b

variable (hN) in
/-- The automorphism `g` normalizes `f` through the formal coordinate `ψ` up to the distance `r`
from the diagonal: `g` preserves the explicit ideals, `residueMatrix hN g 1 1 = 1`,
`NearDiagonalVanishes hN g r` holds, and the residue matrix of `g` is
`mulAnalyticCoeff (residueMatrix hN f) ψ.toPowerSeries` at the entries `a ≤ c` with
`c < p ^ (N0 - 2)`. It is the invariant of an induction on `r` that replaces the paper's choice of
the largest such `r` ([Abrashkin 2010, Prop. 5.9][Abrashkin2010]). -/
structure IsNearDiagonalNormalization (f : magnusAlgebra p N0 ≃ₐ[ℤ_[p]] magnusAlgebra p N0)
    (r : ℕ) (g : magnusAlgebra p N0 ≃ₐ[ℤ_[p]] magnusAlgebra p N0)
    (ψ : TauCeti.FormalCoordinate k) : Prop where
  /-- `g` preserves the explicit ideals. -/
  preserves : PreservesExplicitIdeals hN g
  /-- The first diagonal entry of the residue matrix of `g` is `1`. -/
  residueMatrix_one_one : residueMatrix hN g 1 1 = 1
  /-- The residue matrix of `g` vanishes strictly between the diagonal and the `r`-th diagonal. -/
  nearDiagonalVanishes : NearDiagonalVanishes hN g r
  /-- The residue matrix of `g` is that of `f` acted on by `ψ`, in the range. -/
  residueMatrix_eq : ∀ a c, a ≤ c → c < p ^ (N0 - 2) →
    residueMatrix hN g a c = mulAnalyticCoeff (residueMatrix hN f) ψ.toPowerSeries a c

/-! ## The induction -/

variable {f g : magnusAlgebra p N0 ≃ₐ[ℤ_[p]] magnusAlgebra p N0}
  {realize : TauCeti.FormalCoordinate k → (magnusAlgebra p N0 ≃ₐ[ℤ_[p]] magnusAlgebra p N0)}
  {ψ : TauCeti.FormalCoordinate k} {r : ℕ}

/-- Let `f` preserve the explicit ideals (`hf`), with `3 ≤ N0` (`h3`) and
`residueMatrix hN f 1 1 ≠ 0` (`hf1`), and let `realize` have the properties
`IsCoordinateRealization hN realize` (`hR`). Then `f.trans (realize ψ)`, for `ψ` the homothety by
the inverse of `residueMatrix hN f 1 1`, normalizes `f` through `ψ` up to the distance `1` from the
diagonal ([Abrashkin 2010, Prop. 5.9][Abrashkin2010]). -/
theorem exists_isNearDiagonalNormalization_one (hf : PreservesExplicitIdeals hN f) (h3 : 3 ≤ N0)
    (hf1 : residueMatrix hN f 1 1 ≠ 0) (hR : IsCoordinateRealization hN realize) :
    ∃ g ψ, IsNearDiagonalNormalization hN f 1 g ψ := by
  obtain ⟨u, hu⟩ : ∃ u : kˣ, (u : k) = (residueMatrix hN f 1 1)⁻¹ :=
    ⟨Units.mk0 _ (inv_ne_zero hf1), rfl⟩
  have e : ∀ a c, a ≤ c → c < p ^ (N0 - 2) →
      residueMatrix hN (f.trans (realize (TauCeti.FormalCoordinate.homothety u))) a c =
        mulAnalyticCoeff (residueMatrix hN f) (TauCeti.FormalCoordinate.homothety u).toPowerSeries
          a c := fun _ _ hac hc ↦ residueMatrix_trans_eq_mulAnalyticCoeff hf (hR.preserves _) h3
    hf1 _ (hR.residueMatrix_eq _) hac hc
  refine ⟨f.trans (realize (TauCeti.FormalCoordinate.homothety u)),
    TauCeti.FormalCoordinate.homothety u, hf.trans (hR.preserves _), ?_,
    nearDiagonalVanishes_one hN _, e⟩
  rw [e 1 1 le_rfl (one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)), mulAnalyticCoeff,
    Finset.Icc_self, Finset.sum_singleton, analyticCoeff_toPowerSeries_self _ (by simp), pow_one,
    TauCeti.FormalCoordinate.toPowerSeries_homothety, coeff_smul, coeff_one_X, smul_eq_mul,
    mul_one, hu, mul_inv_cancel₀ hf1]

/-- Let `realize` have the properties `IsCoordinateRealization hN realize` (`hR`), with `3 ≤ N0`
(`h3`), let `g` normalize `f` through `ψ` up to the distance `r` from the diagonal (`h`), with
`1 ≤ r` (`hr`), and let `φ` be a formal coordinate with
`mulAnalyticCoeff (residueMatrix hN g) φ.toPowerSeries a b = residueMatrix hN g a b` at the entries
`a ≤ b` with `b` prime to `p` and `b < a + r` (`hφ`). Then `g.trans (realize φ)` normalizes `f`
through `ψ * φ` up to the same distance. -/
private theorem IsNearDiagonalNormalization.trans_realize (hR : IsCoordinateRealization hN realize)
    (h3 : 3 ≤ N0) (hr : 1 ≤ r) (h : IsNearDiagonalNormalization hN f r g ψ)
    (φ : TauCeti.FormalCoordinate k)
    (hφ : ∀ a b, a ≤ b → ¬p ∣ b → b < a + r →
      mulAnalyticCoeff (residueMatrix hN g) φ.toPowerSeries a b = residueMatrix hN g a b) :
    IsNearDiagonalNormalization hN f r (g.trans (realize φ)) (ψ * φ) := by
  have hpr := (Fact.out : p.Prime)
  have e : ∀ a c, a ≤ c → c < p ^ (N0 - 2) → residueMatrix hN (g.trans (realize φ)) a c =
      mulAnalyticCoeff (residueMatrix hN g) φ.toPowerSeries a c :=
    fun _ _ hac hc ↦ residueMatrix_trans_eq_mulAnalyticCoeff h.preserves (hR.preserves φ) h3
      (by rw [h.residueMatrix_one_one]; exact one_ne_zero) φ (hR.residueMatrix_eq φ) hac hc
  refine ⟨h.preserves.trans (hR.preserves φ), ?_, fun a b hab hb hbP ↦ ?_, fun a c hac hc ↦ ?_⟩
  · rw [e 1 1 le_rfl (one_lt_pow₀ hpr.one_lt (by omega)),
      hφ 1 1 le_rfl hpr.not_dvd_one (by omega), h.residueMatrix_one_one]
  · by_cases hpb : p ∣ b
    · exact residueMatrix_eq_zero_of_dvd_right hN _ a hpb
    · rw [e a b hab.le hbP, hφ a b hab.le hpb hb, h.nearDiagonalVanishes a b hab hb hbP]
  · rw [e a c hac hc, ← mulAnalyticCoeff_mul, mulAnalyticCoeff, mulAnalyticCoeff]
    exact Finset.sum_congr rfl fun b hb ↦ by
      rw [h.residueMatrix_eq a b (Finset.mem_Icc.1 hb).1 ((Finset.mem_Icc.1 hb).2.trans_lt hc)]

/-- Let `realize` have the properties `IsCoordinateRealization hN realize` (`hR`), with `3 ≤ N0`
(`h3`), and let `g` normalize `f` through `ψ` up to the distance `r` from the diagonal (`h`), with
`1 ≤ r` (`hr`) and `r + 2 ≤ p ^ (N0 - 3)` (`hrN`). Then some automorphism normalizes `f` through
some formal coordinate up to the distance `r + 1`. For `p ≠ 2`, and for `p = 2` with `r` divisible
by `4`, it is `g` composed with the automorphism of an elementary coordinate that removes the entry
of the `r`-th diagonal at the row `1`, or at the row `2` if `r` is `-1` modulo `p`. For `p = 2` and
`r` congruent to `2` modulo `4`, the coordinate removes the entries at the rows `1` and `3`. For
`p = 2` and `r` odd, it is `g` itself. Where the paper normalizes by its Props. 2.5 and 2.6 and then
argues on the largest `r`, one elementary coordinate is used here for `p ≠ 2` and for `r` divisible
by `4` ([Abrashkin 2010, Prop. 5.9][Abrashkin2010]). -/
theorem exists_isNearDiagonalNormalization_succ (hR : IsCoordinateRealization hN realize)
    (h3 : 3 ≤ N0) (hr : 1 ≤ r) (hrN : r + 2 ≤ p ^ (N0 - 3))
    (h : IsNearDiagonalNormalization hN f r g ψ) :
    ∃ g' ψ', IsNearDiagonalNormalization hN f (r + 1) g' ψ' := by
  have hpr := (Fact.out : p.Prime)
  have hP : p ^ (N0 - 2) = p * p ^ (N0 - 3) := by
    rw [← pow_succ']
    congr 1
    omega
  have hb : r + 3 < p ^ (N0 - 2) := by
    have := Nat.mul_le_mul_right (p ^ (N0 - 3)) hpr.two_le
    omega
  have hP1 : p ^ (N0 - 2) ≤ p ^ (N0 - 1) := Nat.pow_le_pow_right hpr.pos (by omega)
  have hdiag : ∀ a, 0 < a → ¬p ∣ a → a ≤ r + 3 → residueMatrix hN g a a = 1 :=
    fun a ha hpa har ↦
      residueMatrix_self_eq_one h.preserves h.residueMatrix_one_one ha hpa (Or.inl (by omega))
  have e : ∀ (φ : TauCeti.FormalCoordinate k) (a c : ℕ), a ≤ c → c < p ^ (N0 - 2) →
      residueMatrix hN (g.trans (realize φ)) a c =
        mulAnalyticCoeff (residueMatrix hN g) φ.toPowerSeries a c :=
    fun φ _ _ hac hc ↦ residueMatrix_trans_eq_mulAnalyticCoeff h.preserves (hR.preserves φ) h3
      (by rw [h.residueMatrix_one_one]; exact one_ne_zero) φ (hR.residueMatrix_eq φ) hac hc
  obtain ⟨rr, rfl⟩ : ∃ rr : ℕ+, (rr : ℕ) = r := ⟨⟨r, hr⟩, rfl⟩
  -- an elementary coordinate removes the entry of the `r`-th diagonal at the row `a`
  have hone : ∀ a, 0 < a → ¬p ∣ a → ¬p ∣ a + rr → a ≤ 2 →
      ∃ φ : TauCeti.FormalCoordinate k,
        IsNearDiagonalNormalization hN f rr (g.trans (realize φ)) (ψ * φ) ∧
          residueMatrix hN (g.trans (realize φ)) a (a + rr) = 0 := by
    intro a ha hpa hpar ha2
    obtain ⟨γ, hγ⟩ := exists_mulAnalyticCoeff_elementaryCoord_eq_zero (residueMatrix hN g) rr
      (fun h0 ↦ hpa ((CharP.cast_eq_zero_iff k p a).1 h0))
      (fun h0 ↦ hpar ((CharP.cast_eq_zero_iff k p _).1 h0))
      (by rw [hdiag a ha hpa (by omega)]; exact one_ne_zero)
    refine ⟨elementaryCoord rr γ, h.trans_realize hR h3 hr _ fun a b hab hpb hlt ↦
      mulAnalyticCoeff_elementaryCoord_of_lt _ rr γ hab
        (fun h0 ↦ hpb ((CharP.cast_eq_zero_iff k p b).1 h0)) hlt, ?_⟩
    rw [e _ a (a + rr) (by omega) (by omega), hγ]
  have fin : ∀ {g' ψ'}, IsNearDiagonalNormalization hN f rr g' ψ' →
      NearDiagonalVanishes hN g' (rr + 1) →
        ∃ g' ψ', IsNearDiagonalNormalization hN f (rr + 1) g' ψ' :=
    fun h' hH ↦ ⟨_, _, { h' with nearDiagonalVanishes := hH }⟩
  rcases eq_or_ne p 2 with hp | hp
  · have hodd : ∀ n, ¬p ∣ n ↔ n % 2 = 1 := fun n ↦ by rw [hp]; omega
    rcases (by omega : (rr : ℕ) % 4 = 0 ∨ (rr : ℕ) % 4 = 2 ∨ (rr : ℕ) % 2 = 1) with
      hr4 | hr4 | hr4
    · obtain ⟨φ, h', h0⟩ := hone 1 one_pos hpr.not_dvd_one ((hodd _).2 (by omega)) (by norm_num)
      exact fin h' (NearDiagonalVanishes.succ_of_two hp h'.preserves h3 h'.residueMatrix_one_one
        h'.nearDiagonalVanishes hr hrN (fun h4 ↦ absurd h4 (by omega)) fun _ ↦ h0)
    · have h1 : ∀ a, Odd a → a ≤ 4 * (((rr : ℕ) + 2) / 4) - 3 →
          residueMatrix hN g 1 a = if a = 1 then 1 else 0 := fun a ha ha' ↦ by
        have := Nat.odd_iff.1 ha
        rcases eq_or_ne a 1 with rfl | ha1
        · rw [ite_eq_left rfl]
          exact h.residueMatrix_one_one
        · rw [ite_eq_right ha1]
          exact h.nearDiagonalVanishes 1 a (by omega) (by omega) (by omega)
      have h3' : ∀ a, Odd a → 3 ≤ a → a ≤ 4 * (((rr : ℕ) + 2) / 4) - 1 →
          residueMatrix hN g 3 a = if a = 3 then 1 else 0 := fun a ha ha3 ha' ↦ by
        rcases eq_or_ne a 3 with rfl | ha3'
        · rw [ite_eq_left rfl]
          exact hdiag 3 (by norm_num) ((hodd 3).2 rfl) (by omega)
        · rw [ite_eq_right ha3']
          exact h.nearDiagonalVanishes 3 a (by omega) (by omega) (by omega)
      have hnorm := by
        have : CharP k 2 := hp ▸ ‹CharP k p›
        exact exists_formalCoordinate_normalize_rows_one_three _ (M := ((rr : ℕ) + 2) / 4)
          (by omega) h1 h3'
      obtain ⟨φ, hrow1, hrow3, hpres, -⟩ := hnorm
      have h' := h.trans_realize hR h3 hr φ fun a b hab hpb hlt ↦
        hpres a b hab (Nat.odd_iff.2 ((hodd b).1 hpb)) (by omega)
      refine fin h' (NearDiagonalVanishes.succ_of_two hp h'.preserves h3 h'.residueMatrix_one_one
        h'.nearDiagonalVanishes hr hrN (fun _ ↦ ⟨?_, ?_⟩) fun h4 ↦ absurd h4 (by omega))
      · rw [e φ 1 (1 + rr) (by omega) (by omega),
          hrow1 (1 + rr) (Nat.odd_iff.2 (by omega)) (by omega), ite_eq_right (by omega)]
      · rw [e φ 3 (3 + rr) (by omega) (by omega),
          hrow3 (3 + rr) (Nat.odd_iff.2 (by omega)) (by omega) (by omega), ite_eq_right (by omega)]
    · exact fin h (NearDiagonalVanishes.succ_of_two hp h.preserves h3 h.residueMatrix_one_one
        h.nearDiagonalVanishes hr hrN (fun h4 ↦ absurd h4 (by omega)) fun h4 ↦ absurd h4 (by omega))
  · by_cases hr1 : ((rr : ℕ) : ZMod p) = -1
    · have hp2 : ¬p ∣ 2 := fun h2 ↦ hp ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).1 h2)
      obtain ⟨φ, h', h0⟩ := hone 2 two_pos hp2 (fun h2 ↦ by
        have h2' := (ZMod.natCast_eq_zero_iff (2 + rr) p).2 h2
        push_cast at h2'
        rw [hr1] at h2'
        exact one_ne_zero (by linear_combination h2' : (1 : ZMod p) = 0)) le_rfl
      exact fin h' (NearDiagonalVanishes.succ_of_ne_two hp h'.preserves h3
        h'.residueMatrix_one_one h'.nearDiagonalVanishes hr hrN (fun h4 ↦ absurd hr1 h4) fun _ ↦ h0)
    · obtain ⟨φ, h', h0⟩ := hone 1 one_pos hpr.not_dvd_one (fun h1 ↦ hr1 (by
        have h1' := (ZMod.natCast_eq_zero_iff (1 + rr) p).2 h1
        push_cast at h1'
        linear_combination h1')) (by norm_num)
      exact fin h' (NearDiagonalVanishes.succ_of_ne_two hp h'.preserves h3
        h'.residueMatrix_one_one h'.nearDiagonalVanishes hr hrN (fun _ ↦ h0) fun h4 ↦ absurd h4 hr1)

/-- Let `f` preserve the explicit ideals (`hf`), with `3 ≤ N0` (`h3`) and
`residueMatrix hN f 1 1 ≠ 0` (`hf1`), let `realize` have the properties
`IsCoordinateRealization hN realize` (`hR`), and let `1 ≤ p ^ (N0 - 3) - 1` (`hN3`). Then some `g`
normalizes `f` through some formal coordinate `ψ` up to the distance `p ^ (N0 - 3) - 1` from the
diagonal ([Abrashkin 2010, Prop. 5.9][Abrashkin2010]). -/
theorem exists_isNearDiagonalNormalization (hf : PreservesExplicitIdeals hN f) (h3 : 3 ≤ N0)
    (hf1 : residueMatrix hN f 1 1 ≠ 0) (hR : IsCoordinateRealization hN realize)
    (hN3 : 1 ≤ p ^ (N0 - 3) - 1) :
    ∃ g ψ, IsNearDiagonalNormalization hN f (p ^ (N0 - 3) - 1) g ψ := by
  have key : ∀ r, 1 ≤ r → r ≤ p ^ (N0 - 3) - 1 → ∃ g ψ, IsNearDiagonalNormalization hN f r g ψ := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => exact fun _ ↦ exists_isNearDiagonalNormalization_one hf h3 hf1 hR
    | succ r hr ih =>
      intro hle
      obtain ⟨g, ψ, h⟩ := ih (by omega)
      exact exists_isNearDiagonalNormalization_succ hR h3 hr (by omega) h
  exact key _ hN3 le_rfl

/-- Let `g` normalize `f` through `ψ` up to the distance `p ^ (N0 - 3) - 1` from the diagonal (`h`),
with `3 ≤ N0` (`h3`). Then `residueMatrix hN g a c` is `1` if `a = c` and `0` otherwise, for natural
numbers `a ≤ c` (`hac`) with `c < p ^ (N0 - 3)` (`hc`) and `a` positive (`ha0`) and prime to `p`
(`hpa`). -/
private theorem IsNearDiagonalNormalization.residueMatrix_eq_ite (h3 : 3 ≤ N0)
    (h : IsNearDiagonalNormalization hN f (p ^ (N0 - 3) - 1) g ψ) {a c : ℕ} (ha0 : 0 < a)
    (hpa : ¬p ∣ a) (hac : a ≤ c) (hc : c < p ^ (N0 - 3)) :
    residueMatrix hN g a c = if a = c then 1 else 0 := by
  have hpr := (Fact.out : p.Prime)
  have hP32 : p ^ (N0 - 3) < p ^ (N0 - 2) := Nat.pow_lt_pow_right hpr.one_lt (by omega)
  have hP21 : p ^ (N0 - 2) ≤ p ^ (N0 - 1) := Nat.pow_le_pow_right hpr.pos (by omega)
  rcases eq_or_lt_of_le hac with rfl | hlt
  · rw [ite_eq_left rfl]
    exact residueMatrix_self_eq_one h.preserves h.residueMatrix_one_one ha0 hpa (Or.inl (by omega))
  · rw [ite_eq_right hlt.ne]
    exact h.nearDiagonalVanishes a c hlt (by omega) (by omega)

/-- Let `f` preserve the explicit ideals (`hf`), with `3 ≤ N0` (`h3`) and
`residueMatrix hN f 1 1 ≠ 0` (`hf1`), and let `realize` have the properties
`IsCoordinateRealization hN realize` (`hR`). Then there is a formal coordinate `ψ` over `k` with
`residueMatrix hN f a b = analyticCoeff ψ.toPowerSeries a b` for all natural numbers `a ≤ b` with
`b < p ^ (N0 - 3)`. The paper states that the residue matrix of f η* is the identity in this range,
at the entries prime to `p`, for some automorphism η of the field
([Abrashkin 2010, Prop. 5.9][Abrashkin2010]); that statement is
`LocalFieldReconstruction.exists_formalCoordinate_residueMatrix_trans_eq` below. The paper uses it
in its last section to show that its systems of automorphisms are locally analytic
([Abrashkin 2010, §6][Abrashkin2010]). The form here follows from the paper's statement with the
product formula. -/
theorem exists_formalCoordinate_residueMatrix_eq (hf : PreservesExplicitIdeals hN f)
    (h3 : 3 ≤ N0) (hf1 : residueMatrix hN f 1 1 ≠ 0) (hR : IsCoordinateRealization hN realize) :
    ∃ ψ : TauCeti.FormalCoordinate k, ∀ a b : ℕ, a ≤ b → b < p ^ (N0 - 3) →
      residueMatrix hN f a b = analyticCoeff ψ.toPowerSeries a b := by
  have hpr := (Fact.out : p.Prime)
  rcases Nat.lt_or_ge N0 4 with hN4 | hN4
  · refine ⟨1, fun a b hab hb ↦ ?_⟩
    rw [show N0 - 3 = 0 by omega, pow_zero] at hb
    obtain rfl : b = 0 := by omega
    obtain rfl : a = 0 := by omega
    rw [residueMatrix_eq_zero_of_dvd_left hN f (dvd_zero p) 0,
      analyticCoeff_of_natCast_eq_zero_left Nat.cast_zero]
  have hP3 : p ≤ p ^ (N0 - 3) := Nat.le_self_pow (by omega) p
  obtain ⟨g, ψ, h⟩ :=
    exists_isNearDiagonalNormalization hf h3 hf1 hR (by have := hpr.two_le; omega)
  have hP32 : p ^ (N0 - 3) < p ^ (N0 - 2) := Nat.pow_lt_pow_right hpr.one_lt (by omega)
  refine ⟨ψ⁻¹, fun a b hab hb ↦ ?_⟩
  by_cases hpb : p ∣ b
  · rw [residueMatrix_eq_zero_of_dvd_right hN f a hpb,
      analyticCoeff_of_natCast_eq_zero_right ((CharP.cast_eq_zero_iff k p b).2 hpb)]
  by_cases hpa : p ∣ a
  · rw [residueMatrix_eq_zero_of_dvd_left hN f hpa b,
      analyticCoeff_of_natCast_eq_zero_left ((CharP.cast_eq_zero_iff k p a).2 hpa)]
  have ha0 : 0 < a := Nat.pos_of_ne_zero fun h0 ↦ hpa (h0 ▸ dvd_zero p)
  rw [← mulAnalyticCoeff_X (residueMatrix hN f) hab
      fun h0 ↦ hpb ((CharP.cast_eq_zero_iff k p b).1 h0),
    ← TauCeti.FormalCoordinate.toPowerSeries_mul_inv ψ, ← mulAnalyticCoeff_mul,
    ← mulAnalyticCoeff_ite_eq _ hab, mulAnalyticCoeff, mulAnalyticCoeff]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  obtain ⟨hac, hcb⟩ := Finset.mem_Icc.1 hc
  rw [← h.residueMatrix_eq a c hac (by omega)]
  congr 1
  exact h.residueMatrix_eq_ite h3 ha0 hpa hac (by omega)

/-- Let `f` preserve the explicit ideals (`hf`), with `3 ≤ N0` (`h3`) and
`residueMatrix hN f 1 1 ≠ 0` (`hf1`), and let `realize` have the properties
`IsCoordinateRealization hN realize` (`hR`). Then there is a formal coordinate `ψ` over `k` such
that `residueMatrix hN (f.trans (realize ψ)) a b` is `1` if `a = b` and `0` otherwise, for all
natural numbers `a ≤ b` with `b < p ^ (N0 - 3)` and `a` positive and prime to `p`
([Abrashkin 2010, Prop. 5.9][Abrashkin2010]). -/
theorem exists_formalCoordinate_residueMatrix_trans_eq (hf : PreservesExplicitIdeals hN f)
    (h3 : 3 ≤ N0) (hf1 : residueMatrix hN f 1 1 ≠ 0) (hR : IsCoordinateRealization hN realize) :
    ∃ ψ : TauCeti.FormalCoordinate k, ∀ a b : ℕ, 0 < a → ¬p ∣ a → a ≤ b → b < p ^ (N0 - 3) →
      residueMatrix hN (f.trans (realize ψ)) a b = if a = b then 1 else 0 := by
  have hpr := (Fact.out : p.Prime)
  rcases Nat.lt_or_ge N0 4 with hN4 | hN4
  · refine ⟨1, fun a b ha0 _ hab hb ↦ ?_⟩
    rw [show N0 - 3 = 0 by omega, pow_zero] at hb
    omega
  have hP3 : p ≤ p ^ (N0 - 3) := Nat.le_self_pow (by omega) p
  obtain ⟨g, ψ, h⟩ :=
    exists_isNearDiagonalNormalization hf h3 hf1 hR (by have := hpr.two_le; omega)
  have hP32 : p ^ (N0 - 3) < p ^ (N0 - 2) := Nat.pow_lt_pow_right hpr.one_lt (by omega)
  refine ⟨ψ, fun a b ha0 hpa hab hb ↦ ?_⟩
  rw [residueMatrix_trans_eq_mulAnalyticCoeff hf (hR.preserves ψ) h3 hf1 ψ (hR.residueMatrix_eq ψ)
    hab (by omega), ← h.residueMatrix_eq a b hab (by omega)]
  exact h.residueMatrix_eq_ite h3 ha0 hpa hab hb

end LocalFieldReconstruction
