module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.ArtinSchreier.Array

/-!
# Admissible endomorphisms of the Artin–Schreier quotient

Let `k` be a finite field with `p ^ N0` elements, and let `φ` be a `ZMod p`-linear endomorphism of
the quotient `ArtinSchreierPolarQuotient k⸨X⸩ p (integralPart k)` of `k⸨X⸩` by the image of the
Artin–Schreier map and the power series, with its array of coefficients
`artinSchreierCoeff p hN φ a b n`. The endomorphism `φ` is *admissible* when its coefficient of
indices `a`, `b`, `n` vanishes whenever `(b : ℕ) < a * p ^ (-n).val`, and admissible *below* a bound
`B` when this holds for the indices `a` and `b` below `B`. When `φ` is the transpose of a continuous
automorphism f of the abelianized inertia group modulo `p` of the maximal `p`-extension of `k⸨X⸩`,
the first condition says that f is one of the admissible automorphisms of the paper
([Abrashkin 2010, §2.3][Abrashkin2010]).

This file proves that admissibility passes to composites and to inverses, so that the admissible
linear automorphisms form a group, and that admissibility below `B` does so among the maps that
preserve the pole filtration; that the diagonal of an admissible array is concentrated at the index
`(0 : ZMod N0)`, where it does not vanish if `φ` is injective; and that the coefficients of index
`0` of the composite of two admissible endomorphisms are, in a range of indices, the entries of the
product of their two matrices of coefficients of index `0`.

## Main definitions

* `LocalFieldReconstruction.IsAdmissibleBelow p hN B φ`: `φ` is admissible below `B`.
* `LocalFieldReconstruction.IsAdmissible p hN φ`: `φ` is admissible.
* `LocalFieldReconstruction.admissibleSubgroup p hN`: the group of the admissible linear
  automorphisms.

## Main statements

* `LocalFieldReconstruction.IsAdmissibleBelow.comp`: the composite of two endomorphisms that are
  admissible below `B` is admissible below `B`, when the right one preserves the pole filtration.
* `LocalFieldReconstruction.analyticArray_comp`: for two such endomorphisms `φ` and `ψ`, the entry
  of `analyticArray p hN (φ ∘ₗ ψ)` at `a` and `b` below `B`, with `b < a * p ^ N0`, is the entry of
  the product of the matrices `analyticArray p hN φ` and `analyticArray p hN ψ`.
* `LocalFieldReconstruction.IsAdmissible.analyticArray_comp_of_lt_pow`: for admissible `φ` and `ψ`,
  the same holds in every column `b < p ^ N0`.
* `LocalFieldReconstruction.IsAdmissibleBelow.artinSchreierCoeff_self_ne_zero`: the diagonal
  coefficients of index `0` and of first index below `B` of an injective endomorphism that is
  admissible below `B` and preserves the pole filtration do not vanish.
* `LocalFieldReconstruction.IsAdmissibleBelow.symm`: the inverse of a linear automorphism that is
  admissible below `B` and preserves the pole filtration is admissible below `B`.

## Implementation notes

* The paper states the condition on the coefficient of indices `a`, `b` and a nonpositive integer of
  absolute value below `N0`: it vanishes if `b` times `p` to the power of that integer is below `a`
  ([Abrashkin 2010, §2.3][Abrashkin2010]). Here the third index is the class `n : ZMod N0` of that
  integer, and the exponent `(-n).val` is its absolute value, so that the condition reads
  `(b : ℕ) < a * p ^ (-n).val`. `LocalFieldReconstruction.isAdmissible_iff` states the condition
  with the exponent as a natural number below `N0`.
* Admissibility below `B` is a predicate on linear maps, and no group of truncated automorphisms is
  defined. It holds for every bound `B` if and only if the map is admissible.
* The paper states the formula for the coefficients of index `0` of a composite for two admissible
  automorphisms ([Abrashkin 2010, Prop. 2.2][Abrashkin2010]). In its truncated form
  `LocalFieldReconstruction.analyticArray_comp`, the right factor `ψ` is admissible below `B` and
  also preserves the pole filtration. Neither hypothesis can be dropped. Admissibility below `B`
  says nothing about the coefficients of `ψ` whose first index is `B` or more, and these enter the
  array of the composite. Preserving the pole filtration does not make `ψ` admissible: for `2 ≤ N0`,
  the endomorphism induced by the Frobenius of the coefficients of `k⸨X⸩` preserves the pole
  filtration, its array is `1` at the indices `a`, `a`, `1` and `0` elsewhere, and
  `(a : ℕ) < a * p ^ (N0 - 1)`. Composing with it on the right shifts the third index of an array by
  one, so that the coefficients of index `0` of the composite are the coefficients of index `-1` of
  the left factor.
* The paper asserts without proof that the admissible automorphisms form a subgroup
  ([Abrashkin 2010, §2.3][Abrashkin2010]). For inverses, the proof here is by finiteness: a linear
  automorphism `e` that preserves the pole filtration permutes the finite set
  `polarPoleSubmodule p (B - 1)`, so a positive power of `e` is the identity on that set, and
  `e.symm` agrees there with a power of `e`. The powers of `e` are admissible below `B` by the case
  of composites.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

open scoped LaurentSeries

namespace LocalFieldReconstruction

variable {k : Type*} [Field k] [Finite k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
  [Algebra (ZMod p) k] {N0 : ℕ} (hN : Nat.card k = p ^ N0) [NeZero N0]

local notation "V°" => ArtinSchreierPolarQuotient k⸨X⸩ p (integralPart k)

/-! ## Admissible arrays -/

/-- A `ZMod p`-linear endomorphism `φ` of the quotient of `k⸨X⸩` by the image of the Artin–Schreier
map and the power series is admissible below `B`, for a field `k` with `p ^ N0` elements: its
coefficient `artinSchreierCoeff p hN φ a b n` vanishes whenever `(b : ℕ) < a * p ^ (-n).val`, for
all indices `a` and `b` below `B`. The paper uses this condition without defining it, as
admissibility modulo its closed subgroup $M^{(B)}$ ([Abrashkin 2010, §6, p.45][Abrashkin2010]). -/
def IsAdmissibleBelow (B : ℕ) (φ : V° →ₗ[ZMod p] V°) : Prop :=
  ∀ a b : PrimeToPNat p, (a : ℕ) < B → (b : ℕ) < B → ∀ n : ZMod N0,
    (b : ℕ) < a * p ^ (-n).val → artinSchreierCoeff p hN φ a b n = 0

/-- A `ZMod p`-linear endomorphism `φ` of the quotient of `k⸨X⸩` by the image of the Artin–Schreier
map and the power series is admissible, for a field `k` with `p ^ N0` elements: its coefficient
`artinSchreierCoeff p hN φ a b n` vanishes whenever `(b : ℕ) < a * p ^ (-n).val`. For the transpose
`φ` of a continuous automorphism f of the abelianized inertia group modulo `p` of the maximal
`p`-extension of `k⸨X⸩`, this says that f is an admissible automorphism in the sense of the paper,
which states the same condition as `b` times `p` to the power of a nonpositive integer of absolute
value below `N0` being below `a`, for `n` the class of that integer
([Abrashkin 2010, §2.3][Abrashkin2010]). -/
def IsAdmissible (φ : V° →ₗ[ZMod p] V°) : Prop :=
  ∀ (a b : PrimeToPNat p) (n : ZMod N0), (b : ℕ) < a * p ^ (-n).val →
    artinSchreierCoeff p hN φ a b n = 0

/-- The identity is admissible, for a field `k` with `p ^ N0` elements. -/
theorem isAdmissible_id : IsAdmissible p hN (LinearMap.id : V° →ₗ[ZMod p] V°) :=
  fun a b n hba ↦ by
    rw [artinSchreierCoeff_id, ite_eq_right]
    rintro ⟨rfl, rfl⟩
    simp at hba

variable {p hN}

/-- `φ` is admissible below `B` if and only if, for all indices `a` and `b` below `B` and every
`m < N0` with `(b : ℕ) < a * p ^ m`, its coefficient
`artinSchreierCoeff p hN φ a b (-(m : ZMod N0))` vanishes, for a field `k` with `p ^ N0`
elements. -/
theorem isAdmissibleBelow_iff {B : ℕ} {φ : V° →ₗ[ZMod p] V°} :
    IsAdmissibleBelow p hN B φ ↔ ∀ a b : PrimeToPNat p, (a : ℕ) < B → (b : ℕ) < B →
      ∀ m < N0, (b : ℕ) < a * p ^ m → artinSchreierCoeff p hN φ a b (-(m : ZMod N0)) = 0 := by
  refine ⟨fun h a b ha hb m hm hba ↦ h a b ha hb _ ?_, fun h a b ha hb n hba ↦ ?_⟩
  · rwa [neg_neg, ZMod.val_cast_of_lt hm]
  · have := h a b ha hb (-n).val (ZMod.val_lt _) hba
    rwa [ZMod.natCast_zmod_val, neg_neg] at this

/-- `φ` is admissible if and only if, for all indices `a` and `b` and every `m < N0` with
`(b : ℕ) < a * p ^ m`, its coefficient `artinSchreierCoeff p hN φ a b (-(m : ZMod N0))` vanishes,
for a field `k` with `p ^ N0` elements. This is the condition as the paper writes it, with `m` in
place of its opposite ([Abrashkin 2010, §2.3][Abrashkin2010]). -/
theorem isAdmissible_iff {φ : V° →ₗ[ZMod p] V°} :
    IsAdmissible p hN φ ↔ ∀ a b : PrimeToPNat p, ∀ m < N0, (b : ℕ) < a * p ^ m →
      artinSchreierCoeff p hN φ a b (-(m : ZMod N0)) = 0 := by
  refine ⟨fun h a b m hm hba ↦ h a b _ ?_, fun h a b n hba ↦ ?_⟩
  · rwa [neg_neg, ZMod.val_cast_of_lt hm]
  · have := h a b (-n).val (ZMod.val_lt _) hba
    rwa [ZMod.natCast_zmod_val, neg_neg] at this

/-- `φ` is admissible if and only if it is admissible below every bound `B`, for a field `k` with
`p ^ N0` elements. -/
theorem isAdmissible_iff_forall_isAdmissibleBelow {φ : V° →ₗ[ZMod p] V°} :
    IsAdmissible p hN φ ↔ ∀ B, IsAdmissibleBelow p hN B φ :=
  ⟨fun h _ a b _ _ n hba ↦ h a b n hba,
    fun h a b n hba ↦ h (a + b + 1) a b (by omega) (by omega) n hba⟩

/-- An admissible endomorphism is admissible below every bound `B`, for a field `k` with `p ^ N0`
elements. -/
theorem IsAdmissible.isAdmissibleBelow {φ : V° →ₗ[ZMod p] V°} (h : IsAdmissible p hN φ)
    (B : ℕ) : IsAdmissibleBelow p hN B φ :=
  isAdmissible_iff_forall_isAdmissibleBelow.1 h B

/-- An endomorphism that is admissible below `B` is admissible below every `B' ≤ B`, for a field `k`
with `p ^ N0` elements. -/
theorem IsAdmissibleBelow.mono {B B' : ℕ} {φ : V° →ₗ[ZMod p] V°}
    (h : IsAdmissibleBelow p hN B φ) (hB : B' ≤ B) : IsAdmissibleBelow p hN B' φ :=
  fun a b ha hb ↦ h a b (ha.trans_le hB) (hb.trans_le hB)

/-- The array of an endomorphism `φ` that is admissible below `B` is triangular below `B`: its
coefficients of indices `a`, `b` below `B` with `(b : ℕ) < a` vanish, for a field `k` with `p ^ N0`
elements. -/
theorem IsAdmissibleBelow.artinSchreierCoeff_eq_zero_of_lt {B : ℕ} {φ : V° →ₗ[ZMod p] V°}
    (h : IsAdmissibleBelow p hN B φ) {a b : PrimeToPNat p} (ha : (a : ℕ) < B) (hb : (b : ℕ) < B)
    (hba : (b : ℕ) < a) (n : ZMod N0) : artinSchreierCoeff p hN φ a b n = 0 :=
  h a b ha hb n (hba.trans_le (Nat.le_mul_of_pos_right _ (pow_pos hp.out.pos _)))

/-- The array of an admissible endomorphism `φ` is triangular: its coefficients of indices `a`, `b`
with `(b : ℕ) < a` vanish, for a field `k` with `p ^ N0` elements. -/
theorem IsAdmissible.artinSchreierCoeff_eq_zero_of_lt {φ : V° →ₗ[ZMod p] V°}
    (h : IsAdmissible p hN φ) {a b : PrimeToPNat p} (hba : (b : ℕ) < a) (n : ZMod N0) :
    artinSchreierCoeff p hN φ a b n = 0 :=
  h a b n (hba.trans_le (Nat.le_mul_of_pos_right _ (pow_pos hp.out.pos _)))

/-- An admissible endomorphism preserves the pole filtration, for a field `k` with `p ^ N0`
elements. In the dual statement, an admissible automorphism of the abelianized inertia group modulo
`p` preserves the image of the ramification filtration ([Abrashkin 2010, §2.3][Abrashkin2010]). -/
theorem IsAdmissible.mapsPoleFiltration {φ : V° →ₗ[ZMod p] V°} (h : IsAdmissible p hN φ) :
    MapsPoleFiltration p φ :=
  (mapsPoleFiltration_iff p hN).2 fun _ _ hbc n ↦ h.artinSchreierCoeff_eq_zero_of_lt hbc n

/-! ## Composites -/

/-- The composite `φ ∘ₗ ψ` of two endomorphisms that are admissible below `B` is admissible below
`B`, when `ψ` preserves the pole filtration, for a field `k` with `p ^ N0` elements. -/
theorem IsAdmissibleBelow.comp {B : ℕ} {φ ψ : V° →ₗ[ZMod p] V°}
    (hφ : IsAdmissibleBelow p hN B φ) (hψ : IsAdmissibleBelow p hN B ψ)
    (hψ' : MapsPoleFiltration p ψ) : IsAdmissibleBelow p hN B (φ ∘ₗ ψ) := by
  intro a b ha hb n hba
  rw [hψ'.artinSchreierCoeff_comp hN]
  refine Finset.sum_eq_zero fun c hc ↦ Finset.sum_eq_zero fun n₁ _ ↦ ?_
  have hcb : (c : ℕ) ≤ b := PrimeToPNat.mem_finsetLE.1 hc
  by_cases h1 : (c : ℕ) < a * p ^ (-n₁).val
  · rw [hφ a c ha (hcb.trans_lt hb) n₁ h1, zero_mul]
  by_cases h2 : (b : ℕ) < c * p ^ (-(n - n₁)).val
  · rw [hψ c b (hcb.trans_lt hb) hb _ h2, zero_pow (pow_pos hp.out.pos _).ne', mul_zero]
  -- otherwise the two exponents add up to at least `(-n).val`, against the choice of `b`
  have hle : (-n).val ≤ (-n₁).val + (-(n - n₁)).val := by
    have := ZMod.val_add_le (-n₁) (-(n - n₁))
    rwa [show -n₁ + -(n - n₁) = -n by abel] at this
  rw [not_lt] at h1 h2
  refine absurd hba (not_lt.2 ?_)
  calc (a : ℕ) * p ^ (-n).val ≤ a * p ^ ((-n₁).val + (-(n - n₁)).val) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.out.pos hle)
    _ = a * p ^ (-n₁).val * p ^ (-(n - n₁)).val := by rw [pow_add, mul_assoc]
    _ ≤ c * p ^ (-(n - n₁)).val := Nat.mul_le_mul_right _ h1
    _ ≤ b := h2

/-- The composite of two admissible endomorphisms is admissible, for a field `k` with `p ^ N0`
elements. The paper asserts, without proof, the dual statement that the admissible automorphisms are
closed under products ([Abrashkin 2010, §2.3][Abrashkin2010]). -/
theorem IsAdmissible.comp {φ ψ : V° →ₗ[ZMod p] V°} (hφ : IsAdmissible p hN φ)
    (hψ : IsAdmissible p hN ψ) : IsAdmissible p hN (φ ∘ₗ ψ) :=
  isAdmissible_iff_forall_isAdmissibleBelow.2 fun B ↦
    (hφ.isAdmissibleBelow B).comp (hψ.isAdmissibleBelow B) hψ.mapsPoleFiltration

/-- The powers `φ ^ j` of an endomorphism `φ` that is admissible below `B` and preserves the pole
filtration are admissible below `B` and preserve the pole filtration, for a field `k` with `p ^ N0`
elements. -/
theorem IsAdmissibleBelow.pow {B : ℕ} {φ : V° →ₗ[ZMod p] V°} (hφ : IsAdmissibleBelow p hN B φ)
    (hφ' : MapsPoleFiltration p φ) (j : ℕ) :
    IsAdmissibleBelow p hN B (φ ^ j) ∧ MapsPoleFiltration p (φ ^ j) := by
  induction j with
  | zero =>
    rw [pow_zero, Module.End.one_eq_id]
    exact ⟨(isAdmissible_id p hN).isAdmissibleBelow B, mapsPoleFiltration_id p⟩
  | succ j ih =>
    rw [pow_succ, Module.End.mul_eq_comp]
    exact ⟨ih.1.comp hφ hφ', ih.2.comp hφ'⟩

/-! ## The coefficients of index zero of a composite -/

/-- The coefficients of index `0` of a composite, below a bound `B`, for a field `k` with `p ^ N0`
elements: when `φ` and `ψ` are admissible below `B` and `ψ` preserves the pole filtration, the entry
of `analyticArray p hN (φ ∘ₗ ψ)` at `a` and `b` below `B` with `b < a * p ^ N0` is the sum, over `c`
from `a` to `b`, of the `analyticArray p hN φ a c * analyticArray p hN ψ c b`. The paper states this
formula for two admissible automorphisms. It does not extend as it stands to two automorphisms that
are only admissible below `B`, since that leaves the coefficients of `ψ` of first index `B` or more
free: here `ψ` is also required to preserve the pole filtration
([Abrashkin 2010, Prop. 2.2][Abrashkin2010]). -/
theorem analyticArray_comp {B : ℕ} {φ ψ : V° →ₗ[ZMod p] V°} (hφ : IsAdmissibleBelow p hN B φ)
    (hψ : IsAdmissibleBelow p hN B ψ) (hψ' : MapsPoleFiltration p ψ) {a b : ℕ} (ha : a < B)
    (hb : b < B) (hab : b < a * p ^ N0) :
    analyticArray p hN (φ ∘ₗ ψ) a b =
      ∑ c ∈ Finset.Icc a b, analyticArray p hN φ a c * analyticArray p hN ψ c b := by
  by_cases ha' : a = 0 ∨ p ∣ a
  · rw [analyticArray_eq_zero_of_left p hN _ ha']
    exact (Finset.sum_eq_zero fun c _ ↦ by
      rw [analyticArray_eq_zero_of_left p hN _ ha', zero_mul]).symm
  by_cases hb' : b = 0 ∨ p ∣ b
  · rw [analyticArray_eq_zero_of_right p hN _ _ hb']
    exact (Finset.sum_eq_zero fun c _ ↦ by
      rw [analyticArray_eq_zero_of_right p hN _ _ hb', mul_zero]).symm
  rw [not_or] at ha' hb'
  obtain ⟨a, rfl⟩ : ∃ a' : PrimeToPNat p, (a' : ℕ) = a :=
    ⟨⟨a, Nat.pos_of_ne_zero ha'.1, ha'.2⟩, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b' : PrimeToPNat p, (b' : ℕ) = b :=
    ⟨⟨b, Nat.pos_of_ne_zero hb'.1, hb'.2⟩, rfl⟩
  rw [analyticArray_coe, hψ'.artinSchreierCoeff_comp hN]
  -- step 1: in the array of the composite, only the terms of index `n₁ = 0` remain
  have step (c : PrimeToPNat p) (hc : c ∈ PrimeToPNat.finsetLE p b) :
      ∑ n₁ : ZMod N0, artinSchreierCoeff p hN φ a c n₁ *
          artinSchreierCoeff p hN ψ c b (0 - n₁) ^ p ^ n₁.val =
        analyticArray p hN φ a c * analyticArray p hN ψ c b := by
    have hcb : (c : ℕ) ≤ b := PrimeToPNat.mem_finsetLE.1 hc
    rw [Finset.sum_eq_single 0 _ fun h ↦ absurd (Finset.mem_univ _) h]
    · rw [sub_zero, ZMod.val_zero, pow_zero, pow_one, analyticArray_coe, analyticArray_coe]
    intro n₁ _ hn₁
    rw [zero_sub]
    by_cases h1 : (c : ℕ) < a * p ^ (-n₁).val
    · rw [hφ a c ha (hcb.trans_lt hb) n₁ h1, zero_mul]
    by_cases h2 : (b : ℕ) < c * p ^ (-(-n₁)).val
    · rw [hψ c b (hcb.trans_lt hb) hb _ h2, zero_pow (pow_pos hp.out.pos _).ne', mul_zero]
    have hval : (-n₁).val + (-(-n₁)).val = N0 := by
      have := n₁.val_lt
      rw [neg_neg, ZMod.neg_val, ite_eq_right hn₁]
      omega
    rw [not_lt] at h1 h2
    refine absurd hab (not_lt.2 ?_)
    calc (a : ℕ) * p ^ N0 = a * p ^ (-n₁).val * p ^ (-(-n₁)).val := by
          rw [mul_assoc, ← pow_add, hval]
      _ ≤ c * p ^ (-(-n₁)).val := Nat.mul_le_mul_right _ h1
      _ ≤ b := h2
  rw [Finset.sum_congr rfl step]
  refine (Finset.sum_map _ (⟨fun c ↦ (c : ℕ), PrimeToPNat.coe_injective⟩ : PrimeToPNat p ↪ ℕ)
    fun c ↦ analyticArray p hN φ a c * analyticArray p hN ψ c b).symm.trans ?_
  -- step 2: the terms of index `c` below `a` vanish, and so do those of index divisible by `p`
  refine Finset.sum_congr_of_eq_on_inter (fun c hc hc' ↦ ?_) (fun c hc hc' ↦ ?_) fun _ _ _ ↦ rfl
  · obtain ⟨c, hcb, rfl⟩ := Finset.mem_map.1 hc
    rw [PrimeToPNat.mem_finsetLE] at hcb
    have hca : (c : ℕ) < a := by
      by_contra hca
      exact hc' (Finset.mem_Icc.2 ⟨not_lt.1 hca, hcb⟩)
    exact mul_eq_zero_of_left ((analyticArray_coe p hN φ a c).trans
      (hφ.artinSchreierCoeff_eq_zero_of_lt ha (hcb.trans_lt hb) hca 0)) _
  · have hc0 : c = 0 ∨ p ∣ c := by
      by_contra h
      rw [not_or] at h
      exact hc' (Finset.mem_map.2 ⟨⟨c, Nat.pos_of_ne_zero h.1, h.2⟩,
        PrimeToPNat.mem_finsetLE.2 (Finset.mem_Icc.1 hc).2, rfl⟩)
    rw [analyticArray_eq_zero_of_left p hN ψ hc0, mul_zero]

/-- The coefficients of index `0` of the composite of two admissible endomorphisms `φ` and `ψ`, for
a field `k` with `p ^ N0` elements: the entry of `analyticArray p hN (φ ∘ₗ ψ)` at `a` and `b` with
`b < a * p ^ N0` is the sum, over `c` from `a` to `b`, of the
`analyticArray p hN φ a c * analyticArray p hN ψ c b`
([Abrashkin 2010, Prop. 2.2][Abrashkin2010]). -/
theorem IsAdmissible.analyticArray_comp {φ ψ : V° →ₗ[ZMod p] V°} (hφ : IsAdmissible p hN φ)
    (hψ : IsAdmissible p hN ψ) {a b : ℕ} (hab : b < a * p ^ N0) :
    analyticArray p hN (φ ∘ₗ ψ) a b =
      ∑ c ∈ Finset.Icc a b, analyticArray p hN φ a c * analyticArray p hN ψ c b :=
  _root_.LocalFieldReconstruction.analyticArray_comp (hφ.isAdmissibleBelow (a + b + 1))
    (hψ.isAdmissibleBelow _) hψ.mapsPoleFiltration (by omega) (by omega) hab

/-- For two admissible endomorphisms `φ` and `ψ`, the columns of index `b < p ^ N0` of
`analyticArray p hN (φ ∘ₗ ψ)` are those of the product of the matrices `analyticArray p hN φ` and
`analyticArray p hN ψ`, for a field `k` with `p ^ N0` elements: the entry at `a` and `b` is the sum,
over `c` from `a` to `b`, of the `analyticArray p hN φ a c * analyticArray p hN ψ c b`. In the dual
statement, the map that sends an admissible automorphism f to the endomorphism $f_{an}$ of the paper
is multiplicative modulo the closed subgroups $M^{(v)}$ of the paper of index up to `p ^ N0`, which
the paper states for those of index below `p ^ N0`; the composite `φ ∘ₗ ψ` of the transposes is the
transpose of the paper's product of the two automorphisms, in the same order
([Abrashkin 2010, Cor. 2.3][Abrashkin2010]). -/
theorem IsAdmissible.analyticArray_comp_of_lt_pow {φ ψ : V° →ₗ[ZMod p] V°}
    (hφ : IsAdmissible p hN φ) (hψ : IsAdmissible p hN ψ) {a b : ℕ} (hb : b < p ^ N0) :
    analyticArray p hN (φ ∘ₗ ψ) a b =
      ∑ c ∈ Finset.Icc a b, analyticArray p hN φ a c * analyticArray p hN ψ c b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [analyticArray_eq_zero_of_left p hN _ (Or.inl rfl)]
    exact (Finset.sum_eq_zero fun c _ ↦ by
      rw [analyticArray_eq_zero_of_left p hN _ (Or.inl rfl), zero_mul]).symm
  · exact hφ.analyticArray_comp hψ (hb.trans_le (Nat.le_mul_of_pos_left _ ha))

/-! ## The diagonal of an admissible array -/

/-- The diagonal of the array of an endomorphism `φ` that is admissible below `B` is concentrated at
the index `0`: its coefficients of indices `a`, `a`, `n` with `(a : ℕ) < B` and `n ≠ 0` vanish, for
a field `k` with `p ^ N0` elements. -/
theorem IsAdmissibleBelow.artinSchreierCoeff_self_eq_zero {B : ℕ} {φ : V° →ₗ[ZMod p] V°}
    (h : IsAdmissibleBelow p hN B φ) {a : PrimeToPNat p} (ha : (a : ℕ) < B) {n : ZMod N0}
    (hn : n ≠ 0) : artinSchreierCoeff p hN φ a a n = 0 :=
  h a a ha ha n (lt_mul_of_one_lt_right a.coe_pos
    (Nat.one_lt_pow (by rwa [ne_eq, ZMod.val_eq_zero, neg_eq_zero]) hp.out.one_lt))

/-- The diagonal coefficients of index `0` of an injective endomorphism `φ` that is admissible below
`B` and preserves the pole filtration do not vanish: `artinSchreierCoeff p hN φ a a 0 ≠ 0` for
`(a : ℕ) < B`, for a field `k` with `p ^ N0` elements. The paper asserts this, without proof, for
the admissible automorphisms; the truncated form needs only the three hypotheses on `φ`
([Abrashkin 2010, §2.3][Abrashkin2010]). -/
theorem IsAdmissibleBelow.artinSchreierCoeff_self_ne_zero {B : ℕ} {φ : V° →ₗ[ZMod p] V°}
    (h : IsAdmissibleBelow p hN B φ) (h' : MapsPoleFiltration p φ) (hinj : Function.Injective φ)
    {a : PrimeToPNat p} (ha : (a : ℕ) < B) : artinSchreierCoeff p hN φ a a 0 ≠ 0 := by
  intro h0
  have hzero (n : ZMod N0) : artinSchreierCoeff p hN φ a a n = 0 := by
    rcases eq_or_ne n 0 with rfl | hn
    · exact h0
    · exact h.artinSchreierCoeff_self_eq_zero ha hn
  -- the diagonal block of index `a` is injective, so it does not send `0` and `1` to `0`
  exact zero_ne_one (injective_sum_artinSchreierCoeff_self p hN h' hinj a (a₁ := 0) (a₂ := 1)
    (by simp only [hzero, zero_mul, Finset.sum_const_zero]))

/-- The diagonal of the array of an admissible endomorphism `φ` is concentrated at the index `0`:
its coefficients of indices `a`, `a`, `n` with `n ≠ 0` vanish, for a field `k` with `p ^ N0`
elements ([Abrashkin 2010, §2.3][Abrashkin2010]). -/
theorem IsAdmissible.artinSchreierCoeff_self_eq_zero {φ : V° →ₗ[ZMod p] V°}
    (h : IsAdmissible p hN φ) (a : PrimeToPNat p) {n : ZMod N0} (hn : n ≠ 0) :
    artinSchreierCoeff p hN φ a a n = 0 :=
  (h.isAdmissibleBelow (a + 1)).artinSchreierCoeff_self_eq_zero (Nat.lt_succ_self _) hn

/-- The diagonal coefficients `artinSchreierCoeff p hN φ a a 0` of an injective admissible
endomorphism `φ` do not vanish, for a field `k` with `p ^ N0` elements
([Abrashkin 2010, §2.3][Abrashkin2010]). -/
theorem IsAdmissible.artinSchreierCoeff_self_ne_zero {φ : V° →ₗ[ZMod p] V°}
    (h : IsAdmissible p hN φ) (hinj : Function.Injective φ) (a : PrimeToPNat p) :
    artinSchreierCoeff p hN φ a a 0 ≠ 0 :=
  (h.isAdmissibleBelow (a + 1)).artinSchreierCoeff_self_ne_zero h.mapsPoleFiltration hinj
    (Nat.lt_succ_self _)

/-! ## Inverses -/

/-- The inverse of a linear automorphism `e` that is admissible below `B` and preserves the pole
filtration is admissible below `B`, for a field `k` with `p ^ N0` elements: on the finite set
`polarPoleSubmodule p (B - 1)`, which `e` permutes, `e.symm` is a power of `e`. -/
theorem IsAdmissibleBelow.symm {B : ℕ} (e : V° ≃ₗ[ZMod p] V°)
    (he : IsAdmissibleBelow p hN B (e : V° →ₗ[ZMod p] V°))
    (he' : MapsPoleFiltration p (e : V° →ₗ[ZMod p] V°)) :
    IsAdmissibleBelow p hN B (e.symm : V° →ₗ[ZMod p] V°) := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, ∀ w ∈ polarPoleSubmodule (k := k) p (B - 1),
      (e.symm : V° →ₗ[ZMod p] V°) w = ((e : V° →ₗ[ZMod p] V°) ^ j) w := by
    have := finite_polarPoleSubmodule (k := k) p (B - 1)
    -- the permutation `π` that `e` induces on the classes with poles of order at most `B - 1`
    have hinj : Function.Injective fun w : polarPoleSubmodule (k := k) p (B - 1) ↦
        (⟨e w, he' _ _ w.property⟩ : polarPoleSubmodule (k := k) p (B - 1)) :=
      fun v w h ↦ Subtype.ext (e.injective (congrArg Subtype.val h))
    let π : Equiv.Perm (polarPoleSubmodule (k := k) p (B - 1)) :=
      Equiv.ofBijective _ ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩
    have hπ (j : ℕ) (w : polarPoleSubmodule (k := k) p (B - 1)) :
        ((π ^ j) w : V°) = ((e : V° →ₗ[ZMod p] V°) ^ j) w := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, mul_apply_eq_comp, ← ih]
        rfl
    -- `π` has finite order, and `e.symm` is the power of `e` of exponent one less
    refine ⟨orderOf π - 1, fun w hw ↦ e.injective ?_⟩
    have h1 := hπ (orderOf π) ⟨w, hw⟩
    rw [pow_orderOf_eq_one, Equiv.Perm.one_apply] at h1
    rw [LinearEquiv.coe_toLinearMap, e.apply_symm_apply]
    calc w = ((e : V° →ₗ[ZMod p] V°) ^ (orderOf π - 1 + 1)) w := by
          rw [Nat.sub_add_cancel (orderOf_pos π)]
          exact h1
      _ = e (((e : V° →ₗ[ZMod p] V°) ^ (orderOf π - 1)) w) := by
          rw [pow_succ', mul_apply_eq_comp]
          rfl
  intro a b ha hb n hba
  rw [artinSchreierCoeff_congr p hN
    (fun y ↦ hj _ (polarQuotientMonomial_mem p (Nat.le_sub_one_of_lt hb) y)) a n]
  exact (he.pow he' j).1 a b ha hb n hba

/-- The inverse of an admissible linear automorphism `e` is admissible, for a field `k` with
`p ^ N0` elements. The paper asserts, without proof, the dual statement that the admissible
automorphisms are closed under inverses ([Abrashkin 2010, §2.3][Abrashkin2010]). -/
theorem IsAdmissible.symm (e : V° ≃ₗ[ZMod p] V°)
    (he : IsAdmissible p hN (e : V° →ₗ[ZMod p] V°)) :
    IsAdmissible p hN (e.symm : V° →ₗ[ZMod p] V°) :=
  isAdmissible_iff_forall_isAdmissibleBelow.2 fun B ↦
    IsAdmissibleBelow.symm e (he.isAdmissibleBelow B) he.mapsPoleFiltration

/-! ## The group of admissible automorphisms -/

variable (p hN) in
/-- The group of the admissible `ZMod p`-linear automorphisms of the quotient of `k⸨X⸩` by the image
of the Artin–Schreier map and the power series, for a field `k` with `p ^ N0` elements.
Transposition is an isomorphism onto it from the group of admissible automorphisms of the
abelianized inertia group modulo `p` of the maximal `p`-extension of `k⸨X⸩`, with the paper's
product, in which composites are written from left to right
([Abrashkin 2010, §2.3][Abrashkin2010]). -/
def admissibleSubgroup : Subgroup (V° ≃ₗ[ZMod p] V°) where
  carrier := {e | IsAdmissible p hN (e : V° →ₗ[ZMod p] V°)}
  mul_mem' h₁ h₂ := h₁.comp h₂
  one_mem' := isAdmissible_id p hN
  inv_mem' h := IsAdmissible.symm _ h

/-- A linear automorphism `e` lies in `admissibleSubgroup p hN` if and only if it is admissible. -/
@[simp]
theorem mem_admissibleSubgroup {e : V° ≃ₗ[ZMod p] V°} :
    e ∈ admissibleSubgroup p hN ↔ IsAdmissible p hN (e : V° →ₗ[ZMod p] V°) :=
  Iff.rfl

end LocalFieldReconstruction
