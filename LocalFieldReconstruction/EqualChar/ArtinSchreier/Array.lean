module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.ArtinSchreier.FiniteField

/-!
# The coefficient arrays of linear maps on the Artin–Schreier quotient

Let `k` be a perfect field of characteristic `p`. The classes of `k⸨X⸩` modulo the sum of the image
of the Artin–Schreier map and the power series `integralPart k` correspond to the finitely supported
families of coefficients indexed by the positive integers prime to `p`, through
`polarQuotientEquiv p`. This file names the two halves of that correspondence on the quotient
`ArtinSchreierPolarQuotient k⸨X⸩ p (integralPart k)`: the coordinate `polarQuotientCoord p a` of
index `a`, and the class `polarQuotientMonomial p b x` of the monomial `single (-(b : ℤ)) x`. The
quotient is filtered by the order of the poles: `polarPoleSubmodule p n` consists of the classes of
the Laurent series with poles of order at most `n`, those whose coordinates of index above `n`
vanish.

Let now `k` be finite, with `p ^ N0` elements, and let `φ` be a `ZMod p`-linear endomorphism of the
quotient. For indices `a` and `b`, the map that sends `y : k` to the coordinate of index `a` of
`φ (polarQuotientMonomial p b y)` is `ZMod p`-linear, so it is a combination of the powers of the
Frobenius of `k`, with unique coefficients `artinSchreierCoeff p hN φ a b n` for `n : ZMod N0`: it
sends `y` to the sum of the `artinSchreierCoeff p hN φ a b n * y ^ p ^ n.val`. When `φ` is the
transpose of a continuous automorphism f of the abelianized inertia group modulo `p` of the maximal
`p`-extension of `k⸨X⸩`, these are the paper's coefficients $\alpha_{abn} (f)$ of that automorphism
([Abrashkin 2010, §2.3][Abrashkin2010]). The array of a composite is the product of the arrays, as
matrices whose entries are twisted by the Frobenius; an endomorphism preserves the pole filtration
if and only if its array is triangular; and each diagonal block of the array of an injective such
endomorphism is injective, as an additive map from `k` to itself.

## Main definitions

* `LocalFieldReconstruction.polarQuotientCoord p a`,
  `LocalFieldReconstruction.polarQuotientMonomial p b`: the coordinate of index `a` of a class, and
  the classes of the monomials of order `-(b : ℤ)`.
* `LocalFieldReconstruction.polarPoleSubmodule p n`: the classes of the Laurent series with poles of
  order at most `n`.
* `LocalFieldReconstruction.MapsPoleFiltration p φ`: `φ` maps every `polarPoleSubmodule p n` into
  itself.
* `LocalFieldReconstruction.artinSchreierCoeff p hN φ a b n`: the array of coefficients of `φ`.
* `LocalFieldReconstruction.analyticArray p hN φ`: the coefficients
  `artinSchreierCoeff p hN φ a b 0` of the array of `φ`, as a matrix indexed by `ℕ`.

## Main statements

* `LocalFieldReconstruction.polarQuotientCoord_apply_monomial`,
  `LocalFieldReconstruction.artinSchreierCoeff_eq_of_forall`: the expansion that defines the array
  of `φ`, and the uniqueness of its coefficients.
* `LocalFieldReconstruction.artinSchreierCoeff_comp`: the array of a composite.
* `LocalFieldReconstruction.mapsPoleFiltration_iff`: `φ` preserves the pole filtration if and only
  if its array is triangular.
* `LocalFieldReconstruction.injective_sum_artinSchreierCoeff_self`: each diagonal block of the array
  of an injective `φ` that preserves the pole filtration is injective, as an additive map from `k`
  to itself.

## Implementation notes

* The abelianized inertia group modulo `p` of the maximal `p`-extension of `k⸨X⸩` is, in the paper,
  the image of the inertia subgroup in the abelianization of the Galois group of that extension,
  modulo `p` ([Abrashkin 2010, §2][Abrashkin2010]). It is the dual of
  `ArtinSchreierPolarQuotient k⸨X⸩ p (integralPart k)` over `ZMod p`, by Artin–Schreier theory. This
  file never mentions that group: an endomorphism of it is represented by its transpose `φ`, and its
  closed subgroup $M^{(n + 1)}$ of the paper by the subspace `polarPoleSubmodule p n` that it
  annihilates.
* The paper writes its composites from left to right ([Abrashkin 2010, p.3][Abrashkin2010]), and
  transposition reverses composites, so that the array of the paper's product of f and g is the
  array of the composite `φ ∘ₗ ψ` of their transposes `φ` and `ψ`, in the same order.
* The quotient by the power series, and not only by the image of the Artin–Schreier map, is what
  makes `LocalFieldReconstruction.artinSchreierCoeff_comp` hold for all `φ` and `ψ`: on the quotient
  by that image alone, the class of a constant has no coordinates, and the formula would need `φ` to
  preserve the classes of the constants.
* The arrays are indexed by `n : ZMod N0`, since the indices of a composite add up, and the power of
  the Frobenius of index `n` is `fun y : k ↦ y ^ p ^ n.val`. The coefficients given by
  `frobeniusCoeff p N0 hN`, which define them, are indexed by `Fin N0`.
* `analyticArray p hN φ` is extended by `0` to the indices that are zero or divisible by `p`, so
  that it can be compared with arrays of coefficients of power series, which are indexed by `ℕ`.
* The `ZMod p`-algebra structure of `k` is a variable `[Algebra (ZMod p) k]`, as in
  `LocalFieldReconstruction.EqualChar.ArtinSchreier.FiniteField`.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

open HahnSeries LaurentSeries
open scoped LaurentSeries PowerSeries

namespace LocalFieldReconstruction

/-! ## The indices below a bound -/

/-- The finite set of the positive integers prime to `p` that are at most `n`. -/
def PrimeToPNat.finsetLE (p n : ℕ) : Finset (PrimeToPNat p) :=
  (PrimeToPNat.finite_setOf_le p n).toFinset

/-- `a` lies in `PrimeToPNat.finsetLE p n` if and only if `(a : ℕ) ≤ n`. -/
@[simp]
theorem PrimeToPNat.mem_finsetLE {p n : ℕ} {a : PrimeToPNat p} :
    a ∈ PrimeToPNat.finsetLE p n ↔ (a : ℕ) ≤ n := by
  simp [PrimeToPNat.finsetLE]

/-!
## Coordinates and monomials on the quotient

In this section and the next, `k` is a perfect field of characteristic `p`.
-/

section Coordinates

variable {k : Type*} [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p] [PerfectRing k p]

local notation "V°" => ArtinSchreierPolarQuotient k⸨X⸩ p (integralPart k)

/-- The coordinate of index `a` of a class of `k⸨X⸩` modulo the image of the Artin–Schreier map and
the power series: the coefficient of `single (-(a : ℤ)) 1` in its normal form. The composites of
these coordinates with the powers of the Frobenius of a finite field `k` are the free generators
$D_{an}$ of the abelianized inertia group modulo `p` of the maximal `p`-extension of `k⸨X⸩`, with
scalars extended to `k` ([Abrashkin 2010, §2.2][Abrashkin2010]). -/
def polarQuotientCoord (a : PrimeToPNat p) : V° →+ k :=
  (FunLike.evalAddMonoidHom (PrimeToPNat p →₀ k) a).comp (polarQuotientEquiv p).symm.toAddMonoidHom

/-- The coordinate of index `a` of `v` is the value at `a` of `(polarQuotientEquiv p).symm v`. -/
theorem polarQuotientCoord_apply (a : PrimeToPNat p) (v : V°) :
    polarQuotientCoord p a v = (polarQuotientEquiv p).symm v a := rfl

/-- The coordinate of index `a` of the class of `z` is `artinSchreierCoord p a z`. -/
@[simp]
theorem polarQuotientCoord_mk (a : PrimeToPNat p) (z : k⸨X⸩) :
    polarQuotientCoord p a (ArtinSchreierPolarQuotient.mk p (integralPart k) z) =
      artinSchreierCoord p a z := rfl

/-- The class of the monomial `single (-(b : ℤ)) x` modulo the image of the Artin–Schreier map and
the power series, as an additive map in `x`. -/
def polarQuotientMonomial (b : PrimeToPNat p) : k →+ V° :=
  (polarQuotientEquiv p).toAddMonoidHom.comp (Finsupp.singleAddHom b)

/-- `polarQuotientMonomial p b x` is the class of `single (-(b : ℤ)) x`. -/
theorem polarQuotientMonomial_apply (b : PrimeToPNat p) (x : k) :
    polarQuotientMonomial p b x =
      ArtinSchreierPolarQuotient.mk p (integralPart k) (single (-(b : ℤ)) x) :=
  polarQuotientEquiv_single p b x

/-- The coordinate of index `a` of the class of `single (-(b : ℤ)) x` is `x` if `a = b`, and `0`
otherwise. -/
@[simp]
theorem polarQuotientCoord_monomial (a b : PrimeToPNat p) (x : k) :
    polarQuotientCoord p a (polarQuotientMonomial p b x) = if a = b then x else 0 := by
  rw [polarQuotientMonomial_apply, polarQuotientCoord_mk, artinSchreierCoord_single]

/-- Two classes with the same coordinates are equal. -/
theorem polarQuotientCoord_injective {v w : V°}
    (h : ∀ a, polarQuotientCoord p a v = polarQuotientCoord p a w) : v = w :=
  (polarQuotientEquiv p).symm.injective (Finsupp.ext h)

/-- A class `v` whose coordinates vanish outside a finite set `S` of indices is the sum, over `b` in
`S`, of the classes of the monomials `single (-(b : ℤ)) (polarQuotientCoord p b v)`. -/
theorem eq_sum_polarQuotientMonomial (v : V°) (S : Finset (PrimeToPNat p))
    (hS : ∀ b ∉ S, polarQuotientCoord p b v = 0) :
    v = ∑ b ∈ S, polarQuotientMonomial p b (polarQuotientCoord p b v) := by
  refine polarQuotientCoord_injective p fun a ↦ ?_
  simp only [map_sum, polarQuotientCoord_monomial, Finset.sum_ite_eq]
  split_ifs with ha
  · rfl
  · exact hS a ha

/-! ## The pole filtration -/

/-- The classes, modulo the image of the Artin–Schreier map and the power series, of the Laurent
series with poles of order at most `n`: the classes whose coordinates of index `a` with `n < a`
vanish. In the duality with the abelianized inertia group modulo `p` of the maximal `p`-extension of
`k⸨X⸩`, for a finite field `k`, the annihilator of `polarPoleSubmodule p n` is the closed subgroup
$M^{(n + 1)}$ of the paper: the one that the free generators whose first index is above `n` span
topologically, once the scalars are extended to `k` ([Abrashkin 2010, §2.3][Abrashkin2010]). -/
def polarPoleSubmodule (n : ℕ) : Submodule (ZMod p) V° where
  carrier := {v | ∀ a : PrimeToPNat p, n < (a : ℕ) → polarQuotientCoord p a v = 0}
  add_mem' {v w} hv hw a ha := by rw [map_add, hv a ha, hw a ha, add_zero]
  zero_mem' _ _ := map_zero _
  smul_mem' c v hv a ha := by
    have : NeZero p := ⟨hp.out.ne_zero⟩
    rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, map_nsmul, hv a ha, smul_zero]

variable {p} in
/-- `v` lies in `polarPoleSubmodule p n` if and only if its coordinates of index `a` with `n < a`
vanish. -/
theorem mem_polarPoleSubmodule_iff {n : ℕ} {v : V°} :
    v ∈ polarPoleSubmodule p n ↔ ∀ a : PrimeToPNat p, n < (a : ℕ) → polarQuotientCoord p a v = 0 :=
  Iff.rfl

/-- `v` lies in `polarPoleSubmodule p n` if and only if it is the class of a Laurent series `z` with
poles of order at most `n`, one whose coefficients of index below `-(n : ℤ)` vanish. -/
theorem mem_polarPoleSubmodule_iff_exists {n : ℕ} (v : V°) :
    v ∈ polarPoleSubmodule p n ↔ ∃ z : k⸨X⸩, (∀ j < -(n : ℤ), z.coeff j = 0) ∧
      ArtinSchreierPolarQuotient.mk p (integralPart k) z = v := by
  constructor
  · intro hv
    refine ⟨polarSum p ((polarQuotientEquiv p).symm v), fun j hj ↦ ?_,
      (polarQuotientEquiv p).apply_symm_apply v⟩
    rw [polarSum_apply, Finsupp.sum, HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun a ha ↦ HahnSeries.coeff_single_of_ne ?_
    have : (a : ℕ) ≤ n := not_lt.1 fun hna ↦ Finsupp.mem_support_iff.1 ha (hv a hna)
    omega
  · rintro ⟨z, hz, rfl⟩ a ha
    rw [polarQuotientCoord_mk]
    refine artinSchreierCoord_eq_zero_of_forall p a fun s ↦ hz _ ?_
    have h : ((n : ℕ) : ℤ) < ((a * p ^ s : ℕ) : ℤ) := by
      exact_mod_cast ha.trans_le (Nat.le_mul_of_pos_right _ (pow_pos hp.out.pos s))
    exact neg_lt_neg h

/-- The class of `single (-(b : ℤ)) x` lies in `polarPoleSubmodule p n` when `(b : ℕ) ≤ n`. -/
theorem polarQuotientMonomial_mem {b : PrimeToPNat p} {n : ℕ} (hb : (b : ℕ) ≤ n) (x : k) :
    polarQuotientMonomial p b x ∈ polarPoleSubmodule p n := fun a ha ↦ by
  rw [polarQuotientCoord_monomial, ite_eq_right]
  rintro rfl
  omega

/-- The pole filtration is increasing. -/
theorem polarPoleSubmodule_mono : Monotone (polarPoleSubmodule (k := k) p) :=
  fun _ _ hmn _ hv a ha ↦ hv a (hmn.trans_lt ha)

/-- Over a finite field `k`, the classes of the Laurent series with poles of order at most `n` form
a finite set. -/
theorem finite_polarPoleSubmodule [Finite k] (n : ℕ) :
    Finite (polarPoleSubmodule (k := k) p n) := by
  have : Finite {a : PrimeToPNat p // (a : ℕ) ≤ n} := (PrimeToPNat.finite_setOf_le p n).to_subtype
  refine Finite.of_injective
    (fun (v : polarPoleSubmodule (k := k) p n) (a : {a : PrimeToPNat p // (a : ℕ) ≤ n}) ↦
      polarQuotientCoord p a.val v.val)
    fun v w h ↦ Subtype.ext (polarQuotientCoord_injective p fun a ↦ ?_)
  by_cases ha : (a : ℕ) ≤ n
  · exact congrFun h ⟨a, ha⟩
  · rw [v.property a (not_le.1 ha), w.property a (not_le.1 ha)]

/-- A `ZMod p`-linear endomorphism `φ` of the quotient of `k⸨X⸩` by the image of the Artin–Schreier
map and the power series preserves the pole filtration: it maps `polarPoleSubmodule p n` into itself
for every `n`. For the transpose `φ` of an endomorphism f of the abelianized inertia group modulo
`p` of the maximal `p`-extension of `k⸨X⸩`, it says that f preserves the image of the ramification
filtration ([Abrashkin 2010, §2.3][Abrashkin2010]). -/
def MapsPoleFiltration (φ : V° →ₗ[ZMod p] V°) : Prop :=
  ∀ n, ∀ v ∈ polarPoleSubmodule p n, φ v ∈ polarPoleSubmodule p n

/-- The identity preserves the pole filtration. -/
theorem mapsPoleFiltration_id : MapsPoleFiltration p (LinearMap.id : V° →ₗ[ZMod p] V°) :=
  fun _ _ hv ↦ hv

variable {p}

/-- The composite of two endomorphisms that preserve the pole filtration preserves it. -/
theorem MapsPoleFiltration.comp {φ ψ : V° →ₗ[ZMod p] V°} (hφ : MapsPoleFiltration p φ)
    (hψ : MapsPoleFiltration p ψ) : MapsPoleFiltration p (φ ∘ₗ ψ) :=
  fun n v hv ↦ hφ n _ (hψ n v hv)

/-- Over a finite field `k`, an injective endomorphism `φ` that preserves the pole filtration maps
each `polarPoleSubmodule p n` onto itself. -/
theorem MapsPoleFiltration.surjOn [Finite k] {φ : V° →ₗ[ZMod p] V°} (h : MapsPoleFiltration p φ)
    (hinj : Function.Injective φ) (n : ℕ) :
    Set.SurjOn φ (polarPoleSubmodule (k := k) p n) (polarPoleSubmodule (k := k) p n) := by
  have := finite_polarPoleSubmodule (k := k) p n
  exact (((Set.toFinite (polarPoleSubmodule (k := k) p n : Set V°)).injOn_iff_bijOn_of_mapsTo
    fun v hv ↦ h n v hv).1 hinj.injOn).surjOn

/-- Over a finite field `k`, the inverse of a linear automorphism `e` that preserves the pole
filtration preserves it. -/
theorem MapsPoleFiltration.symm [Finite k] (e : V° ≃ₗ[ZMod p] V°)
    (h : MapsPoleFiltration p (e : V° →ₗ[ZMod p] V°)) :
    MapsPoleFiltration p (e.symm : V° →ₗ[ZMod p] V°) := fun n v hv ↦ by
  obtain ⟨w, hw, rfl⟩ := h.surjOn e.injective n hv
  rw [LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, e.symm_apply_apply]
  exact hw

end Coordinates

/-!
## The array of coefficients of a linear map

From here on, `k` is a finite field of characteristic `p` with `p ^ N0` elements, a vector space
over `ZMod p`.
-/

section Array

variable {k : Type*} [Field k] [Finite k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
  [Algebra (ZMod p) k] {N0 : ℕ} (hN : Nat.card k = p ^ N0) [NeZero N0]

local notation "V°" => ArtinSchreierPolarQuotient k⸨X⸩ p (integralPart k)

include hN in
omit hp [CharP k p] [Algebra (ZMod p) k] [NeZero N0] in
/-- In a field `k` with `p ^ N0` elements, `x ^ p ^ j` depends only on the class `n` of `j` modulo
`N0`. -/
theorem pow_pow_eq_pow_pow_val (x : k) {j : ℕ} {n : ZMod N0} (h : (j : ZMod N0) = n) :
    x ^ p ^ j = x ^ p ^ n.val := by
  have : Fintype k := Fintype.ofFinite k
  have hx (q : ℕ) : x ^ (p ^ N0) ^ q = x := by
    rw [← hN, Nat.card_eq_fintype_card, FiniteField.pow_card_pow]
  subst h
  rw [ZMod.val_natCast]
  conv_lhs => rw [← Nat.div_add_mod j N0, _root_.pow_add, _root_.pow_mul, _root_.pow_mul, hx]

include hN in
omit hp [CharP k p] [Algebra (ZMod p) k] [NeZero N0] in
/-- A field with `p ^ N0` elements has `N0 ≠ 0`. -/
private theorem neZero_of_natCard_eq_pow : NeZero N0 :=
  ⟨fun h0 ↦ (Finite.one_lt_card (α := k)).ne' (by rw [hN, h0, pow_zero])⟩

include hN in
omit hp [CharP k p] [Algebra (ZMod p) k] [NeZero N0] in
/-- In a field `k` with `p ^ N0` elements, the powers of the Frobenius of index `m` and
`n : ZMod N0` compose to the power of index `m + n`. -/
theorem pow_pow_val_pow_pow_val (x : k) (m n : ZMod N0) :
    (x ^ p ^ m.val) ^ p ^ n.val = x ^ p ^ (m + n).val := by
  have := neZero_of_natCard_eq_pow p hN
  rw [← _root_.pow_mul, ← _root_.pow_add]
  exact pow_pow_eq_pow_pow_val p hN x
    (by rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val])

include hN in
omit [Algebra (ZMod p) k] [NeZero N0] in
/-- In a field `k` with `p ^ N0` elements, the inverse of the `s`-th power of the Frobenius is its
power of index `-(s : ZMod N0)`. -/
theorem iterateFrobeniusEquiv_symm_apply_eq (s : ℕ) (y : k) :
    (iterateFrobeniusEquiv k p s).symm y = y ^ p ^ (-(s : ZMod N0)).val := by
  have := neZero_of_natCard_eq_pow p hN
  apply (iterateFrobeniusEquiv k p s).injective
  rw [RingEquiv.apply_symm_apply, iterateFrobeniusEquiv_def, ← _root_.pow_mul, ← _root_.pow_add,
    pow_pow_eq_pow_pow_val p hN y (j := (-(s : ZMod N0)).val + s) (n := 0)
      (by rw [Nat.cast_add, ZMod.natCast_zmod_val, neg_add_cancel]),
    ZMod.val_zero, pow_zero, pow_one]

include hN in
omit [Algebra (ZMod p) k] [NeZero N0] in
/-- In a field `k` with `p ^ N0` elements, the `s`-th iterate of the inverse of the Frobenius is the
power of the Frobenius of index `-(s : ZMod N0)`. -/
theorem iterate_frobeniusEquiv_symm_apply_eq (s : ℕ) (y : k) :
    (frobeniusEquiv k p).symm^[s] y = y ^ p ^ (-(s : ZMod N0)).val := by
  rw [← iterateFrobeniusEquiv_symm_apply_eq p hN]
  apply (iterateFrobeniusEquiv k p s).injective
  rw [RingEquiv.apply_symm_apply, iterateFrobeniusEquiv_def, iterate_frobeniusEquiv_symm_pow_p_pow]

/-- A sum over `Fin N0` is the sum over `ZMod N0` of the terms of index `n.val`. -/
private theorem sum_fin_eq_sum_zmod {M : Type*} [AddCommMonoid M] (f : Fin N0 → M) :
    ∑ i, f i = ∑ n : ZMod N0, f ⟨n.val, n.val_lt⟩ :=
  (Fintype.sum_equiv
    { toFun := fun n : ZMod N0 ↦ (⟨n.val, n.val_lt⟩ : Fin N0)
      invFun := fun i ↦ ((i : ℕ) : ZMod N0)
      left_inv := fun n ↦ ZMod.natCast_zmod_val n
      right_inv := fun i ↦ Fin.ext (ZMod.val_cast_of_lt i.isLt) } _ _ fun _ ↦ rfl).symm

/-- The array of coefficients of a `ZMod p`-linear endomorphism `φ` of the quotient of `k⸨X⸩` by the
image of the Artin–Schreier map and the power series, for a field `k` with `p ^ N0` elements: the
coefficient of `fun y : k ↦ y ^ p ^ n.val` in the expansion, in the powers of the Frobenius, of the
map that sends `y : k` to the coordinate of index `a` of `φ (polarQuotientMonomial p b y)`. For the
transpose `φ` of a continuous automorphism f of the abelianized inertia group modulo `p` of the
maximal `p`-extension of `k⸨X⸩`, this is the paper's coefficient $\alpha_{abn} (f)$, the one of the
free generator of indices `b` and `n` in the image under f of the free generator of indices `a` and
`0`; the convention that it vanishes when `p` divides one of the two indices is built into the type
of `a` and `b` ([Abrashkin 2010, §2.3][Abrashkin2010]). -/
def artinSchreierCoeff (φ : V° →ₗ[ZMod p] V°) (a b : PrimeToPNat p) (n : ZMod N0) : k :=
  frobeniusCoeff p N0 hN (((polarQuotientCoord p a).comp
    (φ.toAddMonoidHom.comp (polarQuotientMonomial p b))).toZModLinearMap p) ⟨n.val, n.val_lt⟩

/-- The array of `φ` through any `ZMod p`-linear map `L` from `k` to itself that sends `y` to the
coordinate of index `a` of `φ (polarQuotientMonomial p b y)`: `artinSchreierCoeff p hN φ a b n` is
the coefficient of index `n.val` of `L` in the powers of the Frobenius, for a field `k` with
`p ^ N0` elements. -/
theorem artinSchreierCoeff_eq_frobeniusCoeff {φ : V° →ₗ[ZMod p] V°} {a b : PrimeToPNat p}
    (L : k →ₗ[ZMod p] k)
    (h : ∀ y, L y = polarQuotientCoord p a (φ (polarQuotientMonomial p b y))) (n : ZMod N0) :
    artinSchreierCoeff p hN φ a b n = frobeniusCoeff p N0 hN L ⟨n.val, n.val_lt⟩ :=
  congrArg (frobeniusCoeff p N0 hN · ⟨n.val, n.val_lt⟩) (LinearMap.ext fun y ↦ (h y).symm)

/-- The coordinate of index `a` of the image under `φ` of the class of `single (-(b : ℤ)) y` is the
sum of the `artinSchreierCoeff p hN φ a b n * y ^ p ^ n.val` over `n : ZMod N0`, for a field `k`
with `p ^ N0` elements. -/
theorem polarQuotientCoord_apply_monomial (φ : V° →ₗ[ZMod p] V°) (a b : PrimeToPNat p) (y : k) :
    polarQuotientCoord p a (φ (polarQuotientMonomial p b y)) =
      ∑ n : ZMod N0, artinSchreierCoeff p hN φ a b n * y ^ p ^ n.val :=
  (eq_sum_frobeniusCoeff_self p N0 hN (((polarQuotientCoord p a).comp
    (φ.toAddMonoidHom.comp (polarQuotientMonomial p b))).toZModLinearMap p) y).trans
    (sum_fin_eq_sum_zmod (M := k) _)

/-- The coefficients of the array of `φ` are unique: if the coordinate of index `a` of the image
under `φ` of the class of `single (-(b : ℤ)) y` is the sum of the `c n * y ^ p ^ n.val` over
`n : ZMod N0` for every `y : k`, then `artinSchreierCoeff p hN φ a b n = c n`, for a field `k` with
`p ^ N0` elements. -/
theorem artinSchreierCoeff_eq_of_forall {φ : V° →ₗ[ZMod p] V°} {a b : PrimeToPNat p}
    (c : ZMod N0 → k) (h : ∀ y, polarQuotientCoord p a (φ (polarQuotientMonomial p b y)) =
      ∑ n, c n * y ^ p ^ n.val) (n : ZMod N0) : artinSchreierCoeff p hN φ a b n = c n := by
  have key := frobeniusCoeff_unique_self p N0 hN (φ := ((polarQuotientCoord p a).comp
    (φ.toAddMonoidHom.comp (polarQuotientMonomial p b))).toZModLinearMap p)
    (fun i : Fin N0 ↦ c ((i : ℕ) : ZMod N0)) fun y ↦ by
      rw [sum_fin_eq_sum_zmod]
      simp only [ZMod.natCast_zmod_val]
      exact h y
  have := congrFun key ⟨n.val, n.val_lt⟩
  simp only [ZMod.natCast_zmod_val] at this
  exact this.symm

/-- The coefficients `artinSchreierCoeff p hN φ a b n` depend only on the values of `φ` at the
classes of the monomials `single (-(b : ℤ)) y`: two endomorphisms `φ₁` and `φ₂` that agree on these
classes have the same coefficients of second index `b`, for a field `k` with `p ^ N0` elements. -/
theorem artinSchreierCoeff_congr {φ₁ φ₂ : V° →ₗ[ZMod p] V°} {b : PrimeToPNat p}
    (h : ∀ y, φ₁ (polarQuotientMonomial p b y) = φ₂ (polarQuotientMonomial p b y))
    (a : PrimeToPNat p) (n : ZMod N0) :
    artinSchreierCoeff p hN φ₁ a b n = artinSchreierCoeff p hN φ₂ a b n :=
  artinSchreierCoeff_eq_of_forall p hN _
    (fun y ↦ by rw [h y, polarQuotientCoord_apply_monomial p hN]) n

/-- The array of the identity is `1` at the indices `a = b` and `n = 0`, and `0` elsewhere, for a
field `k` with `p ^ N0` elements. -/
theorem artinSchreierCoeff_id (a b : PrimeToPNat p) (n : ZMod N0) :
    artinSchreierCoeff p hN (LinearMap.id : V° →ₗ[ZMod p] V°) a b n =
      if a = b ∧ n = 0 then 1 else 0 := by
  refine artinSchreierCoeff_eq_of_forall p hN (fun n ↦ if a = b ∧ n = 0 then 1 else 0)
    (fun y ↦ ?_) n
  rw [LinearMap.id_apply, polarQuotientCoord_monomial]
  by_cases hab : a = b <;> simp [hab]

/-- The array of the zero map vanishes, for a field `k` with `p ^ N0` elements. -/
theorem artinSchreierCoeff_zero (a b : PrimeToPNat p) (n : ZMod N0) :
    artinSchreierCoeff p hN (0 : V° →ₗ[ZMod p] V°) a b n = 0 :=
  artinSchreierCoeff_eq_of_forall p hN (fun _ ↦ 0) (fun y ↦ by simp) n

/-- The array of a sum is the sum of the arrays, for a field `k` with `p ^ N0` elements. -/
theorem artinSchreierCoeff_add (φ ψ : V° →ₗ[ZMod p] V°) (a b : PrimeToPNat p) (n : ZMod N0) :
    artinSchreierCoeff p hN (φ + ψ) a b n =
      artinSchreierCoeff p hN φ a b n + artinSchreierCoeff p hN ψ a b n :=
  artinSchreierCoeff_eq_of_forall p hN
    (fun n ↦ artinSchreierCoeff p hN φ a b n + artinSchreierCoeff p hN ψ a b n)
    (fun y ↦ by
      simp only [LinearMap.add_apply, map_add, polarQuotientCoord_apply_monomial p hN, add_mul,
        Finset.sum_add_distrib]) n

/-! ## The array of a composite -/

/-- The coordinates of `φ v` through the array of `φ`: when the coordinates of `v` vanish outside a
finite set `S` of indices, the coordinate of index `a` of `φ v` is the sum, over `b` in `S` and
`n : ZMod N0`, of the `artinSchreierCoeff p hN φ a b n * polarQuotientCoord p b v ^ p ^ n.val`, for
a field `k` with `p ^ N0` elements. -/
theorem polarQuotientCoord_apply_eq_sum (φ : V° →ₗ[ZMod p] V°) (v : V°)
    (S : Finset (PrimeToPNat p)) (hS : ∀ b ∉ S, polarQuotientCoord p b v = 0)
    (a : PrimeToPNat p) :
    polarQuotientCoord p a (φ v) = ∑ b ∈ S, ∑ n : ZMod N0,
      artinSchreierCoeff p hN φ a b n * polarQuotientCoord p b v ^ p ^ n.val := by
  conv_lhs => rw [eq_sum_polarQuotientMonomial p v S hS, map_sum, map_sum]
  exact Finset.sum_congr rfl fun b _ ↦ polarQuotientCoord_apply_monomial p hN φ a b _

/-- The coefficients `artinSchreierCoeff p hN ψ c b n` of second index `b` vanish for all first
indices `c` outside some finite set, for a field `k` with `p ^ N0` elements. -/
theorem exists_finset_artinSchreierCoeff_eq_zero (ψ : V° →ₗ[ZMod p] V°) (b : PrimeToPNat p) :
    ∃ S : Finset (PrimeToPNat p), ∀ c ∉ S, ∀ n, artinSchreierCoeff p hN ψ c b n = 0 := by
  have : Fintype k := Fintype.ofFinite k
  refine ⟨Finset.univ.biUnion fun y : k ↦
    ((polarQuotientEquiv p).symm (ψ (polarQuotientMonomial p b y))).support, fun c hc n ↦
    artinSchreierCoeff_eq_of_forall p hN (fun _ ↦ 0) (fun y ↦ ?_) n⟩
  simp only [zero_mul, Finset.sum_const_zero]
  by_contra h
  exact hc (Finset.mem_biUnion.2 ⟨y, Finset.mem_univ y, Finsupp.mem_support_iff.2 h⟩)

/-- The array of a composite `φ ∘ₗ ψ`, for a field `k` with `p ^ N0` elements: when the coefficients
`artinSchreierCoeff p hN ψ c b n` vanish for `c` outside a finite set `S`, the coefficient of
`φ ∘ₗ ψ` of indices `a`, `b`, `n` is the sum, over `c` in `S` and `n₁ : ZMod N0`, of the product of
`artinSchreierCoeff p hN φ a c n₁` and of the image of `artinSchreierCoeff p hN ψ c b (n - n₁)`
under the power of the Frobenius of index `n₁`. The paper uses this formula, without stating it, in
the proof of its Corollary 2.3 ([Abrashkin 2010, Cor. 2.3][Abrashkin2010]). -/
theorem artinSchreierCoeff_comp (φ ψ : V° →ₗ[ZMod p] V°) (a b : PrimeToPNat p)
    (S : Finset (PrimeToPNat p)) (hS : ∀ c ∉ S, ∀ n, artinSchreierCoeff p hN ψ c b n = 0)
    (n : ZMod N0) : artinSchreierCoeff p hN (φ ∘ₗ ψ) a b n = ∑ c ∈ S, ∑ n₁ : ZMod N0,
      artinSchreierCoeff p hN φ a c n₁ * artinSchreierCoeff p hN ψ c b (n - n₁) ^ p ^ n₁.val := by
  refine artinSchreierCoeff_eq_of_forall p hN (fun n ↦ ∑ c ∈ S, ∑ n₁ : ZMod N0,
    artinSchreierCoeff p hN φ a c n₁ * artinSchreierCoeff p hN ψ c b (n - n₁) ^ p ^ n₁.val)
    (fun y ↦ ?_) n
  have hS' : ∀ c ∉ S, polarQuotientCoord p c (ψ (polarQuotientMonomial p b y)) = 0 :=
    fun c hc ↦ by
      rw [polarQuotientCoord_apply_monomial p hN]
      exact Finset.sum_eq_zero fun n _ ↦ by rw [hS c hc n, zero_mul]
  rw [LinearMap.comp_apply, polarQuotientCoord_apply_eq_sum p hN φ _ S hS' a]
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
  -- the power of the Frobenius of index `n₁` is additive, and the indices add up
  rw [polarQuotientCoord_apply_monomial p hN, sum_pow_char_pow, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft n₁) _ _ fun n₂ ↦ ?_
  rw [Equiv.coe_addLeft, add_sub_cancel_left, mul_pow, pow_pow_val_pow_pow_val p hN, mul_assoc,
    add_comm]

/-! ## Triangular arrays and their diagonal -/

variable {p} in
/-- The array of an endomorphism `φ` that preserves the pole filtration is triangular: its
coefficients of indices `c`, `b` with `(b : ℕ) < c` vanish, for a field `k` with `p ^ N0`
elements. -/
theorem MapsPoleFiltration.artinSchreierCoeff_eq_zero {φ : V° →ₗ[ZMod p] V°}
    (h : MapsPoleFiltration p φ) {b c : PrimeToPNat p} (hbc : (b : ℕ) < c) (n : ZMod N0) :
    artinSchreierCoeff p hN φ c b n = 0 :=
  artinSchreierCoeff_eq_of_forall p hN (fun _ ↦ 0) (fun y ↦ by
    rw [h b _ (polarQuotientMonomial_mem p le_rfl y) c hbc]
    simp only [zero_mul, Finset.sum_const_zero]) n

/-- A `ZMod p`-linear endomorphism `φ` preserves the pole filtration if and only if its array is
triangular: its coefficients of indices `c`, `b` with `(b : ℕ) < c` vanish, for a field `k` with
`p ^ N0` elements. In the dual statement, an automorphism of the abelianized inertia group modulo
`p` whose array is triangular preserves the image of the ramification filtration
([Abrashkin 2010, §2.3][Abrashkin2010]). -/
theorem mapsPoleFiltration_iff {φ : V° →ₗ[ZMod p] V°} : MapsPoleFiltration p φ ↔
    ∀ c b : PrimeToPNat p, (b : ℕ) < c → ∀ n, artinSchreierCoeff p hN φ c b n = 0 := by
  refine ⟨fun h c b hbc n ↦ h.artinSchreierCoeff_eq_zero hN hbc n, fun h n v hv a ha ↦ ?_⟩
  rw [polarQuotientCoord_apply_eq_sum p hN φ v (PrimeToPNat.finsetLE p n)
    (fun b hb ↦ hv b (by simpa using hb)) a]
  refine Finset.sum_eq_zero fun b hb ↦ Finset.sum_eq_zero fun m _ ↦ ?_
  rw [h a b (by have := PrimeToPNat.mem_finsetLE.1 hb; omega), zero_mul]

variable {p} in
/-- The array of a composite `φ ∘ₗ ψ` when `ψ` preserves the pole filtration, for a field `k` with
`p ^ N0` elements: the formula of `LocalFieldReconstruction.artinSchreierCoeff_comp`, with its sum
over the indices `c` with `(c : ℕ) ≤ b`. -/
theorem MapsPoleFiltration.artinSchreierCoeff_comp {ψ : V° →ₗ[ZMod p] V°}
    (hψ : MapsPoleFiltration p ψ) (φ : V° →ₗ[ZMod p] V°) (a b : PrimeToPNat p) (n : ZMod N0) :
    artinSchreierCoeff p hN (φ ∘ₗ ψ) a b n = ∑ c ∈ PrimeToPNat.finsetLE p b, ∑ n₁ : ZMod N0,
      artinSchreierCoeff p hN φ a c n₁ * artinSchreierCoeff p hN ψ c b (n - n₁) ^ p ^ n₁.val :=
  _root_.LocalFieldReconstruction.artinSchreierCoeff_comp p hN φ ψ a b _
    (fun c hc m ↦ hψ.artinSchreierCoeff_eq_zero hN (by simpa using hc) m) n

/-- The diagonal blocks of the array of an injective endomorphism `φ` that preserves the pole
filtration are injective: for every index `a`, the additive map that sends `y : k` to the sum of the
`artinSchreierCoeff p hN φ a a n * y ^ p ^ n.val` over `n : ZMod N0` is injective, for a field `k`
with `p ^ N0` elements. -/
theorem injective_sum_artinSchreierCoeff_self {φ : V° →ₗ[ZMod p] V°}
    (h : MapsPoleFiltration p φ) (hinj : Function.Injective φ) (a : PrimeToPNat p) :
    Function.Injective fun y : k ↦
      ∑ n : ZMod N0, artinSchreierCoeff p hN φ a a n * y ^ p ^ n.val := by
  have hfun : (fun y : k ↦ ∑ n : ZMod N0, artinSchreierCoeff p hN φ a a n * y ^ p ^ n.val) =
      (polarQuotientCoord p a).comp (φ.toAddMonoidHom.comp (polarQuotientMonomial p a)) :=
    funext fun y ↦ (polarQuotientCoord_apply_monomial p hN φ a a y).symm
  rw [hfun, injective_iff_map_eq_zero]
  intro y hy
  have hy' : polarQuotientCoord p a (φ (polarQuotientMonomial p a y)) = 0 := hy
  -- the image of the class of `single (-(a : ℤ)) y` has poles of order below `a`
  have hmem : φ (polarQuotientMonomial p a y) ∈ polarPoleSubmodule p ((a : ℕ) - 1) :=
    fun c hc ↦ by
      rcases eq_or_ne c a with rfl | hca
      · exact hy'
      · have hne : (c : ℕ) ≠ a := fun hc' ↦ hca (PrimeToPNat.ext hc')
        exact h a _ (polarQuotientMonomial_mem p le_rfl y) c (by omega)
  obtain ⟨w, hw, hwy⟩ := h.surjOn hinj _ hmem
  have hwa := hw a (by have := a.coe_pos; omega)
  rwa [hinj hwy, polarQuotientCoord_monomial, ite_eq_left rfl] at hwa

/-- The diagonal blocks of the array of an injective endomorphism `φ` that preserves the pole
filtration do not vanish: for every index `a`, some coefficient `artinSchreierCoeff p hN φ a a n` is
nonzero, for a field `k` with `p ^ N0` elements. -/
theorem exists_artinSchreierCoeff_self_ne_zero {φ : V° →ₗ[ZMod p] V°}
    (h : MapsPoleFiltration p φ) (hinj : Function.Injective φ) (a : PrimeToPNat p) :
    ∃ n, artinSchreierCoeff p hN φ a a n ≠ 0 := by
  by_contra hcon
  have h0 (n : ZMod N0) : artinSchreierCoeff p hN φ a a n = 0 :=
    not_not.1 fun hn ↦ hcon ⟨n, hn⟩
  exact zero_ne_one (injective_sum_artinSchreierCoeff_self p hN h hinj a (a₁ := 0) (a₂ := 1)
    (by simp only [h0, zero_mul, Finset.sum_const_zero]))

/-! ## The coefficients of index zero -/

/-- The coefficients of the array of `φ` whose index in `ZMod N0` is zero, as a matrix indexed by
`ℕ`, for a field `k` with `p ^ N0` elements: the entry at `a` and `b` is the coefficient of `φ` at
these two indices and at `0` when `a` and `b` are positive and prime to `p`, and `0` otherwise. For
the transpose `φ` of a continuous automorphism f of the abelianized inertia group modulo `p` of the
maximal `p`-extension of `k⸨X⸩`, this is the matrix of the endomorphism $f_{an}$ of the paper in the
free generators of second index `0` ([Abrashkin 2010, §2.3][Abrashkin2010]). -/
def analyticArray (φ : V° →ₗ[ZMod p] V°) (a b : ℕ) : k :=
  if h : (0 < a ∧ ¬p ∣ a) ∧ (0 < b ∧ ¬p ∣ b) then
    artinSchreierCoeff p hN φ ⟨a, h.1⟩ ⟨b, h.2⟩ 0
  else 0

/-- At two positive integers `a` and `b` prime to `p`, `analyticArray p hN φ` is the coefficient
`artinSchreierCoeff p hN φ a b 0`. -/
@[simp]
theorem analyticArray_coe (φ : V° →ₗ[ZMod p] V°) (a b : PrimeToPNat p) :
    analyticArray p hN φ a b = artinSchreierCoeff p hN φ a b 0 :=
  dite_eq_left ⟨a.property, b.property⟩

/-- `analyticArray p hN φ a b` vanishes when `a` is zero or divisible by `p`. -/
theorem analyticArray_eq_zero_of_left (φ : V° →ₗ[ZMod p] V°) {a : ℕ} (h : a = 0 ∨ p ∣ a)
    (b : ℕ) : analyticArray p hN φ a b = 0 :=
  dite_eq_right fun h' ↦ h.elim (fun h0 ↦ h'.1.1.ne' h0) h'.1.2

/-- `analyticArray p hN φ a b` vanishes when `b` is zero or divisible by `p`. -/
theorem analyticArray_eq_zero_of_right (φ : V° →ₗ[ZMod p] V°) (a : ℕ) {b : ℕ}
    (h : b = 0 ∨ p ∣ b) : analyticArray p hN φ a b = 0 :=
  dite_eq_right fun h' ↦ h.elim (fun h0 ↦ h'.2.1.ne' h0) h'.2.2

variable {p} in
/-- For an endomorphism `φ` that preserves the pole filtration, `analyticArray p hN φ` is
triangular: `analyticArray p hN φ a b` vanishes when `b < a`, for a field `k` with `p ^ N0`
elements. -/
theorem MapsPoleFiltration.analyticArray_eq_zero {φ : V° →ₗ[ZMod p] V°}
    (h : MapsPoleFiltration p φ) {a b : ℕ} (hab : b < a) : analyticArray p hN φ a b = 0 := by
  rw [analyticArray]
  split_ifs with h'
  · exact h.artinSchreierCoeff_eq_zero hN hab 0
  · rfl

end Array

end LocalFieldReconstruction
