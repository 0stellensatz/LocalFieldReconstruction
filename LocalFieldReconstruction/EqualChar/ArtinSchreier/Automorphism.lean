module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.ArtinSchreier.Array
public import LocalFieldReconstruction.LocalField.ConstantField
public import LocalFieldReconstruction.EqualChar.Analytic.LaurentSeriesAutomorphism

/-!
# The action of the automorphisms of a Laurent series field on its Artin–Schreier quotient

Let `k` be a finite field of characteristic `p`. A ring automorphism `ε` of `k⸨X⸩` preserves the
image of the Artin–Schreier map and the power series `integralPart k`, so it acts on the quotient
`ArtinSchreierPolarQuotient k⸨X⸩ p (integralPart k)` of `k⸨X⸩` by their sum: `polarAut p ε` sends
the class of `z` to the class of `ε z`. This quotient is the dual of the abelianized inertia group
modulo `p` of the maximal `p`-extension of `k⸨X⸩`, and the action of `ε` on that group is the
transpose of `polarAut p ε.symm` ([Abrashkin 2010, §2.2][Abrashkin2010]).

Every automorphism of `k⸨X⸩` is a substitution f ↦ f(ψ) followed by a power of the Frobenius of the
constants. The file computes the arrays of coefficients `artinSchreierCoeff p hN` of the two actions
`substDual p ψ` and `frobeniusDual p x`, for a field `k` with `p ^ N0` elements: the second shifts
the index in `ZMod N0`, and the first is given by the coefficients of the negative powers of the
compositional inverse `ψ⁻¹` ([Abrashkin 2010, Prop. 2.1][Abrashkin2010]). The file also reads a
linear map between the Artin–Schreier quotients of two fields isomorphic to `k⸨X⸩` as an
endomorphism `polarConj p e e' g hg` of the quotient above, so that it has an array as well.

## Main definitions

* `LocalFieldReconstruction.polarAut p ε`: the action of a ring automorphism `ε` of `k⸨X⸩` on the
  quotient.
* `LocalFieldReconstruction.polarConj p e e' g hg`: a linear map `g` between the Artin–Schreier
  quotients of two fields, read through isomorphisms `e` and `e'` from `k⸨X⸩` onto these fields.
* `LocalFieldReconstruction.substDual p ψ`: the action of the inverse of the substitution of a
  formal coordinate `ψ`.
* `LocalFieldReconstruction.frobeniusDual p x`: the action of the inverse of the `x`-th power of the
  Frobenius of the constants.

## Main statements

* `LocalFieldReconstruction.artinSchreierCoeff_substDual`,
  `LocalFieldReconstruction.artinSchreierCoeff_substDual_zero`: the array of `substDual p ψ`, and
  its coefficients of index `0`, which are analytic coefficients of `ψ`.
* `LocalFieldReconstruction.artinSchreierCoeff_frobeniusDual`,
  `LocalFieldReconstruction.artinSchreierCoeff_comp_frobeniusDual`,
  `LocalFieldReconstruction.artinSchreierCoeff_frobeniusDual_comp`: the array of
  `frobeniusDual p x`, and the arrays of its composites with an endomorphism.
* `LocalFieldReconstruction.exists_eq_substAlgEquiv_trans_laurentSeriesCongr`: every automorphism of
  `k⸨X⸩` is a substitution followed by a power of the Frobenius of the constants.
* `LocalFieldReconstruction.artinSchreierCoeff_polarConj`: the array of `polarConj p e e' g hg`
  through the expansion of a linear map from `k` to itself in the powers of the Frobenius.
* `LocalFieldReconstruction.polarConj_map_symm`: for the map `g` induced by the inverse of a field
  isomorphism, `polarConj p e e' g hg` is the action of an automorphism of `k⸨X⸩`.
* `LocalFieldReconstruction.polarConj_comp_eq_id`: `polarConj p e e' g hg` has a left inverse when
  `g` has one that satisfies the hypothesis of `polarConj`.

## Implementation notes

* `polarAut p ε` sends the class of `z` to the class of `ε z`, so that
  `polarAut p (ε₁.trans ε₂) = polarAut p ε₂ * polarAut p ε₁`. The action of `ε` on the abelianized
  inertia group modulo `p`, seen as the dual of the quotient, sends a linear form to its composite
  with `polarAut p ε.symm`: it is the transpose of `polarAut p ε.symm`, and its array of
  coefficients is that of `polarAut p ε.symm`.
* `TauCeti.LaurentSeries.substAlgEquiv ψ` is the substitution f ↦ f(ψ), which sends the variable to
  `ψ`, and its inverse is the substitution of `ψ⁻¹`. Hence the action of this automorphism is the
  transpose of `substDual p ψ`, and `substDual p (ψ₁ * ψ₂) = substDual p ψ₁ * substDual p ψ₂`. The
  paper writes its composites from left to right ([Abrashkin 2010, p.3][Abrashkin2010]), and
  transposition reverses composites: the action of the substitution of `ψ₁` followed by the action
  of the substitution of `ψ₂` is the transpose of `substDual p (ψ₁ * ψ₂)`.
* The automorphism Fr(t) of the paper, which is the Frobenius on the constants and fixes the
  variable, is `laurentSeriesCongr (frobeniusEquiv k p)`, and its `x`-th power is
  `laurentSeriesCongr (iterateFrobeniusEquiv k p x)`. The action of this power is the transpose of
  `frobeniusDual p x`.
* The array of `substDual p ψ` is a sum over the `s < N`, for any `N` with `(b : ℕ) < c * p ^ N`:
  the terms with `(b : ℕ) < c * p ^ s` vanish, and the two uses of the formula take `N = N0` and
  `N = (b : ℕ)`.
* `polarConj p e e' g hg` takes as a hypothesis `hg` that `g` maps the classes of the images of the
  power series under `e'` to classes of images of power series under `e`. For the maps induced by
  isomorphisms of Galois groups this holds when these preserve the inertia subgroups; it is a
  hypothesis here so that the file does not depend on Galois theory.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

open HahnSeries LaurentSeries
open scoped LaurentSeries PowerSeries

namespace LocalFieldReconstruction

/-! ## The action of an automorphism on the quotient -/

section Action

variable {k : Type*} [Field k] [Finite k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]

local notation "V°" => ArtinSchreierPolarQuotient k⸨X⸩ p (integralPart k)

/-- A ring automorphism `ε` of `k⸨X⸩`, for a finite field `k`, maps the power series onto the power
series. -/
theorem map_integralPart_eq_self (ε : k⸨X⸩ ≃+* k⸨X⸩) :
    (integralPart k).map (ε : k⸨X⸩ →+ k⸨X⸩) = integralPart k := by
  have key (e : k⸨X⸩ ≃+* k⸨X⸩) {z : k⸨X⸩} (hz : z ∈ integralPart k) : e z ∈ integralPart k :=
    mem_integralPart_iff.2 fun _ hj ↦ coeff_map_eq_zero_of_lt e (mem_integralPart_iff.1 hz) hj
  refine le_antisymm ?_ fun z hz ↦ ⟨ε.symm z, key ε.symm hz, ε.apply_symm_apply z⟩
  rintro _ ⟨z, hz, rfl⟩
  exact key ε hz

/-- The action of a ring automorphism `ε` of `k⸨X⸩`, for a finite field `k` of characteristic `p`,
on the quotient of `k⸨X⸩` by the image of the Artin–Schreier map and the power series: it sends the
class of `z` to the class of `ε z`. The action of `ε` on the abelianized inertia group modulo `p` of
the maximal `p`-extension of `k⸨X⸩`, the dual of this quotient, is the transpose of
`polarAut p ε.symm` ([Abrashkin 2010, §2.2][Abrashkin2010]). -/
def polarAut (ε : k⸨X⸩ ≃+* k⸨X⸩) : V° ≃ₗ[ZMod p] V° :=
  (ArtinSchreierPolarQuotient.congr p ε (map_integralPart_eq_self ε)).toLinearEquiv
    (ZMod.map_smul _)

/-- `polarAut p ε` sends the class of `z` to the class of `ε z`, for a finite field `k` of
characteristic `p`. -/
@[simp]
theorem polarAut_mk (ε : k⸨X⸩ ≃+* k⸨X⸩) (z : k⸨X⸩) :
    polarAut p ε (ArtinSchreierPolarQuotient.mk p (integralPart k) z) =
      ArtinSchreierPolarQuotient.mk p (integralPart k) (ε z) := rfl

/-- The identity of `k⸨X⸩` acts as the identity, for a finite field `k` of characteristic `p`. -/
theorem polarAut_refl : polarAut p (RingEquiv.refl k⸨X⸩) = 1 :=
  LinearEquiv.ext fun v ↦ ArtinSchreierPolarQuotient.induction_on p v fun _ ↦ rfl

/-- The action of the composite "first `ε₁`, then `ε₂`" of two ring automorphisms of `k⸨X⸩`, for a
finite field `k` of characteristic `p`, is the action of `ε₁` followed by the action of `ε₂`. -/
theorem polarAut_trans (ε₁ ε₂ : k⸨X⸩ ≃+* k⸨X⸩) :
    polarAut p (ε₁.trans ε₂) = polarAut p ε₂ * polarAut p ε₁ :=
  LinearEquiv.ext fun v ↦ ArtinSchreierPolarQuotient.induction_on p v fun _ ↦ rfl

/-- The inverse of a ring automorphism of `k⸨X⸩`, for a finite field `k` of characteristic `p`, acts
as the inverse of its action. -/
theorem polarAut_symm (ε : k⸨X⸩ ≃+* k⸨X⸩) : polarAut p ε.symm = (polarAut p ε)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← polarAut_trans, RingEquiv.self_trans_symm, polarAut_refl])

/-- The action of a ring automorphism of `k⸨X⸩`, for a finite field `k` of characteristic `p`,
preserves the pole filtration of the quotient. -/
theorem mapsPoleFiltration_polarAut (ε : k⸨X⸩ ≃+* k⸨X⸩) :
    MapsPoleFiltration p (polarAut p ε : V° →ₗ[ZMod p] V°) := fun n v hv ↦ by
  obtain ⟨z, hz, rfl⟩ := (mem_polarPoleSubmodule_iff_exists p v).1 hv
  exact (mem_polarPoleSubmodule_iff_exists p _).2
    ⟨ε z, fun _ hj ↦ coeff_map_eq_zero_of_lt ε hz hj, rfl⟩

/-! ## Substitutions -/

/-- The action, on the quotient of `k⸨X⸩` by the image of the Artin–Schreier map and the power
series, of the inverse of the substitution of a formal coordinate `ψ` over a finite field `k` of
characteristic `p`. It is the transpose of the action, on the abelianized inertia group modulo `p`
of the maximal `p`-extension of `k⸨X⸩`, of the automorphism of `k⸨X⸩` over `k` that sends the
variable to `ψ` ([Abrashkin 2010, §2.2][Abrashkin2010]). -/
def substDual (ψ : TauCeti.FormalCoordinate k) : V° ≃ₗ[ZMod p] V° :=
  polarAut p (TauCeti.LaurentSeries.substAlgEquiv ψ⁻¹).toRingEquiv

/-- The formal coordinate `1`, the variable, acts as the identity, for a finite field `k` of
characteristic `p`. -/
theorem substDual_one : substDual p (1 : TauCeti.FormalCoordinate k) = 1 := by
  rw [substDual, inv_one, TauCeti.LaurentSeries.substAlgEquiv_one]
  exact polarAut_refl p

/-- The action of a product of formal coordinates over a finite field `k` of characteristic `p` is
the product of their actions, in the same order. -/
theorem substDual_mul (ψ₁ ψ₂ : TauCeti.FormalCoordinate k) :
    substDual p (ψ₁ * ψ₂) = substDual p ψ₁ * substDual p ψ₂ := by
  rw [substDual, mul_inv_rev, TauCeti.LaurentSeries.substAlgEquiv_mul]
  exact polarAut_trans p _ _

/-- The inverse of the substitution of a formal coordinate `ψ` over a finite field `k` of
characteristic `p` acts as `substDual p ψ`. -/
theorem polarAut_substAlgEquiv_symm (ψ : TauCeti.FormalCoordinate k) :
    polarAut p (TauCeti.LaurentSeries.substAlgEquiv ψ).toRingEquiv.symm = substDual p ψ := by
  rw [substDual, ← TauCeti.LaurentSeries.substAlgEquiv_symm]
  rfl

/-- The inverse of a ring automorphism `ε` of `k⸨X⸩` that fixes the constants, for a finite field
`k` of characteristic `p`, acts as `substDual p (coordOfRingEquiv ε)`. -/
theorem polarAut_symm_eq_substDual (ε : k⸨X⸩ ≃+* k⸨X⸩) (hC : ∀ c, ε (C c) = C c) :
    polarAut p ε.symm = substDual p (coordOfRingEquiv ε) :=
  (congrArg (fun e : k⸨X⸩ ≃+* k⸨X⸩ ↦ polarAut p e.symm)
    (eq_substAlgEquiv_coordOfRingEquiv ε hC)).trans (polarAut_substAlgEquiv_symm p _)

/-- `substDual p ψ` sends the class of the monomial `single (-(b : ℤ)) x` to the class of its image
under the substitution of `ψ⁻¹`, for a finite field `k` of characteristic `p`. -/
theorem substDual_monomial (ψ : TauCeti.FormalCoordinate k) (b : PrimeToPNat p) (x : k) :
    substDual p ψ (polarQuotientMonomial p b x) = ArtinSchreierPolarQuotient.mk p (integralPart k)
      (TauCeti.LaurentSeries.substAlgEquiv ψ⁻¹ (single (-(b : ℤ)) x)) := by
  rw [polarQuotientMonomial_apply]
  rfl

/-- `substDual p ψ` preserves the pole filtration of the quotient, for a finite field `k` of
characteristic `p`. -/
theorem mapsPoleFiltration_substDual (ψ : TauCeti.FormalCoordinate k) :
    MapsPoleFiltration p (substDual p ψ : V° →ₗ[ZMod p] V°) :=
  mapsPoleFiltration_polarAut p _

/-! ## The Frobenius of the constants -/

/-- `laurentSeriesCongr e` maps the monomial `single n c` to `single n (e c)`. -/
private theorem laurentSeriesCongr_single {k k' : Type*} [Semiring k] [Semiring k'] (e : k ≃+* k')
    (n : ℤ) (c : k) : laurentSeriesCongr e (single n c) = single n (e c) := by
  ext j
  rw [coeff_laurentSeriesCongr, coeff_single, coeff_single, apply_ite e, map_zero]

/-- The action, on the quotient of `k⸨X⸩` by the image of the Artin–Schreier map and the power
series, of the inverse of the `x`-th power of the automorphism that is the Frobenius on the
constants and fixes the variable, for a finite field `k` of characteristic `p`. It is the transpose
of the action of that power on the abelianized inertia group modulo `p` of the maximal `p`-extension
of `k⸨X⸩` ([Abrashkin 2010, Prop. 2.1][Abrashkin2010]). -/
def frobeniusDual (x : ℕ) : V° ≃ₗ[ZMod p] V° :=
  polarAut p (laurentSeriesCongr (iterateFrobeniusEquiv k p x)).symm

/-- `frobeniusDual p x` sends the class of the monomial `single (-(b : ℤ)) y` to the class of the
monomial whose coefficient is the image of `y` under the inverse of the `x`-th power of the
Frobenius, for a finite field `k` of characteristic `p`. -/
theorem frobeniusDual_monomial (x : ℕ) (b : PrimeToPNat p) (y : k) :
    frobeniusDual p x (polarQuotientMonomial p b y) =
      polarQuotientMonomial p b ((iterateFrobeniusEquiv k p x).symm y) := by
  rw [polarQuotientMonomial_apply, polarQuotientMonomial_apply, frobeniusDual, polarAut_mk,
    laurentSeriesCongr_symm, laurentSeriesCongr_single]

/-- The coordinates of `frobeniusDual p x v` are the images of the coordinates of `v` under the
inverse of the `x`-th power of the Frobenius, for a finite field `k` of characteristic `p`. -/
theorem polarQuotientCoord_frobeniusDual (x : ℕ) (a : PrimeToPNat p) (v : V°) :
    polarQuotientCoord p a (frobeniusDual p x v) =
      (iterateFrobeniusEquiv k p x).symm (polarQuotientCoord p a v) := by
  have hS : ∀ b ∉ ((polarQuotientEquiv p).symm v).support, polarQuotientCoord p b v = 0 :=
    fun b hb ↦ Finsupp.notMem_support_iff.1 hb
  conv_lhs => rw [eq_sum_polarQuotientMonomial p v _ hS]
  simp only [map_sum, frobeniusDual_monomial, polarQuotientCoord_monomial, Finset.sum_ite_eq]
  split_ifs with ha
  · rfl
  · rw [hS a ha, map_zero]

/-- `frobeniusDual p 0` is the identity, for a finite field `k` of characteristic `p`. -/
theorem frobeniusDual_zero : frobeniusDual (k := k) p 0 = 1 :=
  LinearEquiv.ext fun v ↦ polarQuotientCoord_injective p fun a ↦ by
    rw [polarQuotientCoord_frobeniusDual, iterateFrobeniusEquiv_zero]
    rfl

/-- `frobeniusDual p (x + y)` is the product of `frobeniusDual p x` and `frobeniusDual p y`, for a
finite field `k` of characteristic `p`. -/
theorem frobeniusDual_add (x y : ℕ) :
    frobeniusDual (k := k) p (x + y) = frobeniusDual p x * frobeniusDual p y :=
  LinearEquiv.ext fun v ↦ polarQuotientCoord_injective p fun a ↦ by
    rw [polarQuotientCoord_frobeniusDual, iterateFrobeniusEquiv_symm_add_apply,
      ← polarQuotientCoord_frobeniusDual, ← polarQuotientCoord_frobeniusDual]
    rfl

/-- `frobeniusDual p x` preserves the pole filtration of the quotient, for a finite field `k` of
characteristic `p`. -/
theorem mapsPoleFiltration_frobeniusDual (x : ℕ) :
    MapsPoleFiltration p (frobeniusDual (k := k) p x : V° →ₗ[ZMod p] V°) :=
  mapsPoleFiltration_polarAut p _

/-- The inverse of the substitution of a formal coordinate `ψ` followed by the `n`-th power of the
Frobenius of the constants acts as the product of `substDual p ψ` and `frobeniusDual p n`, for a
finite field `k` of characteristic `p`. -/
theorem polarAut_symm_substAlgEquiv_trans (ψ : TauCeti.FormalCoordinate k) (n : ℕ) :
    polarAut p ((TauCeti.LaurentSeries.substAlgEquiv ψ).toRingEquiv.trans
      (laurentSeriesCongr (iterateFrobeniusEquiv k p n))).symm =
        substDual p ψ * frobeniusDual p n := by
  rw [RingEquiv.symm_trans, polarAut_trans, polarAut_substAlgEquiv_symm]
  rfl

end Action

/-! ## The decomposition of an automorphism -/

section Decomposition

variable {k : Type*} [Field k] [Finite k] (p : ℕ) [hp : Fact p.Prime] [CharP k p] {N0 : ℕ}
  (hN : Nat.card k = p ^ N0)

include hN in
/-- A ring automorphism `ε` of `k⸨X⸩`, for a field `k` of characteristic `p` with `p ^ N0` elements,
acts on the constants as a power of the Frobenius of exponent below `N0`. -/
theorem exists_lt_forall_map_C_eq (ε : k⸨X⸩ ≃+* k⸨X⸩) :
    ∃ n < N0, ∀ c : k, ε (C c) = C (c ^ p ^ n) := by
  have : Fintype k := Fintype.ofFinite k
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  have hτ (c : k) : ε (C c) = C ((ε (C c)).coeff 0) := map_C_eq (p := p) ε c
  -- the action of `ε` on the constants, as an endomorphism of `k` over `ZMod p`
  let τ : k →+* k :=
    { toFun := fun c ↦ (ε (C c)).coeff 0
      map_one' := C_injective (by rw [← hτ, map_one, map_one])
      map_mul' := fun c d ↦ C_injective (by rw [← hτ, map_mul, map_mul, map_mul, ← hτ, ← hτ])
      map_zero' := C_injective (by rw [← hτ, map_zero, map_zero])
      map_add' := fun c d ↦ C_injective (by rw [← hτ, map_add, map_add, map_add, ← hτ, ← hτ]) }
  let τ' : k →ₐ[ZMod p] k :=
    { τ with
      commutes' := fun r ↦ RingHom.congr_fun
        (RingHom.ext_zmod (τ.comp (algebraMap (ZMod p) k)) (algebraMap (ZMod p) k)) r }
  obtain ⟨i, hi⟩ := (FiniteField.bijective_frobeniusAlgHom_pow (ZMod p) k).2 τ'
  have hrank : Module.finrank (ZMod p) k = N0 := by
    refine Nat.pow_right_injective hp.out.two_le ?_
    have h := Module.card_eq_pow_finrank (K := ZMod p) (V := k)
    rw [ZMod.card, ← Nat.card_eq_fintype_card, hN] at h
    exact h.symm
  refine ⟨i, hrank ▸ i.isLt, fun c ↦ ?_⟩
  have hc : τ' c = c ^ p ^ (i : ℕ) := by
    rw [← hi, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, ZMod.card]
  rw [hτ, ← hc]
  rfl

include hN in
/-- Every ring automorphism of `k⸨X⸩`, for a field `k` of characteristic `p` with `p ^ N0` elements,
is the substitution of a formal coordinate followed by a power, of exponent below `N0`, of the
automorphism that is the Frobenius on the constants and fixes the variable
([Abrashkin 2010, §2.1][Abrashkin2010]). -/
theorem exists_eq_substAlgEquiv_trans_laurentSeriesCongr (ε : k⸨X⸩ ≃+* k⸨X⸩) :
    ∃ n < N0, ∃ ψ : TauCeti.FormalCoordinate k,
      ε = (TauCeti.LaurentSeries.substAlgEquiv ψ).toRingEquiv.trans
        (laurentSeriesCongr (iterateFrobeniusEquiv k p n)) := by
  obtain ⟨n, hn, h⟩ := exists_lt_forall_map_C_eq p hN ε
  have hC (c : k) :
      (ε.trans (laurentSeriesCongr (iterateFrobeniusEquiv k p n)).symm) (C c) = C c := by
    rw [RingEquiv.trans_apply, h, laurentSeriesCongr_symm, C_apply, C_apply,
      laurentSeriesCongr_single, ← iterateFrobeniusEquiv_def, RingEquiv.symm_apply_apply]
  refine ⟨n, hn,
    coordOfRingEquiv (ε.trans (laurentSeriesCongr (iterateFrobeniusEquiv k p n)).symm), ?_⟩
  rw [← eq_substAlgEquiv_coordOfRingEquiv _ hC]
  exact RingEquiv.ext fun z ↦ ((laurentSeriesCongr _).apply_symm_apply _).symm

end Decomposition

/-! ## The arrays of the substitutions and of the Frobenius -/

section Array

variable {k : Type*} [Field k] [Finite k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
  [Algebra (ZMod p) k] {N0 : ℕ} (hN : Nat.card k = p ^ N0) [NeZero N0]

local notation "V°" => ArtinSchreierPolarQuotient k⸨X⸩ p (integralPart k)

/-- The array of `frobeniusDual p x`, for a field `k` with `p ^ N0` elements: its coefficient of
indices `a`, `b`, `n` is `1` when `a = b` and `n = -(x : ZMod N0)`, and `0` otherwise. In the dual
statement, the automorphism that is the Frobenius on the constants and fixes the variable sends the
paper's generator $D_{an}$ of the abelianized inertia group modulo `p` to $D_{a, n - 1}$
([Abrashkin 2010, Prop. 2.1][Abrashkin2010]). -/
theorem artinSchreierCoeff_frobeniusDual (x : ℕ) (a b : PrimeToPNat p) (n : ZMod N0) :
    artinSchreierCoeff p hN (frobeniusDual (k := k) p x : V° →ₗ[ZMod p] V°) a b n =
      if a = b ∧ n = -(x : ZMod N0) then 1 else 0 := by
  refine artinSchreierCoeff_eq_of_forall p hN
    (fun n ↦ if a = b ∧ n = -(x : ZMod N0) then 1 else 0) (fun y ↦ ?_) n
  rw [LinearEquiv.coe_toLinearMap, frobeniusDual_monomial, polarQuotientCoord_monomial,
    iterateFrobeniusEquiv_symm_apply_eq p hN]
  by_cases hab : a = b <;> simp [hab]

/-- Composing an endomorphism `φ` with `frobeniusDual p x` on the right shifts its array, for a
field `k` with `p ^ N0` elements: the coefficient of the composite of indices `a`, `b`, `n` is the
coefficient of `φ` of indices `a`, `b`, `n + x`. -/
theorem artinSchreierCoeff_comp_frobeniusDual (φ : V° →ₗ[ZMod p] V°) (x : ℕ)
    (a b : PrimeToPNat p) (n : ZMod N0) :
    artinSchreierCoeff p hN (φ ∘ₗ (frobeniusDual (k := k) p x : V° →ₗ[ZMod p] V°)) a b n =
      artinSchreierCoeff p hN φ a b (n + x) := by
  refine artinSchreierCoeff_eq_of_forall p hN (fun n ↦ artinSchreierCoeff p hN φ a b (n + x))
    (fun y ↦ ?_) n
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, frobeniusDual_monomial,
    polarQuotientCoord_apply_monomial p hN, iterateFrobeniusEquiv_symm_apply_eq p hN]
  refine (Fintype.sum_equiv (Equiv.addRight (x : ZMod N0)) _ _ fun m ↦ ?_).symm
  rw [Equiv.coe_addRight, pow_pow_val_pow_pow_val p hN, neg_add_cancel_comm_assoc]

/-- Composing an endomorphism `φ` with `frobeniusDual p x` on the left shifts its array and twists
it, for a field `k` with `p ^ N0` elements: the coefficient of the composite of indices `a`, `b`,
`n` is the image, under the inverse of the `x`-th power of the Frobenius, of the coefficient of `φ`
of indices `a`, `b`, `n + x`. -/
theorem artinSchreierCoeff_frobeniusDual_comp (φ : V° →ₗ[ZMod p] V°) (x : ℕ)
    (a b : PrimeToPNat p) (n : ZMod N0) :
    artinSchreierCoeff p hN ((frobeniusDual (k := k) p x : V° →ₗ[ZMod p] V°) ∘ₗ φ) a b n =
      (iterateFrobeniusEquiv k p x).symm (artinSchreierCoeff p hN φ a b (n + x)) := by
  refine artinSchreierCoeff_eq_of_forall p hN
    (fun n ↦ (iterateFrobeniusEquiv k p x).symm (artinSchreierCoeff p hN φ a b (n + x)))
    (fun y ↦ ?_) n
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, polarQuotientCoord_frobeniusDual,
    polarQuotientCoord_apply_monomial p hN, map_sum]
  refine (Fintype.sum_equiv (Equiv.addRight (x : ZMod N0)) _ _ fun m ↦ ?_).symm
  rw [Equiv.coe_addRight, map_mul, iterateFrobeniusEquiv_symm_apply_eq p hN x (y ^ _),
    pow_pow_val_pow_pow_val p hN, add_neg_cancel_right]

/-- The array of `substDual p ψ`, for a formal coordinate `ψ` over a field `k` with `p ^ N0`
elements and indices `c`, `b` with `(b : ℕ) < c * p ^ N`: its coefficient of indices `c`, `b`, `n`
is the sum, over the `s < N` with `-(s : ZMod N0) = n`, of the image under the `s`-th iterate of
`(frobeniusEquiv k p).symm` of the coefficient at `-((c * p ^ s : ℕ) : ℤ)` of the power of exponent
`-(b : ℤ)` of the compositional inverse `ψ⁻¹`. This is the action, in coefficients, of the
automorphism η of `k⸨X⸩` over `k` that sends the variable to `ψ` on the generators of the
abelianized inertia group modulo `p`, `ψ⁻¹` being the series η⁻¹(X)
([Abrashkin 2010, Prop. 2.1][Abrashkin2010]). The paper groups the terms in this way, by the class
of `s` in `ZMod N0`, to prove that the array vanishes below the diagonal twisted by the Frobenius
([Abrashkin 2010, Prop. 2.4][Abrashkin2010]). -/
theorem artinSchreierCoeff_substDual (ψ : TauCeti.FormalCoordinate k) (c b : PrimeToPNat p)
    (n : ZMod N0) {N : ℕ} (hbN : (b : ℕ) < c * p ^ N) :
    artinSchreierCoeff p hN (substDual p ψ : V° →ₗ[ZMod p] V°) c b n =
      ∑ s ∈ (Finset.range N).filter (fun s ↦ -((s : ℕ) : ZMod N0) = n),
        (frobeniusEquiv k p).symm^[s]
          (((ψ⁻¹.toPowerSeries : k⸨X⸩) ^ (-(b : ℤ))).coeff (-((c * p ^ s : ℕ) : ℤ))) := by
  refine artinSchreierCoeff_eq_of_forall p hN
    (fun n ↦ ∑ s ∈ (Finset.range N).filter (fun s ↦ -((s : ℕ) : ZMod N0) = n),
      (frobeniusEquiv k p).symm^[s]
        (((ψ⁻¹.toPowerSeries : k⸨X⸩) ^ (-(b : ℤ))).coeff (-((c * p ^ s : ℕ) : ℤ))))
    (fun y ↦ ?_) n
  rw [LinearEquiv.coe_toLinearMap, substDual_monomial, polarQuotientCoord_mk,
    artinSchreierCoord_substAlgEquiv_inv_single p ψ c b y hbN,
    ← Finset.sum_fiberwise (Finset.range N) (fun s ↦ -((s : ℕ) : ZMod N0))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  -- the `s`-th iterate of the inverse of the Frobenius is its power of index `m`
  rw [iterate_map_mul, iterate_frobeniusEquiv_symm_apply_eq p hN s y, (Finset.mem_filter.1 hs).2,
    mul_comm]

/-- The coefficients of index `0` of the array of `substDual p ψ` are analytic coefficients of `ψ`:
for a formal coordinate `ψ` over a field `k` with `p ^ N0` elements and indices `c`, `b` with
`(b : ℕ) < c * p ^ N0`, the coefficient of indices `c`, `b`, `0` is
`analyticCoeff ψ.toPowerSeries c b`. -/
theorem artinSchreierCoeff_substDual_zero (ψ : TauCeti.FormalCoordinate k) (c b : PrimeToPNat p)
    (h : (b : ℕ) < c * p ^ N0) :
    artinSchreierCoeff p hN (substDual p ψ : V° →ₗ[ZMod p] V°) c b 0 =
      analyticCoeff ψ.toPowerSeries c b := by
  have hfilter : (Finset.range N0).filter (fun s ↦ -((s : ℕ) : ZMod N0) = 0) = {0} := by
    ext s
    rw [Finset.mem_filter, Finset.mem_range, neg_eq_zero, ZMod.natCast_eq_zero_iff,
      Finset.mem_singleton]
    exact ⟨fun hs ↦ Nat.eq_zero_of_dvd_of_lt hs.2 hs.1,
      fun hs ↦ hs ▸ ⟨NeZero.pos N0, dvd_zero N0⟩⟩
  rw [artinSchreierCoeff_substDual p hN ψ c b 0 h, hfilter, Finset.sum_singleton,
    Function.iterate_zero, id, pow_zero, mul_one,
    coeff_inv_zpow_neg_eq_analyticCoeff ψ ((CharP.cast_eq_zero_iff k p c).not.mpr c.not_dvd)]

/-- The array of `substDual p ψ` vanishes below the diagonal twisted by the Frobenius: for a formal
coordinate `ψ` over a field `k` with `p ^ N0` elements, `m < N0`, and indices `c`, `b` with
`(b : ℕ) < c * p ^ m`, the coefficient of indices `c`, `b`, `-(m : ZMod N0)` is zero
([Abrashkin 2010, Prop. 2.4][Abrashkin2010]). -/
theorem artinSchreierCoeff_substDual_eq_zero (ψ : TauCeti.FormalCoordinate k)
    (c b : PrimeToPNat p) {m : ℕ} (hm : m < N0) (h : (b : ℕ) < c * p ^ m) :
    artinSchreierCoeff p hN (substDual p ψ : V° →ₗ[ZMod p] V°) c b (-(m : ZMod N0)) = 0 := by
  rw [artinSchreierCoeff_substDual p hN ψ c b _ ((Nat.lt_pow_self hp.out.one_lt).trans_le
    (Nat.le_mul_of_pos_left _ c.coe_pos))]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  have hms : m ≤ s := by
    have hs' := congrArg ZMod.val (neg_inj.1 (Finset.mem_filter.1 hs).2)
    rw [ZMod.val_natCast, ZMod.val_cast_of_lt hm] at hs'
    exact hs' ▸ Nat.mod_le s N0
  rw [coeff_zpow_neg_toPowerSeries_of_lt _ (h.trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.out.pos hms))), iterate_map_zero]

/-- The diagonal coefficients of index `0` of the array of `substDual p ψ`, for a formal coordinate
`ψ` over a field `k` with `p ^ N0` elements: the coefficient of indices `a`, `a`, `0` is the `a`-th
power of the linear coefficient of `ψ`. -/
theorem artinSchreierCoeff_substDual_self (ψ : TauCeti.FormalCoordinate k) (a : PrimeToPNat p) :
    artinSchreierCoeff p hN (substDual p ψ : V° →ₗ[ZMod p] V°) a a 0 =
      PowerSeries.coeff 1 ψ.toPowerSeries ^ (a : ℕ) := by
  rw [artinSchreierCoeff_substDual_zero p hN ψ a a (lt_mul_of_one_lt_right a.coe_pos
      (Nat.one_lt_pow (NeZero.ne N0) hp.out.one_lt)),
    analyticCoeff_toPowerSeries_self ψ ((CharP.cast_eq_zero_iff k p a).not.mpr a.not_dvd)]

/-- For a formal coordinate `ψ` over a field `k` with `p ^ N0` elements and natural numbers `c`, `b`
with `b < c * p ^ N0`, the entry `analyticArray p hN (substDual p ψ) c b` of the matrix of the
coefficients of index `0` is `analyticCoeff ψ.toPowerSeries c b`. -/
theorem analyticArray_substDual (ψ : TauCeti.FormalCoordinate k) {c b : ℕ}
    (h : b < c * p ^ N0) :
    analyticArray p hN (substDual p ψ : V° →ₗ[ZMod p] V°) c b =
      analyticCoeff ψ.toPowerSeries c b := by
  have h0 {a : ℕ} (ha : ¬(0 < a ∧ ¬p ∣ a)) : (a : k) = 0 := by
    rw [CharP.cast_eq_zero_iff k p]
    by_contra hd
    exact ha ⟨Nat.pos_of_ne_zero fun h0 ↦ hd (h0 ▸ dvd_zero p), hd⟩
  have h0' {a : ℕ} (ha : ¬(0 < a ∧ ¬p ∣ a)) : a = 0 ∨ p ∣ a :=
    or_iff_not_imp_left.2 fun ha0 ↦ not_not.1 fun hd ↦ ha ⟨Nat.pos_of_ne_zero ha0, hd⟩
  by_cases hc : 0 < c ∧ ¬p ∣ c
  · by_cases hb : 0 < b ∧ ¬p ∣ b
    · exact (analyticArray_coe p hN _ ⟨c, hc⟩ ⟨b, hb⟩).trans
        (artinSchreierCoeff_substDual_zero p hN ψ ⟨c, hc⟩ ⟨b, hb⟩ h)
    · rw [analyticArray_eq_zero_of_right p hN _ c (h0' hb),
        analyticCoeff_of_natCast_eq_zero_right (h0 hb)]
  · rw [analyticArray_eq_zero_of_left p hN _ (h0' hc) b,
      analyticCoeff_of_natCast_eq_zero_left (h0 hc)]

end Array

/-!
## Linear maps between Artin–Schreier quotients, read in `k⸨X⸩`

In this section, `k` is a field of characteristic `p`, and `e`, `e'`, `e''` are ring isomorphisms
from `k⸨X⸩` onto fields `F`, `F'`, `F''` of characteristic `p`.
-/

section Conj

variable {k : Type*} [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
  {F F' F'' : Type*} [Field F] [Field F'] [Field F''] [CharP F p] [CharP F' p] [CharP F'' p]

local notation "V°" => ArtinSchreierPolarQuotient k⸨X⸩ p (integralPart k)

/-- The inverse of the isomorphism of Artin–Schreier quotients induced by a ring isomorphism `e`
sends the class of `y` to the class of `e.symm y`. -/
private theorem mapEquiv_symm_mk (e : k⸨X⸩ ≃+* F) (y : F) :
    (ArtinSchreierQuotient.mapEquiv p e).symm (ArtinSchreierQuotient.mk p y) =
      ArtinSchreierQuotient.mk p (e.symm y) := rfl

/-- A `ZMod p`-linear map `g` from the Artin–Schreier quotient of a field `F'` to that of a field
`F`, both of characteristic `p`, read through ring isomorphisms `e` and `e'` from `k⸨X⸩` onto `F`
and `F'`, for a field `k` of characteristic `p`: the endomorphism of the quotient of `k⸨X⸩` by the
image of the Artin–Schreier map and the power series that sends the class of `z` to the class of the
preimage under `e` of a representative of the image under `g` of the class of `e' z`. The hypothesis
`hg` says that `g` maps the class of the image under `e'` of a power series to the class of the
image under `e` of a power series. -/
def polarConj (e : k⸨X⸩ ≃+* F) (e' : k⸨X⸩ ≃+* F')
    (g : ArtinSchreierQuotient F' p →ₗ[ZMod p] ArtinSchreierQuotient F p)
    (hg : ∀ z ∈ integralPart k, ∃ z' ∈ integralPart k,
      g (ArtinSchreierQuotient.mk p (e' z)) = ArtinSchreierQuotient.mk p (e z')) :
    V° →ₗ[ZMod p] V° :=
  (ArtinSchreierPolarQuotient.lift p
    ((ArtinSchreierQuotient.toPolar p (integralPart k) ∘ₗ
      ((ArtinSchreierQuotient.mapEquiv p e).symm : ArtinSchreierQuotient F p →ₗ[ZMod p] _) ∘ₗ
        g ∘ₗ ArtinSchreierQuotient.map p (e' : k⸨X⸩ →+* F')).toAddMonoidHom.comp
      (ArtinSchreierQuotient.mk p))
    (fun y ↦ by rw [AddMonoidHom.comp_apply, ArtinSchreierQuotient.mk_pow_sub_self, map_zero])
    (fun z hz ↦ by
      obtain ⟨z', hz', h⟩ := hg z hz
      change ArtinSchreierQuotient.toPolar p _ ((ArtinSchreierQuotient.mapEquiv p e).symm
        (g (ArtinSchreierQuotient.mk p (e' z)))) = 0
      rw [h, mapEquiv_symm_mk, e.symm_apply_apply, ArtinSchreierQuotient.toPolar_mk,
        ArtinSchreierPolarQuotient.mk_eq_zero_iff]
      exact le_sup_right (α := AddSubgroup k⸨X⸩) hz')).toZModLinearMap p

variable (e : k⸨X⸩ ≃+* F) (e' : k⸨X⸩ ≃+* F') (e'' : k⸨X⸩ ≃+* F'')
  (g : ArtinSchreierQuotient F' p →ₗ[ZMod p] ArtinSchreierQuotient F p)
  (hg : ∀ z ∈ integralPart k, ∃ z' ∈ integralPart k,
    g (ArtinSchreierQuotient.mk p (e' z)) = ArtinSchreierQuotient.mk p (e z'))

/-- The value of `polarConj p e e' g hg` at the class of `z`: the class of the image, under the
inverse of the isomorphism induced by `e`, of the image under `g` of the class of `e' z`. -/
@[simp]
theorem polarConj_mk (z : k⸨X⸩) :
    polarConj p e e' g hg (ArtinSchreierPolarQuotient.mk p (integralPart k) z) =
      ArtinSchreierQuotient.toPolar p (integralPart k) ((ArtinSchreierQuotient.mapEquiv p e).symm
        (g (ArtinSchreierQuotient.mk p (e' z)))) := rfl

variable {e e' g hg} in
/-- The coordinates of the image under `polarConj p e e' g hg` of the class of the monomial
`single (-(b : ℤ)) x`, for a perfect field `k` of characteristic `p`: if `y` represents the image
under `g` of the class of the image of this monomial under `e'`, the coordinate of index `a` is the
Artin–Schreier coordinate of index `a` of `e.symm y`. -/
theorem polarQuotientCoord_polarConj_monomial [PerfectRing k p] (b a : PrimeToPNat p) (x : k)
    {y : F} (hy : ArtinSchreierQuotient.mk p y =
      g (ArtinSchreierQuotient.mk p (e' (single (-(b : ℤ)) x)))) :
    polarQuotientCoord p a (polarConj p e e' g hg (polarQuotientMonomial p b x)) =
      artinSchreierCoord p a (e.symm y) := by
  rw [polarQuotientMonomial_apply, polarConj_mk, ← hy, mapEquiv_symm_mk,
    ArtinSchreierQuotient.toPolar_mk, polarQuotientCoord_mk]

variable {e e' g hg} in
/-- The array of `polarConj p e e' g hg`, for a field `k` with `p ^ N0` elements: if a linear form
`χ` sends the class of `y` to the Artin–Schreier coordinate of index `a` of `e.symm y`, and a linear
map `μ` sends `x : k` to the class of the image of `single (-(b : ℤ)) x` under `e'`, the coefficient
of indices `a`, `b`, `n` is the coefficient of index `n.val` of `χ ∘ₗ g ∘ₗ μ` in the powers of the
Frobenius. -/
theorem artinSchreierCoeff_polarConj [Finite k] [Algebra (ZMod p) k] {N0 : ℕ}
    (hN : Nat.card k = p ^ N0) [NeZero N0] (a b : PrimeToPNat p)
    (χ : ArtinSchreierQuotient F p →ₗ[ZMod p] k)
    (hχ : ∀ y, χ (ArtinSchreierQuotient.mk p y) = artinSchreierCoord p a (e.symm y))
    (μ : k →ₗ[ZMod p] ArtinSchreierQuotient F' p)
    (hμ : ∀ x, μ x = ArtinSchreierQuotient.mk p (e' (single (-(b : ℤ)) x))) (n : ZMod N0) :
    artinSchreierCoeff p hN (polarConj p e e' g hg) a b n =
      frobeniusCoeff p N0 hN (χ ∘ₗ g ∘ₗ μ) ⟨n.val, n.val_lt⟩ :=
  artinSchreierCoeff_eq_frobeniusCoeff p hN _ (fun x ↦ by
    obtain ⟨y, hy⟩ := ArtinSchreierQuotient.mk_surjective p (g (μ x))
    rw [polarQuotientCoord_polarConj_monomial p b a x (hy.trans (by rw [hμ])),
      LinearMap.comp_apply, LinearMap.comp_apply, ← hy, hχ]) n

variable {e e' e'' g} in
include hg in
omit [CharP k p] in
/-- The hypothesis of `polarConj` for a composite `g ∘ₗ g'`, from those for `g` and `g'`. -/
theorem polarConj_comp_cond
    {g' : ArtinSchreierQuotient F'' p →ₗ[ZMod p] ArtinSchreierQuotient F' p}
    (hg' : ∀ z ∈ integralPart k, ∃ z' ∈ integralPart k,
      g' (ArtinSchreierQuotient.mk p (e'' z)) = ArtinSchreierQuotient.mk p (e' z')) :
    ∀ z ∈ integralPart k, ∃ z' ∈ integralPart k,
      (g ∘ₗ g') (ArtinSchreierQuotient.mk p (e'' z)) = ArtinSchreierQuotient.mk p (e z') :=
  fun z hz ↦ by
    obtain ⟨z₁, hz₁, h₁⟩ := hg' z hz
    obtain ⟨z₂, hz₂, h₂⟩ := hg z₁ hz₁
    exact ⟨z₂, hz₂, by rw [LinearMap.comp_apply, h₁, h₂]⟩

/-- The composite of `polarConj p e e' g hg` and `polarConj p e' e'' g' hg'` is
`polarConj p e e'' (g ∘ₗ g')`, for a field `k` of characteristic `p`. -/
theorem polarConj_comp (g' : ArtinSchreierQuotient F'' p →ₗ[ZMod p] ArtinSchreierQuotient F' p)
    (hg' : ∀ z ∈ integralPart k, ∃ z' ∈ integralPart k,
      g' (ArtinSchreierQuotient.mk p (e'' z)) = ArtinSchreierQuotient.mk p (e' z')) :
    polarConj p e e' g hg ∘ₗ polarConj p e' e'' g' hg' =
      polarConj p e e'' (g ∘ₗ g') (polarConj_comp_cond p hg hg') :=
  LinearMap.ext fun v ↦ ArtinSchreierPolarQuotient.induction_on p v fun z ↦ by
    obtain ⟨y', hy'⟩ := ArtinSchreierQuotient.mk_surjective p
      (g' (ArtinSchreierQuotient.mk p (e'' z)))
    rw [LinearMap.comp_apply, polarConj_mk, polarConj_mk, LinearMap.comp_apply, ← hy',
      mapEquiv_symm_mk, ArtinSchreierQuotient.toPolar_mk, polarConj_mk, e'.apply_symm_apply]

omit [CharP k p] in
/-- The hypothesis of `polarConj` for the identity. -/
theorem polarConj_id_cond : ∀ z ∈ integralPart k, ∃ z' ∈ integralPart k,
    (LinearMap.id : ArtinSchreierQuotient F p →ₗ[ZMod p] ArtinSchreierQuotient F p)
      (ArtinSchreierQuotient.mk p (e z)) = ArtinSchreierQuotient.mk p (e z') :=
  fun z hz ↦ ⟨z, hz, rfl⟩

/-- `polarConj p e e LinearMap.id` is the identity, for a field `k` of characteristic `p`. -/
theorem polarConj_id : polarConj p e e LinearMap.id (polarConj_id_cond p e) = LinearMap.id :=
  LinearMap.ext fun v ↦ ArtinSchreierPolarQuotient.induction_on p v fun z ↦ by
    rw [polarConj_mk, LinearMap.id_apply, mapEquiv_symm_mk, e.symm_apply_apply,
      ArtinSchreierQuotient.toPolar_mk, LinearMap.id_apply]

/-- If `g' ∘ₗ g` is the identity, then `polarConj p e' e g' hg'` is a left inverse of
`polarConj p e e' g hg`, for a field `k` of characteristic `p`. -/
theorem polarConj_comp_eq_id (g' : ArtinSchreierQuotient F p →ₗ[ZMod p] ArtinSchreierQuotient F' p)
    (hg' : ∀ z ∈ integralPart k, ∃ z' ∈ integralPart k,
      g' (ArtinSchreierQuotient.mk p (e z)) = ArtinSchreierQuotient.mk p (e' z'))
    (h : g' ∘ₗ g = LinearMap.id) :
    polarConj p e' e g' hg' ∘ₗ polarConj p e e' g hg = LinearMap.id := by
  have key : ∀ g₀ hg₀, g₀ = LinearMap.id → polarConj p e' e' g₀ hg₀ = LinearMap.id := by
    rintro _ _ rfl
    exact polarConj_id p e'
  exact (polarConj_comp p e' e e' g' hg' g hg).trans (key _ _ h)

/-- If `g` has a left inverse `g'` that satisfies the hypothesis of `polarConj`, then
`polarConj p e e' g hg` is injective, for a field `k` of characteristic `p`. -/
theorem injective_polarConj (g' : ArtinSchreierQuotient F p →ₗ[ZMod p] ArtinSchreierQuotient F' p)
    (hg' : ∀ z ∈ integralPart k, ∃ z' ∈ integralPart k,
      g' (ArtinSchreierQuotient.mk p (e z)) = ArtinSchreierQuotient.mk p (e' z'))
    (h : g' ∘ₗ g = LinearMap.id) : Function.Injective (polarConj p e e' g hg) :=
  Function.LeftInverse.injective (g := polarConj p e' e g' hg') fun v ↦
    LinearMap.congr_fun (polarConj_comp_eq_id p e e' g hg g' hg' h) v

omit [CharP k p] in
/-- The hypothesis of `polarConj` for the map induced by the inverse of a field isomorphism `f`, for
a finite field `k`. -/
theorem polarConj_map_symm_cond [Finite k] (f : F ≃+* F') :
    ∀ z ∈ integralPart k, ∃ z' ∈ integralPart k,
      ArtinSchreierQuotient.map p f.symm.toRingHom (ArtinSchreierQuotient.mk p (e' z)) =
        ArtinSchreierQuotient.mk p (e z') :=
  fun z hz ↦ ⟨((e.trans f).trans e'.symm).symm z,
    (map_integralPart_eq_self ((e.trans f).trans e'.symm).symm).le
      (AddSubgroup.mem_map_of_mem _ hz),
    congrArg (ArtinSchreierQuotient.mk p) (e.apply_symm_apply _).symm⟩

/-- For the map induced by the inverse of a field isomorphism `f` from `F` to `F'`, and a finite
field `k` of characteristic `p`, `polarConj` is the action of the automorphism of `k⸨X⸩` that sends
`z` to the preimage under `e` of the preimage under `f` of `e' z`: the inverse of `f` read through
`e` and `e'`. -/
theorem polarConj_map_symm [Finite k] (f : F ≃+* F') :
    polarConj p e e' (ArtinSchreierQuotient.map p f.symm.toRingHom)
      (polarConj_map_symm_cond p e e' f) =
        (polarAut p ((e.trans f).trans e'.symm).symm : V° →ₗ[ZMod p] V°) :=
  LinearMap.ext fun v ↦ ArtinSchreierPolarQuotient.induction_on p v fun _ ↦ rfl

variable {e e' g} in
omit [CharP k p] in
/-- The hypothesis of `polarConj` holds when `g` maps the class of the image under `e'` of a Laurent
series with poles of order at most `n` to the class of the image under `e` of such a series, for
every `n`. -/
theorem polarConj_cond_of_pole
    (hgn : ∀ n : ℕ, ∀ z : k⸨X⸩, (∀ j < -(n : ℤ), z.coeff j = 0) →
      ∃ z' : k⸨X⸩, (∀ j < -(n : ℤ), z'.coeff j = 0) ∧
        g (ArtinSchreierQuotient.mk p (e' z)) = ArtinSchreierQuotient.mk p (e z')) :
    ∀ z ∈ integralPart k, ∃ z' ∈ integralPart k,
      g (ArtinSchreierQuotient.mk p (e' z)) = ArtinSchreierQuotient.mk p (e z') :=
  fun z hz ↦ by
    obtain ⟨z', hz', h⟩ := hgn 0 z (by simpa using mem_integralPart_iff.1 hz)
    exact ⟨z', mem_integralPart_iff.2 (by simpa using hz'), h⟩

variable {e e' g} in
/-- `polarConj p e e' g` preserves the pole filtration of the quotient when `g` maps the class of
the image under `e'` of a Laurent series with poles of order at most `n` to the class of the image
under `e` of such a series, for every `n`, and `k` is a perfect field of characteristic `p`. -/
theorem mapsPoleFiltration_polarConj [PerfectRing k p]
    (hgn : ∀ n : ℕ, ∀ z : k⸨X⸩, (∀ j < -(n : ℤ), z.coeff j = 0) →
      ∃ z' : k⸨X⸩, (∀ j < -(n : ℤ), z'.coeff j = 0) ∧
        g (ArtinSchreierQuotient.mk p (e' z)) = ArtinSchreierQuotient.mk p (e z')) :
    MapsPoleFiltration p (polarConj p e e' g (polarConj_cond_of_pole p hgn)) := fun n v hv ↦ by
  obtain ⟨z, hz, rfl⟩ := (mem_polarPoleSubmodule_iff_exists p v).1 hv
  obtain ⟨z', hz', h⟩ := hgn n z hz
  exact (mem_polarPoleSubmodule_iff_exists p _).2 ⟨z', hz', by
    rw [polarConj_mk, h, mapEquiv_symm_mk, e.symm_apply_apply, ArtinSchreierQuotient.toPolar_mk]⟩

end Conj

end LocalFieldReconstruction
