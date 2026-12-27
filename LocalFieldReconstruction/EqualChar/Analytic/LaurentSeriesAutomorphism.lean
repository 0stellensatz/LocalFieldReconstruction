module

public import Mathlib
public import TauCeti.RingTheory.LaurentSeries.Substitution.Basic
public import LocalFieldReconstruction.EqualChar.Analytic.Coeff
public import LocalFieldReconstruction.EqualChar.ArtinSchreier.NormalForm

/-!
# Automorphisms of Laurent series fields as substitutions

Let `k` be a finite field. A ring automorphism `ε` of `k⸨X⸩` that fixes the constants is determined
by the image `ε (single 1 1)` of the variable, a power series with zero constant coefficient and
nonzero linear coefficient, which is a formal coordinate `coordOfRingEquiv ε`. The automorphism is
the substitution f ↦ f(φ) of this coordinate `φ`, and every formal coordinate occurs: the group of
automorphisms of `k⸨X⸩` over `k` is the opposite of the group of formal coordinates over `k`
([Abrashkin 2010, §2.1][Abrashkin2010]).

Over an arbitrary field `κ`, the file then computes the negative powers of the compositional inverse
`φ⁻¹` of a formal coordinate `φ`. For `c` nonzero in `κ`, the coefficient of X ^ (-c) in the series
φ⁻¹(X) ^ (-b) is the analytic coefficient `analyticCoeff φ.toPowerSeries c b`. This is a form of the
Lagrange inversion formula, and follows from the invariance of the residue under a change of
coordinate. For a perfect field `k` of characteristic `p` it gives the coordinates, in the
Artin–Schreier normal form of `k⸨X⸩`, of the image of a monomial `single (-(b : ℤ)) x` under the
inverse of the substitution of `φ`. Through these coordinates an automorphism of `k⸨X⸩` over `k`
acts on the generators of the abelianized inertia group modulo `p` of the maximal `p`-extension
([Abrashkin 2010, Prop. 2.1][Abrashkin2010]).

Finally, a continuous homomorphism from `k⸨X⸩` to `κ⸨X⸩` that acts on the constants through a
homomorphism `k →+* κ`, and that sends the variable to a nonzero power series with zero constant
coefficient, is the substitution of this series after that homomorphism. This applies to the
isomorphisms that are the identity on the residue fields ([Abrashkin 2010, §3.5][Abrashkin2010]),
and to their extensions to larger fields of constants.

## Main definitions

* `LocalFieldReconstruction.coordOfRingEquiv ε`: the formal coordinate of a ring automorphism `ε` of
  `k⸨X⸩`, with image `ε (single 1 1)` in `k⸨X⸩`.
* `LocalFieldReconstruction.laurentSubstMulEquiv k`: the isomorphism from the group of formal
  coordinates over `k` onto the opposite of the group of automorphisms of `k⸨X⸩` over `k`.

## Main statements

* `LocalFieldReconstruction.eq_substAlgEquiv_coordOfRingEquiv`: an automorphism of `k⸨X⸩` fixing the
  constants is the substitution of its formal coordinate.
* `LocalFieldReconstruction.coordOfRingEquiv_trans`,
  `LocalFieldReconstruction.analyticCoeff_coordOfRingEquiv_trans`: the formal coordinate of a
  composite, and its matrix of analytic coefficients.
* `LocalFieldReconstruction.coeff_inv_zpow_neg_eq_analyticCoeff`: the Lagrange identity.
* `LocalFieldReconstruction.eq_substAlgHom_comp_mapRingHom`: a continuous homomorphism of Laurent
  series fields that maps constants to constants, and the variable to a nonzero power series with
  zero constant coefficient, is the substitution of this series after a homomorphism of the fields
  of constants.
* `LocalFieldReconstruction.artinSchreierCoord_substAlgEquiv_inv_single`,
  `LocalFieldReconstruction.artinSchreierCoord_substAlgEquiv_inv_single_of_lt`: the Artin–Schreier
  coordinates of the image of a monomial under the inverse of a substitution.

## Implementation notes

* `TauCeti.LaurentSeries.substAlgEquiv φ` is the substitution f ↦ f(φ). It sends `single 1 1` to
  `φ.toPowerSeries`, its inverse is `TauCeti.LaurentSeries.substAlgEquiv φ⁻¹`, and it reverses
  products (`TauCeti.LaurentSeries.substAlgEquiv_mul`), the product `φ * ψ` of formal coordinates
  being the composite φ(ψ(X)). Hence `laurentSubstMulEquiv k` takes values in the opposite group,
  while `coordOfRingEquiv (ε₁.trans ε₂) = coordOfRingEquiv ε₁ * coordOfRingEquiv ε₂`: the coordinate
  of "first `ε₁`, then `ε₂`" is the product in the same order. The paper writes its composites in
  this order as well: its product of two maps applies the left factor first
  ([Abrashkin 2010, p.3][Abrashkin2010]).
* For the automorphism η equal to `TauCeti.LaurentSeries.substAlgEquiv φ`, the series η⁻¹(X) of
  [Abrashkin 2010, Prop. 2.1][Abrashkin2010] is `φ⁻¹.toPowerSeries`.
* The paper obtains the action of η on the generators from the diagonal element of the
  Artin–Schreier duality ([Abrashkin 2010, §1.4][Abrashkin2010]), and expands the powers of η⁻¹(X)
  where it needs their coefficients. Here these coefficients are identified once, with the analytic
  coefficients of η(X), by the residue formula
  `TauCeti.LaurentSeries.coeff_neg_one_substAlgHom_mul_derivative`.
* The statements on Artin–Schreier coordinates concern Laurent series only: the action of an
  automorphism on the generators of the inertia group is not defined in this file.
* The statements on negative powers and the Lagrange identity hold over any field, and those on
  Artin–Schreier coordinates over any perfect field of characteristic `p`. Finiteness of `k` is used
  only to know that a ring automorphism of `k⸨X⸩` preserves the valuation
  (`LocalFieldReconstruction.valuation_map`).

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux 22 (2010), no. 1, 1–50.
-/

@[expose] public section

open HahnSeries LaurentSeries
open scoped LaurentSeries PowerSeries

namespace LocalFieldReconstruction

/-! ## The formal coordinate of an automorphism -/

section Automorphism

variable {k : Type*} [Field k] [Finite k]

/-- The formal coordinate of a ring automorphism `ε` of `k⸨X⸩`, for a finite field `k`: the power
series with zero constant coefficient and nonzero linear coefficient whose image in `k⸨X⸩` is
`ε (single 1 1)`, the image of the variable. -/
noncomputable def coordOfRingEquiv (ε : k⸨X⸩ ≃+* k⸨X⸩) : TauCeti.FormalCoordinate k where
  toPowerSeries := PowerSeries.X * (ε (single 1 1)).powerSeriesPart
  constantCoeff_toPowerSeries := by rw [map_mul, PowerSeries.constantCoeff_X, zero_mul]
  isUnit_coeff_one := by
    have h := PowerSeries.coeff_succ_X_mul 0 (ε (single 1 1)).powerSeriesPart
    rw [zero_add, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
    rw [h]
    exact isUnit_iff_ne_zero.mpr (map_X_eq ε).2

/-- The image in `k⸨X⸩` of the formal coordinate of a ring automorphism `ε` of `k⸨X⸩`, for a finite
field `k`, is the image `ε (single 1 1)` of the variable. -/
@[simp]
theorem coe_coordOfRingEquiv (ε : k⸨X⸩ ≃+* k⸨X⸩) :
    ((coordOfRingEquiv ε).toPowerSeries : k⸨X⸩) = ε (single 1 1) := by
  change ((PowerSeries.X * (ε (single 1 1)).powerSeriesPart : k⟦X⟧) : k⸨X⸩) = _
  rw [PowerSeries.coe_mul, PowerSeries.coe_X]
  exact (map_X_eq ε).1.symm

/-- A ring automorphism `ε` of `k⸨X⸩`, for a finite field `k`, that fixes the constants is the
substitution of its formal coordinate: it is determined by the image of the variable
([Abrashkin 2010, §2.1][Abrashkin2010]). -/
theorem eq_substAlgEquiv_coordOfRingEquiv (ε : k⸨X⸩ ≃+* k⸨X⸩) (hC : ∀ c, ε (C c) = C c) :
    ε = (TauCeti.LaurentSeries.substAlgEquiv (coordOfRingEquiv ε)).toRingEquiv := by
  have hX : TauCeti.LaurentSeries.substAlgEquiv (coordOfRingEquiv ε) (single 1 1) =
      ε (single 1 1) := by
    rw [TauCeti.LaurentSeries.coe_substAlgEquiv, TauCeti.LaurentSeries.substAlgHom_single_one,
      coe_coordOfRingEquiv]
  have h := eq_refl_of_map_C_of_map_X
    (ε.trans (TauCeti.LaurentSeries.substAlgEquiv (coordOfRingEquiv ε)).symm.toRingEquiv)
    (fun c ↦ by
      rw [RingEquiv.trans_apply, hC]
      change (TauCeti.LaurentSeries.substAlgEquiv (coordOfRingEquiv ε)).symm (C c) = C c
      rw [← mul_one (C c), HahnSeries.C_mul_eq_smul, map_smul, map_one])
    (by
      rw [RingEquiv.trans_apply, ← hX]
      exact AlgEquiv.symm_apply_apply _ _)
  ext x : 1
  exact (AlgEquiv.symm_apply_eq _).mp congr($h x)

/-- The formal coordinate of the substitution automorphism of a formal coordinate `φ` over a finite
field `k` is `φ`. -/
theorem coordOfRingEquiv_substAlgEquiv (φ : TauCeti.FormalCoordinate k) :
    coordOfRingEquiv (TauCeti.LaurentSeries.substAlgEquiv φ).toRingEquiv = φ := by
  refine TauCeti.FormalCoordinate.ext (HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_)
  rw [coe_coordOfRingEquiv]
  change TauCeti.LaurentSeries.substAlgEquiv φ (single 1 1) = _
  rw [TauCeti.LaurentSeries.coe_substAlgEquiv, TauCeti.LaurentSeries.substAlgHom_single_one]

/-- The formal coordinate of the composite "first `ε₁`, then `ε₂`" of two ring automorphisms of
`k⸨X⸩`, for a finite field `k`, is the product of their formal coordinates, in this order, if `ε₂`
fixes the constants. -/
theorem coordOfRingEquiv_trans (ε₁ ε₂ : k⸨X⸩ ≃+* k⸨X⸩) (hC₂ : ∀ c, ε₂ (C c) = C c) :
    coordOfRingEquiv (ε₁.trans ε₂) = coordOfRingEquiv ε₁ * coordOfRingEquiv ε₂ := by
  refine TauCeti.FormalCoordinate.ext (HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_)
  rw [coe_coordOfRingEquiv, RingEquiv.trans_apply, ← coe_coordOfRingEquiv ε₁,
    TauCeti.FormalCoordinate.toPowerSeries_mul,
    ← TauCeti.LaurentSeries.substAlgHom_coe (coordOfRingEquiv ε₂).constantCoeff_toPowerSeries
      (coordOfRingEquiv ε₂).toPowerSeries_ne_zero,
    ← TauCeti.LaurentSeries.coe_substAlgEquiv]
  exact congr($(eq_substAlgEquiv_coordOfRingEquiv ε₂ hC₂) _)

/-- The matrix of analytic coefficients of the formal coordinate of the composite "first `ε₁`, then
`ε₂`" of two ring automorphisms of `k⸨X⸩`, for a finite field `k`, is the product of the matrices of
the formal coordinates of `ε₁` and of `ε₂`, in this order, if `ε₂` fixes the constants. The sum is
over the indices between `c` and `d`, the others contributing zero. -/
theorem analyticCoeff_coordOfRingEquiv_trans (ε₁ ε₂ : k⸨X⸩ ≃+* k⸨X⸩)
    (hC₂ : ∀ c, ε₂ (C c) = C c) (c d : ℕ) :
    analyticCoeff (coordOfRingEquiv (ε₁.trans ε₂)).toPowerSeries c d =
      ∑ j ∈ Finset.Icc c d, analyticCoeff (coordOfRingEquiv ε₁).toPowerSeries c j *
        analyticCoeff (coordOfRingEquiv ε₂).toPowerSeries j d := by
  rw [coordOfRingEquiv_trans ε₁ ε₂ hC₂, analyticCoeff_mul]

variable (k) in
/-- For a finite field `k`, the isomorphism from the group of formal coordinates over `k` onto the
opposite of the group of automorphisms of `k⸨X⸩` over `k`, which sends `φ` to the substitution
automorphism f ↦ f(φ). Its inverse sends an automorphism to the image of the variable. Composed with
the inverse of `TauCeti.FormalCoordinate.substAlgEquivMulEquiv k`, it identifies the automorphisms
of `k⟦X⟧` over `k` with those of `k⸨X⸩` ([Abrashkin 2010, §2.1][Abrashkin2010]). -/
noncomputable def laurentSubstMulEquiv :
    TauCeti.FormalCoordinate k ≃* (k⸨X⸩ ≃ₐ[k] k⸨X⸩)ᵐᵒᵖ where
  toFun φ := .op (TauCeti.LaurentSeries.substAlgEquiv φ)
  invFun ε := coordOfRingEquiv ε.unop.toRingEquiv
  left_inv := coordOfRingEquiv_substAlgEquiv
  right_inv ε := MulOpposite.unop_injective <| AlgEquiv.ext fun x ↦
    (congr($(eq_substAlgEquiv_coordOfRingEquiv ε.unop.toRingEquiv fun c ↦ by
      change ε.unop (C c) = C c
      rw [← mul_one (C c), HahnSeries.C_mul_eq_smul, map_smul, map_one]) x)).symm
  map_mul' φ ψ := MulOpposite.unop_injective (TauCeti.LaurentSeries.substAlgEquiv_mul φ ψ)

/-- `laurentSubstMulEquiv k` sends a formal coordinate over the finite field `k` to its substitution
automorphism. -/
@[simp]
theorem laurentSubstMulEquiv_apply (φ : TauCeti.FormalCoordinate k) :
    laurentSubstMulEquiv k φ = .op (TauCeti.LaurentSeries.substAlgEquiv φ) := rfl

/-- The inverse of `laurentSubstMulEquiv k`, for a finite field `k`, sends an automorphism of `k⸨X⸩`
over `k` to its formal coordinate. -/
@[simp]
theorem laurentSubstMulEquiv_symm_apply (ε : (k⸨X⸩ ≃ₐ[k] k⸨X⸩)ᵐᵒᵖ) :
    (laurentSubstMulEquiv k).symm ε = coordOfRingEquiv ε.unop.toRingEquiv := rfl

end Automorphism

/-! ## Negative powers of a formal coordinate and the Lagrange identity -/

section Lagrange

variable {κ : Type*} [Field κ]

/-- The substitution of a formal coordinate `φ` over a field `κ` sends the monomial `single n x` to
`x` times the `n`-th power of `φ`, stated coefficient by coefficient. -/
theorem coeff_substAlgEquiv_single (φ : TauCeti.FormalCoordinate κ) (n : ℤ) (x : κ) (j : ℤ) :
    (TauCeti.LaurentSeries.substAlgEquiv φ (single n x)).coeff j =
      x * ((φ.toPowerSeries : κ⸨X⸩) ^ n).coeff j := by
  rw [TauCeti.LaurentSeries.coe_substAlgEquiv, TauCeti.LaurentSeries.substAlgHom_single,
    C_mul_eq_smul, coeff_smul, smul_eq_mul]

/-- For a formal coordinate `φ` over a field `κ`, the power of `φ` of exponent `-(b : ℤ)` is the
monomial `single (-(b : ℤ)) 1` times a power series: the `b`-th power of the inverse of the series
of the coefficients of `φ` shifted by one. -/
theorem coe_zpow_neg_toPowerSeries (φ : TauCeti.FormalCoordinate κ) (b : ℕ) :
    (φ.toPowerSeries : κ⸨X⸩) ^ (-(b : ℤ)) = single (-(b : ℤ)) 1 *
      (((PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) φ.toPowerSeries)⁻¹ ^ b : κ⟦X⟧) :
        κ⸨X⸩) := by
  generalize hU : (PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) φ.toPowerSeries) = U
  have hU0 : PowerSeries.constantCoeff U ≠ 0 := by
    rw [← hU, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    exact φ.isUnit_coeff_one.ne_zero
  have hφ : φ.toPowerSeries = PowerSeries.X * U := by
    have h := PowerSeries.eq_X_mul_shift_add_const φ.toPowerSeries
    rwa [φ.constantCoeff_toPowerSeries, map_zero, add_zero, hU] at h
  have hinv : (φ.toPowerSeries : κ⸨X⸩)⁻¹ = single (-1) 1 * ((U⁻¹ : κ⟦X⟧) : κ⸨X⸩) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [hφ, PowerSeries.coe_mul, PowerSeries.coe_X, mul_mul_mul_comm, single_mul_single,
      ← PowerSeries.coe_mul, PowerSeries.mul_inv_cancel _ hU0, PowerSeries.coe_one, mul_one,
      add_neg_cancel, mul_one, ← C_apply, C_one]
  rw [zpow_neg, zpow_natCast, ← inv_pow, hinv, mul_pow, single_pow, one_pow, nsmul_eq_mul,
    mul_neg_one, PowerSeries.coe_pow]

/-- For a formal coordinate `φ` over a field `κ` and `b < n`, the power of `φ` of exponent
`-(b : ℤ)` has coefficient zero at `-(n : ℤ)`: its pole has order at most `b`. -/
theorem coeff_zpow_neg_toPowerSeries_of_lt (φ : TauCeti.FormalCoordinate κ) {b n : ℕ}
    (h : b < n) : ((φ.toPowerSeries : κ⸨X⸩) ^ (-(b : ℤ))).coeff (-(n : ℤ)) = 0 := by
  rw [coe_zpow_neg_toPowerSeries]
  exact coeff_single_mul_coe_of_lt _ _ (by omega)

/-- The substitution of a formal coordinate `φ` over a field `κ` sends its compositional inverse
`φ⁻¹` to the variable. -/
theorem substAlgHom_coe_inv_toPowerSeries (φ : TauCeti.FormalCoordinate κ) :
    TauCeti.LaurentSeries.substAlgHom φ.constantCoeff_toPowerSeries φ.toPowerSeries_ne_zero
      (φ⁻¹.toPowerSeries : κ⸨X⸩) = single 1 1 := by
  rw [TauCeti.LaurentSeries.substAlgHom_coe, ← TauCeti.FormalCoordinate.toPowerSeries_mul,
    TauCeti.FormalCoordinate.toPowerSeries_inv_mul, PowerSeries.coe_X]

/-- The substitution of a formal coordinate `φ` over a field `κ` sends the `n`-th power of its
compositional inverse `φ⁻¹`, for an integer `n`, to the monomial `single n 1`. -/
theorem substAlgHom_coe_inv_toPowerSeries_zpow (φ : TauCeti.FormalCoordinate κ) (n : ℤ) :
    TauCeti.LaurentSeries.substAlgHom φ.constantCoeff_toPowerSeries φ.toPowerSeries_ne_zero
      ((φ⁻¹.toPowerSeries : κ⸨X⸩) ^ n) = single n 1 := by
  rw [map_zpow₀, substAlgHom_coe_inv_toPowerSeries, ← RatFunc.single_zpow]

/-- A form of **the Lagrange inversion formula**: for a formal coordinate `φ` over a field `κ` and
`c` nonzero in `κ`, the coefficient at `-(c : ℤ)` of the power of exponent `-(b : ℤ)` of the
compositional inverse `φ⁻¹` is `analyticCoeff φ.toPowerSeries c b`. If η is the automorphism that
substitutes `φ`, this is the coefficient of X ^ (-c) in η⁻¹(X) ^ (-b), through which η acts on the
generators of the abelianized inertia group modulo p of the maximal p-extension
([Abrashkin 2010, Prop. 2.1][Abrashkin2010]). -/
theorem coeff_inv_zpow_neg_eq_analyticCoeff (φ : TauCeti.FormalCoordinate κ) {c : ℕ}
    (hc : (c : κ) ≠ 0) (b : ℕ) :
    ((φ⁻¹.toPowerSeries : κ⸨X⸩) ^ (-(b : ℤ))).coeff (-(c : ℤ)) =
      analyticCoeff φ.toPowerSeries c b := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hc Nat.cast_zero
  obtain _ | b := b
  · rw [Nat.cast_zero, neg_zero, zpow_zero, analyticCoeff_of_natCast_eq_zero_right Nat.cast_zero,
      coeff_one, ite_eq_right (by omega)]
  -- the substitution of `φ` preserves the residue of X ^ (c - 1) φ⁻¹(X) ^ (-(b + 1))
  have h := TauCeti.LaurentSeries.coeff_neg_one_substAlgHom_mul_derivative
    φ.constantCoeff_toPowerSeries φ.toPowerSeries_ne_zero φ.order_toPowerSeries
    (single ((c - 1 : ℕ) : ℤ) 1 * (φ⁻¹.toPowerSeries : κ⸨X⸩) ^ (-((b + 1 : ℕ) : ℤ)))
  rw [map_mul, substAlgHom_coe_inv_toPowerSeries_zpow, TauCeti.LaurentSeries.substAlgHom_single,
    C_one, one_mul, zpow_natCast, ← PowerSeries.coe_derivative, ← PowerSeries.coe_pow,
    mul_right_comm, ← PowerSeries.coe_mul, mul_comm,
    coeff_single_mul_coe_of_eq _ b (by push_cast; ring), coeff_pow_mul_derivative _ hc,
    show (-1 : ℤ) = -(c : ℤ) + ((c - 1 : ℕ) : ℤ) by omega, coeff_single_mul_add, one_mul] at h
  exact h.symm

end Lagrange

/-! ## Continuous homomorphisms preserving the constants -/

open scoped RatFunc in
/-- Let `k` and `κ` be fields, `ι : k →+* κ` a homomorphism and `φ` a nonzero power series over `κ`
with zero constant coefficient. A continuous ring homomorphism `ρ` from `k⸨X⸩` to `κ⸨X⸩` that sends
each constant `c` to the constant `ι c`, and the variable to `φ`, is the application of `ι` to the
coefficients followed by the substitution of `φ`. -/
theorem eq_substAlgHom_comp_mapRingHom {k κ : Type*} [Field k] [Field κ] (ι : k →+* κ)
    (ρ : k⸨X⸩ →+* κ⸨X⸩) (hρ : Continuous ρ) (hC : ∀ c, ρ (C c) = C (ι c)) {φ : κ⟦X⟧}
    (hφ : PowerSeries.constantCoeff φ = 0) (hφ₀ : φ ≠ 0) (hX : ρ (single 1 1) = (φ : κ⸨X⸩)) :
    ρ = (TauCeti.LaurentSeries.substAlgHom hφ hφ₀ : κ⸨X⸩ →+* κ⸨X⸩).comp (mapRingHom ι) := by
  have hσ : Continuous ((TauCeti.LaurentSeries.substAlgHom hφ hφ₀ : κ⸨X⸩ →+* κ⸨X⸩).comp
      (mapRingHom ι)) :=
    (TauCeti.LaurentSeries.continuous_substAlgHom hφ hφ₀).comp
      (TauCeti.LaurentSeries.continuous_mapRingHom ι)
  have hmap (n : ℤ) (a : k) : mapRingHom ι (single n a) = single n (ι a) := by
    ext j
    rw [coeff_mapRingHom, coeff_single, coeff_single, apply_ite ι, map_zero]
  -- the two maps agree on the rational functions, which are dense; `k⸨X⸩` is an algebra over
  -- `RatFunc k` by the scoped instance `RatFunc.liftAlgebra`
  have hrat : ρ.comp (algebraMap (RatFunc k) k⸨X⸩) =
      ((TauCeti.LaurentSeries.substAlgHom hφ hφ₀ : κ⸨X⸩ →+* κ⸨X⸩).comp (mapRingHom ι)).comp
        (algebraMap (RatFunc k) k⸨X⸩) := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial k))
      (Polynomial.ringHom_ext (fun c ↦ ?_) ?_)
    · simp only [RingHom.comp_apply, RingHom.coe_coe]
      rw [← IsScalarTower.algebraMap_apply (Polynomial k) (RatFunc k) k⸨X⸩,
        Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_C, PowerSeries.coe_C, hC, C_apply c,
        hmap, ← C_apply, ← LaurentSeries.algebraMap_apply, AlgHom.commutes]
    · simp only [RingHom.comp_apply, RingHom.coe_coe]
      rw [RatFunc.algebraMap_X, RatFunc.coe_X, hX, hmap, map_one,
        TauCeti.LaurentSeries.substAlgHom_single_one]
  exact DFunLike.coe_injective
    (LaurentSeries.coe_range_dense.equalizer hρ hσ (funext fun f ↦ congr($hrat f)))

/-! ## Artin–Schreier coordinates of the image of a monomial -/

section ArtinSchreier

variable {k : Type*} [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p] [PerfectRing k p]

/-- Let `k` be a perfect field of characteristic `p`, `φ` a formal coordinate over `k`, and `c`, `b`
positive integers prime to `p` with `(b : ℕ) < c * p ^ N`. The Artin–Schreier coordinate of index
`c` of the image of `single (-(b : ℤ)) x` under the inverse of the substitution of `φ` is the sum,
over `s < N`, of the value of the `s`-th iterate of `(frobeniusEquiv k p).symm` at `x` times the
coefficient at `-((c * p ^ s : ℕ) : ℤ)` of the power of exponent `-(b : ℤ)` of the compositional
inverse `φ⁻¹`. If η is the automorphism that substitutes `φ`, these are the coefficients of the
series η⁻¹(X) ^ (-b) through which η acts on the generators of the abelianized inertia group modulo
`p` of the maximal `p`-extension ([Abrashkin 2010, Prop. 2.1][Abrashkin2010]). -/
theorem artinSchreierCoord_substAlgEquiv_inv_single (φ : TauCeti.FormalCoordinate k)
    (c b : PrimeToPNat p) (x : k) {N : ℕ} (hN : (b : ℕ) < c * p ^ N) :
    artinSchreierCoord p c (TauCeti.LaurentSeries.substAlgEquiv φ⁻¹ (single (-(b : ℤ)) x)) =
      ∑ s ∈ Finset.range N, (frobeniusEquiv k p).symm^[s]
        (x * ((φ⁻¹.toPowerSeries : k⸨X⸩) ^ (-(b : ℤ))).coeff (-((c * p ^ s : ℕ) : ℤ))) := by
  rw [artinSchreierCoord_eq_sum_of_forall p c (N := N) fun s hs ↦ ?_]
  · simp only [coeff_substAlgEquiv_single]
  · rw [coeff_substAlgEquiv_single, coeff_zpow_neg_toPowerSeries_of_lt _ (hN.trans_le
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.out.pos hs))), mul_zero]

/-- Let `k` be a perfect field of characteristic `p`, `φ` a formal coordinate over `k`, and `c`, `b`
positive integers prime to `p` with `(b : ℕ) < c * p`. The Artin–Schreier coordinate of index `c` of
the image of `single (-(b : ℤ)) x` under the inverse of the substitution of `φ` is
`x * analyticCoeff φ.toPowerSeries c b` ([Abrashkin 2010, Prop. 2.1][Abrashkin2010]). -/
theorem artinSchreierCoord_substAlgEquiv_inv_single_of_lt (φ : TauCeti.FormalCoordinate k)
    (c b : PrimeToPNat p) (x : k) (h : (b : ℕ) < c * p) :
    artinSchreierCoord p c (TauCeti.LaurentSeries.substAlgEquiv φ⁻¹ (single (-(b : ℤ)) x)) =
      x * analyticCoeff φ.toPowerSeries c b := by
  rw [artinSchreierCoord_substAlgEquiv_inv_single p φ c b x (N := 1) (by simpa using h),
    Finset.sum_range_one, Function.iterate_zero, id, pow_zero, mul_one,
    coeff_inv_zpow_neg_eq_analyticCoeff φ ((CharP.cast_eq_zero_iff k p c).not.mpr c.not_dvd)]

/-- Let `k` be a perfect field of characteristic `p`, `φ` a formal coordinate over `k`, and `c`, `b`
positive integers prime to `p` with `(b : ℕ) < c`. The Artin–Schreier coordinate of index `c` of the
image of `single (-(b : ℤ)) x` under the inverse of the substitution of `φ` is zero. -/
theorem artinSchreierCoord_substAlgEquiv_inv_single_eq_zero (φ : TauCeti.FormalCoordinate k)
    (c b : PrimeToPNat p) (x : k) (h : (b : ℕ) < c) :
    artinSchreierCoord p c (TauCeti.LaurentSeries.substAlgEquiv φ⁻¹ (single (-(b : ℤ)) x)) = 0 :=
  artinSchreierCoord_eq_zero_of_forall p c fun s ↦ by
    rw [coeff_substAlgEquiv_single, coeff_zpow_neg_toPowerSeries_of_lt _
      (h.trans_le (Nat.le_mul_of_pos_right _ (pow_pos hp.out.pos s))), mul_zero]

end ArtinSchreier

end LocalFieldReconstruction
