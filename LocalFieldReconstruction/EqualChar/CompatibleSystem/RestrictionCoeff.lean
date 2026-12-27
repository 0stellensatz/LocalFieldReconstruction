module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.CompatibleSystem.ResidueMap
public import LocalFieldReconstruction.EqualChar.Analytic.LaurentSeriesAutomorphism

/-!
# Restriction of the module of special coefficients along a chart

Let `κ` be a perfect field of characteristic `p`, and let `θ` be a nonzero power series over `κ`
with zero constant coefficient. The substitution f ↦ f(θ) is an endomorphism of the field `κ⸨X⸩`. It
is the form that the inclusion of a complete discretely valued field of characteristic `p` with
residue field `κ` into a totally ramified finite extension takes once uniformizers are chosen, `θ`
being the *chart* of the extension, the series that expresses the uniformizer of the smaller field
in that of the larger one. This substitution induces an additive endomorphism `polarSubst p hθ hθ₀`
of the classes of `κ⸨X⸩` modulo the image of the Artin–Schreier map and the power series. This file
defines its transpose `restrictionCoeff p θ` on the module `SpecialCoeff p κ`: the action of
`restrictionCoeff p θ D` on a class is the action of `D` on the image of that class under
`polarSubst p hθ hθ₀`. The component of index `a` of `restrictionCoeff p θ D` is
`evalCoeff p D ((θ : κ⸨X⸩) ^ (-(a : ℤ)))`, so that `restrictionCoeff p θ` is given by the
coefficients `restrCoeff p θ a b r`, of index `-((b * p ^ r : ℕ) : ℤ)`, of the powers of `θ` of
exponent `-(a : ℤ)`. The map `restrictionCoeff p θ` preserves the depth filtration, and if the
derivative of `θ` is not zero, then some coefficient `restrCoeff p θ a b 0` is not zero.

When `θ` is the compositional inverse of a formal coordinate `ψ`, the substitution is an
automorphism of `κ⸨X⸩`, and `restrictionCoeff p ψ⁻¹.toPowerSeries` is the map that the paper denotes
by $\eta^*$ on its module $M_{K \infty}$, which `SpecialCoeff p κ` models, for the automorphism
`TauCeti.LaurentSeries.substAlgEquiv ψ` that substitutes `ψ` for the uniformizer, the paper's
$\eta$. This map is special admissible, which is the independence of the paper's module of the
choice of the uniformizer ([Abrashkin 2010, Prop. 3.1][Abrashkin2010]). Its entries of second index
`0` are the analytic coefficients of `ψ`, and the residue map `piInf p` intertwines it with the
action of `TauCeti.LaurentSeries.substAlgEquiv ψ` on the differentials, which, a differential being
recorded by its coefficient `f` against the differential of the uniformizer, sends `f` to
`f.subst ψ.toPowerSeries * d⁄dX ψ.toPowerSeries` ([Abrashkin 2010, §3.5][Abrashkin2010]).

## Main definitions

* `LocalFieldReconstruction.restrCoeff p θ a b r`: the coefficient of index `-((b * p ^ r : ℕ) : ℤ)`
  of the power of `θ` of exponent `-(a : ℤ)`.
* `LocalFieldReconstruction.restrictionCoeff p θ`: the restriction along `θ`, a linear endomorphism
  of `SpecialCoeff p κ`.
* `LocalFieldReconstruction.polarSubst p hθ hθ₀`: the map that the substitution of `θ` induces on
  the classes of `κ⸨X⸩` modulo the image of the Artin–Schreier map and the power series.

## Main statements

* `LocalFieldReconstruction.restrictionCoeff_apply`,
  `LocalFieldReconstruction.evalPolar_restrictionCoeff`: the components of `restrictionCoeff p θ D`,
  and `restrictionCoeff p θ` as the transpose of `polarSubst p hθ hθ₀`.
* `LocalFieldReconstruction.exists_restrCoeff_ne_zero`: if the derivative of `θ` is not zero, then
  some `restrCoeff p θ a b 0` is not zero.
* `LocalFieldReconstruction.isSpecialAdmissible_restrictionCoeff_inv`,
  `LocalFieldReconstruction.arrayOf_restrictionCoeff_inv_zero`: the restriction along the
  compositional inverse of a formal coordinate `ψ` is special admissible, and its entries of second
  index `0` are the analytic coefficients of `ψ`.
* `LocalFieldReconstruction.piInf_restrictionCoeff_inv`,
  `LocalFieldReconstruction.infMap_restrictionCoeff_inv`: the residue map intertwines that
  restriction with the map that sends `f` to `f.subst ψ.toPowerSeries * d⁄dX ψ.toPowerSeries`, which
  is the map on the power series attached to that restriction.

## Implementation notes

* No extension of fields is introduced: `θ` is any nonzero power series with zero constant
  coefficient. The statements apply to the series that expresses a uniformizer of a field in a
  uniformizer of a totally ramified extension and, for the compositional inverse of a formal
  coordinate, to a change of uniformizer. The prime `p` is an explicit argument of every
  declaration, as in `LocalFieldReconstruction.piInf`.
* The proof of [Abrashkin 2010, Prop. 3.1][Abrashkin2010] computes the images under the paper's
  $\eta^*$, which is `restrictionCoeff p ψ⁻¹.toPowerSeries`, of the generators `specialGen p a n`
  with `0 ≤ n` only, which shows that it maps the paper's module into itself, while the statement
  needs it to map the module onto itself. Here
  `LocalFieldReconstruction.isSpecialAdmissible_restrictionCoeff_inv` holds on the whole module
  `SpecialCoeff p κ`, and the equality is the bijectivity that
  `LocalFieldReconstruction.IsSpecialAdmissible.bijective` deduces from it.
* The paper states without proof that the map on the differentials attached to the system of an
  isomorphism $\eta$ is the map $\Omega^1 (\eta)$ that it induces on the differentials
  ([Abrashkin 2010, §3.5][Abrashkin2010]). Here a differential is recorded by its coefficient `f`, a
  power series, against the differential of the uniformizer, as in `LocalFieldReconstruction.piInf`,
  so that the map that the automorphism `TauCeti.LaurentSeries.substAlgEquiv ψ` induces on the
  differentials sends `f` to `f.subst ψ.toPowerSeries * d⁄dX ψ.toPowerSeries`; the map on
  `SpecialCoeff p κ` that corresponds to it is the restriction along `ψ⁻¹.toPowerSeries`, the
  compositional inverse. The proof is the invariance of the residue under a change of coordinate,
  `TauCeti.LaurentSeries.coeff_neg_one_substAlgHom_mul_derivative`.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

open scoped LaurentSeries PowerSeries

namespace LocalFieldReconstruction

/-!
## The restriction along a chart

Throughout the file, `κ` is a perfect field of characteristic a prime number `p`, and `θ` is a power
series over `κ`. The statements on the coefficients `restrCoeff p θ a b r` alone do not use that `κ`
is perfect.
-/

section Restriction

variable (p : ℕ) [hp : Fact p.Prime] {κ : Type*} [Field κ] [CharP κ p] [PerfectRing κ p]

local notation "V°" => ArtinSchreierPolarQuotient κ⸨X⸩ p (integralPart κ)

/-- The coefficient of index `-((b * p ^ r : ℕ) : ℤ)` of the power of exponent `-(a : ℤ)` of the
power series `θ`, in `κ⸨X⸩`. These are the coefficients of the restriction along `θ`. -/
def restrCoeff (θ : κ⟦X⟧) (a b : PrimeToPNat p) (r : ℕ) : κ :=
  ((θ : κ⸨X⸩) ^ (-(a : ℤ))).coeff (-((b * p ^ r : ℕ) : ℤ))

/-- The restriction along a power series `θ`: the linear endomorphism of the module of special
coefficients that sends `D` to the family whose component of index `a` is the family of the
coefficients of `D` against the power of exponent `-(a : ℤ)` of `θ`. When `θ` is nonzero with zero
constant coefficient, it is the transpose of the map that the substitution of `θ` induces on the
classes of `κ⸨X⸩` modulo the image of the Artin–Schreier map and the power series, by
`LocalFieldReconstruction.evalPolar_restrictionCoeff`. For the compositional inverse of a formal
coordinate, it is the map on `SpecialCoeff p κ`, the model of the paper's module $M_{K \infty}$,
that the paper attaches to an automorphism ([Abrashkin 2010, §3.1][Abrashkin2010]). -/
def restrictionCoeff (θ : κ⟦X⟧) : SpecialCoeff p κ →ₗ[κ] SpecialCoeff p κ :=
  arrayMap p fun a ↦ laurentColumn p ((θ : κ⸨X⸩) ^ (-(a : ℤ)))

/-- The component of index `a` of `restrictionCoeff p θ D` is the family of the coefficients of `D`
against the power of exponent `-(a : ℤ)` of `θ`. -/
theorem restrictionCoeff_apply (θ : κ⟦X⟧) (D : SpecialCoeff p κ) (a : PrimeToPNat p) :
    restrictionCoeff p θ D a = evalCoeff p D ((θ : κ⸨X⸩) ^ (-(a : ℤ))) := rfl

/-- The coefficient of index `(a, n)` of `restrictionCoeff p θ D` is the sum, over the pairs `br`,
of the products of the image under `frobeniusZPow κ p n` of `restrCoeff p θ a br.1 br.2` and of
`D br.1 (n + br.2)`. -/
theorem restrictionCoeff_apply_apply (θ : κ⟦X⟧) (D : SpecialCoeff p κ) (a : PrimeToPNat p)
    (n : ℤ) : restrictionCoeff p θ D a n =
      (laurentColumn p ((θ : κ⸨X⸩) ^ (-(a : ℤ)))).sum fun br _ ↦
        frobeniusZPow κ p n (restrCoeff p θ a br.1 br.2) * D br.1 (n + br.2) :=
  evalCoeff_apply p D _ n

/-- If `D` has depth below `ρ`, then so has its restriction `restrictionCoeff p θ D` along any power
series `θ`. -/
theorem restrictionCoeff_mem_depthLT (θ : κ⟦X⟧) {ρ : ℤ} {D : SpecialCoeff p κ}
    (h : D ∈ depthLT p κ ρ) : restrictionCoeff p θ D ∈ depthLT p κ ρ :=
  arrayMap_mem_depthLT p _ h

/-- The coefficient of index `(a, -1)` of the restriction along `θ` of the generator
`specialGen p b (-1)` is the image under the inverse of the Frobenius of `restrCoeff p θ a b 0`. -/
theorem restrictionCoeff_specialGen_neg_one (θ : κ⟦X⟧) (a b : PrimeToPNat p) :
    restrictionCoeff p θ (specialGen p b (-1)) a (-1) =
      frobeniusZPow κ p (-1) (restrCoeff p θ a b 0) := by
  rw [restrictionCoeff_apply_apply, Finsupp.sum, Finset.sum_eq_single (b, 0)]
  · simp [specialGen_apply]
  · rintro ⟨b', r⟩ - h
    rw [specialGen_apply, ite_eq_right, mul_zero]
    rintro ⟨rfl, h0⟩
    exact h (by rw [show r = 0 by omega])
  · intro h
    have h0 := Finsupp.notMem_support_iff.1 h
    rw [laurentColumn_apply, RingEquiv.map_eq_zero_iff] at h0
    rw [restrCoeff, h0, map_zero, zero_mul]

/-! ## The transpose of the restriction -/

/-- The additive endomorphism of the classes of `κ⸨X⸩` modulo the image of the Artin–Schreier map
and the power series that the substitution of a nonzero power series `θ` with zero constant
coefficient induces: it sends the class of `z` to the class of the series obtained by substituting
`θ` for the variable in `z`. -/
def polarSubst {θ : κ⟦X⟧} (hθ : PowerSeries.constantCoeff θ = 0) (hθ₀ : θ ≠ 0) : V° →+ V° :=
  ArtinSchreierPolarQuotient.lift p
    ((ArtinSchreierPolarQuotient.mk p (integralPart κ)).comp
      (TauCeti.LaurentSeries.substAlgHom hθ hθ₀ : κ⸨X⸩ →+* κ⸨X⸩).toAddMonoidHom)
    (fun y ↦ by
      rw [AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, map_sub,
        map_pow, ArtinSchreierPolarQuotient.mk_pow_sub_self])
    fun i hi ↦ by
      obtain ⟨g, rfl⟩ := RingHom.mem_range.1 hi
      rw [AddMonoidHom.comp_apply, ArtinSchreierPolarQuotient.mk_eq_zero_iff,
        RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass]
      refine le_sup_right (α := AddSubgroup κ⸨X⸩) ?_
      rw [RingHom.coe_coe, TauCeti.LaurentSeries.substAlgHom_coe]
      exact coe_mem_integralPart _

omit [PerfectRing κ p] in
/-- The map that the substitution of a nonzero power series `θ` with zero constant coefficient
induces sends the class of `z` to the class of the image of `z` under
`TauCeti.LaurentSeries.substAlgHom hθ hθ₀`. -/
@[simp]
theorem polarSubst_mk {θ : κ⟦X⟧} (hθ : PowerSeries.constantCoeff θ = 0) (hθ₀ : θ ≠ 0)
    (z : κ⸨X⸩) :
    polarSubst p hθ hθ₀ (ArtinSchreierPolarQuotient.mk p (integralPart κ) z) =
      ArtinSchreierPolarQuotient.mk p (integralPart κ)
        (TauCeti.LaurentSeries.substAlgHom hθ hθ₀ z) :=
  rfl

/-- The map that the substitution of a nonzero power series `θ` with zero constant coefficient
induces sends the class of the monomial `HahnSeries.single (-(b : ℤ)) x` to the class of the product
of `HahnSeries.C x` and of the power of exponent `-(b : ℤ)` of `θ`. -/
theorem polarSubst_monomial {θ : κ⟦X⟧} (hθ : PowerSeries.constantCoeff θ = 0) (hθ₀ : θ ≠ 0)
    (b : PrimeToPNat p) (x : κ) :
    polarSubst p hθ hθ₀ (polarQuotientMonomial p b x) =
      ArtinSchreierPolarQuotient.mk p (integralPart κ)
        (HahnSeries.C x * (θ : κ⸨X⸩) ^ (-(b : ℤ))) := by
  rw [polarQuotientMonomial_apply, polarSubst_mk, TauCeti.LaurentSeries.substAlgHom_single]

/-- For a nonzero power series `θ` with zero constant coefficient, the restriction along `θ` is the
transpose of the map that the substitution of `θ` induces on the classes of `κ⸨X⸩` modulo the image
of the Artin–Schreier map and the power series: the action of `restrictionCoeff p θ D` on a class
`v` is the action of `D` on `polarSubst p hθ hθ₀ v`. -/
theorem evalPolar_restrictionCoeff {θ : κ⟦X⟧} (hθ : PowerSeries.constantCoeff θ = 0)
    (hθ₀ : θ ≠ 0) (D : SpecialCoeff p κ) (v : V°) :
    evalPolar p (restrictionCoeff p θ D) v = evalPolar p D (polarSubst p hθ hθ₀ v) := by
  suffices h : (evalPolar p (restrictionCoeff p θ D)).comp (polarQuotientEquiv p).toAddMonoidHom =
      ((evalPolar p D).comp (polarSubst p hθ hθ₀)).comp (polarQuotientEquiv p).toAddMonoidHom by
    simpa using DFunLike.congr_fun h ((polarQuotientEquiv p).symm v)
  refine Finsupp.addHom_ext fun b x ↦ ?_
  change evalPolar p (restrictionCoeff p θ D) (polarQuotientMonomial p b x) =
    evalPolar p D (polarSubst p hθ hθ₀ (polarQuotientMonomial p b x))
  rw [evalPolar_monomial, restrictionCoeff_apply, sigmaPoly_evalCoeff, polarSubst_monomial]

/-! ## A nonzero coefficient of index `0` -/

omit hp [CharP κ p] [PerfectRing κ p] in
private theorem order_zpow {x : κ⸨X⸩} (hx : x ≠ 0) (n : ℤ) : (x ^ n).order = n * x.order := by
  have hinv : x⁻¹.order = -x.order := by
    have h := HahnSeries.order_mul hx (inv_ne_zero hx)
    rw [mul_inv_cancel₀ hx, HahnSeries.order_one] at h
    omega
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, HahnSeries.order_pow, nsmul_eq_mul]
  · rw [zpow_neg, zpow_natCast, ← inv_pow, HahnSeries.order_pow, hinv, nsmul_eq_mul, neg_mul,
      mul_neg]

omit [PerfectRing κ p] in
/-- Let `θ` be a nonzero power series with zero constant coefficient whose derivative is not zero.
Then some coefficient `restrCoeff p θ a b 0` is not zero: some power of `θ` of exponent `-(a : ℤ)`,
with `a` prime to `p`, has a nonzero coefficient of index `-(b : ℤ)` with `b` prime to `p`. Indeed,
for `a` large, the derivative of that power is not zero and has a pole. The derivative of `θ` is not
zero when the extension that `θ` describes is separable. -/
theorem exists_restrCoeff_ne_zero {θ : κ⟦X⟧} (hθ : PowerSeries.constantCoeff θ = 0) (hθ₀ : θ ≠ 0)
    (hθ' : d⁄dX θ ≠ 0) : ∃ a b : PrimeToPNat p, restrCoeff p θ a b 0 ≠ 0 := by
  have hΘ : (θ : κ⸨X⸩) ≠ 0 := (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).2 hθ₀
  have hΘ' : ((d⁄dX θ : κ⟦X⟧) : κ⸨X⸩) ≠ 0 :=
    (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).2 hθ'
  -- the order of `θ` is positive
  have he : 1 ≤ (θ : κ⸨X⸩).order := by
    by_contra h
    refine hΘ (HahnSeries.coeff_order_eq_zero.1 ?_)
    rw [PowerSeries.coeff_coe]
    split_ifs with h0
    · rfl
    · rw [show (θ : κ⸨X⸩).order = 0 by omega]
      simpa using hθ
  -- an index `a` above the order of the derivative of `θ`
  obtain ⟨a, ha⟩ : ∃ a : PrimeToPNat p, ((d⁄dX θ : κ⟦X⟧) : κ⸨X⸩).order < (a : ℕ) := by
    refine ⟨⟨((d⁄dX θ : κ⟦X⟧) : κ⸨X⸩).order.toNat * p + 1, Nat.succ_pos _, fun h ↦
      hp.out.not_dvd_one ((Nat.dvd_add_right (dvd_mul_left p _)).1 h)⟩, ?_⟩
    have h1 := Nat.le_mul_of_pos_right ((d⁄dX θ : κ⟦X⟧) : κ⸨X⸩).order.toNat hp.out.pos
    change _ < ((((d⁄dX θ : κ⟦X⟧) : κ⸨X⸩).order.toNat * p + 1 : ℕ) : ℤ)
    omega
  have haκ : ((-(a : ℤ) : ℤ) : κ) ≠ 0 := by
    rw [Int.cast_neg, Int.cast_natCast, neg_ne_zero]
    exact (CharP.cast_eq_zero_iff κ p a).not.2 a.not_dvd
  -- the derivative of the power of exponent `-a` of `θ`, and its order
  have hg : LaurentSeries.derivative κ ((θ : κ⸨X⸩) ^ (-(a : ℤ))) =
      HahnSeries.C ((-(a : ℤ) : ℤ) : κ) *
        ((θ : κ⸨X⸩) ^ (-(a : ℤ) - 1) * ((d⁄dX θ : κ⟦X⟧) : κ⸨X⸩)) := by
    rw [← TauCeti.laurentSeriesDerivation_apply, Derivation.leibniz_zpow,
      TauCeti.laurentSeriesDerivation_apply, ← PowerSeries.coe_derivative, smul_eq_mul,
      HahnSeries.C_mul_eq_smul, Int.cast_smul_eq_zsmul]
  have hpow : (θ : κ⸨X⸩) ^ (-(a : ℤ) - 1) ≠ 0 := zpow_ne_zero _ hΘ
  have hg0 : LaurentSeries.derivative κ ((θ : κ⸨X⸩) ^ (-(a : ℤ))) ≠ 0 := by
    rw [hg]
    exact mul_ne_zero (HahnSeries.C_ne_zero haκ) (mul_ne_zero hpow hΘ')
  have hord : (LaurentSeries.derivative κ ((θ : κ⸨X⸩) ^ (-(a : ℤ)))).order =
      (-(a : ℤ) - 1) * (θ : κ⸨X⸩).order + ((d⁄dX θ : κ⟦X⟧) : κ⸨X⸩).order := by
    rw [hg, HahnSeries.order_mul (HahnSeries.C_ne_zero haκ) (mul_ne_zero hpow hΘ'),
      HahnSeries.order_C, zero_add, HahnSeries.order_mul hpow hΘ', order_zpow hΘ]
  -- the coefficient of the power at `j`, one more than the order of its derivative, is not zero
  obtain ⟨j, hj⟩ : ∃ j : ℤ,
      (LaurentSeries.derivative κ ((θ : κ⸨X⸩) ^ (-(a : ℤ)))).order = j - 1 :=
    ⟨_, (add_sub_cancel_right _ _).symm⟩
  have hc := HahnSeries.coeff_order_eq_zero.not.2 hg0
  rw [hj, LaurentSeries.coeff_derivative_sub_one, zsmul_eq_mul, mul_eq_zero, not_or] at hc
  have hj0 : ¬(p : ℤ) ∣ j := fun h ↦ hc.1 ((CharP.intCast_eq_zero_iff κ p j).2 h)
  have hjneg : j < 0 := by
    have h1 : j ≠ 0 := fun h ↦ hj0 (h ▸ dvd_zero _)
    have h2 : ((a : ℤ) + 1) * 1 ≤ ((a : ℤ) + 1) * (θ : κ⸨X⸩).order :=
      mul_le_mul_of_nonneg_left he (by omega)
    have h3 : (-(a : ℤ) - 1) * (θ : κ⸨X⸩).order = -(((a : ℤ) + 1) * (θ : κ⸨X⸩).order) := by ring
    rw [hord, h3] at hj
    omega
  refine ⟨a, ⟨(-j).toNat, by omega, fun h ↦ hj0 ?_⟩, ?_⟩
  · rw [← dvd_neg, ← Int.toNat_of_nonneg (show 0 ≤ -j by omega)]
    exact Int.natCast_dvd_natCast.2 h
  · have hb : -(((-j).toNat * p ^ 0 : ℕ) : ℤ) = j := by
      rw [pow_zero, mul_one, Int.toNat_of_nonneg (by omega), neg_neg]
    change ((θ : κ⸨X⸩) ^ (-(a : ℤ))).coeff (-(((-j).toNat * p ^ 0 : ℕ) : ℤ)) ≠ 0
    rw [hb]
    exact hc.2

end Restriction

/-! ## The restriction along the inverse of a formal coordinate -/

section Automorphism

variable (p : ℕ) [hp : Fact p.Prime] {κ : Type*} [Field κ] [CharP κ p] [PerfectRing κ p]

omit hp [CharP κ p] [PerfectRing κ p] in
/-- For a formal coordinate `ψ`, the coefficient `restrCoeff p ψ⁻¹.toPowerSeries a b r` vanishes if
`(a : ℕ) < b * p ^ r`: the power of exponent `-(a : ℤ)` of the compositional inverse of `ψ` has a
pole of order `a`. -/
theorem restrCoeff_inv_eq_zero (ψ : TauCeti.FormalCoordinate κ) {a b : PrimeToPNat p} {r : ℕ}
    (h : (a : ℕ) < b * p ^ r) : restrCoeff p ψ⁻¹.toPowerSeries a b r = 0 :=
  coeff_zpow_neg_toPowerSeries_of_lt ψ⁻¹ h

omit hp [PerfectRing κ p] in
/-- For a formal coordinate `ψ`, the coefficient `restrCoeff p ψ⁻¹.toPowerSeries b a 0` is the
analytic coefficient `analyticCoeff ψ.toPowerSeries a b`. This is the Lagrange inversion formula
`LocalFieldReconstruction.coeff_inv_zpow_neg_eq_analyticCoeff`. -/
theorem restrCoeff_inv_zero (ψ : TauCeti.FormalCoordinate κ) (a b : PrimeToPNat p) :
    restrCoeff p ψ⁻¹.toPowerSeries b a 0 = analyticCoeff ψ.toPowerSeries a b := by
  rw [restrCoeff, pow_zero, mul_one]
  exact coeff_inv_zpow_neg_eq_analyticCoeff ψ ((CharP.cast_eq_zero_iff κ p a).not.2 a.not_dvd) b

private theorem isSpecialArray_laurentColumn_inv (ψ : TauCeti.FormalCoordinate κ) :
    IsSpecialArray p fun b ↦ laurentColumn p ((ψ⁻¹.toPowerSeries : κ⸨X⸩) ^ (-(b : ℤ))) := by
  refine ⟨fun b a m h ↦ not_lt.1 fun hlt ↦ h ?_, fun b ↦ ?_⟩
  · exact (laurentColumn_apply p _ _).trans
      ((RingEquiv.map_eq_zero_iff _).2 (restrCoeff_inv_eq_zero p ψ hlt))
  · rw [laurentColumn_apply]
    exact (RingEquiv.map_ne_zero_iff _).2 (((restrCoeff_inv_zero p ψ b b).trans
      (analyticCoeff_toPowerSeries_self ψ
        ((CharP.cast_eq_zero_iff κ p b).not.2 b.not_dvd))).trans_ne
      (pow_ne_zero _ ψ.isUnit_coeff_one.ne_zero))

/-- The restriction along the compositional inverse of a formal coordinate `ψ` is special
admissible. In the paper, this restriction is the map $\eta^*$, for the automorphism
`TauCeti.LaurentSeries.substAlgEquiv ψ` that substitutes for the uniformizer another uniformizer,
the series `ψ`, and the statement is that it maps the module `SpecialCoeff p κ` onto itself, that
is, that the paper's module does not depend on the choice of the uniformizer. The proof of the paper
computes the map on the generators `specialGen p a n` with `0 ≤ n`, which gives an inclusion; here
the map is defined on the whole module, and it is bijective by
`LocalFieldReconstruction.IsSpecialAdmissible.bijective`
([Abrashkin 2010, Prop. 3.1][Abrashkin2010]). -/
theorem isSpecialAdmissible_restrictionCoeff_inv (ψ : TauCeti.FormalCoordinate κ) :
    IsSpecialAdmissible p (restrictionCoeff p ψ⁻¹.toPowerSeries) :=
  isSpecialAdmissible_arrayMap p (isSpecialArray_laurentColumn_inv p ψ)

/-- The entry of index `(b, (a, m))` of the column array of the restriction along the compositional
inverse of a formal coordinate `ψ` is the image under `frobeniusZPow κ p (-(m : ℤ))` of
`restrCoeff p ψ⁻¹.toPowerSeries b a m`. These entries are the paper's coefficients
$\alpha^\infty_{a, b, -m} (\eta^*)$ ([Abrashkin 2010, Prop. 3.1][Abrashkin2010]). -/
theorem arrayOf_restrictionCoeff_inv (ψ : TauCeti.FormalCoordinate κ) (a b : PrimeToPNat p)
    (m : ℕ) : arrayOf p (restrictionCoeff p ψ⁻¹.toPowerSeries) b (a, m) =
      frobeniusZPow κ p (-(m : ℤ)) (restrCoeff p ψ⁻¹.toPowerSeries b a m) :=
  DFunLike.congr_fun (congrFun (arrayOf_arrayMap p (isSpecialArray_laurentColumn_inv p ψ).1) b)
    (a, m)

/-- The entry of index `(b, (a, 0))` of the column array of the restriction along the compositional
inverse of a formal coordinate `ψ` is the analytic coefficient `analyticCoeff ψ.toPowerSeries a b`:
the analytic part of this restriction is the matrix of the analytic coefficients of `ψ`. -/
theorem arrayOf_restrictionCoeff_inv_zero (ψ : TauCeti.FormalCoordinate κ) (a b : PrimeToPNat p) :
    arrayOf p (restrictionCoeff p ψ⁻¹.toPowerSeries) b (a, 0) =
      analyticCoeff ψ.toPowerSeries a b := by
  rw [arrayOf_restrictionCoeff_inv, Nat.cast_zero, neg_zero, frobeniusZPow_zero,
    RingEquiv.refl_apply, restrCoeff_inv_zero]

/-! ## The compatibility of the residue map with the action on differentials -/

/-- For a formal coordinate `ψ`, the residue map `piInf p` intertwines the restriction along the
compositional inverse of `ψ` and the map that sends a power series `f` to
`f.subst ψ.toPowerSeries * d⁄dX ψ.toPowerSeries`. A differential being recorded by its coefficient
`f` against the differential of the uniformizer, the latter is the action on the differentials of
the automorphism `TauCeti.LaurentSeries.substAlgEquiv ψ`: the paper states without proof that it is
the map on the differentials attached to the system of that automorphism
([Abrashkin 2010, §3.5][Abrashkin2010]). -/
theorem piInf_restrictionCoeff_inv (ψ : TauCeti.FormalCoordinate κ) (D : SpecialCoeff p κ) :
    piInf p (restrictionCoeff p ψ⁻¹.toPowerSeries D) =
      (piInf p D).subst ψ.toPowerSeries * d⁄dX ψ.toPowerSeries := by
  ext j
  obtain ⟨b, k, rfl⟩ := PrimeToPNat.exists_eq_mul_pow_sub_one p j
  have hpos : 0 < (b : ℕ) * p ^ k := Nat.mul_pos b.coe_pos (pow_pos hp.out.pos k)
  -- the coefficient is a residue against a power of the compositional inverse of `ψ`
  have h1 := evalCoeff_pow_char_pow p D ((ψ⁻¹.toPowerSeries : κ⸨X⸩) ^ (-(b : ℤ))) 0 k
  have h2 : ((ψ⁻¹.toPowerSeries : κ⸨X⸩) ^ (-(b : ℤ))) ^ p ^ k =
      (ψ⁻¹.toPowerSeries : κ⸨X⸩) ^ (-((b * p ^ k : ℕ) : ℤ)) := by
    rw [← zpow_natCast, ← zpow_mul]
    congr 1
    push_cast
    ring
  rw [zero_add, h2, evalCoeff_zero] at h1
  -- the residue is invariant under the substitution of `ψ`
  have h3 := TauCeti.LaurentSeries.coeff_neg_one_substAlgHom_mul_derivative
    ψ.constantCoeff_toPowerSeries ψ.toPowerSeries_ne_zero ψ.order_toPowerSeries
    ((ψ⁻¹.toPowerSeries : κ⸨X⸩) ^ (-((b * p ^ k : ℕ) : ℤ)) * (piInf p D : κ⸨X⸩))
  have h4 : (-1 : ℤ) = (((b : ℕ) * p ^ k - 1 : ℕ) : ℤ) + -((b * p ^ k : ℕ) : ℤ) := by omega
  rw [map_mul, substAlgHom_coe_inv_toPowerSeries_zpow, TauCeti.LaurentSeries.substAlgHom_coe,
    ← PowerSeries.coe_derivative, mul_assoc, ← PowerSeries.coe_mul, h4,
    HahnSeries.coeff_single_mul_add, one_mul, LaurentSeries.coeff_coe_powerSeries] at h3
  rw [coeff_piInf, restrictionCoeff_apply, ← h1, h3, ← h4]

/-- For a formal coordinate `ψ`, the map on the power series attached to the restriction along the
compositional inverse of `ψ` sends every power series `f` to
`f.subst ψ.toPowerSeries * d⁄dX ψ.toPowerSeries`: on all the differentials, the map attached to the
system of the automorphism `TauCeti.LaurentSeries.substAlgEquiv ψ` is the action of that
automorphism on the differentials, the paper's $\Omega^1 (\eta)$
([Abrashkin 2010, §3.5][Abrashkin2010]). -/
theorem infMap_restrictionCoeff_inv (ψ : TauCeti.FormalCoordinate κ) (f : κ⟦X⟧) :
    infMap p (restrictionCoeff p ψ⁻¹.toPowerSeries) f =
      f.subst ψ.toPowerSeries * d⁄dX ψ.toPowerSeries := by
  have h := eq_infMap_of_forall (isSpecialAdmissible_restrictionCoeff_inv p ψ)
    (LinearMap.mulRight κ (d⁄dX ψ.toPowerSeries) ∘ₗ
      (PowerSeries.substAlgHom ψ.hasSubst).toLinearMap)
    (fun D ↦ by
      rw [piInf_restrictionCoeff_inv, LinearMap.comp_apply, LinearMap.mulRight_apply,
        AlgHom.toLinearMap_apply, PowerSeries.coe_substAlgHom])
    fun r g hg ↦ by
      rw [LinearMap.comp_apply, LinearMap.mulRight_apply, AlgHom.toLinearMap_apply,
        PowerSeries.coe_substAlgHom]
      exact (PowerSeries.X_pow_dvd_subst ψ.constantCoeff_toPowerSeries hg).mul_right _
  rw [← h, LinearMap.comp_apply, LinearMap.mulRight_apply, AlgHom.toLinearMap_apply,
    PowerSeries.coe_substAlgHom]

end Automorphism

end LocalFieldReconstruction
