module

public import Mathlib
public import TauCeti.RingTheory.Derivation.Determinant
public import TauCeti.RingTheory.LaurentSeries.LogDeriv
public import LocalFieldReconstruction.LaurentSeries.CartierIdentity
public import LocalFieldReconstruction.LaurentSeries.SubstChartBasis

/-!
# The residue of a trace in a substitution chart

Let `κ` be a perfect field of characteristic `p`, and `g : κ⟦X⟧` a nonzero power series with zero
constant coefficient and derivative g'. The substitution chart
`LocalFieldReconstruction.SubstChart κ g` is the Laurent series field in a variable u, a finite
extension of the Laurent series field in a variable t through t = g(u). This file proves that the
trace of this extension preserves residues: for every h in the chart, the coefficient of t⁻¹ in the
trace Tr(h) is the coefficient of u⁻¹ in h g'. In terms of differential forms, dt is g' du, so that
h g' du is the form h dt written in u, and the statement is that h dt and Tr(h) dt have the same
residue. The formula is Hasse's, for the completions of an extension of function fields at a place
and at the place below it; it is quoted from him, without proof, in
([Schmid 1936, §1, (4b), p.96][Schmid1936]). The residue there is followed by the trace to the field
of constants, which is the identity when that field is `κ`. No hypothesis is made here on the
ramification, which may be wild, nor on g', which may vanish. The case t = uᵈ, over any field, is
`TauCeti.LaurentSeries.Level.coeff_neg_one_trace`.

Since the trace is linear over the base, the formula for the products of h with the powers of t
gives all the coefficients of Tr(h). When g' is nonzero, the trace of the form φ du is defined as
Tr(φ / g') dt, since φ du is (φ / g') dt. Its coefficients are then read off from φ alone, without
g'.

When g' is zero, the chart is not separable over its base, and both sides vanish. Suppose that g' is
nonzero, and let w be the inverse of u g', so that w dt is du / u. The residue of Tr(h) dt and that
of h dt are two `κ`-linear forms in h, and the proof compares them on the following elements.

* Both vanish when h dt is exact. The derivation z ↦ z' / g' of the chart extends the derivative in
  t, so it commutes with the trace, and the trace of an exact form is exact.
* Both vanish when h is a power series in u, since Tr(h) is then a power series in t.
* Both are 1 when h is w. Since w is the logarithmic derivative of u, its trace is the logarithmic
  derivative of the norm of u, whose residue is the order of this norm in t, which is 1.
* The value of either at xᵖ w is the `p`-th power of its value at x w. For the trace this comes from
  **Cartier's identity**, in the form `LocalFieldReconstruction.exists_derivative_div_eq_sub`: the
  form (w - wᵖ tᵖ⁻¹) dt is exact. So the trace of xᵖ w has the same residue as that of (x w)ᵖ tᵖ⁻¹,
  which is tᵖ⁻¹ times the `p`-th power of Tr(x w).

Every h is a power series plus a finite sum of terms c uʲ w, with c in `κ`. Such a term gives an
exact form if `p` does not divide j, and it is c w if j is 0. Otherwise j is `p` times some i, and c
is bᵖ for some b, since `κ` is perfect. The term is then xᵖ w with x = b uⁱ, and since i has a
smaller absolute value than j, the two residues agree by induction. No infinite sum is involved, and
no continuity. We know of no published source for this proof.

## Main definitions

* `LocalFieldReconstruction.SubstChart.differentialTrace g`: the trace of differential forms,
  sending φ to the trace of φ / g'.

## Main statements

* `LocalFieldReconstruction.SubstChart.coeff_neg_one_trace`: the residue of Tr(h) dt is the residue
  of h g' du.
* `LocalFieldReconstruction.SubstChart.coeff_trace`,
  `LocalFieldReconstruction.SubstChart.trace_eq_iff_coeff`: every coefficient of a trace as a
  residue in u.
* `LocalFieldReconstruction.SubstChart.differentialTrace_substAlgHom_mul`: the trace of differential
  forms is linear over the base.
* `LocalFieldReconstruction.SubstChart.coeff_differentialTrace`: every coefficient of the trace of a
  form φ du as a residue in u.

## Implementation notes

* The prime `p` is an explicit argument of the theorems whose conclusion does not mention it. The
  field `κ` is perfect but need not be finite: the formula is also meant for an infinite algebraic
  extension of a finite field.
* A differential form is represented by its coefficient: φ du in the chart by φ, and f dt in the
  base by f. So `differentialTrace g` is an additive map from `κ⸨X⸩` to itself. It is unrelated to
  `Algebra.traceForm`, the bilinear form of the trace. It is zero when g' is, since then φ / g' is.
* The derivative g' is written `((d⁄dX g : κ⟦X⟧) : κ⸨X⸩)`, as in
  `LocalFieldReconstruction.SubstChart.derivation g`.

## References

* [Schmid1936] H. L. Schmid, *Über das Reziprozitätsgesetz in relativ-zyklischen algebraischen
  Funktionenkörpern mit endlichem Konstantenkörper*, Math. Z. **40** (1936), 94–109.
-/

@[expose] public section

open HahnSeries PowerSeries TauCeti.LaurentSeries
open scoped LaurentSeries PowerSeries

namespace LocalFieldReconstruction

namespace SubstChart

variable {κ : Type*} [Field κ] (g : κ⟦X⟧) [Fact (PowerSeries.constantCoeff g = 0)] [Fact (g ≠ 0)]

/-! ## The two residues -/

/-- The residue of Tr(h) dt, as a `κ`-linear form in `h`. -/
noncomputable def traceResidue : SubstChart κ g →ₗ[κ] κ where
  toFun h := (Algebra.trace κ⸨X⸩ (SubstChart κ g) h).coeff (-1)
  map_add' x y := by rw [map_add, coeff_add]
  map_smul' c x := by
    rw [LinearMap.map_smul_of_tower, HahnSeries.coeff_smul, RingHom.id_apply]

/-- The residue of Tr(h) dt is the coefficient of t⁻¹ in Tr(h). -/
private theorem traceResidue_apply (h : SubstChart κ g) :
    traceResidue g h = (Algebra.trace κ⸨X⸩ (SubstChart κ g) h).coeff (-1) := rfl

/-- The residue of the form h dt, which is h g' du, as a `κ`-linear form in `h`. -/
noncomputable def chartResidue : SubstChart κ g →ₗ[κ] κ where
  toFun h := (h.toLaurentSeries * ((d⁄dX g : κ⟦X⟧) : κ⸨X⸩)).coeff (-1)
  map_add' x y := by rw [toLaurentSeries_add, add_mul, coeff_add]
  map_smul' c x := by
    rw [toLaurentSeries_smul, smul_mul_assoc, HahnSeries.coeff_smul, RingHom.id_apply]

/-- The residue of h dt is the coefficient of u⁻¹ in h g'. -/
private theorem chartResidue_apply (h : SubstChart κ g) :
    chartResidue g h = (h.toLaurentSeries * ((d⁄dX g : κ⟦X⟧) : κ⸨X⸩)).coeff (-1) := rfl

/-! ## Exact forms and power series -/

omit [Fact (PowerSeries.constantCoeff g = 0)] [Fact (g ≠ 0)] in
variable {g} in
/-- When g' is nonzero, it is also nonzero as a Laurent series. -/
private theorem coe_derivative_ne_zero (hg' : d⁄dX g ≠ 0) : ((d⁄dX g : κ⟦X⟧) : κ⸨X⸩) ≠ 0 :=
  (map_ne_zero_iff _ ofPowerSeries_injective).mpr hg'

/-- The trace of an exact form has residue 0: the trace commutes with the derivations, so it is
exact. -/
private theorem traceResidue_derivation (hg' : d⁄dX g ≠ 0) (y : SubstChart κ g) :
    traceResidue g (derivation g y) = 0 := by
  rw [traceResidue_apply, ← Derivation.map_trace (TauCeti.laurentSeriesAlgebraDerivation κ)
    (derivation g) (derivation_algebraMap' g hg'), TauCeti.laurentSeriesAlgebraDerivation_apply,
    LaurentSeries.coeff_neg_one_derivative]

/-- An exact form has residue 0. -/
private theorem chartResidue_derivation (hg' : d⁄dX g ≠ 0) (y : SubstChart κ g) :
    chartResidue g (derivation g y) = 0 := by
  rw [chartResidue_apply, derivation_apply, toLaurentSeries_mul, toLaurentSeries_inv,
    toLaurentSeries_ofLaurentSeries, laurentDerivation_apply, toLaurentSeries_ofLaurentSeries,
    mul_right_comm, inv_mul_cancel₀ (coe_derivative_ne_zero hg'), one_mul,
    LaurentSeries.coeff_neg_one_derivative]

/-- The residue of Tr(q) dt is 0 for a power series `q` in u, since Tr(q) is a power series in t. -/
private theorem traceResidue_coe (q : κ⟦X⟧) : traceResidue g (.ofLaurentSeries (q : κ⸨X⸩)) = 0 := by
  obtain ⟨r, hr⟩ := exists_trace_eq_coe g q
  rw [traceResidue_apply, hr, PowerSeries.coeff_coe, ite_eq_left (by decide)]

/-- The residue of q dt is 0 for a power series `q` in u. -/
private theorem chartResidue_coe (q : κ⟦X⟧) : chartResidue g (.ofLaurentSeries (q : κ⸨X⸩)) = 0 := by
  rw [chartResidue_apply, toLaurentSeries_ofLaurentSeries, ← PowerSeries.coe_mul,
    PowerSeries.coeff_coe, ite_eq_left (by decide)]

/-! ## The logarithmic form du / u -/

/-- The logarithmic derivative w of the chart variable u, so that du / u is w dt. -/
noncomputable def dlogParameter : SubstChart κ g :=
  (parameter g)⁻¹ * derivation g (parameter g)

/-- The logarithmic derivative w of u is the inverse of u g'. -/
private theorem dlogParameter_eq :
    dlogParameter g = .ofLaurentSeries (single 1 1 * ((d⁄dX g : κ⟦X⟧) : κ⸨X⸩))⁻¹ := by
  ext : 1
  rw [dlogParameter, derivation_parameter, toLaurentSeries_mul, toLaurentSeries_inv,
    toLaurentSeries_parameter, toLaurentSeries_ofLaurentSeries, toLaurentSeries_ofLaurentSeries,
    mul_inv]

/-- The form w dt is du / u, that is, w g' is u⁻¹. -/
private theorem toLaurentSeries_dlogParameter_mul (hg' : d⁄dX g ≠ 0) :
    (dlogParameter g).toLaurentSeries * ((d⁄dX g : κ⟦X⟧) : κ⸨X⸩) = single (-1) 1 := by
  rw [dlogParameter_eq, toLaurentSeries_ofLaurentSeries, mul_inv, mul_assoc,
    inv_mul_cancel₀ (coe_derivative_ne_zero hg'), mul_one, inv_single, inv_one]

/-- The trace of du / u has residue 1: it is the logarithmic derivative of the norm of u, which has
order 1 in t. -/
private theorem traceResidue_dlogParameter (hg' : d⁄dX g ≠ 0) :
    traceResidue g (dlogParameter g) = 1 := by
  have h := Derivation.leibniz_norm (TauCeti.laurentSeriesAlgebraDerivation κ) (derivation g)
    (derivation_algebraMap' g hg') (Units.mk0 (parameter g) (parameter_ne_zero g))
  rw [Units.val_inv_eq_inv_val, Units.val_mk0, TauCeti.laurentSeriesAlgebraDerivation_apply,
    mul_comm] at h
  have hN : Algebra.norm κ⸨X⸩ (parameter g) ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr (parameter_ne_zero g)
  rw [traceResidue_apply, dlogParameter, (eq_mul_inv_iff_mul_eq₀ hN).mpr h.symm,
    LaurentSeries.coeff_neg_one_derivative_mul_inv, order_norm_parameter, Int.cast_one]

/-- The form du / u has residue 1. -/
private theorem chartResidue_dlogParameter (hg' : d⁄dX g ≠ 0) :
    chartResidue g (dlogParameter g) = 1 := by
  rw [chartResidue_apply, toLaurentSeries_dlogParameter_mul g hg', coeff_single_same]

/-! ## The Frobenius step -/

section CharP

variable (p : ℕ) [Fact p.Prime] [CharP κ p]

/-- The residue of xᵖ du / u is the `p`-th power of the residue of x du / u. -/
private theorem chartResidue_pow_char_mul (hg' : d⁄dX g ≠ 0) (x : SubstChart κ g) :
    chartResidue g (x ^ p * dlogParameter g) = chartResidue g (x * dlogParameter g) ^ p := by
  have h (y : κ⸨X⸩) : (y * single (-1) 1).coeff (-1) = y.coeff 0 := by
    simpa using coeff_mul_single_add (r := (1 : κ)) (x := y) (a := 0) (b := -1)
  rw [chartResidue_apply, chartResidue_apply, toLaurentSeries_mul, toLaurentSeries_mul, mul_assoc,
    mul_assoc, toLaurentSeries_dlogParameter_mul g hg', h, h, toLaurentSeries_pow,
    ← coeff_pow_char_mul p, mul_zero]

/-- The residue of the trace of xᵖ du / u is the `p`-th power of that of the trace of x du / u. -/
private theorem traceResidue_pow_char_mul (hg' : d⁄dX g ≠ 0) (x : SubstChart κ g) :
    traceResidue g (x ^ p * dlogParameter g) = traceResidue g (x * dlogParameter g) ^ p := by
  have : CharP κ⸨X⸩ p := charP_of_injective_algebraMap (Algebra.algebraMap κ κ⸨X⸩).injective p
  have hp : (p : ℤ) * (-1) + ((p - 1 : ℕ) : ℤ) = -1 := by
    rw [Nat.cast_pred (Fact.out : p.Prime).pos]
    ring
  obtain ⟨z, hz⟩ := exists_derivative_div_eq_sub p hg'
  have hδ : derivation g (.ofLaurentSeries z) = dlogParameter g -
      Algebra.algebraMap κ⸨X⸩ (SubstChart κ g) (single ((p - 1 : ℕ) : ℤ) 1) *
        dlogParameter g ^ p := by
    ext : 1
    rw [toLaurentSeries_sub, toLaurentSeries_mul, toLaurentSeries_algebraMap_single, map_one,
      one_mul, zpow_natCast, toLaurentSeries_pow, dlogParameter_eq, toLaurentSeries_ofLaurentSeries,
      mul_comm (_ ^ (p - 1)), ← hz, derivation_apply, toLaurentSeries_mul, toLaurentSeries_inv,
      toLaurentSeries_ofLaurentSeries, laurentDerivation_apply, toLaurentSeries_ofLaurentSeries,
      toLaurentSeries_ofLaurentSeries, mul_comm]
  have hx : x ^ p * dlogParameter g = derivation g (x ^ p * .ofLaurentSeries z) +
      (single ((p - 1 : ℕ) : ℤ) 1 : κ⸨X⸩) • (x * dlogParameter g) ^ p := by
    rw [Derivation.leibniz, derivation_pow_char, smul_zero, add_zero, hδ, smul_eq_mul,
      Algebra.smul_def]
    ring
  rw [hx, map_add, traceResidue_derivation g hg', zero_add, traceResidue_apply, map_smul,
    trace_pow_char p, smul_eq_mul, traceResidue_apply, ← coeff_pow_char_mul p]
  have h := coeff_single_mul_add (r := (1 : κ)) (a := (p : ℤ) * (-1)) (b := ((p - 1 : ℕ) : ℤ))
    (x := Algebra.trace κ⸨X⸩ (SubstChart κ g) (x * dlogParameter g) ^ p)
  rwa [hp, one_mul] at h

/-! ## The residue formula -/

variable [PerfectRing κ p]

include p in
/-- The form c uʲ du / u and its trace have the same residue. The proof is by induction on the
absolute value of `j`. -/
private theorem traceResidue_single_mul (hg' : d⁄dX g ≠ 0) (j : ℤ) (c : κ) :
    traceResidue g (.ofLaurentSeries (single j c) * dlogParameter g) =
      chartResidue g (.ofLaurentSeries (single j c) * dlogParameter g) := by
  induction hn : j.natAbs using Nat.strong_induction_on generalizing j c with
  | _ n ih =>
    subst hn
    rcases eq_or_ne j 0 with rfl | hj
    · -- the constant multiples of du / u
      have hc : ofLaurentSeries (single 0 c) * dlogParameter g = c • dlogParameter g := by
        ext : 1
        rw [toLaurentSeries_mul, toLaurentSeries_smul, toLaurentSeries_ofLaurentSeries,
          ← C_mul_eq_smul, HahnSeries.C_apply]
      rw [hc, map_smul, map_smul, traceResidue_dlogParameter g hg',
        chartResidue_dlogParameter g hg']
    by_cases hpj : (p : ℤ) ∣ j
    · -- a `p`-th power times du / u
      obtain ⟨i, rfl⟩ := hpj
      have hi : i ≠ 0 := right_ne_zero_of_mul hj
      have hlt : i.natAbs < ((p : ℤ) * i).natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hi) (Fact.out : p.Prime).one_lt
      have hb : (ofLaurentSeries (single ((p : ℤ) * i) c) : SubstChart κ g) =
          ofLaurentSeries (single i ((frobeniusEquiv κ p).symm c)) ^ p := by
        ext : 1
        rw [toLaurentSeries_pow, toLaurentSeries_ofLaurentSeries, toLaurentSeries_ofLaurentSeries,
          single_pow, frobeniusEquiv_symm_pow_p, nsmul_eq_mul]
      rw [hb, traceResidue_pow_char_mul g p hg', chartResidue_pow_char_mul g p hg',
        ih _ hlt i _ rfl]
    · -- an exact form
      have hj' : (j : κ) ≠ 0 := (CharP.intCast_eq_zero_iff κ p j).not.mpr hpj
      have he : ofLaurentSeries (single j c) * dlogParameter g =
          derivation g (.ofLaurentSeries (single j (c / j))) := by
        rw [derivation_single, mul_div_cancel₀ _ hj', dlogParameter_eq]
        rfl
      rw [he, traceResidue_derivation g hg', chartResidue_derivation g hg']

include p in
/-- When g' is nonzero, h dt and its trace have the same residue: up to a power series, `h` is a
finite sum of terms c uʲ w, where w dt is du / u. -/
private theorem traceResidue_eq_chartResidue (hg' : d⁄dX g ≠ 0) (h : SubstChart κ g) :
    traceResidue g h = chartResidue g h := by
  have hw : (dlogParameter g).toLaurentSeries ≠ 0 := by
    rw [dlogParameter_eq, toLaurentSeries_ofLaurentSeries]
    exact inv_ne_zero (mul_ne_zero (single_ne_zero one_ne_zero) (coe_derivative_ne_zero hg'))
  obtain ⟨φ, hφ⟩ : ∃ φ : κ⸨X⸩, h = .ofLaurentSeries φ * dlogParameter g :=
    ⟨h.toLaurentSeries * (dlogParameter g).toLaurentSeries⁻¹, SubstChart.ext <| by
      rw [toLaurentSeries_mul, toLaurentSeries_ofLaurentSeries, inv_mul_cancel_right₀ hw]⟩
  let N : ℤ := -(dlogParameter g).toLaurentSeries.order
  have hsplit : h = .ofLaurentSeries (truncLT N φ) * dlogParameter g +
      .ofLaurentSeries (φ - truncLT N φ) * dlogParameter g := by
    rw [hφ, ← add_mul]
    congr 1
    ext : 1
    rw [toLaurentSeries_add, toLaurentSeries_ofLaurentSeries, toLaurentSeries_ofLaurentSeries,
      toLaurentSeries_ofLaurentSeries, add_sub_cancel]
  -- the head is a finite sum of monomials times du / u
  have hhead : traceResidue g (.ofLaurentSeries (truncLT N φ) * dlogParameter g) =
      chartResidue g (.ofLaurentSeries (truncLT N φ) * dlogParameter g) := by
    rw [← LaurentSeries.toLaurentSeries_trunc, LaurentSeries.trunc_eq_sum_Ico, map_sum,
      ← ringEquivLaurentSeries_symm_apply, map_sum, Finset.sum_mul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LaurentPolynomial.toLaurentSeries_single, ringEquivLaurentSeries_symm_apply,
      traceResidue_single_mul g p hg']
  -- the tail is a power series
  obtain ⟨q, hq⟩ : ∃ q : κ⟦X⟧,
      .ofLaurentSeries (φ - truncLT N φ) * dlogParameter g = ofLaurentSeries (q : κ⸨X⸩) := by
    rcases eq_or_ne (φ - truncLT N φ) 0 with h0 | h0
    · exact ⟨0, by rw [h0, map_zero, ofLaurentSeries_zero, zero_mul]⟩
    have hN : N ≤ (φ - truncLT N φ).order := (le_order_iff_forall h0).mpr fun n hn ↦ by
      rw [coeff_sub, coeff_truncLT_of_lt hn, sub_self]
    have hord : 0 ≤ ((φ - truncLT N φ) * (dlogParameter g).toLaurentSeries).order := by
      rw [HahnSeries.order_mul h0 hw]
      linarith
    obtain ⟨q, hq⟩ := TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mpr fun n hn ↦
      coeff_eq_zero_of_lt_order (hn.trans_le hord)
    exact ⟨q, SubstChart.ext hq.symm⟩
  rw [hsplit, map_add, map_add, hhead, hq, traceResidue_coe, chartResidue_coe]

end CharP

/-- **The residue of a trace**: for every `h` in the chart, the residue of Tr(h) dt in t is the
residue of h g' du in u. The latter form is h dt, since t = g(u), so the trace preserves residues.
The chart may be wildly ramified over its base, and g' may be zero, in which case both sides are
zero ([Schmid 1936, §1, (4b), p.96][Schmid1936]). -/
theorem coeff_neg_one_trace (p : ℕ) [Fact p.Prime] [CharP κ p] [PerfectRing κ p]
    (h : SubstChart κ g) :
    (Algebra.trace κ⸨X⸩ (SubstChart κ g) h).coeff (-1) =
      (h.toLaurentSeries * ((d⁄dX g : κ⟦X⟧) : κ⸨X⸩)).coeff (-1) := by
  by_cases hg' : d⁄dX g = 0
  · rw [Algebra.trace_eq_zero_of_not_isSeparable (not_isSeparable_of_derivative_eq_zero g hg'),
      LinearMap.zero_apply, hg', map_zero, mul_zero]
  · exact traceResidue_eq_chartResidue g p hg' h

/-- The coefficient of tⁿ in the trace of `h` is the residue in u of h g⁻ⁿ⁻¹ g' du. This is the
residue formula `LocalFieldReconstruction.SubstChart.coeff_neg_one_trace` for the product of `h` and
t⁻ⁿ⁻¹. -/
theorem coeff_trace (p : ℕ) [Fact p.Prime] [CharP κ p] [PerfectRing κ p]
    (h : SubstChart κ g) (n : ℤ) :
    (Algebra.trace κ⸨X⸩ (SubstChart κ g) h).coeff n =
      (h.toLaurentSeries * (g : κ⸨X⸩) ^ (-(n + 1)) * ((d⁄dX g : κ⟦X⟧) : κ⸨X⸩)).coeff (-1) := by
  have hn := coeff_single_mul_add (r := (1 : κ)) (a := n) (b := -(n + 1))
    (x := Algebra.trace κ⸨X⸩ (SubstChart κ g) h)
  rw [one_mul, show n + -(n + 1) = -1 by ring, ← smul_eq_mul, ← map_smul,
    coeff_neg_one_trace g p, Algebra.smul_def, toLaurentSeries_mul,
    toLaurentSeries_algebraMap_single, map_one, one_mul, mul_comm (_ ^ _)] at hn
  exact hn.symm

/-- A Laurent series `f` in t is the trace of `h` if and only if, for every `n`, its coefficient of
tⁿ is the residue in u of h g⁻ⁿ⁻¹ g' du. -/
theorem trace_eq_iff_coeff (p : ℕ) [Fact p.Prime] [CharP κ p] [PerfectRing κ p]
    (h : SubstChart κ g) (f : κ⸨X⸩) :
    Algebra.trace κ⸨X⸩ (SubstChart κ g) h = f ↔ ∀ n : ℤ, f.coeff n =
      (h.toLaurentSeries * (g : κ⸨X⸩) ^ (-(n + 1)) * ((d⁄dX g : κ⟦X⟧) : κ⸨X⸩)).coeff (-1) := by
  simp only [← coeff_trace g p]
  exact ⟨fun hf _ ↦ by rw [hf], fun hf ↦ HahnSeries.ext (funext fun n ↦ (hf n).symm)⟩

/-! ## The trace of differential forms -/

/-- The trace of differential forms from the chart to its base. The form φ du is (φ / g') dt when g'
is nonzero, and its trace is Tr(φ / g') dt. A form is represented by its coefficient, so this map
sends φ to Tr(φ / g'). It is zero when g' is, in which case the chart is not separable over its
base. -/
noncomputable def differentialTrace : κ⸨X⸩ →+ κ⸨X⸩ where
  toFun φ := Algebra.trace κ⸨X⸩ (SubstChart κ g)
    (.ofLaurentSeries (φ / ((d⁄dX g : κ⟦X⟧) : κ⸨X⸩)))
  map_zero' := by rw [zero_div, ofLaurentSeries_zero, map_zero]
  map_add' φ ψ := by
    rw [add_div, ← map_add]
    rfl

/-- The trace of the form φ du is Tr(φ / g') dt. -/
@[simp]
theorem differentialTrace_apply (φ : κ⸨X⸩) :
    differentialTrace g φ = Algebra.trace κ⸨X⸩ (SubstChart κ g)
      (.ofLaurentSeries (φ / ((d⁄dX g : κ⟦X⟧) : κ⸨X⸩))) := rfl

/-- The trace of differential forms is linear over the base: multiplying φ du by f(g), for a Laurent
series `f` in t, multiplies its trace by `f`. -/
theorem differentialTrace_substAlgHom_mul (f φ : κ⸨X⸩) :
    differentialTrace g (substAlgHom (φ := g) Fact.out Fact.out f * φ) =
      f * differentialTrace g φ := by
  rw [differentialTrace_apply, differentialTrace_apply, ← smul_eq_mul f, ← map_smul]
  congr 1
  ext : 1
  rw [Algebra.smul_def, toLaurentSeries_mul, toLaurentSeries_algebraMap,
    toLaurentSeries_ofLaurentSeries, toLaurentSeries_ofLaurentSeries, mul_div_assoc]

/-- When g' is nonzero, the coefficient of tⁿ dt in the trace of φ du is the residue of φ g⁻ⁿ⁻¹ du
in u. -/
theorem coeff_differentialTrace (p : ℕ) [Fact p.Prime] [CharP κ p] [PerfectRing κ p]
    (hg' : d⁄dX g ≠ 0) (φ : κ⸨X⸩) (n : ℤ) :
    (differentialTrace g φ).coeff n = (φ * (g : κ⸨X⸩) ^ (-(n + 1))).coeff (-1) := by
  rw [differentialTrace_apply, coeff_trace g p, toLaurentSeries_ofLaurentSeries, mul_right_comm,
    div_mul_cancel₀ _ (coe_derivative_ne_zero hg')]

end SubstChart

end LocalFieldReconstruction
