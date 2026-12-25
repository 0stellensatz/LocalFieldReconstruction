module

public import Mathlib
public import TauCeti.RingTheory.LaurentSeries.Primitive
public import TauCeti.RingTheory.LaurentSeries.Cartier
public import TauCeti.RingTheory.LaurentSeries.Derivative
public import LocalFieldReconstruction.LaurentSeries.ArtinSchreierRigidity

/-!
# Cartier's identity for Laurent series

Let `κ` be a field of characteristic `p`. In the derivative of a Laurent series over `κ`, the
coefficients at the exponents congruent to -1 modulo `p` vanish, and this is the only obstruction to
being a derivative. These coefficients are collected by the *Cartier operator*, which sends a series
to the one whose coefficient at n is the coefficient of the given series at p n + (p - 1). It is
`PowerSeries.cartier κ p (p - 1)` on power series, and the component of residue p - 1 of
`LaurentSeries.contract` on Laurent series. Its kernel consists of the derivatives.

**Cartier's identity** says that the Cartier operator sends `y ^ (p - 1) * d⁄dX y`, for a power
series `y`, to `d⁄dX y` with its coefficients raised to the power `p`. In terms of differential
forms, and up to this Frobenius twist, it sends yᵖ⁻¹ dy to dy.

This is applied to a change of variable t = g(u), where the derivative g' of `g` is nonzero. If w is
the inverse of u g'(u), then du / u is equal to w dt. The Cartier operator in u sends du / u to
itself, and by Cartier's identity for `g` it sends wᵖ tᵖ⁻¹ dt to w dt, which is du / u again. The
difference of du / u and wᵖ tᵖ⁻¹ dt is therefore the differential of a Laurent series in u.

The file ends with a fact on traces that goes with this one: in characteristic `p`, the trace of a
field extension commutes with the `p`-th power map.

## Main statements

* `LocalFieldReconstruction.exists_derivative_eq_iff`,
  `LocalFieldReconstruction.exists_derivative_eq_iff_contract`: which Laurent series are
  derivatives.
* `LocalFieldReconstruction.exists_derivative_eq_iff_cartier`: which power series are derivatives of
  power series.
* `LocalFieldReconstruction.pow_char_eq_expand_map`: the `p`-th power of a Laurent series.
* `LocalFieldReconstruction.coeff_pow_sub_one_mul_derivative`,
  `LocalFieldReconstruction.cartier_pow_sub_one_mul_derivative`,
  `LocalFieldReconstruction.contract_pow_sub_one_mul_derivative`: Cartier's identity on
  coefficients, for power series, and in Laurent series.
* `LocalFieldReconstruction.exists_derivative_eq_inv_X_sub`,
  `LocalFieldReconstruction.exists_derivative_div_eq_sub`: the difference of du / u and wᵖ tᵖ⁻¹ dt
  is exact.
* `LocalFieldReconstruction.trace_pow_char`: the trace of a `p`-th power.

## Implementation notes

* Cartier's identity is proved by reduction to monomials: both sides are additive in `y`, and they
  only see finitely many coefficients of `y`. The left side is additive because the map sending `y`
  to `y ^ (p - 1) * d⁄dX y` is additive up to derivatives, by an identity valid for every derivation
  of a commutative semiring (`LocalFieldReconstruction.exists_add_pow_sub_one_mul_derivation_eq`).
  Another route is to lift `y` to a power series over a polynomial ring over `ℤ`, where
  `y ^ (p - 1) * d⁄dX y` is the derivative of `y ^ p` divided by `p`; compare
  ([Fesenko–Vostokov 2002, Chap. IV, (5.5) Prop. (2), pp.149–150][FesenkoVostokov2002]).
* The modulus of `LaurentSeries.expand` and `LaurentSeries.contract` is a variable `d : ℕ+` with
  `(d : ℕ) = p`, as in Tau Ceti's `LaurentSeries.contract_pow_card_mul`, and the residue is a
  variable `r : Fin d` with `(r : ℕ) = p - 1`. An anonymous constructor in place of `d` would have
  the subtype that defines `ℕ+` as its type, rather than `ℕ+` itself, and `rw` would then fail to
  apply the lemmas on `LaurentSeries.contract`.
* The derivative of a power series, seen as a Laurent series, is written `((d⁄dX y : κ⟦X⟧) : κ⸨X⸩)`;
  `PowerSeries.coe_derivative` rewrites it to `LaurentSeries.derivative κ (y : κ⸨X⸩)`.

## References

* [FesenkoVostokov2002] I. B. Fesenko, S. V. Vostokov, *Local Fields and Their Extensions*, 2nd ed.,
  Translations of Mathematical Monographs **121**, American Mathematical Society (2002).
-/

@[expose] public section

open HahnSeries
open scoped LaurentSeries PowerSeries

namespace LocalFieldReconstruction

variable {κ : Type*} [Field κ] (p : ℕ) [hp : Fact p.Prime] [CharP κ p]

/-! ## The range of the derivative -/

omit hp in
/-- A Laurent series is a derivative if and only if its coefficients at the exponents `p * n - 1`
vanish. For `p = 0`, that is, in characteristic zero, the only such exponent is -1, and the
statement is `TauCeti.mem_range_laurentSeries_derivative_iff`. -/
theorem exists_derivative_eq_iff (ψ : κ⸨X⸩) :
    (∃ z : κ⸨X⸩, LaurentSeries.derivative κ z = ψ) ↔ ∀ n : ℤ, ψ.coeff (p * n - 1) = 0 := by
  constructor
  · rintro ⟨z, rfl⟩ n
    rw [LaurentSeries.coeff_derivative_sub_one, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
      CharP.cast_eq_zero, zero_mul, zero_mul]
  · intro h
    -- termwise integration, dividing in `κ`: zero where `p ∣ n`, which `h` makes harmless
    have hb : BddBelow (Function.support fun n : ℤ ↦ ψ.coeff (n - 1) / n) :=
      ⟨ψ.order + 1, fun n hn ↦ by
        contrapose! hn
        simp [Function.mem_support, coeff_eq_zero_of_lt_order (by omega : n - 1 < ψ.order)]⟩
    refine ⟨ofSuppBddBelow _ hb, ?_⟩
    ext n
    rw [LaurentSeries.coeff_derivative, coeff_ofSuppBddBelow, add_sub_cancel_right, zsmul_eq_mul]
    by_cases hn : ((n + 1 : ℤ) : κ) = 0
    · obtain ⟨m, hm⟩ := (CharP.intCast_eq_zero_iff κ p _).mp hn
      rw [hn, zero_mul, eq_sub_of_add_eq hm, h]
    · exact mul_div_cancel₀ _ hn

/-- A Laurent series is a derivative if and only if the Cartier operator kills it. The modulus of
the operator is given as a positive natural number `d` with `d = p`, and its residue as
`r = p - 1`. -/
theorem exists_derivative_eq_iff_contract {d : ℕ+} (hd : (d : ℕ) = p) {r : Fin d}
    (hr : (r : ℕ) = p - 1) (ψ : κ⸨X⸩) :
    (∃ z : κ⸨X⸩, LaurentSeries.derivative κ z = ψ) ↔ LaurentSeries.contract d ψ r = 0 := by
  have key (k : ℤ) : (LaurentSeries.contract d ψ r).coeff k = ψ.coeff (p * (k + 1) - 1) := by
    rw [LaurentSeries.coeff_contract, hr, hd, Nat.cast_pred hp.out.pos]
    congr 1
    ring
  rw [exists_derivative_eq_iff p]
  refine ⟨fun h ↦ ?_, fun h n ↦ ?_⟩
  · ext k
    rw [key, h, coeff_zero]
  · rw [← sub_add_cancel n 1, ← key, h, coeff_zero]

/-- The Cartier operator kills the derivatives. -/
theorem cartier_derivative_eq_zero (b : κ⟦X⟧) :
    PowerSeries.cartier κ p (p - 1) (d⁄dX b) = 0 := by
  ext n
  have hn : p * n + (p - 1) + 1 = p * (n + 1) := by
    rw [add_assoc, Nat.sub_add_cancel hp.out.one_le, mul_add_one]
  rw [PowerSeries.coeff_cartier, PowerSeries.coeff_derivative, ← Nat.cast_add_one, hn,
    Nat.cast_mul, CharP.cast_eq_zero, zero_mul, mul_zero, map_zero]

/-- A power series is the derivative of a power series if and only if the Cartier operator kills
it. -/
theorem exists_derivative_eq_iff_cartier (f : κ⟦X⟧) :
    (∃ b : κ⟦X⟧, d⁄dX b = f) ↔ PowerSeries.cartier κ p (p - 1) f = 0 := by
  constructor
  · rintro ⟨b, rfl⟩
    exact cartier_derivative_eq_zero p b
  · intro h
    refine ⟨PowerSeries.mk fun n ↦ PowerSeries.coeff (n - 1) f / n, ?_⟩
    ext n
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, add_tsub_cancel_right,
      Nat.cast_add_one]
    by_cases hn : ((n + 1 : ℕ) : κ) = 0
    · obtain ⟨m, hm⟩ := (CharP.cast_eq_zero_iff κ p _).mp hn
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 :=
        Nat.exists_eq_succ_of_ne_zero (by rintro rfl; exact n.succ_ne_zero hm)
      have hn' : n = p * k + (p - 1) := by
        have := hp.out.pos
        rw [mul_add_one] at hm
        omega
      rw [← Nat.cast_add_one, hn, mul_zero, hn', ← PowerSeries.coeff_cartier, h, map_zero]
    · exact div_mul_cancel₀ _ (by exact_mod_cast hn)

/-! ## The `p`-th power of a Laurent series -/

/-- The `p`-th power of a Laurent series is obtained by raising its coefficients to the power `p`
and replacing the variable by its `p`-th power. The modulus of the expansion is given as a positive
natural number `d` with `d = p`. -/
theorem pow_char_eq_expand_map {d : ℕ+} (hd : (d : ℕ) = p) (y : κ⸨X⸩) :
    y ^ p = LaurentSeries.expand κ d (mapRingHom (frobenius κ p) y) := by
  ext j
  by_cases hj : (d : ℤ) ∣ j
  · obtain ⟨i, rfl⟩ := hj
    rw [LaurentSeries.coeff_expand_mul, coeff_mapRingHom, frobenius_def, hd, coeff_pow_char_mul]
  · rw [LaurentSeries.coeff_expand_of_not_dvd d _ hj, coeff_pow_char_of_not_dvd p y (by rwa [← hd])]

/-! ## Cartier's identity -/

/-- For a prime `p` and a derivation `D` of a commutative semiring, the map sending `y` to
`y ^ (p - 1) * D y` is additive up to a value of `D`. For `s` one can take the sum of the mixed
terms in the binomial expansion of `(y + z) ^ p`, with their coefficients divided by `p`. No
assumption is made on the characteristic. -/
theorem exists_add_pow_sub_one_mul_derivation_eq {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (D : Derivation R A A) (y z : A) :
    ∃ s : A, (y + z) ^ (p - 1) * D (y + z) = y ^ (p - 1) * D y + z ^ (p - 1) * D z + D s := by
  obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
  have hprime : (m + 1).Prime := hm ▸ hp.out
  rw [hm, Nat.add_sub_cancel]
  -- the binomial coefficients of `m + 1`, divided by `m + 1`
  let c (i : ℕ) : ℕ := (m + 1).choose (i + 1) / (m + 1)
  have hc {i : ℕ} (hi : i < m) : (m + 1) * c i = (m + 1).choose (i + 1) :=
    Nat.mul_div_cancel' (hprime.dvd_choose_self i.succ_ne_zero (Nat.succ_lt_succ hi))
  have hc₁ {i : ℕ} (hi : i < m) : c i * (i + 1) = m.choose i :=
    Nat.eq_of_mul_eq_mul_left m.succ_pos (by
      rw [← mul_assoc, hc hi, Nat.add_one_mul_choose_eq])
  have hc₂ {i : ℕ} (hi : i < m) : c i * (m - i) = m.choose (i + 1) :=
    Nat.eq_of_mul_eq_mul_left m.succ_pos (by
      rw [← mul_assoc, hc hi, mul_comm (m + 1), Nat.choose_mul_succ_eq, Nat.add_sub_add_right])
  have h₁ : (y + z) ^ m =
      ∑ i ∈ Finset.range m, y ^ i * z ^ (m - i) * m.choose i + y ^ m := by
    rw [add_pow, Finset.sum_range_succ, tsub_self, pow_zero, mul_one, Nat.choose_self,
      Nat.cast_one, mul_one]
  have h₂ : (y + z) ^ m =
      ∑ i ∈ Finset.range m, y ^ (i + 1) * z ^ (m - (i + 1)) * m.choose (i + 1) + z ^ m := by
    rw [add_pow, Finset.sum_range_succ', pow_zero, one_mul, tsub_zero, Nat.choose_zero_right,
      Nat.cast_one, mul_one]
  refine ⟨∑ i ∈ Finset.range m, (c i : A) * (y ^ (i + 1) * z ^ (m - i)), ?_⟩
  have hs : D (∑ i ∈ Finset.range m, (c i : A) * (y ^ (i + 1) * z ^ (m - i))) =
      (∑ i ∈ Finset.range m, y ^ i * z ^ (m - i) * m.choose i) * D y +
        (∑ i ∈ Finset.range m, y ^ (i + 1) * z ^ (m - (i + 1)) * m.choose (i + 1)) * D z := by
    rw [map_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← hc₁ (Finset.mem_range.mp hi), ← hc₂ (Finset.mem_range.mp hi)]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_natCast, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_mul, Nat.add_sub_cancel, Nat.sub_sub, mul_zero, add_zero]
    ring
  calc (y + z) ^ m * D (y + z) = (y + z) ^ m * D y + (y + z) ^ m * D z := by
        rw [map_add, mul_add]
    _ = (∑ i ∈ Finset.range m, y ^ i * z ^ (m - i) * m.choose i + y ^ m) * D y +
        (∑ i ∈ Finset.range m, y ^ (i + 1) * z ^ (m - (i + 1)) * m.choose (i + 1) + z ^ m) *
          D z := by rw [← h₁, ← h₂]
    _ = _ := by rw [hs]; ring

/-- **Cartier's identity** on coefficients: the coefficient of `y ^ (p - 1) * d⁄dX y` at
`p * n + (p - 1)` is the `p`-th power of the coefficient of `d⁄dX y` at `n`. This is classical; for
the device of lifting `y` to characteristic zero, compare
([Fesenko–Vostokov 2002, Chap. IV, (5.5) Prop. (2), pp.149–150][FesenkoVostokov2002]), where it
shows that the residue of yⁱ⁻¹ y' vanishes for nonzero i. -/
theorem coeff_pow_sub_one_mul_derivative (y : κ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff (p * n + (p - 1)) (y ^ (p - 1) * d⁄dX y) =
      PowerSeries.coeff n (d⁄dX y) ^ p := by
  have hp0 := hp.out.pos
  let P (y : κ⟦X⟧) : Prop := PowerSeries.coeff (p * n + (p - 1)) (y ^ (p - 1) * d⁄dX y) =
    PowerSeries.coeff n (d⁄dX y) ^ p
  -- both sides are additive in `y`
  have hadd {y z : κ⟦X⟧} (hy : P y) (hz : P z) : P (y + z) := by
    obtain ⟨s, hs⟩ := exists_add_pow_sub_one_mul_derivation_eq p (d⁄dX : Derivation κ κ⟦X⟧ κ⟦X⟧) y z
    have h0 : PowerSeries.coeff (p * n + (p - 1)) (d⁄dX s) = 0 := by
      rw [← PowerSeries.coeff_cartier, cartier_derivative_eq_zero, map_zero]
    simp only [P] at hy hz ⊢
    rw [hs, map_add, map_add, h0, add_zero, hy, hz, map_add, map_add, add_pow_char]
  -- the identity for a monomial
  have hmon (i : ℕ) (c : κ) : P (PowerSeries.monomial i c) := by
    simp only [P]
    obtain _ | k := i
    · simp [hp.out.ne_zero]
    · have hk : (p - 1) * (k + 1) + k = p * k + (p - 1) := by
        obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
        rw [hm, Nat.add_sub_cancel]
        ring
      have hfrob : ((k : κ) + 1) ^ p = k + 1 := by
        rw [← Nat.cast_add_one, ← frobenius_def, map_natCast]
      rw [PowerSeries.derivative_monomial_succ, PowerSeries.monomial_pow,
        PowerSeries.monomial_mul_monomial, hk, PowerSeries.coeff_monomial,
        PowerSeries.coeff_monomial]
      by_cases hnk : n = k
      · rw [ite_eq_left hnk, ite_eq_left (by rw [hnk]), mul_pow, hfrob, ← mul_assoc,
          pow_sub_one_mul hp.out.ne_zero]
      · rw [ite_eq_right hnk, ite_eq_right (fun h ↦ hnk (Nat.eq_of_mul_eq_mul_left hp0 (by omega))),
          zero_pow hp.out.ne_zero]
  -- hence for a polynomial
  have hpoly (q : Polynomial κ) : P q := by
    induction q using Polynomial.induction_on' with
    | add q r hq hr => rw [Polynomial.coe_add]; exact hadd hq hr
    | monomial i c => rw [Polynomial.coe_monomial]; exact hmon i c
  -- both sides vanish if `y` starts in degree `p * n + p + 1` or later
  have htail {y : κ⟦X⟧} (hy : ∀ m < p * n + p + 1, PowerSeries.coeff m y = 0) : P y := by
    have hy' {m : ℕ} (hm : m < p * n + p) : PowerSeries.coeff m (d⁄dX y) = 0 := by
      rw [PowerSeries.coeff_derivative, hy _ (by omega), zero_mul]
    have hdvd := Dvd.dvd.mul_left (PowerSeries.X_pow_dvd_iff.mpr fun m hm ↦ hy' hm) (y ^ (p - 1))
    have hn : n ≤ p * n := Nat.le_mul_of_pos_left n hp0
    simp only [P]
    rw [PowerSeries.X_pow_dvd_iff.mp hdvd _ (by omega), hy' (by omega), zero_pow hp.out.ne_zero]
  rw [← sub_add_cancel y (PowerSeries.trunc (p * n + p + 1) y)]
  refine hadd (htail fun m hm ↦ ?_) (hpoly _)
  rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left hm, sub_self]

/-- Cartier's identity for power series: the Cartier operator sends `y ^ (p - 1) * d⁄dX y` to
`d⁄dX y` with its coefficients raised to the power `p`. -/
theorem cartier_pow_sub_one_mul_derivative (y : κ⟦X⟧) :
    PowerSeries.cartier κ p (p - 1) (y ^ (p - 1) * d⁄dX y) =
      PowerSeries.map (frobenius κ p) (d⁄dX y) := by
  ext n
  rw [PowerSeries.coeff_cartier, coeff_pow_sub_one_mul_derivative, PowerSeries.coeff_map,
    frobenius_def]

/-- Cartier's identity in Laurent series, for a power series `y`. The modulus of the Cartier
operator is given as a positive natural number `d` with `d = p`, and its residue as `r = p - 1`. -/
theorem contract_pow_sub_one_mul_derivative {d : ℕ+} (hd : (d : ℕ) = p) {r : Fin d}
    (hr : (r : ℕ) = p - 1) (y : κ⟦X⟧) :
    LaurentSeries.contract d ((y : κ⸨X⸩) ^ (p - 1) * ((d⁄dX y : κ⟦X⟧) : κ⸨X⸩)) r =
      mapRingHom (frobenius κ p) ((d⁄dX y : κ⟦X⟧) : κ⸨X⸩) := by
  rw [← PowerSeries.coe_pow, ← PowerSeries.coe_mul, LaurentSeries.contract_coe, hr, hd,
    cartier_pow_sub_one_mul_derivative]
  ext k
  rw [coeff_mapRingHom, PowerSeries.coeff_coe, PowerSeries.coeff_coe, apply_ite (frobenius κ p),
    map_zero, PowerSeries.coeff_map]

/-! ## Cartier's identity under a change of variable -/

/-- Let `g` be a power series with nonzero derivative g', and let w be the inverse of X g'. The
Laurent series X⁻¹ - gᵖ⁻¹ g' wᵖ is a derivative. Write u for the variable and t for g(u). Then w dt
is du / u, and the statement is that the difference of the forms du / u and wᵖ tᵖ⁻¹ dt is exact: the
Cartier operator in u sends both to du / u. We know of no published source for this statement. -/
theorem exists_derivative_eq_inv_X_sub {g : κ⟦X⟧} (hg' : d⁄dX g ≠ 0) :
    ∃ z : κ⸨X⸩, LaurentSeries.derivative κ z =
      single (-1) 1 - (g : κ⸨X⸩) ^ (p - 1) * ((d⁄dX g : κ⟦X⟧) : κ⸨X⸩) *
        (single 1 1 * ((d⁄dX g : κ⟦X⟧) : κ⸨X⸩))⁻¹ ^ p := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ+, (d : ℕ) = p := ⟨⟨p, hp.out.pos⟩, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : Fin d, (r : ℕ) = p - 1 :=
    ⟨⟨p - 1, by rw [hd]; exact Nat.sub_lt hp.out.pos one_pos⟩, rfl⟩
  have hC := contract_pow_sub_one_mul_derivative p hd hr g
  have hg0 : ((d⁄dX g : κ⟦X⟧) : κ⸨X⸩) ≠ 0 := (map_ne_zero_iff _ ofPowerSeries_injective).mpr hg'
  generalize ((d⁄dX g : κ⟦X⟧) : κ⸨X⸩) = g' at hC hg0 ⊢
  have hw : (single 1 1 * g')⁻¹ * g' = single (-1) 1 := by
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ hg0, mul_one, inv_single, inv_one]
  have hF : mapRingHom (frobenius κ p) (single (-1) 1 : κ⸨X⸩) = single (-1) 1 := by
    ext k
    rw [coeff_mapRingHom, coeff_single, apply_ite (frobenius κ p), map_one, map_zero]
  have hX : LaurentSeries.contract d (single (-1) 1 : κ⸨X⸩) r = single (-1) 1 := by
    have h : (-1 : ℤ) - ((p - 1 : ℕ) : ℤ) = p * (-1) := by
      rw [Nat.cast_pred hp.out.pos]
      ring
    rw [LaurentSeries.contract_single, hr, hd, h, ite_eq_left (dvd_mul_right _ _),
      Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.out.ne_zero)]
  have h : LaurentSeries.contract d
      ((g : κ⸨X⸩) ^ (p - 1) * g' * (single 1 1 * g')⁻¹ ^ p) r = single (-1) 1 := by
    rw [mul_comm, pow_char_eq_expand_map p hd, LaurentSeries.contract_expand_mul, hC, ← map_mul,
      hw, hF]
  rw [exists_derivative_eq_iff_contract p hd hr]
  ext k
  have hk := congr(coeff $(hX.trans h.symm) k)
  rw [LaurentSeries.coeff_contract, LaurentSeries.coeff_contract] at hk
  rw [LaurentSeries.coeff_contract, coeff_sub, hk, sub_self, coeff_zero]

/-- The statement of `LocalFieldReconstruction.exists_derivative_eq_inv_X_sub` divided by g': with w
the inverse of X g', the series w - wᵖ gᵖ⁻¹ is z' / g' for some Laurent series z. When `g` has zero
constant coefficient, so that Laurent series in t can be read in u through t = g(u), the derivation
sending z to z' / g' extends the derivative in t. -/
theorem exists_derivative_div_eq_sub {g : κ⟦X⟧} (hg' : d⁄dX g ≠ 0) :
    ∃ z : κ⸨X⸩, LaurentSeries.derivative κ z * ((d⁄dX g : κ⟦X⟧) : κ⸨X⸩)⁻¹ =
      (single 1 1 * ((d⁄dX g : κ⟦X⟧) : κ⸨X⸩))⁻¹ -
        (single 1 1 * ((d⁄dX g : κ⟦X⟧) : κ⸨X⸩))⁻¹ ^ p * (g : κ⸨X⸩) ^ (p - 1) := by
  obtain ⟨z, hz⟩ := exists_derivative_eq_inv_X_sub p hg'
  have hg0 : ((d⁄dX g : κ⟦X⟧) : κ⸨X⸩) ≠ 0 := (map_ne_zero_iff _ ofPowerSeries_injective).mpr hg'
  refine ⟨z, ?_⟩
  rw [hz]
  generalize ((d⁄dX g : κ⟦X⟧) : κ⸨X⸩) = g' at hg0 ⊢
  have hX : (single (-1) 1 : κ⸨X⸩) = (single 1 1)⁻¹ := by rw [inv_single, inv_one]
  rw [hX]
  field_simp

/-! ## The trace of a `p`-th power -/

/-- In characteristic `p`, the trace of a field extension commutes with the `p`-th power map. The
extension need not be finite or separable: its trace is zero if it is not both. -/
theorem trace_pow_char {K L : Type*} [Field K] [Field L] [Algebra K L] [CharP K p] (x : L) :
    Algebra.trace K L (x ^ p) = Algebra.trace K L x ^ p := by
  by_cases hsep : Algebra.IsSeparable K L
  · by_cases hfin : FiniteDimensional K L
    · have : CharP (AlgebraicClosure L) p :=
        charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure L)).injective p
      apply (algebraMap K (AlgebraicClosure L)).injective
      rw [trace_eq_sum_embeddings (AlgebraicClosure L), map_pow (algebraMap K _),
        trace_eq_sum_embeddings (AlgebraicClosure L), sum_pow_char]
      exact Finset.sum_congr rfl fun σ _ ↦ map_pow σ x p
    · have h : Algebra.trace K L = 0 := Algebra.trace_eq_zero_of_not_exists_basis K
        fun ⟨s, ⟨b⟩⟩ ↦ hfin (Module.Finite.of_basis b)
      rw [h, LinearMap.zero_apply, LinearMap.zero_apply, zero_pow hp.out.ne_zero]
  · rw [Algebra.trace_eq_zero_of_not_isSeparable hsep, LinearMap.zero_apply, LinearMap.zero_apply,
      zero_pow hp.out.ne_zero]

end LocalFieldReconstruction
