module

public import Mathlib
public import TauCeti.RingTheory.LaurentSeries.LocalField
public import TauCeti.RingTheory.LaurentSeries.Basic
public import LocalFieldReconstruction.LocalField.FieldIsomorphism

/-!
# Artin–Schreier rigidity of Laurent series fields

Let `k` be a finite field of characteristic `p` and `℘(y) = y ^ p - y` the Artin–Schreier
operator on `k⸨X⸩`. Its image is detected by low-order coefficients: if `z = ℘(y)` has no
coefficients below `-m`, where `m > 0` is prime to `p`, then its coefficient at `-m` vanishes,
since the polar part of `y ^ p` is concentrated in degrees divisible by `p`; in characteristic `2`
the analogous statement for `-2m` (`m` odd) is that the coefficient at `-2m` is the square of
the one at `-m`.

These obstructions show that an automorphism of `k⸨X⸩` acting trivially on `k⸨X⸩ / ℘(k⸨X⸩)`,
even only up to elements of bounded-below order, is the identity, unless `k = 𝔽₂`
(`LocalFieldReconstruction.eq_refl_of_forall_exists_pow_sub`). Applied to `x = c X⁻ᵃ`, the
condition forces `ε` to fix the constants and `ε X ≡ X mod X²`; writing `X / ε X = 1 + γ Xˢ + ⋯`,
it then forces `γ = 0` by a choice of `a` with `p ∤ a` and `p ∤ a - s`, or, when `p = 2` and
`s` is odd, through the characteristic-`2` obstruction and a residue field with more than two
elements. This rigidity makes the field isomorphism inducing a given isomorphism of maximal
pro-`p` quotients unique, which the passage from pro-`p` quotients to absolute Galois groups
needs ([Abrashkin 2010, p.2][Abrashkin2010]).

## Main statements

* `LocalFieldReconstruction.coeff_pow_char_mul`,
  `LocalFieldReconstruction.coeff_pow_char_of_not_dvd`: the coefficients of `y ^ p` in `k⸨X⸩`.
* `LocalFieldReconstruction.coeff_neg_eq_zero_of_pow_sub_self`,
  `LocalFieldReconstruction.coeff_two_mul_eq_sq_of_pow_sub_self`: the obstructions to lying in
  the image of `℘`.
* `LocalFieldReconstruction.valuation_map`: a ring automorphism of `k⸨X⸩` preserves the `X`-adic
  valuation.
* `LocalFieldReconstruction.eq_refl_of_forall_exists_pow_sub`: Artin–Schreier rigidity.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux 22 (2010), no. 1, 1–50.
-/

@[expose] public section

open HahnSeries LaurentSeries ValuativeRel WithZero
open scoped LaurentSeries PowerSeries

namespace LocalFieldReconstruction

variable {k : Type*} [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]

theorem coeff_pow_char_eq (y : k⸨X⸩) (j : ℤ) :
    (y ^ p).coeff j = if j < p * y.order then 0 else
      PowerSeries.coeff (j - p * y.order).natAbs
        (PowerSeries.expand p hp.out.ne_zero
          (PowerSeries.map (frobenius k p) y.powerSeriesPart)) := by
  conv_lhs => rw [← single_order_mul_powerSeriesPart y]
  rw [mul_pow, single_pow, one_pow, ← PowerSeries.coe_pow,
    ← PowerSeries.map_frobenius_expand (hp := hp.out.ne_zero)]
  conv_lhs => rw [show j = (j - p • y.order) + p • y.order by abel]
  rw [coeff_single_mul_add, one_mul, PowerSeries.coeff_coe]
  simp

/-- The coefficients of `y ^ p` at multiples of `p`. -/
theorem coeff_pow_char_mul (y : k⸨X⸩) (i : ℤ) : (y ^ p).coeff (p * i) = y.coeff i ^ p := by
  rw [coeff_pow_char_eq]
  split_ifs with h
  · rw [coeff_eq_zero_of_lt_order (by
      by_contra h'; exact h.not_ge (mul_le_mul_of_nonneg_left (not_lt.mp h') (by positivity))),
      zero_pow hp.out.ne_zero]
  · push Not at h
    have hi : y.order ≤ i := le_of_mul_le_mul_left h (by exact_mod_cast hp.out.pos)
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hi)
    rw [← mul_sub, hn, ← Nat.cast_mul, Int.natAbs_natCast, PowerSeries.coeff_expand_mul,
      PowerSeries.coeff_map, LaurentSeries.powerSeriesPart_coeff, ← hn, add_sub_cancel,
      frobenius_def]

/-- `y ^ p` has no coefficients away from the multiples of `p`. -/
theorem coeff_pow_char_of_not_dvd (y : k⸨X⸩) {j : ℤ} (hj : ¬ (p : ℤ) ∣ j) :
    (y ^ p).coeff j = 0 := by
  rw [coeff_pow_char_eq]
  split_ifs with h
  · rfl
  · refine PowerSeries.coeff_expand_of_not_dvd _ _ _ fun ⟨m, hm⟩ ↦ hj ⟨m + y.order, ?_⟩
    push Not at h
    have := Int.natAbs_of_nonneg (sub_nonneg.mpr h)
    rw [hm] at this
    push_cast at this
    linarith

/-- If `z = y ^ p - y` has no coefficients below `M ≤ 0`, then `y` has none below `M / p`. -/
theorem coeff_eq_zero_of_pow_sub_self {y : k⸨X⸩} {M : ℤ} (hM : M ≤ 0)
    (hz : ∀ j < M, (y ^ p - y).coeff j = 0) {j : ℤ} (hj : p * j < M) : y.coeff j = 0 := by
  by_contra hne
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.out.two_le
  have hy : y ≠ 0 := by rintro rfl; exact hne rfl
  have hd : y.order ≤ j := order_le_of_coeff_ne_zero hne
  have hj0 : j < 0 := by nlinarith
  have hd0 : y.order < 0 := hd.trans_lt hj0
  have h := hz (p * y.order) (by nlinarith)
  have h' : y.coeff (p * y.order) = 0 := coeff_eq_zero_of_lt_order (by nlinarith)
  rw [coeff_sub, coeff_pow_char_mul, h', sub_zero] at h
  exact hy (coeff_order_eq_zero.mp (pow_eq_zero_iff hp.out.ne_zero |>.mp h))

/-- An element of `𝔽⸨X⸩` of the form `y ^ p - y` with no coefficients below `-m`, for `m > 0`
prime to `p`, has no coefficient at `-m` either. -/
theorem coeff_neg_eq_zero_of_pow_sub_self {y : k⸨X⸩} {m : ℤ} (hm : 0 < m) (hpm : ¬ (p : ℤ) ∣ m)
    (hz : ∀ j < -m, (y ^ p - y).coeff j = 0) : (y ^ p - y).coeff (-m) = 0 := by
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.out.two_le
  rw [coeff_sub, coeff_pow_char_of_not_dvd p y (by rwa [Int.dvd_neg]),
    coeff_eq_zero_of_pow_sub_self p (by linarith) hz (by nlinarith), sub_zero]

/-- In characteristic `2`, an element of `𝔽⸨X⸩` of the form `y ^ 2 - y` with no coefficients
below `-2` has its coefficient at `-2` the square of its coefficient at `-1`. -/
theorem coeff_neg_two_eq_sq_of_pow_sub_self (hp2 : p = 2) {y : k⸨X⸩}
    (hz : ∀ j < -2, (y ^ p - y).coeff j = 0) :
    (y ^ p - y).coeff (-2) = (y ^ p - y).coeff (-1) ^ 2 := by
  subst hp2
  have h2 : y.coeff (-2) = 0 := coeff_eq_zero_of_pow_sub_self 2 (by norm_num) hz (by norm_num)
  have h1 : (y ^ 2).coeff (-1) = 0 := coeff_pow_char_of_not_dvd 2 y (by decide)
  have h3 : (y ^ 2).coeff (-2) = y.coeff (-1) ^ 2 := by
    simpa using coeff_pow_char_mul 2 y (-1)
  rw [coeff_sub, coeff_sub, h3, h2, h1]
  ring

/-- In characteristic `2`, if `z = y ^ 2 - y` has no coefficients below `-2m`, for `m` odd and
positive, then its coefficient at `-2m` is the square of its coefficient at `-m`. -/
theorem coeff_two_mul_eq_sq_of_pow_sub_self (hp2 : p = 2) {y : k⸨X⸩} {m : ℤ} (hm : 0 < m)
    (hm2 : ¬ (2 : ℤ) ∣ m) (hz : ∀ j < -(2 * m), (y ^ p - y).coeff j = 0) :
    (y ^ p - y).coeff (-(2 * m)) = (y ^ p - y).coeff (-m) ^ 2 := by
  subst hp2
  have h2 : y.coeff (-(2 * m)) = 0 :=
    coeff_eq_zero_of_pow_sub_self 2 (by omega) hz (by push_cast; omega)
  have h1 : (y ^ 2).coeff (-m) = 0 :=
    coeff_pow_char_of_not_dvd 2 y (by rwa [Int.dvd_neg, Nat.cast_ofNat])
  have h3 : (y ^ 2).coeff (-(2 * m)) = y.coeff (-m) ^ 2 := by
    simpa using coeff_pow_char_mul 2 y (-m)
  rw [coeff_sub, coeff_sub, h3, h2, h1]
  ring

theorem coeff_single_mul_coe (b : ℤ) (F : k⟦X⟧) (n : ℕ) :
    (single b 1 * (F : k⸨X⸩)).coeff (n + b) = PowerSeries.coeff n F := by
  rw [coeff_single_mul_add, one_mul, coeff_coe_powerSeries]

theorem coeff_single_mul_coe_of_eq {b j : ℤ} (F : k⟦X⟧) (n : ℕ) (h : j = n + b) :
    (single b 1 * (F : k⸨X⸩)).coeff j = PowerSeries.coeff n F := by
  subst h
  exact coeff_single_mul_coe b F n

theorem coeff_single_mul_coe_of_lt (b : ℤ) (F : k⟦X⟧) {j : ℤ} (hj : j < b) :
    (single b 1 * (F : k⸨X⸩)).coeff j = 0 := by
  rw [show j = (j - b) + b by ring, coeff_single_mul_add, one_mul, PowerSeries.coeff_coe]
  split_ifs with h
  · rfl
  · omega

/-- If `z = X⁻ᵐ F` (`F` a power series, `m > 0` prime to `p`) agrees with some `y ^ p - y` below
`B > -m`, then `F` has zero constant term. -/
theorem constantCoeff_eq_zero_of_exists_pow_sub {z : k⸨X⸩} {B : ℤ}
    (hz : ∃ y : k⸨X⸩, ∀ j < B, z.coeff j = (y ^ p - y).coeff j) {m : ℕ} (hm : 0 < m)
    (hpm : ¬ p ∣ m) (hmB : -(m : ℤ) < B) {F : k⟦X⟧} (hzF : z = single (-(m : ℤ)) 1 * (F : k⸨X⸩)) :
    PowerSeries.constantCoeff F = 0 := by
  obtain ⟨y, hy⟩ := hz
  have h := coeff_neg_eq_zero_of_pow_sub_self p (y := y) (m := m) (by exact_mod_cast hm)
    (by exact_mod_cast hpm) fun j hj ↦ by
      rw [← hy j (hj.trans hmB), hzF, coeff_single_mul_coe_of_lt _ _ hj]
  rw [← hy _ hmB, hzF, coeff_single_mul_coe_of_eq F 0 (by simp)] at h
  simpa using h

/-- In characteristic `2`, if `z = X⁻²ᵐ F` (`F` a power series, `m > 0` odd) agrees with some
`y ^ 2 - y` below `B > -m`, then the constant term of `F` is the square of its `m`th
coefficient. -/
theorem constantCoeff_eq_sq_of_exists_pow_sub (hp2 : p = 2) {z : k⸨X⸩} {B : ℤ}
    (hz : ∃ y : k⸨X⸩, ∀ j < B, z.coeff j = (y ^ p - y).coeff j) {m : ℕ} (hm : 0 < m)
    (hm2 : ¬ 2 ∣ m) (hmB : -(m : ℤ) < B) {F : k⟦X⟧}
    (hzF : z = single (-(2 * m : ℤ)) 1 * (F : k⸨X⸩)) :
    PowerSeries.constantCoeff F = PowerSeries.coeff m F ^ 2 := by
  obtain ⟨y, hy⟩ := hz
  have h := coeff_two_mul_eq_sq_of_pow_sub_self p hp2 (y := y) (m := m) (by exact_mod_cast hm)
    (by exact_mod_cast hm2) fun j hj ↦ by
      rw [← hy j (by omega), hzF, coeff_single_mul_coe_of_lt _ _ hj]
  rw [← hy _ (by omega), ← hy _ hmB, hzF, coeff_single_mul_coe_of_eq F 0 (by simp),
    coeff_single_mul_coe_of_eq F m (by ring)] at h
  simpa using h

section Automorphism

variable [Finite k]

omit hp [CharP k p] in
theorem le_exp_neg_one_of_lt_one {a : ℤᵐ⁰} (ha0 : a ≠ 0) (ha : a < 1) : a ≤ exp (-1) := by
  rw [← exp_log ha0] at ha ⊢
  rw [← exp_zero, exp_lt_exp] at ha
  exact exp_le_exp.mpr (by omega)

omit hp [CharP k p] in
/-- A ring automorphism of `𝔽⸨X⸩` preserves the `X`-adic valuation. -/
theorem valuation_map (ε : k⸨X⸩ ≃+* k⸨X⸩) (x : k⸨X⸩) : Valued.v (ε x) = Valued.v x := by
  set v : Valuation k⸨X⸩ ℤᵐ⁰ := Valued.v
  have key (e : k⸨X⸩ ≃+* k⸨X⸩) (x y : k⸨X⸩) : v (e x) ≤ v (e y) ↔ v x ≤ v y := by
    rw [← v.vle_iff_le, ← v.vle_iff_le]
    exact vle_map_iff e x y
  have hX : v (single 1 1) = exp (-1) := valuation_single_zpow k 1
  have hlt (e : k⸨X⸩ ≃+* k⸨X⸩) : v (e (single 1 1)) ≤ (exp (-1) : ℤᵐ⁰) := by
    refine le_exp_neg_one_of_lt_one (by simp) ?_
    have h1 : ¬ v 1 ≤ v (single 1 1) := by
      rw [hX, map_one, not_le, ← exp_zero, exp_lt_exp]; norm_num
    rw [← key e, map_one, map_one] at h1
    exact lt_of_not_ge h1
  have hεX : v (ε (single 1 1)) = exp (-1) := by
    refine le_antisymm (hlt ε) ?_
    have := (key ε (ε.symm (single 1 1)) (single 1 1)).mpr ((hlt ε.symm).trans hX.ge)
    rwa [RingEquiv.apply_symm_apply, hX] at this
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hxs : v x = v (single x.order 1) := by
    rw [TauCeti.LaurentSeries.valuation_eq_exp_neg_order hx, valuation_single_zpow k]
  have hεxs : v (ε x) = v (ε (single x.order 1)) :=
    le_antisymm ((key ε _ _).mpr hxs.le) ((key ε _ _).mpr hxs.ge)
  rw [hεxs, hxs, RatFunc.single_zpow, map_zpow₀, map_zpow₀, map_zpow₀, hεX, hX]

omit hp [CharP k p] in
theorem order_map (ε : k⸨X⸩ ≃+* k⸨X⸩) {x : k⸨X⸩} (hx : x ≠ 0) : (ε x).order = x.order := by
  have h := valuation_map ε x
  rw [TauCeti.LaurentSeries.valuation_eq_exp_neg_order hx,
    TauCeti.LaurentSeries.valuation_eq_exp_neg_order ((map_ne_zero ε).mpr hx), exp_inj,
    neg_inj] at h
  exact h

omit hp [CharP k p] in
theorem coeff_map_eq_zero_of_lt (ε : k⸨X⸩ ≃+* k⸨X⸩) {x : k⸨X⸩} {D : ℤ}
    (hx : ∀ n < D, x.coeff n = 0) {n : ℤ} (hn : n < D) : (ε x).coeff n = 0 := by
  rw [← valuation_le_iff_coeff_lt_eq_zero, ← valuation_map ε] at hx
  exact (valuation_le_iff_coeff_lt_eq_zero k).mp hx n hn

omit hp [CharP k p] in
theorem eq_one_of_pow_eq_self {a : ℤᵐ⁰} {q : ℕ} (hq : 2 ≤ q) (ha0 : a ≠ 0) (ha : a ^ q = a) :
    a = 1 := by
  rw [← exp_log ha0] at ha ⊢
  rw [← exp_nsmul, exp_inj, nsmul_eq_mul] at ha
  rw [← exp_zero, exp_inj]
  nlinarith

include p in
/-- The solutions of `y ^ q = y` in `𝔽_q⸨X⸩` are the constants. -/
theorem eq_C_of_pow_natCard_eq {y : k⸨X⸩} (hy : y ^ Nat.card k = y) : y = C (y.coeff 0) := by
  let _ := Fintype.ofFinite k
  obtain ⟨n, -, hn⟩ := FiniteField.card k p
  have hq : 2 ≤ Nat.card k := Finite.one_lt_card
  have : CharP k⸨X⸩ p := charP_of_injective_algebraMap (algebraMap k k⸨X⸩).injective p
  set d := y - C (y.coeff 0)
  have hval (z : k⸨X⸩) (hz : z ^ Nat.card k = z) (hz0 : z ≠ 0) : Valued.v z = 1 :=
    eq_one_of_pow_eq_self hq (by simpa using hz0) (by rw [← map_pow, hz])
  rcases eq_or_ne y 0 with h0 | h0
  · simp [h0]
  have hd : d ^ Nat.card k = d := by
    rw [Nat.card_eq_fintype_card, hn, sub_pow_char_pow, ← hn, ← Nat.card_eq_fintype_card, hy,
      ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]
  by_contra hne
  have hd0 : d ≠ 0 := sub_ne_zero.mpr hne
  have hle : Valued.v d ≤ exp (-1) := by
    rw [show (-1 : ℤ) = -((1 : ℤ)) from rfl, valuation_le_iff_coeff_lt_eq_zero]
    intro m hm
    have hy0 : ∀ n < 0, y.coeff n = 0 :=
      (valuation_le_iff_coeff_lt_eq_zero k).mp (by rw [hval y hy h0, neg_zero, exp_zero])
    rcases lt_or_eq_of_le (show m ≤ 0 by omega) with hm | rfl
    · simp [d, C_apply, hm.ne, hy0 m hm]
    · simp [d, C_apply]
  rw [hval d hd hd0, ← exp_zero, exp_le_exp] at hle
  omega

variable {p} in
/-- An automorphism `ε` of `𝔽⸨X⸩` maps `X` to `X * U` for a power series `U` with nonzero constant
term. -/
theorem map_X_eq (ε : k⸨X⸩ ≃+* k⸨X⸩) :
    ε (single 1 1) = single 1 1 * ((ε (single 1 1)).powerSeriesPart : k⸨X⸩) ∧
      PowerSeries.constantCoeff (ε (single 1 1)).powerSeriesPart ≠ 0 := by
  have h0 : ε (single 1 1) ≠ 0 := (map_ne_zero ε).mpr (by simp)
  have hord : (ε (single 1 1)).order = 1 := by
    rw [order_map ε (by simp), order_single (one_ne_zero)]
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← single_order_mul_powerSeriesPart (ε (single 1 1))]
    rw [hord]
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, powerSeriesPart_coeff, Nat.cast_zero,
      add_zero]
    exact coeff_order_eq_zero.not.mpr h0

include p in
variable {p} in
/-- An automorphism `ε` of `𝔽_q⸨X⸩` maps constants to constants. -/
theorem map_C_eq (ε : k⸨X⸩ ≃+* k⸨X⸩) (c : k) : ε (C c) = C ((ε (C c)).coeff 0) := by
  let _ := Fintype.ofFinite k
  refine eq_C_of_pow_natCard_eq p ?_
  rw [← map_pow, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]

variable {p} in
/-- The image of `X⁻ᵃ` under an automorphism `ε` of `𝔽⸨X⸩`, where `ε X = X * U`. -/
theorem map_single_neg (ε : k⸨X⸩ ≃+* k⸨X⸩) (a : ℕ) :
    ε (single (-(a : ℤ)) 1) =
      single (-(a : ℤ)) 1 * (((ε (single 1 1)).powerSeriesPart⁻¹ ^ a : k⟦X⟧) : k⸨X⸩) := by
  set U := (ε (single 1 1)).powerSeriesPart
  obtain ⟨hU, hU0⟩ := map_X_eq ε
  have hinv : ε (single (-1) 1) = single (-1) 1 * ((U⁻¹ : k⟦X⟧) : k⸨X⸩) := by
    have hX0 : ε (single 1 1) ≠ 0 := (map_ne_zero ε).mpr (by simp)
    refine mul_right_cancel₀ hX0 ?_
    rw [← map_mul, single_mul_single, neg_add_cancel, one_mul, ← C_apply, C_one, map_one]
    conv_rhs => rw [hU]
    rw [show single (-1) (1 : k) * ((U⁻¹ : k⟦X⟧) : k⸨X⸩) * (single 1 1 * (U : k⸨X⸩)) =
        (single (-1) 1 * single 1 1) * ((U⁻¹ * U : k⟦X⟧) : k⸨X⸩) by
      rw [PowerSeries.coe_mul]; ring]
    rw [PowerSeries.inv_mul_cancel _ hU0, single_mul_single, neg_add_cancel, one_mul,
      PowerSeries.coe_one, mul_one, ← C_apply, C_one]
  have hpow : (single (-(a : ℤ)) 1 : k⸨X⸩) = single (-1) 1 ^ a := by
    rw [single_pow, one_pow, nsmul_eq_mul, mul_neg_one]
  rw [hpow, map_pow, hinv, mul_pow, PowerSeries.coe_pow]

variable {p} in
/-- An automorphism of `𝔽⸨X⸩` fixing the constants and `X` is the identity. -/
theorem eq_refl_of_map_C_of_map_X (ε : k⸨X⸩ ≃+* k⸨X⸩) (hC : ∀ c, ε (C c) = C c)
    (hX : ε (single 1 1) = single 1 1) : ε = RingEquiv.refl _ := by
  have hmono (c : k) (d : ℤ) : ε (single d c) = single d c := by
    rw [show (single d c : k⸨X⸩) = C c * single 1 1 ^ d by
        rw [← RatFunc.single_zpow, C_apply, single_mul_single, zero_add, mul_one],
      map_mul, map_zpow₀, hC, hX]
  -- approximation of `x` by finite sums of monomials, which `ε` fixes
  have happrox (x : k⸨X⸩) (N : ℕ) :
      ∃ P : k⸨X⸩, ε P = P ∧ ∀ j < x.order + N, (x - P).coeff j = 0 := by
    induction N with
    | zero =>
      refine ⟨0, map_zero ε, fun j hj ↦ ?_⟩
      rw [sub_zero]
      exact coeff_eq_zero_of_lt_order (by simpa using hj)
    | succ N ih =>
      obtain ⟨P, hP, hPx⟩ := ih
      set d := x.order + N
      refine ⟨P + single d ((x - P).coeff d), by rw [map_add, hP, hmono], fun j hj ↦ ?_⟩
      rw [sub_add_eq_sub_sub, coeff_sub, coeff_single]
      rcases lt_or_eq_of_le (show j ≤ d by push_cast at hj; omega) with h | rfl
      · simp [hPx j h, h.ne]
      · simp
  ext x j
  obtain ⟨P, hP, hPx⟩ := happrox x (j - x.order + 1).toNat
  have hj : j < x.order + ((j - x.order + 1).toNat : ℕ) := by omega
  have h1 := hPx j hj
  have h2 := coeff_map_eq_zero_of_lt ε (x := x - P) (fun n hn ↦ hPx n hn) hj
  rw [map_sub, hP, coeff_sub] at h2
  rw [coeff_sub] at h1
  rw [RingEquiv.refl_apply]
  exact (sub_eq_zero.mp h2).trans (sub_eq_zero.mp h1).symm

include p in
/-- **Artin–Schreier rigidity.** Let `ε` be a ring automorphism of `𝔽_q⸨X⸩` such that, for every
`x`, the difference `ε x - x` agrees with an element `y ^ p - y` of `℘(𝔽_q⸨X⸩)` below some
fixed degree `B`. If `p ≠ 2` or `q > 2`, then `ε` is the identity. -/
theorem eq_refl_of_forall_exists_pow_sub (ε : k⸨X⸩ ≃+* k⸨X⸩) (hk : p ≠ 2 ∨ 2 < Nat.card k)
    (B : ℤ) (hε : ∀ x : k⸨X⸩, ∃ y : k⸨X⸩, ∀ j < B, (ε x - x).coeff j = (y ^ p - y).coeff j) :
    ε = RingEquiv.refl _ := by
  set U := (ε (single 1 1)).powerSeriesPart
  set V := U⁻¹ with hVdef
  obtain ⟨hU, hU0⟩ := map_X_eq ε
  set τ : k → k := fun c ↦ (ε (C c)).coeff 0
  have hτ (c : k) : ε (C c) = C (τ c) := map_C_eq ε c
  have hτ1 : τ 1 = 1 := by simp [τ]
  have hz (a : ℕ) (c : k) : ε (C c * single (-(a : ℤ)) 1) - C c * single (-(a : ℤ)) 1 =
      single (-(a : ℤ)) 1 *
        ((PowerSeries.C (τ c) * V ^ a - PowerSeries.C c : k⟦X⟧) : k⸨X⸩) := by
    rw [map_mul, hτ, map_single_neg, PowerSeries.coe_sub, PowerSeries.coe_mul, PowerSeries.coe_C,
      PowerSeries.coe_C]
    ring
  have hp2 : 2 ≤ p := hp.out.two_le
  obtain ⟨N, hN⟩ : ∃ N : ℕ, -B < N := ⟨(-B).toNat + 1, by have := Int.self_le_toNat (-B); omega⟩
  have hpZ : (2 : ℤ) ≤ p := by exact_mod_cast hp2
  have hnotdvd (n r : ℕ) (hr : 0 < r) (hrp : r < p) : ¬ p ∣ p * n + r := fun h ↦
    Nat.not_dvd_of_pos_of_lt hr hrp ((Nat.dvd_add_right (dvd_mul_right p n)).mp h)
  -- Step 1: `ε` fixes the constants and `ε X ≡ X mod X²`.
  have h1 (a : ℕ) (ha : 0 < a) (hpa : ¬ p ∣ a) (haB : -(a : ℤ) < B) (c : k) :
      τ c * PowerSeries.constantCoeff V ^ a = c := by
    have := constantCoeff_eq_zero_of_exists_pow_sub p (hε (C c * single (-(a : ℤ)) 1)) ha hpa
      haB (hz a c)
    simpa [sub_eq_zero] using this
  have ha₁ : -((p * N + 1 : ℕ) : ℤ) < B := by push_cast; nlinarith
  have ha₂ : -((p * (N + 1) + 1 : ℕ) : ℤ) < B := by push_cast; nlinarith
  have hv1 := h1 _ (by omega) (hnotdvd N 1 one_pos hp2) ha₁ 1
  have hv2 := h1 _ (by omega) (hnotdvd (N + 1) 1 one_pos hp2) ha₂ 1
  rw [hτ1, one_mul] at hv1 hv2
  have hV0 : PowerSeries.constantCoeff V = 1 := by
    have hpow : PowerSeries.constantCoeff V ^ p = 1 := by
      rw [show p * (N + 1) + 1 = (p * N + 1) + p by ring, _root_.pow_add, hv1, one_mul] at hv2
      exact hv2
    have : (PowerSeries.constantCoeff V - 1) ^ p = 0 := by
      rw [sub_pow_char, hpow, one_pow, sub_self]
    exact sub_eq_zero.mp (pow_eq_zero_iff hp.out.ne_zero |>.mp this)
  have hτid (c : k) : τ c = c := by
    simpa [hV0] using h1 _ (by omega) (hnotdvd N 1 one_pos hp2) ha₁ c
  have hC (c : k) : ε (C c) = C c := by rw [hτ, hτid]
  -- Step 2: `ε X = X`.
  have hV : V = 1 := by
    by_contra hV1
    set D := V - 1
    have hD0 : D ≠ 0 := sub_ne_zero.mpr hV1
    have hDc : PowerSeries.constantCoeff D = 0 := by simp [D, hV0]
    set s := D.order.toNat
    set G := PowerSeries.divXPowOrder D
    have hDG : PowerSeries.X ^ s * G = D := PowerSeries.X_pow_order_mul_divXPowOrder
    have hγ : PowerSeries.constantCoeff G ≠ 0 :=
      PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.not.mpr hD0
    have hs : 1 ≤ s := by
      by_contra h0
      rw [show s = 0 by omega, pow_zero, one_mul] at hDG
      exact hγ (hDG ▸ hDc)
    set H : ℕ → k⟦X⟧ := fun a ↦ G * ∑ i ∈ Finset.range a, V ^ i
    have hHc (a : ℕ) : PowerSeries.constantCoeff (H a) = PowerSeries.constantCoeff G * a := by
      simp [H, hV0]
    have hzs (a : ℕ) (c : k) : ε (C c * single (-(a : ℤ)) 1) - C c * single (-(a : ℤ)) 1 =
        single ((s : ℤ) - a) 1 * ((PowerSeries.C c * H a : k⟦X⟧) : k⸨X⸩) := by
      rw [hz, hτid]
      have hgeom := geom_sum_mul V a
      have : (PowerSeries.C c * V ^ a - PowerSeries.C c : k⟦X⟧) =
          PowerSeries.X ^ s * (PowerSeries.C c * H a) := by
        rw [show PowerSeries.C c * V ^ a - PowerSeries.C c = PowerSeries.C c * (V ^ a - 1) by
          ring, ← hgeom, show V - 1 = D from rfl, ← hDG]
        ring
      rw [this, PowerSeries.coe_mul, PowerSeries.coe_pow, PowerSeries.coe_X, single_pow,
        one_pow, ← mul_assoc, single_mul_single, mul_one, nsmul_eq_mul, mul_one]
      ring_nf
    by_cases hcase : p = 2 ∧ ¬ 2 ∣ s
    · -- characteristic `2`, `s` odd: use `q > 2`
      obtain ⟨hp2', hs2⟩ := hcase
      have hcard : 2 < Nat.card k := hk.resolve_left (not_not.mpr hp2')
      obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 2 * N + 1 := ⟨_, rfl⟩
      have hmB : -(m : ℤ) < B := by rw [hm]; push_cast; omega
      obtain ⟨a, ha⟩ : ∃ a : ℕ, a = s + 2 * m := ⟨_, rfl⟩
      have ha : (a : k) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff k p, hp2']
        omega
      have hsq (c : k) : c * (PowerSeries.constantCoeff G * a) =
          (c * PowerSeries.coeff m (H a)) ^ 2 := by
        have := constantCoeff_eq_sq_of_exists_pow_sub p hp2' (hε (C c * single (-(a : ℤ)) 1))
          (m := m) (by omega) (by omega) hmB (F := PowerSeries.C c * H a)
          (by rw [hzs, show (s : ℤ) - a = -(2 * m : ℤ) by omega])
        simpa [hHc] using this
      have hγa : PowerSeries.constantCoeff G * a ≠ 0 := mul_ne_zero hγ ha
      have hidem (c : k) : c = 0 ∨ c = 1 := by
        have h1' := hsq 1
        have hc := hsq c
        rw [one_mul, one_mul] at h1'
        rw [mul_pow, ← h1'] at hc
        have : c * (c - 1) * (PowerSeries.constantCoeff G * a) = 0 := by linear_combination -hc
        rcases mul_eq_zero.mp (mul_eq_zero.mp this |>.resolve_right hγa) with h | h
        · exact Or.inl h
        · exact Or.inr (sub_eq_zero.mp h)
      have : Nat.card k ≤ 2 := by
        calc Nat.card k = (Set.univ : Set k).ncard := Set.ncard_univ k |>.symm
          _ ≤ ({0, 1} : Set k).ncard :=
            Set.ncard_le_ncard (fun c _ ↦ by simpa using hidem c) (Set.toFinite _)
          _ ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)
      omega
    · -- otherwise choose `m > -B` with `p ∤ m` and `p ∤ s + m`
      obtain ⟨m, hm0, hpm, hpsm, hmB⟩ :
          ∃ m : ℕ, 0 < m ∧ ¬ p ∣ m ∧ ¬ p ∣ s + m ∧ -(m : ℤ) < B := by
        by_cases hp2' : p = 2
        · have hs2 : 2 ∣ s := by by_contra h; exact hcase ⟨hp2', h⟩
          subst hp2'
          exact ⟨2 * N + 1, by omega, by omega, by omega, by push_cast; omega⟩
        · have hp3 : 3 ≤ p := by omega
          by_cases hd : p ∣ s + (p * N + 1)
          · refine ⟨p * N + 2, by omega, hnotdvd N 2 two_pos (by omega), fun h ↦ ?_,
              by push_cast; nlinarith⟩
            have := (Nat.dvd_sub h hd)
            rw [show s + (p * N + 2) - (s + (p * N + 1)) = 1 by omega] at this
            exact hp.out.one_lt.ne' (Nat.dvd_one.mp this)
          · exact ⟨p * N + 1, by omega, hnotdvd N 1 one_pos hp2, hd, ha₁⟩
      obtain ⟨a, ha⟩ : ∃ a : ℕ, a = s + m := ⟨_, rfl⟩
      have := constantCoeff_eq_zero_of_exists_pow_sub p (hε (C 1 * single (-(a : ℤ)) 1)) hm0 hpm
        hmB (F := PowerSeries.C 1 * H a) (by rw [hzs, show (s : ℤ) - a = -(m : ℤ) by omega])
      rw [map_mul, PowerSeries.constantCoeff_C, one_mul, hHc] at this
      have ha' : (a : k) = 0 := (mul_eq_zero.mp this).resolve_left hγ
      exact hpsm (ha ▸ (CharP.cast_eq_zero_iff k p a).mp ha')
  have hU1 : U = 1 := by
    have := PowerSeries.mul_inv_cancel U hU0
    rwa [← hVdef, hV, mul_one] at this
  refine eq_refl_of_map_C_of_map_X ε hC ?_
  rw [hU]
  change single 1 1 * (U : k⸨X⸩) = _
  rw [hU1, PowerSeries.coe_one, mul_one]

end Automorphism

end LocalFieldReconstruction
