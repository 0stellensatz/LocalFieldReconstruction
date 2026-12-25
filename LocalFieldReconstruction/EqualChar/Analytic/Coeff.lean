module

public import Mathlib
public import TauCeti.RingTheory.PowerSeries.Substitution
public import TauCeti.RingTheory.PowerSeries.Coordinate.Basic

/-!
# Analytic coefficients of a formal coordinate

Let `κ` be a field. The *analytic coefficients* of a power series `φ` over `κ` are the scalars
`analyticCoeff φ c b`, equal to b / c times the coefficient of `X ^ b` in `φ ^ c`. They form a
matrix, which is upper triangular when `φ` has constant coefficient zero, and which describes the
substitution X ↦ φ(X) on differential forms: for `c` nonzero in `κ`, it sends X ^ c dX / X to the
sum over b of `analyticCoeff φ c b` · X ^ b dX / X.

These matrices are the elementary side of the action of the automorphisms of a local field of
characteristic p on the abelianized inertia group, modulo p, of its maximal p-extension, in
Abrashkin's proof of the local analogue of the Grothendieck conjecture. If η is an automorphism of
the field k((t)) over its finite residue field k, and `φ` is the expansion of η(t) in t, then
`analyticCoeff φ c b` is, in a range of indices, the coefficient α_cb0(η*) of the matrix of η*
([Abrashkin 2010, §2.3][Abrashkin2010]). The paper finds these coefficients by expanding powers of
η⁻¹(t) in each proof ([Abrashkin 2010, pp.11–14][Abrashkin2010]). Here they are defined from `φ`
alone, and the facts which those expansions provide are proved once, over an arbitrary field: the
matrix of a composite is the product of the matrices, an entry depends only on a truncation of `φ`,
and the entries near the diagonal are polynomials in the first coefficients of `φ`.

## Main definitions

* `LocalFieldReconstruction.analyticCoeff φ c b`: the analytic coefficients.
* `LocalFieldReconstruction.coordTail φ`: the series `u` of constant coefficient zero in
  `φ = X * (1 + u)`, for `φ` with constant coefficient `0` and linear coefficient `1`.

## Main statements

* `LocalFieldReconstruction.analyticCoeff_of_lt`, `LocalFieldReconstruction.analyticCoeff_self`: the
  matrix of a series with constant coefficient zero is upper triangular, and its diagonal entry at
  an index `c` nonzero in `κ` is the `c`-th power of the linear coefficient.
* `LocalFieldReconstruction.coeff_pow_mul_derivative`: for `c` nonzero in `κ`, the coefficient of
  `X ^ b` in `φ ^ (c - 1) * d⁄dX φ` is `analyticCoeff φ c (b + 1)`.
* `LocalFieldReconstruction.analyticCoeff_subst`, `LocalFieldReconstruction.analyticCoeff_mul`,
  `LocalFieldReconstruction.sum_analyticCoeff_mul_analyticCoeff_inv`: for series with constant
  coefficient zero, the matrix of a composite is the product of the matrices, and that of the
  compositional inverse is the inverse matrix, on the indices nonzero in `κ`.
* `LocalFieldReconstruction.analyticCoeff_eq_of_X_pow_dvd_sub`: among the series with constant
  coefficient zero, `analyticCoeff φ c b` depends only on `φ` modulo `X ^ n`, for any `n` with
  `b + 2 ≤ c + n`.
* `LocalFieldReconstruction.analyticCoeff_map`: base change along a homomorphism of fields.
* `LocalFieldReconstruction.analyticCoeff_X_mul_one_add`,
  `LocalFieldReconstruction.analyticCoeff_X_mul_one_add_two_mul`: the entries of the matrix of
  `X * (1 + u)` near the diagonal, to first and to second order in `u`.

## Implementation notes

* The indices `c` and `b` are natural numbers. In the paper they are prime to the characteristic,
  and coefficients with another index are zero by convention
  ([Abrashkin 2010, §2.3][Abrashkin2010]). Here this holds by itself: if `(c : κ) = 0` then
  `(c : κ)⁻¹ = 0`, and `(b : κ)` is a factor of `analyticCoeff φ c b`.
* No statement assumes anything about the characteristic of `κ`. It enters only through the casts of
  natural numbers to `κ`, and the multiplicativity holds for all indices: a term whose summation
  index `j` has `(j : κ) = 0` vanishes in the product of the matrices by the previous remark, and in
  the expansion of the composite because the derivative of `ψ ^ j` is then zero
  (`LocalFieldReconstruction.coeff_pow_eq_zero_of_natCast_eq_zero`).
* `analyticCoeff` takes a power series, neither a `TauCeti.FormalCoordinate` nor an automorphism of
  a field of Laurent series. Two automorphisms of Laurent series fields with different residue
  fields can then be compared over a common extension `κ` of these, by base change alone.
* The product `φ * ψ` of two formal coordinates is the composite φ(ψ(X))
  (`TauCeti.FormalCoordinate.toPowerSeries_mul`), so the matrix of `φ * ψ` is the matrix of `φ`
  times that of `ψ`, in this order. Sending a formal coordinate to its substitution automorphism
  reverses products (`TauCeti.FormalCoordinate.substAlgEquiv_mul`).

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux 22 (2010), no. 1, 1–50.
-/

@[expose] public section

open PowerSeries

namespace LocalFieldReconstruction

variable {κ : Type*} [Field κ] {φ ψ u : κ⟦X⟧} {c b : ℕ}

/-- The analytic coefficient of a power series `φ` at `c` and `b`: b / c times the coefficient of
`X ^ b` in `φ ^ c`. It is zero when `c` or `b` is zero in `κ`.

Suppose that `κ` is a finite field with p ^ N₀ elements, and that η is an automorphism of κ((t))
over `κ` with η(t) = φ(t). For `c` and `b` prime to p with b < c p ^ N₀, this is the paper's
α_cb0(η*), the coefficient of D_b0 in η*(D_c0): the description of η* through η⁻¹(t) gives it as the
coefficient of t ^ (-c) in η⁻¹(t) ^ (-b), and Lagrange inversion turns that into the expression used
here ([Abrashkin 2010, Prop. 2.1][Abrashkin2010]). -/
noncomputable def analyticCoeff (φ : κ⟦X⟧) (c b : ℕ) : κ :=
  (b : κ) * (c : κ)⁻¹ * coeff b (φ ^ c)

/-! ## Vanishing and diagonal coefficients -/

/-- The row of index `c` is zero if `c` is zero in `κ`. -/
theorem analyticCoeff_of_natCast_eq_zero_left (hc : (c : κ) = 0) : analyticCoeff φ c b = 0 := by
  simp [analyticCoeff, hc]

/-- The column of index `b` is zero if `b` is zero in `κ`. -/
theorem analyticCoeff_of_natCast_eq_zero_right (hb : (b : κ) = 0) : analyticCoeff φ c b = 0 := by
  simp [analyticCoeff, hb]

/-- The matrix of analytic coefficients of a series with constant coefficient zero is upper
triangular. -/
theorem analyticCoeff_of_lt (hφ : constantCoeff φ = 0) (h : b < c) : analyticCoeff φ c b = 0 := by
  rw [analyticCoeff, X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hφ) c) b h, mul_zero]

/-- If `u` is divisible by `X ^ r`, then the coefficient of `X ^ (r * i)` in `u ^ i` is the `i`-th
power of the coefficient of `X ^ r` in `u`. -/
private theorem coeff_mul_pow_of_X_pow_dvd {r : ℕ} (hu : X ^ r ∣ u) (i : ℕ) :
    coeff (r * i) (u ^ i) = coeff r u ^ i := by
  obtain ⟨v, rfl⟩ := hu
  simp [mul_pow, ← pow_mul, coeff_X_pow_mul', coeff_zero_eq_constantCoeff_apply]

/-- For `φ` with constant coefficient zero, the coefficient of `X ^ c` in `φ ^ c` is the `c`-th
power of the linear coefficient. -/
theorem coeff_self_pow (hφ : constantCoeff φ = 0) (c : ℕ) :
    coeff c (φ ^ c) = coeff 1 φ ^ c := by
  simpa using coeff_mul_pow_of_X_pow_dvd (r := 1) (by simpa using X_dvd_iff.mpr hφ) c

/-- For `φ` with constant coefficient zero and `c` nonzero in `κ`, the diagonal analytic coefficient
at `c` is the `c`-th power of the linear coefficient. -/
theorem analyticCoeff_self (hφ : constantCoeff φ = 0) (hc : (c : κ) ≠ 0) :
    analyticCoeff φ c c = coeff 1 φ ^ c := by
  rw [analyticCoeff, mul_inv_cancel₀ hc, one_mul, coeff_self_pow hφ]

/-- The diagonal analytic coefficient of `X` at an index `c` nonzero in `κ` is `1`. -/
theorem analyticCoeff_X_self (hc : (c : κ) ≠ 0) : analyticCoeff (X : κ⟦X⟧) c c = 1 := by
  rw [analyticCoeff_self constantCoeff_X hc, coeff_one_X, one_pow]

/-- The analytic coefficients of `X` off the diagonal are zero. -/
theorem analyticCoeff_X_of_ne (h : c ≠ b) : analyticCoeff (X : κ⟦X⟧) c b = 0 := by
  rw [analyticCoeff, coeff_X_pow, ite_eq_right h.symm, mul_zero]

/-- The diagonal analytic coefficient of the identity coordinate at an index `c` nonzero in `κ` is
`1`. -/
theorem analyticCoeff_one_self (hc : (c : κ) ≠ 0) :
    analyticCoeff (1 : TauCeti.FormalCoordinate κ).toPowerSeries c c = 1 := by
  rw [TauCeti.FormalCoordinate.toPowerSeries_one, analyticCoeff_X_self hc]

/-- The analytic coefficients of the identity coordinate off the diagonal are zero. -/
theorem analyticCoeff_one_of_ne (h : c ≠ b) :
    analyticCoeff (1 : TauCeti.FormalCoordinate κ).toPowerSeries c b = 0 := by
  rw [TauCeti.FormalCoordinate.toPowerSeries_one, analyticCoeff_X_of_ne h]

/-- The diagonal analytic coefficient of a formal coordinate at an index `c` nonzero in `κ` is the
`c`-th power of its linear coefficient, which is `TauCeti.FormalCoordinate.linearCoeff φ`. -/
theorem analyticCoeff_toPowerSeries_self (φ : TauCeti.FormalCoordinate κ) (hc : (c : κ) ≠ 0) :
    analyticCoeff φ.toPowerSeries c c = coeff 1 φ.toPowerSeries ^ c :=
  analyticCoeff_self φ.constantCoeff_toPowerSeries hc

/-! ## The derivative form -/

/-- For `c` nonzero in `κ`, the substitution X ↦ φ(X) sends the differential form X ^ c dX / X to
the sum over b of `analyticCoeff φ c b` · X ^ b dX / X, stated coefficient by coefficient. -/
theorem coeff_pow_mul_derivative (φ : κ⟦X⟧) (hc : (c : κ) ≠ 0) (b : ℕ) :
    coeff b (φ ^ (c - 1) * d⁄dX φ) = analyticCoeff φ c (b + 1) := by
  have h := coeff_derivative (φ ^ c) b
  rw [derivative_pow, mul_assoc, ← map_natCast (C (R := κ)), coeff_C_mul] at h
  rw [analyticCoeff, Nat.cast_add_one, eq_comm, ← mul_right_inj' hc, h]
  field_simp

/-- If `j` is zero in `κ` and `d` is not, then `X ^ d` has coefficient zero in every `j`-th power,
because the derivative of a `j`-th power is zero. -/
theorem coeff_pow_eq_zero_of_natCast_eq_zero (ψ : κ⟦X⟧) {j d : ℕ} (hj : (j : κ) = 0)
    (hd : (d : κ) ≠ 0) : coeff d (ψ ^ j) = 0 := by
  obtain _ | d := d
  · exact absurd Nat.cast_zero hd
  have h := coeff_derivative (ψ ^ j) d
  rw [derivative_pow, ← map_natCast (C (R := κ)), hj, map_zero, zero_mul, zero_mul, map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_right (by exact_mod_cast hd)

/-! ## Multiplicativity -/

/-- For `φ` and `ψ` with constant coefficient zero, the matrix of analytic coefficients of the
composite φ(ψ(X)) is the product of the matrices of `φ` and `ψ`. The sum is over the indices between
`c` and `d`, the others contributing zero. This is the analytic counterpart of the multiplicativity
of the coefficients α_ab0 on admissible automorphisms ([Abrashkin 2010, Prop. 2.2][Abrashkin2010]),
without the bound on the indices which that one requires. -/
theorem analyticCoeff_subst (hφ : constantCoeff φ = 0) (hψ : constantCoeff ψ = 0) (c d : ℕ) :
    analyticCoeff (φ.subst ψ) c d =
      ∑ j ∈ Finset.Icc c d, analyticCoeff φ c j * analyticCoeff ψ j d := by
  have hsub : Finset.Icc c d ⊆ Finset.range (d + 1) := fun j hj ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
  rw [analyticCoeff, ← subst_pow (.of_constantCoeff_zero' hψ), coeff_subst_eq_sum_range _ hψ,
    Finset.mul_sum, Finset.sum_subset hsub fun j hj hj' ↦ ?_]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases eq_or_ne (d : κ) 0 with hd | hd
    · simp [analyticCoeff, hd]
    rcases eq_or_ne (j : κ) 0 with hj | hj
    · rw [coeff_pow_eq_zero_of_natCast_eq_zero ψ hj hd, smul_zero, mul_zero,
        analyticCoeff_of_natCast_eq_zero_right hj, zero_mul]
    · rw [analyticCoeff, analyticCoeff, smul_eq_mul]
      linear_combination (-(d * (c : κ)⁻¹ * coeff j (φ ^ c) * coeff d (ψ ^ j))) *
        mul_inv_cancel₀ hj
  · rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc] at hj'
    rw [analyticCoeff_of_lt hφ (by omega), zero_mul]

/-- The matrix of analytic coefficients of a product of formal coordinates is the product of their
matrices, in the same order, as for the coefficients α_ab0 of a composite of admissible
automorphisms ([Abrashkin 2010, Prop. 2.2][Abrashkin2010]). -/
theorem analyticCoeff_mul (φ ψ : TauCeti.FormalCoordinate κ) (c d : ℕ) :
    analyticCoeff (φ * ψ).toPowerSeries c d =
      ∑ j ∈ Finset.Icc c d,
        analyticCoeff φ.toPowerSeries c j * analyticCoeff ψ.toPowerSeries j d := by
  rw [TauCeti.FormalCoordinate.toPowerSeries_mul,
    analyticCoeff_subst φ.constantCoeff_toPowerSeries ψ.constantCoeff_toPowerSeries]

/-- The matrix of analytic coefficients of `φ⁻¹` is inverse to that of `φ`: their product is the
matrix of `X`, which is the identity matrix on the indices that are nonzero in `κ`. -/
theorem sum_analyticCoeff_mul_analyticCoeff_inv (φ : TauCeti.FormalCoordinate κ) (c d : ℕ) :
    ∑ j ∈ Finset.Icc c d,
        analyticCoeff φ.toPowerSeries c j * analyticCoeff φ⁻¹.toPowerSeries j d =
      analyticCoeff (X : κ⟦X⟧) c d := by
  rw [← analyticCoeff_mul, mul_inv_cancel, TauCeti.FormalCoordinate.toPowerSeries_one]

/-! ## Truncation and base change -/

/-- Among the series with constant coefficient zero, `analyticCoeff φ c b` depends only on `φ`
modulo `X ^ n`, for any `n` with `b + 2 ≤ c + n`. -/
theorem analyticCoeff_eq_of_X_pow_dvd_sub (hφ : constantCoeff φ = 0)
    (hψ : constantCoeff ψ = 0) {n : ℕ} (h : X ^ n ∣ φ - ψ) (hb : b + 2 ≤ c + n) :
    analyticCoeff φ c b = analyticCoeff ψ c b := by
  obtain _ | n := n
  · rw [analyticCoeff_of_lt hφ (by omega), analyticCoeff_of_lt hψ (by omega)]
  obtain ⟨u, rfl⟩ := X_dvd_iff.mpr hφ
  obtain ⟨v, rfl⟩ := X_dvd_iff.mpr hψ
  rw [← mul_sub, pow_succ', mul_dvd_mul_iff_left X_ne_zero] at h
  have hdvd : X ^ (c + n) ∣ (X * u) ^ c - (X * v) ^ c := by
    rw [mul_pow, mul_pow, ← mul_sub, pow_add]
    exact mul_dvd_mul_left _ (h.trans (sub_dvd_pow_sub_pow u v c))
  have h0 := X_pow_dvd_iff.mp hdvd b (by omega)
  rw [map_sub, sub_eq_zero] at h0
  rw [analyticCoeff, analyticCoeff, h0]

/-- The analytic coefficient at `c` and `b` of a formal coordinate depends only on the coordinate
modulo `X ^ n`, for any `n` with `b + 2 ≤ c + n`. -/
theorem analyticCoeff_toPowerSeries_eq_of_X_pow_dvd_sub {φ ψ : TauCeti.FormalCoordinate κ}
    {n : ℕ} (h : X ^ n ∣ φ.toPowerSeries - ψ.toPowerSeries) (hb : b + 2 ≤ c + n) :
    analyticCoeff φ.toPowerSeries c b = analyticCoeff ψ.toPowerSeries c b :=
  analyticCoeff_eq_of_X_pow_dvd_sub φ.constantCoeff_toPowerSeries ψ.constantCoeff_toPowerSeries h hb

section BaseChange

variable {κ' : Type*} [Field κ'] (f : κ →+* κ')

/-- Applying a homomorphism of fields to the coefficients of `φ` applies it to the analytic
coefficients. -/
@[simp]
theorem analyticCoeff_map (φ : κ⟦X⟧) (c b : ℕ) :
    analyticCoeff (PowerSeries.map f φ) c b = f (analyticCoeff φ c b) := by
  simp [analyticCoeff, ← map_pow]

/-- Base change of a formal coordinate along a homomorphism of fields applies the homomorphism to
its analytic coefficients. -/
theorem analyticCoeff_formalCoordinate_map (φ : TauCeti.FormalCoordinate κ) (c b : ℕ) :
    analyticCoeff (TauCeti.FormalCoordinate.map f φ).toPowerSeries c b =
      f (analyticCoeff φ.toPowerSeries c b) := by
  rw [TauCeti.FormalCoordinate.toPowerSeries_map, analyticCoeff_map]

end BaseChange

/-! ## The coefficients near the diagonal -/

/-- The binomial expansion of `(1 + u) ^ c` modulo `u ^ 3`. -/
private theorem exists_one_add_pow_eq (u : κ⟦X⟧) (c : ℕ) :
    ∃ w, (1 + u) ^ c = 1 + C (c : κ) * u + C (c.choose 2 : κ) * u ^ 2 + w * u ^ 3 := by
  induction c with
  | zero => exact ⟨0, by simp⟩
  | succ c ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨C (c.choose 2 : κ) + w + w * u, ?_⟩
    rw [pow_succ, hw, Nat.choose_succ_succ' c 1, Nat.choose_one_right]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring

/-- If `X ^ r₀` divides `u`, then the coefficients of `(1 + u) ^ c` in positive degrees below
`2 * r₀` are `c` times those of `u`. -/
theorem coeff_one_add_pow_of_lt_two_mul {r₀ : ℕ} (hu : X ^ r₀ ∣ u) (c : ℕ) {j : ℕ}
    (hj0 : 0 < j) (hj : j < 2 * r₀) : coeff j ((1 + u) ^ c) = c * coeff j u := by
  obtain ⟨w, hw⟩ := exists_one_add_pow_eq u c
  have h2 : X ^ (2 * r₀) ∣ u ^ 2 := by
    rw [mul_comm, pow_mul]
    exact pow_dvd_pow_of_dvd hu 2
  have h3 : X ^ (2 * r₀) ∣ w * u ^ 3 := (h2.trans (pow_dvd_pow u (by omega))).mul_left w
  rw [hw, map_add, map_add, map_add, coeff_one, ite_eq_right hj0.ne', coeff_C_mul, coeff_C_mul,
    X_pow_dvd_iff.mp h2 j hj, X_pow_dvd_iff.mp h3 j hj]
  ring

/-- If `X ^ r₀` divides `u`, with `r₀` positive, then the coefficient of `(1 + u) ^ c` in degree
`2 * r₀` is given by the terms of first and second order in `u` of the binomial expansion. -/
theorem coeff_one_add_pow_two_mul {r₀ : ℕ} (hr₀ : 0 < r₀) (hu : X ^ r₀ ∣ u) (c : ℕ) :
    coeff (2 * r₀) ((1 + u) ^ c) =
      c * coeff (2 * r₀) u + (c.choose 2 : κ) * coeff r₀ u ^ 2 := by
  obtain ⟨w, hw⟩ := exists_one_add_pow_eq u c
  have h2 : coeff (2 * r₀) (u ^ 2) = coeff r₀ u ^ 2 := by
    rw [mul_comm, coeff_mul_pow_of_X_pow_dvd hu]
  have h3 : X ^ (r₀ * 3) ∣ w * u ^ 3 := by
    rw [pow_mul]
    exact (pow_dvd_pow_of_dvd hu 3).mul_left w
  rw [hw, map_add, map_add, map_add, coeff_one, ite_eq_right (by omega), coeff_C_mul, coeff_C_mul,
    h2, X_pow_dvd_iff.mp h3 _ (by omega)]
  ring

/-- The analytic coefficients of `X * (1 + u)`, for `u` divisible by `X ^ r₀`, at distance `j` from
the diagonal with `0 < j < 2 * r₀`: they are multiples of the coefficient of `X ^ j` in `u`, and so
zero for `j < r₀`. With `LocalFieldReconstruction.analyticCoeff_X_mul_one_add_two_mul`, this takes
the place of the expansions of the powers of η⁻¹(t) in the paper
([Abrashkin 2010, pp.11–14][Abrashkin2010]). -/
theorem analyticCoeff_X_mul_one_add {r₀ : ℕ} (hu : X ^ r₀ ∣ u) (hc : (c : κ) ≠ 0) {j : ℕ}
    (hj0 : 0 < j) (hj : j < 2 * r₀) :
    analyticCoeff (X * (1 + u)) c (c + j) = ((c + j : ℕ) : κ) * coeff j u := by
  rw [analyticCoeff, mul_pow, add_comm c j, coeff_X_pow_mul,
    coeff_one_add_pow_of_lt_two_mul hu c hj0 hj, mul_assoc, inv_mul_cancel_left₀ hc]

/-- The analytic coefficients of `X * (1 + u)`, for `u` divisible by `X ^ r₀`, at distance `2 * r₀`
from the diagonal: a term linear in `u` and a multiple of the square of the coefficient of `X ^ r₀`
in `u`. The factor `(c : κ)⁻¹ * (c.choose 2 : κ)` is (c - 1) / 2 when `2` is invertible in `κ`, and
is written so as to make sense in characteristic `2` as well. Like
`LocalFieldReconstruction.analyticCoeff_X_mul_one_add`, this takes the place of the expansions of
the powers of η⁻¹(t) in the paper ([Abrashkin 2010, pp.11–14][Abrashkin2010]). -/
theorem analyticCoeff_X_mul_one_add_two_mul {r₀ : ℕ} (hr₀ : 0 < r₀) (hu : X ^ r₀ ∣ u)
    (hc : (c : κ) ≠ 0) :
    analyticCoeff (X * (1 + u)) c (c + 2 * r₀) =
      ((c + 2 * r₀ : ℕ) : κ) *
        (coeff (2 * r₀) u + (c : κ)⁻¹ * (c.choose 2 : κ) * coeff r₀ u ^ 2) := by
  rw [analyticCoeff, mul_pow, add_comm c (2 * r₀), coeff_X_pow_mul,
    coeff_one_add_pow_two_mul hr₀ hu, mul_assoc, mul_add, inv_mul_cancel_left₀ hc, mul_assoc]

/-! ## The tail of a formal coordinate -/

/-- The series with constant coefficient zero whose coefficient of `X ^ n`, for `n ≠ 0`, is that of
`X ^ (n + 1)` in `φ`. If `φ` has constant coefficient `0` and linear coefficient `1`, then
`φ = X * (1 + coordTail φ)`. -/
noncomputable def coordTail (φ : κ⟦X⟧) : κ⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else coeff (n + 1) φ

/-- The tail of `φ` has constant coefficient zero. -/
@[simp]
theorem constantCoeff_coordTail (φ : κ⟦X⟧) : constantCoeff (coordTail φ) = 0 := by
  simp [coordTail]

/-- The coefficients of the tail of `φ` in positive degrees are those of `φ`, shifted by one. -/
theorem coeff_coordTail {n : ℕ} (hn : n ≠ 0) : coeff n (coordTail φ) = coeff (n + 1) φ := by
  rw [coordTail, coeff_mk, ite_eq_right hn]

/-- If the coefficients of `φ` in the degrees from `2` to `r₀` are zero, then `X ^ r₀` divides the
tail of `φ`. -/
theorem X_pow_dvd_coordTail {r₀ : ℕ} (h : ∀ j, 0 < j → j < r₀ → coeff (j + 1) φ = 0) :
    X ^ r₀ ∣ coordTail φ := by
  refine X_pow_dvd_iff.mpr fun j hj ↦ ?_
  obtain rfl | hj0 := j.eq_zero_or_pos
  · rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_coordTail]
  · rw [coeff_coordTail hj0.ne', h j hj0 hj]

/-- A series `φ` with constant coefficient `0` and linear coefficient `1` is `X` times one plus its
tail, the form in which `LocalFieldReconstruction.analyticCoeff_X_mul_one_add` applies to it. -/
theorem eq_X_mul_one_add_coordTail (φ : κ⟦X⟧) (h0 : constantCoeff φ = 0) (h1 : coeff 1 φ = 1) :
    φ = X * (1 + coordTail φ) := by
  ext n
  obtain _ | _ | n := n
  · simp [h0]
  · rw [coeff_succ_X_mul, zero_add, h1, coeff_zero_eq_constantCoeff_apply, map_add, map_one,
      constantCoeff_coordTail, add_zero]
  · rw [coeff_succ_X_mul, map_add, coeff_one, ite_eq_right n.succ_ne_zero, zero_add,
      coeff_coordTail n.succ_ne_zero]

end LocalFieldReconstruction
