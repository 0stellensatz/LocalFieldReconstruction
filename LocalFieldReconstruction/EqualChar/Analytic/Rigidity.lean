module

public import Mathlib
public import TauCeti.RingTheory.PowerSeries.Coordinate.Jet
public import LocalFieldReconstruction.EqualChar.Analytic.Coeff

/-!
# Rigidity of formal coordinates through their analytic coefficients

Let `κ` be a field of prime characteristic `p`. The analytic coefficients
`analyticCoeff φ.toPowerSeries c b` of a formal coordinate `φ` over `κ` form a matrix, whose entries
at the indices divisible by `p` are zero. This file proves that a part of this matrix determines `φ`
modulo a power of `X`: if two formal coordinates `φ` and `φ₁` have the same entries at all `c ≤ b`
prime to `p` with `a ≤ c` and `b < w₀`, for suitable `a` and `w₀`, then `φ` and `φ₁` are congruent
modulo `X ^ (w₀ - a + 1)` when `p ≠ 2`, and modulo `X ^ ((w₀ - a + 1) / 2)` when `p = 2`. As `w₀` is
as large as one likes, the rows of the matrix from any index on determine `φ`.

In Abrashkin's proof of the local analogue of the Grothendieck conjecture, this is the local
rigidity of the automorphisms of the field k((t)) over its finite residue field k: such an
automorphism η is determined modulo a power of t by the coefficients α_cb0(η*) of its action on the
abelianized inertia group, modulo p, of the maximal p-extension, in a range of indices
([Abrashkin 2010, Prop. 2.7][Abrashkin2010]).

## Main statements

* `LocalFieldReconstruction.X_pow_dvd_sub_of_analyticCoeff_eq`: the local rigidity in prime
  characteristic `p ≠ 2`.
* `LocalFieldReconstruction.X_pow_dvd_sub_of_analyticCoeff_eq_of_charTwo`: the local rigidity in
  characteristic `2`.
* `LocalFieldReconstruction.eq_of_analyticCoeff_eq`: two formal coordinates over a field of prime
  characteristic `p` whose analytic coefficients agree in all the rows from some index on are equal.

## Implementation notes

* In the paper the local rigidity is stated for two automorphisms η and η₁ of k((t)) over k, a field
  with p ^ N₀ elements, in terms of the coefficients α_cb0(η*) and α_cb0(η₁*), and it is assumed
  that w₀ ≤ a p ^ N₀. Under this bound these are the analytic coefficients of the expansions of η(t)
  and η₁(t) in t. Here the statement is about the analytic coefficients themselves, for formal
  coordinates over any field of the given characteristic, neither finite nor perfect, and the bound
  does not appear.
* The two coordinates to compare may come from fields of Laurent series with different residue
  fields, and are then compared over a common extension `κ` of these: for `ι : k →+* κ`, apply the
  statements to `TauCeti.FormalCoordinate.map ι ψ` and rewrite the hypothesis with
  `LocalFieldReconstruction.analyticCoeff_formalCoordinate_map`. For instance, let
  `ψ : TauCeti.FormalCoordinate k` and `φ₁ : TauCeti.FormalCoordinate κ`, and let `h` be the
  hypothesis that `ι (analyticCoeff ψ.toPowerSeries c b) = analyticCoeff φ₁.toPowerSeries c b` for
  all `c ≤ b` prime to `p` with `M ≤ c`. Then `TauCeti.FormalCoordinate.map ι ψ = φ₁` is proved by
  ```lean
  eq_of_analyticCoeff_eq p M fun c b hc hcb hpc hpb ↦ by
    rw [analyticCoeff_formalCoordinate_map, h c b hc hcb hpc hpb]
  ```
* The hypothesis of the local rigidity concerns the entries at `c ≤ b` prime to `p` with `a ≤ c` and
  `b < w₀`: the *window* in the names of the declarations. These indices form an interval, so that
  this part of the matrix of a product is computed from the same part of the matrices of the
  factors.
* The paper reduces the statement to the case where η₁ is the identity by the multiplicativity of
  the coefficients α_cb0 ([Abrashkin 2010, Prop. 2.2][Abrashkin2010]). Here the reduction is
  `LocalFieldReconstruction.analyticCoeff_mul_inv_of_window`: the matrix of `φ * φ₁⁻¹` is the
  identity at the indices of the hypothesis, the matrix of `φ₁⁻¹` being inverse to that of `φ₁`. The
  congruence of `φ * φ₁⁻¹` to `X` so obtained is carried back to `φ` and `φ₁` by
  `LocalFieldReconstruction.X_pow_dvd_sub_of_X_pow_dvd_mul_inv_sub`.
* The proofs then take the first coefficient of `φ * φ₁⁻¹` after the linear one that is not zero, in
  degree r + 1 say, and find an entry of the matrix at distance r or 2r from the diagonal that is
  not zero. For `p ≠ 2` the distance is r. When `p` divides `a` + r, the proof of the paper takes
  this entry in the row `a + 1`, which is zero when `p` divides `a + 1`; the row `a + 2` is used
  here in that case, which needs `p ≠ 2`.
* For `p = 2` the entries at distance 2r from the diagonal in the rows `a` and `a + 2` differ by the
  square of that coefficient, whether r is odd or even, so that one of them is not zero. The paper
  uses these two entries for odd r = 2M - 1, and reduces to that case by an argument in which
  2M ⩾ w₀ stands for `a` + 2M ⩾ w₀ and the coefficient γ_2M is said to be zero without proof: for
  M = 1 the formula for the entries that it invokes does not hold at distance 2M from the diagonal.
  No such reduction is made here. The paper also assumes for `p = 2` that `4` divides `w₀` and that
  `a + 2 < w₀`; neither is assumed here, the statement being trivial for `w₀ ≤ a + 2`.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux 22 (2010), no. 1, 1–50.
-/

@[expose] public section

open PowerSeries

namespace LocalFieldReconstruction

variable {κ : Type*} [Field κ]

/-! ## Reduction to a coordinate congruent to `X` -/

/-- Let `φ` and `φ₁` be formal coordinates over a field. If `φ * φ₁⁻¹` is congruent to `X` modulo
`X ^ n`, then `φ` is congruent to `φ₁` modulo `X ^ n`. -/
theorem X_pow_dvd_sub_of_X_pow_dvd_mul_inv_sub {φ φ₁ : TauCeti.FormalCoordinate κ} {n : ℕ}
    (h : X ^ n ∣ (φ * φ₁⁻¹).toPowerSeries - X) : X ^ n ∣ φ.toPowerSeries - φ₁.toPowerSeries := by
  rw [← TauCeti.FormalCoordinate.toPowerSeries_one] at h
  simpa using TauCeti.FormalCoordinate.X_pow_dvd_mul_sub_mul_right φ₁ h

/-- A series `θ` with constant coefficient `0` and linear coefficient `1` which is not congruent to
`X` modulo `X ^ v` is `X * (1 + u)`, where the first nonzero coefficient of `u` is that of `X ^ r₀`,
with `0 < r₀` and `r₀ + 1 < v`. -/
private theorem exists_eq_X_mul_one_add_of_not_dvd {θ : κ⟦X⟧} (h0 : constantCoeff θ = 0)
    (h1 : coeff 1 θ = 1) {v : ℕ} (hv : ¬ X ^ v ∣ θ - X) :
    ∃ r₀ u, 0 < r₀ ∧ r₀ + 1 < v ∧ θ = X * (1 + u) ∧ X ^ r₀ ∣ u ∧ coeff r₀ u ≠ 0 := by
  have hex : ∃ j, 0 < j ∧ j + 1 < v ∧ coeff (j + 1) θ ≠ 0 := by
    by_contra hne
    refine hv (X_pow_dvd_iff.mpr fun m hm ↦ ?_)
    obtain _ | _ | m := m
    · simp [h0]
    · simp [h1]
    · rw [map_sub, coeff_X, ite_eq_right (by omega), sub_zero]
      by_contra hc
      exact hne ⟨m + 1, m.succ_pos, hm, hc⟩
  classical
  refine ⟨Nat.find hex, coordTail θ, (Nat.find_spec hex).1, (Nat.find_spec hex).2.1,
    eq_X_mul_one_add_coordTail θ h0 h1, X_pow_dvd_coordTail fun j hj0 hj ↦ ?_, ?_⟩
  · have hlt := (Nat.find_spec hex).2.1
    by_contra hc
    exact Nat.find_min hex hj ⟨hj0, by omega, hc⟩
  · rw [coeff_coordTail (Nat.find_spec hex).1.ne']
    exact (Nat.find_spec hex).2.2

section CharP

variable (p : ℕ) [CharP κ p]

/-- A natural number not divisible by the characteristic `p` of the field `κ` is nonzero in `κ`. -/
private theorem natCast_ne_zero_of_not_dvd {n : ℕ} (hn : ¬ p ∣ n) : (n : κ) ≠ 0 :=
  mt (CharP.cast_eq_zero_iff κ p n).mp hn

/-- Let `κ` be a field of characteristic `p`. If the formal coordinates `φ` and `φ₁` over `κ` have
the same analytic coefficients at all `c ≤ b` not divisible by `p` with `a ≤ c` and `b < w₀`, then
the matrix of analytic coefficients of `φ * φ₁⁻¹` is the identity there: for `a ≤ c` and `d < w₀`
with `c` not divisible by `p`, its entry at `c` and `d` is `1` if `c = d`, and `0` otherwise. This
reduces the local rigidity to the case `φ₁ = 1`, as the paper does at the beginning of its proof
([Abrashkin 2010, Prop. 2.7][Abrashkin2010]). -/
theorem analyticCoeff_mul_inv_of_window {φ φ₁ : TauCeti.FormalCoordinate κ} {a w₀ : ℕ}
    (hA : ∀ c b, a ≤ c → c ≤ b → b < w₀ → ¬ p ∣ c → ¬ p ∣ b →
      analyticCoeff φ.toPowerSeries c b = analyticCoeff φ₁.toPowerSeries c b)
    {c d : ℕ} (hac : a ≤ c) (hd : d < w₀) (hc : ¬ p ∣ c) :
    analyticCoeff (φ * φ₁⁻¹).toPowerSeries c d = if c = d then 1 else 0 := by
  have hsum : ∑ j ∈ Finset.Icc c d,
        analyticCoeff φ.toPowerSeries c j * analyticCoeff φ₁⁻¹.toPowerSeries j d =
      ∑ j ∈ Finset.Icc c d,
        analyticCoeff φ₁.toPowerSeries c j * analyticCoeff φ₁⁻¹.toPowerSeries j d := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    by_cases hpj : p ∣ j
    · have hj0 : (j : κ) = 0 := (CharP.cast_eq_zero_iff κ p j).mpr hpj
      rw [analyticCoeff_of_natCast_eq_zero_right hj0, analyticCoeff_of_natCast_eq_zero_right hj0]
    · rw [hA c j hac hj.1 (hj.2.trans_lt hd) hc hpj]
  rw [analyticCoeff_mul, hsum, sum_analyticCoeff_mul_analyticCoeff_inv]
  split_ifs with h
  · rw [← h, analyticCoeff_X_self (natCast_ne_zero_of_not_dvd p hc)]
  · rw [analyticCoeff_X_of_ne h]

end CharP

/-! ## Prime characteristic `p ≠ 2` -/

section OddCharacteristic

variable (p : ℕ) [hp : Fact p.Prime]

/-- For a prime `p ≠ 2`, let `a` be prime to `p` and `w₀` a multiple of `p` with `a + r < w₀`. Then
there is `c` with `a ≤ c` and `c + r < w₀` such that `c` and `c + r` are prime to `p`: one of `a`,
`a + 1` and `a + 2`. -/
private theorem exists_not_dvd_not_dvd_add (hp2 : p ≠ 2) {a w₀ r : ℕ} (ha : ¬ p ∣ a)
    (hw : p ∣ w₀) (hr : a + r < w₀) : ∃ c, a ≤ c ∧ c + r < w₀ ∧ ¬ p ∣ c ∧ ¬ p ∣ c + r := by
  have h1 : ∀ m, p ∣ m → ¬ p ∣ m + 1 := fun m hm h ↦
    hp.out.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right hm).mp h))
  have h2 : ∀ m, p ∣ m → ¬ p ∣ m + 2 := fun m hm h ↦
    hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp ((Nat.dvd_add_right hm).mp h))
  by_cases har : p ∣ a + r
  · have hle : p ≤ w₀ - (a + r) := Nat.le_of_dvd (Nat.sub_pos_of_lt hr) (Nat.dvd_sub hw har)
    have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
    by_cases ha1 : p ∣ a + 1
    · refine ⟨a + 2, by omega, by omega, h1 _ ha1, ?_⟩
      rw [add_right_comm]
      exact h2 _ har
    · refine ⟨a + 1, by omega, by omega, ha1, ?_⟩
      rw [add_right_comm]
      exact h1 _ har
  · exact ⟨a, le_rfl, hr, ha, har⟩

variable [CharP κ p]

/-- Let `κ` be a field of prime characteristic `p ≠ 2`, let `a` be prime to `p`, and let `w₀` be a
multiple of `p` with `a + 1 < w₀`. If the diagonal analytic coefficient of a formal coordinate `θ`
is `1` at every `c` prime to `p` with `a ≤ c` and `c < w₀`, then the linear coefficient of `θ` is
`1`. -/
theorem coeff_one_eq_one_of_window (hp2 : p ≠ 2) {θ : TauCeti.FormalCoordinate κ} {a w₀ : ℕ}
    (ha : ¬ p ∣ a) (hw : p ∣ w₀) (haw : a + 1 < w₀)
    (h : ∀ c, a ≤ c → c < w₀ → ¬ p ∣ c → analyticCoeff θ.toPowerSeries c c = 1) :
    coeff 1 θ.toPowerSeries = 1 := by
  obtain ⟨c, hac, hcw, hc, hc1⟩ := exists_not_dvd_not_dvd_add p hp2 ha hw haw
  have h0 := h c hac (by omega) hc
  have h1 := h (c + 1) (by omega) hcw hc1
  rw [analyticCoeff_toPowerSeries_self θ (natCast_ne_zero_of_not_dvd p hc)] at h0
  rwa [analyticCoeff_toPowerSeries_self θ (natCast_ne_zero_of_not_dvd p hc1), pow_succ, h0,
    one_mul] at h1

/-- **Local rigidity** of formal coordinates in prime characteristic `p ≠ 2`. Let `κ` be a field of
prime characteristic `p ≠ 2`, let `a` be prime to `p`, and let `w₀` be a multiple of `p` with
`a + 1 < w₀`. If the formal coordinates `φ` and `φ₁` over `κ` have the same analytic coefficients at
all `c ≤ b` prime to `p` with `a ≤ c` and `b < w₀`, then `φ` and `φ₁` are congruent modulo
`X ^ (w₀ - a + 1)`. In the paper `φ` and `φ₁` are the expansions of η(t) and η₁(t), for
automorphisms η and η₁ of k((t)) over the field k with p ^ N₀ elements, and the hypothesis is on the
coefficients α_cb0(η*) and α_cb0(η₁*), which under the bound w₀ ≤ a p ^ N₀ assumed there are these
analytic coefficients ([Abrashkin 2010, Prop. 2.7][Abrashkin2010]). -/
theorem X_pow_dvd_sub_of_analyticCoeff_eq (hp2 : p ≠ 2) {φ φ₁ : TauCeti.FormalCoordinate κ}
    {a w₀ : ℕ} (ha : ¬ p ∣ a) (hw : p ∣ w₀) (haw : a + 1 < w₀)
    (hA : ∀ c b, a ≤ c → c ≤ b → b < w₀ → ¬ p ∣ c → ¬ p ∣ b →
      analyticCoeff φ.toPowerSeries c b = analyticCoeff φ₁.toPowerSeries c b) :
    X ^ (w₀ - a + 1) ∣ φ.toPowerSeries - φ₁.toPowerSeries := by
  refine X_pow_dvd_sub_of_X_pow_dvd_mul_inv_sub ?_
  have h1 : coeff 1 (φ * φ₁⁻¹).toPowerSeries = 1 :=
    coeff_one_eq_one_of_window p hp2 ha hw haw fun c hac hcw hc ↦ by
      rw [analyticCoeff_mul_inv_of_window p hA hac hcw hc, ite_eq_left rfl]
  by_contra hv
  obtain ⟨r₀, u, hr₀, hrv, hθ, hu, hγ⟩ := exists_eq_X_mul_one_add_of_not_dvd
    (φ * φ₁⁻¹).constantCoeff_toPowerSeries h1 hv
  -- an entry at distance `r₀` from the diagonal, at indices prime to `p`
  obtain ⟨c, hac, hcw, hc, hcr⟩ := exists_not_dvd_not_dvd_add p hp2 ha hw (r := r₀) (by omega)
  have h0 := analyticCoeff_mul_inv_of_window p hA hac hcw hc
  rw [ite_eq_right (by omega), hθ,
    analyticCoeff_X_mul_one_add hu (natCast_ne_zero_of_not_dvd p hc) hr₀ (by omega)] at h0
  exact mul_ne_zero (natCast_ne_zero_of_not_dvd p hcr) hγ h0

end OddCharacteristic

/-! ## Characteristic `2` -/

section CharTwo

variable [CharP κ 2]

/-- An odd natural number is `1` in a field of characteristic `2`. -/
private theorem natCast_eq_one_of_mod_two {n : ℕ} (hn : n % 2 = 1) : (n : κ) = 1 := by
  rw [CharTwo.natCast_eq_ite, ite_eq_right (Nat.not_even_iff.mpr hn)]

/-- Let `κ` be a field of characteristic `2`, and let `a` be odd with `a + 2 < w₀`. If the diagonal
analytic coefficient of a formal coordinate `θ` is `1` at every odd `c` with `a ≤ c` and `c < w₀`,
then the linear coefficient of `θ` is `1`. -/
theorem coeff_one_eq_one_of_window_of_charTwo {θ : TauCeti.FormalCoordinate κ} {a w₀ : ℕ}
    (ha : Odd a) (haw : a + 2 < w₀)
    (h : ∀ c, a ≤ c → c < w₀ → ¬ 2 ∣ c → analyticCoeff θ.toPowerSeries c c = 1) :
    coeff 1 θ.toPowerSeries = 1 := by
  have ha' := Nat.odd_iff.mp ha
  have h0 := h a le_rfl (by omega) (by omega)
  have h2 := h (a + 2) (by omega) haw (by omega)
  rw [analyticCoeff_toPowerSeries_self θ (natCast_ne_zero_of_not_dvd 2 (by omega))] at h0 h2
  rw [pow_add, h0, one_mul] at h2
  have hsq : (coeff 1 θ.toPowerSeries - 1) ^ 2 = 0 := by
    rw [sub_pow_char, h2, one_pow, sub_self]
  exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hsq)

/-- **Local rigidity** of formal coordinates in characteristic `2`. Let `κ` be a field of
characteristic `2` and let `a` be odd. If the formal coordinates `φ` and `φ₁` over `κ` have the same
analytic coefficients at all `c ≤ b`, both odd, with `a ≤ c` and `b < w₀`, then `φ` and `φ₁` are
congruent modulo `X ^ ((w₀ - a + 1) / 2)`. There is no condition on `w₀`. The paper assumes that `4`
divides `w₀` and that `a + 2 < w₀`, and states the hypothesis on the coefficients α_cb0(η*) and
α_cb0(η₁*) of two automorphisms of k((t)), as for the odd primes
([Abrashkin 2010, Prop. 2.7][Abrashkin2010]). -/
theorem X_pow_dvd_sub_of_analyticCoeff_eq_of_charTwo {φ φ₁ : TauCeti.FormalCoordinate κ}
    {a w₀ : ℕ} (ha : Odd a) (hA : ∀ c b, a ≤ c → c ≤ b → b < w₀ → ¬ 2 ∣ c → ¬ 2 ∣ b →
      analyticCoeff φ.toPowerSeries c b = analyticCoeff φ₁.toPowerSeries c b) :
    X ^ ((w₀ - a + 1) / 2) ∣ φ.toPowerSeries - φ₁.toPowerSeries := by
  refine X_pow_dvd_sub_of_X_pow_dvd_mul_inv_sub ?_
  have ha' := Nat.odd_iff.mp ha
  obtain haw | haw := le_or_gt w₀ (a + 2)
  · -- the exponent is at most `1`
    refine X_pow_dvd_iff.mpr fun m hm ↦ ?_
    obtain rfl : m = 0 := by omega
    rw [coeff_zero_eq_constantCoeff, map_sub, (φ * φ₁⁻¹).constantCoeff_toPowerSeries,
      constantCoeff_X, sub_zero]
  have h1 : coeff 1 (φ * φ₁⁻¹).toPowerSeries = 1 :=
    coeff_one_eq_one_of_window_of_charTwo ha haw fun c hac hcw hc ↦ by
      rw [analyticCoeff_mul_inv_of_window 2 hA hac hcw hc, ite_eq_left rfl]
  by_contra hv
  obtain ⟨r₀, u, hr₀, hrv, hθ, hu, hγ⟩ := exists_eq_X_mul_one_add_of_not_dvd
    (φ * φ₁⁻¹).constantCoeff_toPowerSeries h1 hv
  have hne : ∀ {n : ℕ}, n % 2 = 1 → (n : κ) ≠ 0 := fun hn ↦ by
    rw [natCast_eq_one_of_mod_two hn]
    exact one_ne_zero
  -- the entries at distance `2 * r₀` from the diagonal in the rows `a` and `a + 2`
  have h0 := analyticCoeff_mul_inv_of_window 2 hA le_rfl (d := a + 2 * r₀) (by omega) (by omega)
  have h2 := analyticCoeff_mul_inv_of_window 2 hA (Nat.le_add_right a 2)
    (d := a + 2 + 2 * r₀) (by omega) (by omega)
  have hch : ((a + 2).choose 2 : κ) = (a.choose 2 : κ) + 1 := by
    have h : (a + 2).choose 2 = a.choose 2 + (2 * a + 1) := by
      rw [Nat.choose_succ_succ' (a + 1) 1, Nat.choose_succ_succ' a 1, Nat.choose_one_right,
        Nat.choose_one_right]
      simp only [Nat.reduceAdd]
      omega
    rw [h, Nat.cast_add, natCast_eq_one_of_mod_two (n := 2 * a + 1) (by omega)]
  rw [ite_eq_right (by omega), hθ, analyticCoeff_X_mul_one_add_two_mul hr₀ hu (hne ha'),
    natCast_eq_one_of_mod_two (n := a + 2 * r₀) (by omega), natCast_eq_one_of_mod_two ha',
    inv_one, one_mul, one_mul] at h0
  rw [ite_eq_right (by omega), hθ, analyticCoeff_X_mul_one_add_two_mul hr₀ hu (hne (by omega)),
    natCast_eq_one_of_mod_two (n := a + 2 + 2 * r₀) (by omega),
    natCast_eq_one_of_mod_two (n := a + 2) (by omega), inv_one, one_mul, one_mul, hch] at h2
  exact hγ (pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination h2 - h0))

end CharTwo

/-! ## Rigidity -/

/-- Over a field of prime characteristic `p`, a formal coordinate is determined by the rows of its
matrix of analytic coefficients from any index `M` on: if the formal coordinates `φ` and `φ₁` have
the same analytic coefficients at all `c ≤ b` prime to `p` with `M ≤ c`, then `φ = φ₁`. -/
theorem eq_of_analyticCoeff_eq (p : ℕ) [hp : Fact p.Prime] [CharP κ p]
    {φ φ₁ : TauCeti.FormalCoordinate κ} (M : ℕ)
    (hA : ∀ c b, M ≤ c → c ≤ b → ¬ p ∣ c → ¬ p ∣ b →
      analyticCoeff φ.toPowerSeries c b = analyticCoeff φ₁.toPowerSeries c b) : φ = φ₁ := by
  refine TauCeti.FormalCoordinate.ext (PowerSeries.ext fun n ↦ ?_)
  obtain ⟨a, hMa, ha⟩ : ∃ a, M ≤ a ∧ ¬ p ∣ a := by
    by_cases h : p ∣ M
    · exact ⟨M + 1, M.le_succ, fun h' ↦
        hp.out.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right h).mp h'))⟩
    · exact ⟨M, le_rfl, h⟩
  have hA' : ∀ w₀ c b, a ≤ c → c ≤ b → b < w₀ → ¬ p ∣ c → ¬ p ∣ b →
      analyticCoeff φ.toPowerSeries c b = analyticCoeff φ₁.toPowerSeries c b :=
    fun _ c b hac hcb _ hc hb ↦ hA c b (hMa.trans hac) hcb hc hb
  have hdvd : X ^ (n + 1) ∣ φ.toPowerSeries - φ₁.toPowerSeries := by
    obtain rfl | hp2 := eq_or_ne p 2
    · exact (pow_dvd_pow X (by omega)).trans (X_pow_dvd_sub_of_analyticCoeff_eq_of_charTwo
        (Nat.odd_iff.mpr (by omega)) (hA' (2 * (a + n + 2))))
    · have h2 : 2 * (a + n + 2) ≤ p * (a + n + 2) := Nat.mul_le_mul_right _ hp.out.two_le
      exact (pow_dvd_pow X (by omega)).trans (X_pow_dvd_sub_of_analyticCoeff_eq p hp2 ha
        (dvd_mul_right p (a + n + 2)) (by omega) (hA' _))
  have h := X_pow_dvd_iff.mp hdvd n n.lt_succ_self
  rwa [map_sub, sub_eq_zero] at h

end LocalFieldReconstruction
