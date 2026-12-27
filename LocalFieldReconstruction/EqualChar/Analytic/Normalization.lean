module

public import Mathlib
public import TauCeti.RingTheory.PowerSeries.Coordinate.Jet
public import LocalFieldReconstruction.EqualChar.Analytic.Coeff

/-!
# Normalization of coefficient arrays by elementary coordinates

Let `κ` be a field. A power series `φ` over `κ` acts on the arrays `F : ℕ → ℕ → κ` through its
matrix of analytic coefficients: `mulAnalyticCoeff F φ a b` is the sum of
`F a c * analyticCoeff φ c b` over the `c` from `a` to `b`. This file computes the action of the
*elementary coordinates* `elementaryCoord r γ`, the series `X + C γ * X ^ ((r : ℕ) + 1)`, whose
analytic coefficients are binomial coefficients times powers of `γ`, and uses it to remove entries
of an array near the diagonal, one at a time.

In Abrashkin's proof of the local analogue of the Grothendieck conjecture, `F a b` is the
coefficient α_ab0(f) of an automorphism f of the abelianized inertia group, modulo p, of the maximal
p-extension of the field k((t)), and `mulAnalyticCoeff F φ` is, in a range of indices, the array of
f η*, for the automorphism η of k((t)) over k with η(t) = `φ`(t)
([Abrashkin 2010, Prop. 2.2][Abrashkin2010]). The paper normalizes such an f by composing it with
suitable η*, in two technical propositions, one for p ≠ 2 and one for p = 2
([Abrashkin 2010, §2.4][Abrashkin2010]). They are proved here for arrays, over any field of the
given characteristic, perfect when it is 2, where they are statements about finite sums and binomial
coefficients.

## Main definitions

* `LocalFieldReconstruction.mulAnalyticCoeff F φ`: the array `F` multiplied on the right by the
  matrix of analytic coefficients of `φ`.
* `LocalFieldReconstruction.elementaryCoord r γ`: the formal coordinate
  `X + C γ * X ^ ((r : ℕ) + 1)`.

## Main statements

* `LocalFieldReconstruction.mulAnalyticCoeff_mulAnalyticCoeff`,
  `LocalFieldReconstruction.mulAnalyticCoeff_mul`: acting by `φ` and then by `ψ` is acting by the
  composite φ(ψ(X)), for `φ` and `ψ` with constant coefficient zero.
* `LocalFieldReconstruction.analyticCoeff_elementaryCoord`: the analytic coefficients of an
  elementary coordinate, in closed form.
* `LocalFieldReconstruction.mulAnalyticCoeff_elementaryCoord_of_lt`,
  `LocalFieldReconstruction.mulAnalyticCoeff_elementaryCoord_add`,
  `LocalFieldReconstruction.exists_mulAnalyticCoeff_elementaryCoord_eq_zero`: the coordinate
  `elementaryCoord r γ` leaves an array unchanged at distance less than `r` from the diagonal,
  changes the entry `F a (a + r)` by a multiple of `γ * F a a`, and so removes it for a suitable `γ`
  when `F a a ≠ 0`.
* `LocalFieldReconstruction.exists_formalCoordinate_normalize_rows_one_two`: the normalization of
  the rows `1` and `2` in prime characteristic different from `2`
  ([Abrashkin 2010, Prop. 2.5][Abrashkin2010]).
* `LocalFieldReconstruction.exists_formalCoordinate_normalize_rows_one_three`: the normalization of
  the rows `1` and `3` over a perfect field of characteristic `2`
  ([Abrashkin 2010, Prop. 2.6][Abrashkin2010]).

## Implementation notes

* An array is a function `F : ℕ → ℕ → κ`, with no condition on its support. In the paper the indices
  are prime to the characteristic p, and α_ab0 is zero by convention when p divides a or b
  ([Abrashkin 2010, §2.3][Abrashkin2010]). Here the columns need no convention: an entry `F a c`
  with `(c : κ) = 0` never contributes to `mulAnalyticCoeff F φ`, being multiplied by
  `analyticCoeff φ c b`, which is then zero, and `mulAnalyticCoeff F φ a b` is zero when
  `(b : κ) = 0`. Nothing is assumed of the rows `a` with `(a : κ) = 0`, which are computed like the
  others. Only the entries `F a c` with `c` from `a` to `b` enter `mulAnalyticCoeff F φ a b`: the
  array is read as upper triangular.
* The paper takes the automorphism η with η⁻¹(t) = t(1 + γ t ^ r) where this file takes the
  coordinate `elementaryCoord r γ`, that is η(t) = t(1 + γ t ^ r). This changes the value of `γ`
  which removes a given entry, and not its existence. With this choice the coefficients are those of
  the powers of a polynomial, and no inverse series has to be expanded.
* A product of the paper such as f η* θ*, with η(t) = `φ`(t) and θ(t) = `ψ`(t) for formal
  coordinates `φ` and `ψ`, has the array `mulAnalyticCoeff F (φ * ψ).toPowerSeries`, by
  `LocalFieldReconstruction.mulAnalyticCoeff_mul`: the coordinates are multiplied in the order of
  the paper's factors.
* The two normalization statements keep the hypotheses of the paper that concern the array. Its
  bound on the indices by a power of p belongs to the comparison of α_ab0(f η*) with
  `mulAnalyticCoeff`, and does not appear. In prime characteristic different from `2` the paper
  allows `w₀ = 1`, to which the expansion in its proof does not apply, and which is excluded here;
  and it has `F 2 2 ≠ 0` from the admissibility of f, where it is a hypothesis here.
* The two normalization statements have conclusions which the proofs of the paper give and its
  propositions do not state: the new array agrees with `F` at the entries `a`, `b` near the
  diagonal, and, when p = 2, the coordinate is congruent to `X` modulo `X ^ (2 * M)`. The first is
  stated for the columns `b` prime to p and for every row `a`, although the indices of the paper are
  all prime to p.
* `LocalFieldReconstruction.exists_mulAnalyticCoeff_elementaryCoord_eq_zero` is stated on its own,
  beside the two normalization statements, because it is all that is needed where a single entry is
  to be removed, as in the case p = 2, r ≡ 0 mod 4 of the proof of
  ([Abrashkin 2010, Prop. 5.9][Abrashkin2010]).

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux 22 (2010), no. 1, 1–50.
-/

@[expose] public section

open PowerSeries

namespace LocalFieldReconstruction

variable {κ : Type*} [Field κ]

/-! ## The action of a power series on an array -/

/-- The array `F` multiplied on the right by the matrix of analytic coefficients of `φ`: the entry
at `a` and `b` is the sum of `F a c * analyticCoeff φ c b` over the `c` from `a` to `b`, so that `F`
is read as upper triangular. If `F a c` is the coefficient α_ac0(f) of an admissible automorphism f,
and η is the automorphism of the field of Laurent series with η(t) = `φ`(t), this is α_ab0(f η*), in
a range of indices ([Abrashkin 2010, Prop. 2.2][Abrashkin2010]). -/
noncomputable def mulAnalyticCoeff (F : ℕ → ℕ → κ) (φ : κ⟦X⟧) (a b : ℕ) : κ :=
  ∑ c ∈ Finset.Icc a b, F a c * analyticCoeff φ c b

/-- For `φ` and `ψ` with constant coefficient zero, acting on an array by `φ` and then by `ψ` is
acting by the composite φ(ψ(X)). -/
theorem mulAnalyticCoeff_mulAnalyticCoeff (F : ℕ → ℕ → κ) {φ ψ : κ⟦X⟧}
    (hφ : constantCoeff φ = 0) (hψ : constantCoeff ψ = 0) :
    mulAnalyticCoeff (mulAnalyticCoeff F φ) ψ = mulAnalyticCoeff F (φ.subst ψ) := by
  ext a d
  simp only [mulAnalyticCoeff, analyticCoeff_subst hφ hψ, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm' fun c j ↦ by simp only [Finset.mem_Icc]; omega

/-- Acting on an array by a formal coordinate `φ` and then by `ψ` is acting by the product
`φ * ψ`. -/
theorem mulAnalyticCoeff_mul (F : ℕ → ℕ → κ) (φ ψ : TauCeti.FormalCoordinate κ) :
    mulAnalyticCoeff (mulAnalyticCoeff F φ.toPowerSeries) ψ.toPowerSeries =
      mulAnalyticCoeff F (φ * ψ).toPowerSeries := by
  rw [TauCeti.FormalCoordinate.toPowerSeries_mul, mulAnalyticCoeff_mulAnalyticCoeff F
    φ.constantCoeff_toPowerSeries ψ.constantCoeff_toPowerSeries]

/-- The series `X` acts trivially on the entries at `a ≤ b` with `b` nonzero in `κ`. -/
theorem mulAnalyticCoeff_X (F : ℕ → ℕ → κ) {a b : ℕ} (hab : a ≤ b) (hb : (b : κ) ≠ 0) :
    mulAnalyticCoeff F X a b = F a b := by
  rw [mulAnalyticCoeff, Finset.sum_eq_single_of_mem b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)
    fun c _ hc ↦ by rw [analyticCoeff_X_of_ne hc, mul_zero], analyticCoeff_X_self hb, mul_one]

/-- A power series `ψ` sends the identity array to its matrix of analytic coefficients, at the
entries with `a ≤ b`. -/
theorem mulAnalyticCoeff_ite_eq (ψ : κ⟦X⟧) {a b : ℕ} (hab : a ≤ b) :
    mulAnalyticCoeff (fun a c ↦ if a = c then 1 else 0) ψ a b = analyticCoeff ψ a b := by
  simp [mulAnalyticCoeff, hab]

/-! ## Elementary coordinates -/

/-- The elementary coordinate `X + C γ * X ^ ((r : ℕ) + 1)`. -/
noncomputable def elementaryCoord (r : ℕ+) (γ : κ) : TauCeti.FormalCoordinate κ :=
  TauCeti.FormalCoordinate.ofStrictCoeffs (Pi.single r γ)

/-- The power series of an elementary coordinate. -/
theorem toPowerSeries_elementaryCoord (r : ℕ+) (γ : κ) :
    (elementaryCoord r γ).toPowerSeries = X + C γ * X ^ ((r : ℕ) + 1) :=
  TauCeti.FormalCoordinate.toPowerSeries_ofStrictCoeffs_single r γ

/-- The elementary coordinate with coefficient zero is the identity coordinate. -/
@[simp]
theorem elementaryCoord_zero (r : ℕ+) : elementaryCoord r (0 : κ) = 1 := by
  rw [elementaryCoord, Pi.single_zero, TauCeti.FormalCoordinate.ofStrictCoeffs_zero]

/-- The elementary coordinate `elementaryCoord r γ` is congruent to `X` modulo
`X ^ ((r : ℕ) + 1)`. -/
theorem X_pow_dvd_toPowerSeries_elementaryCoord_sub (r : ℕ+) (γ : κ) :
    X ^ ((r : ℕ) + 1) ∣ (elementaryCoord r γ).toPowerSeries - X := by
  rw [toPowerSeries_elementaryCoord, add_sub_cancel_left]
  exact dvd_mul_left _ _

/-- The coefficients of the powers of `1 + C γ * X ^ r`, for `r` positive: the coefficient of
`X ^ n` in the `c`-th power is `c.choose (n / r) * γ ^ (n / r)` if `r` divides `n`, and zero
otherwise. -/
theorem coeff_one_add_C_mul_X_pow_pow {r : ℕ} (hr : 0 < r) (γ : κ) (c n : ℕ) :
    coeff n ((1 + C γ * X ^ r) ^ c) =
      if r ∣ n then (c.choose (n / r) : κ) * γ ^ (n / r) else 0 := by
  have hterm : ∀ i, coeff n ((C γ * X ^ r) ^ i * 1 ^ (c - i) * (c.choose i : κ⟦X⟧)) =
      if n = r * i then (c.choose i : κ) * γ ^ i else 0 := fun i ↦ by
    rw [one_pow, mul_one, mul_pow, ← pow_mul, ← map_pow, ← map_natCast (C (R := κ)),
      mul_right_comm, ← map_mul, coeff_C_mul_X_pow, mul_comm (γ ^ i)]
  rw [add_comm, add_pow, map_sum, Finset.sum_congr rfl fun i _ ↦ hterm i]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rw [Nat.mul_div_cancel_left k hr, Finset.sum_eq_single k
      (fun i _ hik ↦ ite_eq_right fun h ↦ hik (Nat.eq_of_mul_eq_mul_left hr h).symm) fun hk ↦ ?_,
      ite_eq_left rfl]
    rw [Finset.mem_range] at hk
    rw [ite_eq_left rfl, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  · exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun hn ↦ h ⟨i, hn⟩

/-- The analytic coefficients of an elementary coordinate: the coefficient at `c` and `b` is zero
unless `c ≤ b` and `r` divides `b - c`, and then it is b / c times
`c.choose ((b - c) / r) * γ ^ ((b - c) / r)`. -/
theorem analyticCoeff_elementaryCoord (r : ℕ+) (γ : κ) (c b : ℕ) :
    analyticCoeff (elementaryCoord r γ).toPowerSeries c b =
      if c ≤ b ∧ (r : ℕ) ∣ b - c then
        (b : κ) * (c : κ)⁻¹ * (c.choose ((b - c) / r) : κ) * γ ^ ((b - c) / r) else 0 := by
  have hX : (X : κ⟦X⟧) + C γ * X ^ ((r : ℕ) + 1) = X * (1 + C γ * X ^ (r : ℕ)) := by ring
  rw [analyticCoeff, toPowerSeries_elementaryCoord, hX, mul_pow, coeff_X_pow_mul',
    coeff_one_add_C_mul_X_pow_pow r.pos, ← ite_and, mul_ite, mul_zero, ← mul_assoc]

/-- The analytic coefficient of `elementaryCoord r γ` at `b - i * r` and `b`, the entry at distance
`i * r` from the diagonal in the column `b`, is `b` divided by `b - i * r`, times
`(b - i * r).choose i * γ ^ i`. No bound on `i` is assumed: if `b < i * r` both sides are zero. -/
theorem analyticCoeff_elementaryCoord_sub (r : ℕ+) (γ : κ) (b i : ℕ) :
    analyticCoeff (elementaryCoord r γ).toPowerSeries (b - i * r) b =
      (b : κ) * ((b - i * r : ℕ) : κ)⁻¹ * ((b - i * r).choose i : κ) * γ ^ i := by
  rcases le_or_gt (i * r) b with h | h
  · rw [analyticCoeff_elementaryCoord, Nat.sub_sub_self h, Nat.mul_div_cancel i r.pos,
      ite_eq_left ⟨Nat.sub_le _ _, dvd_mul_left _ _⟩]
  · rw [Nat.sub_eq_zero_of_le h.le, analyticCoeff_of_natCast_eq_zero_left Nat.cast_zero,
      Nat.cast_zero, inv_zero, mul_zero, zero_mul, zero_mul]

/-- The analytic coefficient of an elementary coordinate at `b - i * r` and `b` is zero if
`b - i * r < i`. -/
theorem analyticCoeff_elementaryCoord_sub_of_lt (r : ℕ+) (γ : κ) {b i : ℕ}
    (h : b - i * r < i) : analyticCoeff (elementaryCoord r γ).toPowerSeries (b - i * r) b = 0 := by
  rw [analyticCoeff_elementaryCoord_sub, Nat.choose_eq_zero_of_lt h, Nat.cast_zero, mul_zero,
    zero_mul]

/-- The diagonal analytic coefficient of an elementary coordinate at an index `c` nonzero in `κ` is
`1`. -/
theorem analyticCoeff_elementaryCoord_self (r : ℕ+) (γ : κ) {c : ℕ} (hc : (c : κ) ≠ 0) :
    analyticCoeff (elementaryCoord r γ).toPowerSeries c c = 1 := by
  rw [analyticCoeff_toPowerSeries_self _ hc, elementaryCoord,
    TauCeti.FormalCoordinate.coeff_one_ofStrictCoeffs, one_pow]

/-- The analytic coefficient of `elementaryCoord r γ` at `c` and `c + r`, for `c` nonzero in `κ`, is
`((c + r : ℕ) : κ) * γ`. -/
theorem analyticCoeff_elementaryCoord_add (r : ℕ+) (γ : κ) {c : ℕ} (hc : (c : κ) ≠ 0) :
    analyticCoeff (elementaryCoord r γ).toPowerSeries c (c + r) = ((c + r : ℕ) : κ) * γ := by
  have h := analyticCoeff_elementaryCoord_sub r γ (c + r) 1
  rwa [one_mul, Nat.add_sub_cancel, Nat.choose_one_right, pow_one, mul_assoc _ _ (c : κ),
    inv_mul_cancel₀ hc, mul_one] at h

/-! ## The action of an elementary coordinate -/

/-- The action of `elementaryCoord r γ` on an array, at an entry `a`, `b` with
`b < a + (n + 1) * r`: only the entries of `F` in the row `a` whose distance from the column `b` is
a multiple of `r`, at most `n * r`, contribute. -/
theorem mulAnalyticCoeff_elementaryCoord_eq_sum (F : ℕ → ℕ → κ) (r : ℕ+) (γ : κ) {a b : ℕ}
    (n : ℕ) (hb : b < a + (n + 1) * r) :
    mulAnalyticCoeff F (elementaryCoord r γ).toPowerSeries a b =
      ∑ i ∈ Finset.range (n + 1), if a + i * r ≤ b then
        F a (b - i * r) * analyticCoeff (elementaryCoord r γ).toPowerSeries (b - i * r) b
      else 0 := by
  rw [mulAnalyticCoeff, ← Finset.sum_filter]
  symm
  refine Finset.sum_of_injOn (fun i ↦ b - i * r) (fun i hi j hj hij ↦ ?_) (fun i hi ↦ ?_)
    (fun c hc hc' ↦ ?_) fun _ _ ↦ rfl
  · rw [Finset.mem_coe, Finset.mem_filter] at hi hj
    exact Nat.eq_of_mul_eq_mul_right r.pos (by dsimp only at hij; omega)
  · rw [Finset.mem_coe, Finset.mem_filter] at hi
    rw [Finset.mem_coe, Finset.mem_Icc]
    dsimp only
    omega
  · rw [analyticCoeff_elementaryCoord, ite_eq_right, mul_zero]
    rintro ⟨hcb, k, hk⟩
    rw [Finset.mem_Icc] at hc
    rw [mul_comm] at hk
    have hkn : k * r < (n + 1) * r := by omega
    exact hc' ⟨k, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_of_mul_lt_mul_right hkn), by omega⟩), by dsimp only; omega⟩

/-- The coordinate `elementaryCoord r γ` leaves an array unchanged at the entries `a ≤ b` with
`b < a + r` and `b` nonzero in `κ`. -/
theorem mulAnalyticCoeff_elementaryCoord_of_lt (F : ℕ → ℕ → κ) (r : ℕ+) (γ : κ) {a b : ℕ}
    (hab : a ≤ b) (hb : (b : κ) ≠ 0) (h : b < a + r) :
    mulAnalyticCoeff F (elementaryCoord r γ).toPowerSeries a b = F a b := by
  rw [mulAnalyticCoeff_elementaryCoord_eq_sum F r γ 0 (by omega), Finset.sum_range_one, zero_mul,
    add_zero, ite_eq_left hab, Nat.sub_zero, analyticCoeff_elementaryCoord_self r γ hb, mul_one]

/-- The first entry which `elementaryCoord r γ` changes in the row `a`, for `a` and `a + r` nonzero
in `κ`: the entry at `a + r` becomes `F a (a + r)` plus `a + r` times `γ * F a a`. -/
theorem mulAnalyticCoeff_elementaryCoord_add (F : ℕ → ℕ → κ) (r : ℕ+) (γ : κ) {a : ℕ}
    (ha : (a : κ) ≠ 0) (har : ((a + r : ℕ) : κ) ≠ 0) :
    mulAnalyticCoeff F (elementaryCoord r γ).toPowerSeries a (a + r) =
      F a (a + r) + ((a + r : ℕ) : κ) * γ * F a a := by
  rw [mulAnalyticCoeff_elementaryCoord_eq_sum F r γ 1 (by have := r.pos; omega),
    Finset.sum_range_succ, Finset.sum_range_one, zero_mul, one_mul, add_zero, Nat.sub_zero,
    ite_eq_left (Nat.le_add_right _ _), ite_eq_left le_rfl, Nat.add_sub_cancel,
    analyticCoeff_elementaryCoord_self r γ har, analyticCoeff_elementaryCoord_add r γ ha, mul_one,
    mul_comm (F a a)]

/-- If `a` and `a + r` are nonzero in `κ` and `F a a ≠ 0`, then some coordinate
`elementaryCoord r γ` removes the entry of `F` at `a` and `a + r`. -/
theorem exists_mulAnalyticCoeff_elementaryCoord_eq_zero (F : ℕ → ℕ → κ) (r : ℕ+) {a : ℕ}
    (ha : (a : κ) ≠ 0) (har : ((a + r : ℕ) : κ) ≠ 0) (hF : F a a ≠ 0) :
    ∃ γ : κ, mulAnalyticCoeff F (elementaryCoord r γ).toPowerSeries a (a + r) = 0 := by
  refine ⟨-F a (a + r) / (((a + r : ℕ) : κ) * F a a), ?_⟩
  rw [mulAnalyticCoeff_elementaryCoord_add F r _ ha har]
  field_simp
  ring

/-! ## Normalization in prime characteristic different from `2` -/

section OddCharacteristic

variable (p : ℕ) [Fact p.Prime] [CharP κ p]

/-- Let `κ` have prime characteristic `p ≠ 2`, and let `2 ≤ w₀`. Let `F` be an array with
`F 2 2 ≠ 0`, whose row `1` is that of the identity array at the columns `a < w₀` prime to `p`, and
whose row `2` is zero at the columns `a` from `2` to `w₀` congruent to `1` modulo `p`. Then some
formal coordinate `φ`, congruent to `X` modulo `X ^ w₀`, sends `F` to an array with these two
properties for `w₀ + 1` in place of `w₀`, which agrees with `F` at the entries `a`, `b` with
`a ≤ b`, `b < a + (w₀ - 1)` and `b` prime to `p`. Here `F a b` stands for the coefficient α_ab0(f)
of an admissible automorphism f, and the new array for that of f η*
([Abrashkin 2010, Prop. 2.5][Abrashkin2010]). -/
theorem exists_formalCoordinate_normalize_rows_one_two (hp2 : p ≠ 2) (F : ℕ → ℕ → κ) {w₀ : ℕ}
    (hw₀ : 2 ≤ w₀) (h1 : ∀ a, ¬ p ∣ a → 1 ≤ a → a < w₀ → F 1 a = if a = 1 then 1 else 0)
    (h2 : ∀ a, a ≡ 1 [MOD p] → 2 ≤ a → a ≤ w₀ → F 2 a = 0) (h22 : F 2 2 ≠ 0) :
    ∃ φ : TauCeti.FormalCoordinate κ, X ^ w₀ ∣ φ.toPowerSeries - X ∧
      (∀ a, ¬ p ∣ a → 1 ≤ a → a ≤ w₀ →
        mulAnalyticCoeff F φ.toPowerSeries 1 a = if a = 1 then 1 else 0) ∧
      (∀ a, a ≡ 1 [MOD p] → 2 ≤ a → a ≤ w₀ + 1 → mulAnalyticCoeff F φ.toPowerSeries 2 a = 0) ∧
      ∀ a b, a ≤ b → ¬ p ∣ b → b < a + (w₀ - 1) →
        mulAnalyticCoeff F φ.toPowerSeries a b = F a b := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ+, (r : ℕ) + 1 = w₀ :=
    ⟨⟨w₀ - 1, by omega⟩, Nat.sub_add_cancel (by omega)⟩
  have hp : p.Prime := Fact.out
  have hne : ∀ {c : ℕ}, ¬ p ∣ c → (c : κ) ≠ 0 := fun h ↦ mt (CharP.cast_eq_zero_iff κ p _).mp h
  have hp1 : ¬ p ∣ 1 := hp.not_dvd_one
  have hmod : ∀ {a : ℕ}, a ≡ 1 [MOD p] → ¬ p ∣ a := fun ha h ↦
    hp1 (Nat.modEq_zero_iff_dvd.mp (((Nat.modEq_zero_iff_dvd.mpr h).symm.trans ha).symm))
  -- an elementary coordinate of shift `w₀ - 1` keeps what is assumed of `F`
  have hpres : ∀ γ a b, a ≤ b → ¬ p ∣ b → b < a + r →
      mulAnalyticCoeff F (elementaryCoord r γ).toPowerSeries a b = F a b :=
    fun γ a b hab hb h ↦ mulAnalyticCoeff_elementaryCoord_of_lt F r γ hab (hne hb) h
  have hrow1 : ∀ γ a, ¬ p ∣ a → 1 ≤ a → a < r + 1 →
      mulAnalyticCoeff F (elementaryCoord r γ).toPowerSeries 1 a = if a = 1 then 1 else 0 :=
    fun γ a ha h1a hlt ↦ (hpres γ 1 a h1a ha (by omega)).trans (h1 a ha h1a hlt)
  have hrow2 : ∀ γ a, a ≡ 1 [MOD p] → 2 ≤ a → a ≤ r + 1 →
      mulAnalyticCoeff F (elementaryCoord r γ).toPowerSeries 2 a = 0 :=
    fun γ a ha h2a hle ↦ (hpres γ 2 a h2a (hmod ha) (by omega)).trans (h2 a ha h2a hle)
  by_cases hw : p ∣ (r : ℕ) + 1
  · -- `p ∣ w₀`: the only new entry is in the row `2`, at `w₀ + 1`
    have hp2' : ¬ p ∣ 2 := fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    have har : ¬ p ∣ 2 + r := fun h ↦
      hp1 ((Nat.dvd_add_right hw).mp (by rwa [show 2 + (r : ℕ) = r + 1 + 1 by omega] at h))
    obtain ⟨γ, hγ⟩ := exists_mulAnalyticCoeff_elementaryCoord_eq_zero F r (a := 2) (hne hp2')
      (hne har) h22
    refine ⟨elementaryCoord r γ, X_pow_dvd_toPowerSeries_elementaryCoord_sub r γ,
      fun a ha h1a hle ↦ hrow1 γ a ha h1a ?_, fun a ha h2a hle ↦ ?_,
      fun a b hab hb h ↦ hpres γ a b hab hb (by omega)⟩
    · rcases hle.eq_or_lt with rfl | hlt
      exacts [absurd hw ha, hlt]
    · rcases hle.eq_or_lt with rfl | hlt
      · rwa [show (r : ℕ) + 1 + 1 = 2 + r by omega]
      · exact hrow2 γ a ha h2a (by omega)
  · -- `¬ p ∣ w₀`: the only new entry is in the row `1`, at `w₀`
    have h11 : F 1 1 = 1 := (h1 1 hp1 le_rfl (by omega)).trans (ite_eq_left rfl)
    obtain ⟨γ, hγ⟩ := exists_mulAnalyticCoeff_elementaryCoord_eq_zero F r (a := 1) (hne hp1)
      (hne (by rwa [add_comm])) (by rw [h11]; exact one_ne_zero)
    refine ⟨elementaryCoord r γ, X_pow_dvd_toPowerSeries_elementaryCoord_sub r γ,
      fun a ha h1a hle ↦ ?_, fun a ha h2a hle ↦ hrow2 γ a ha h2a ?_,
      fun a b hab hb h ↦ hpres γ a b hab hb (by omega)⟩
    · rcases hle.eq_or_lt with rfl | hlt
      · rw [add_comm, hγ, ite_eq_right (by omega)]
      · exact hrow1 γ a ha h1a hlt
    · rcases hle.eq_or_lt with rfl | hlt
      · exact absurd (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1 ha)) hw
      · omega

end OddCharacteristic

/-! ## Normalization in characteristic `2` -/

section CharTwo

variable [CharP κ 2]

/-- In characteristic `2`, the analytic coefficient of an elementary coordinate at an even distance
`i * r` from the diagonal, in a column `b` of odd index. -/
private theorem analyticCoeff_elementaryCoord_sub_of_even_mul (r : ℕ+) (γ : κ) {b i : ℕ}
    (hb : Odd b) (hi : Even (i * r)) :
    analyticCoeff (elementaryCoord r γ).toPowerSeries (b - i * r) b =
      ((b - i * r).choose i : κ) * γ ^ i := by
  have htwo : (2 : κ) = 0 := CharTwo.two_eq_zero
  rw [analyticCoeff_elementaryCoord_sub, natCast_eq_one_of_odd_of_two_eq_zero hb htwo, one_mul]
  rcases Nat.even_or_odd (b - i * r) with h | h
  · have hlt : b - i * r < i := by
      rw [Nat.even_iff] at h hi
      rw [Nat.odd_iff] at hb
      rcases Nat.eq_zero_or_pos i with rfl | hi0 <;> omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
  · rw [natCast_eq_one_of_odd_of_two_eq_zero h htwo, inv_one, one_mul]

/-- In characteristic `2`, the analytic coefficients of an elementary coordinate at an odd distance
`i * r` from the diagonal, in a column `b` of odd index, are zero. -/
private theorem analyticCoeff_elementaryCoord_sub_of_odd_mul (r : ℕ+) (γ : κ) {b i : ℕ}
    (hb : Odd b) (hi : Odd (i * r)) :
    analyticCoeff (elementaryCoord r γ).toPowerSeries (b - i * r) b = 0 := by
  refine analyticCoeff_of_natCast_eq_zero_left
    (natCast_eq_zero_of_even_of_two_eq_zero ?_ CharTwo.two_eq_zero)
  rw [Nat.even_iff]
  rw [Nat.odd_iff] at hb hi
  omega

/-- In characteristic `2`, the action of an elementary coordinate of even shift `r` at an entry `a`,
`b` with `b` odd, `a ≤ b`, `b < a + 3 * r` and `b < 2 * r + 2`: only the entry of `F` at distance
`r` from the column `b` contributes, beside `F a b`. -/
private theorem mulAnalyticCoeff_elementaryCoord_of_even (F : ℕ → ℕ → κ) {r : ℕ+}
    (hr : Even (r : ℕ)) (γ : κ) {a b : ℕ} (hb : Odd b) (hab : a ≤ b) (h3 : b < a + 3 * r)
    (h2 : b < 2 * r + 2) :
    mulAnalyticCoeff F (elementaryCoord r γ).toPowerSeries a b =
      F a b + if a + r ≤ b then F a (b - r) * γ else 0 := by
  have hE := fun i ↦
    analyticCoeff_elementaryCoord_sub_of_even_mul r γ hb (i := i) (hr.mul_left i)
  rw [mulAnalyticCoeff_elementaryCoord_eq_sum F r γ 2 (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hE]
  rw [Nat.choose_eq_zero_of_lt (by omega : b - 2 * r < 2)]
  simp only [zero_mul, one_mul, add_zero, Nat.sub_zero, ite_eq_left hab, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.cast_zero, Nat.cast_one, pow_zero, pow_one, mul_one, mul_zero,
    ite_self]
  split_ifs with h
  · have hodd : Odd (b - r) := by rw [Nat.odd_iff] at hb ⊢; rw [Nat.even_iff] at hr; omega
    rw [natCast_eq_one_of_odd_of_two_eq_zero hodd CharTwo.two_eq_zero, one_mul]
  · rfl

/-- In characteristic `2`, the action of an elementary coordinate of odd shift `r` at an entry `a`,
`b` with `b` odd, `a ≤ b` and `b < a + 5 * r`, and with `b < a + 4 * r` or `b < 4 * r + 4`: only the
entry of `F` at distance `2 * r` from the column `b` contributes, beside `F a b`. -/
private theorem mulAnalyticCoeff_elementaryCoord_of_odd (F : ℕ → ℕ → κ) {r : ℕ+}
    (hr : Odd (r : ℕ)) (γ : κ) {a b : ℕ} (hb : Odd b) (hab : a ≤ b) (h5 : b < a + 5 * r)
    (h4 : b < a + 4 * r ∨ b < 4 * r + 4) :
    mulAnalyticCoeff F (elementaryCoord r γ).toPowerSeries a b =
      F a b + if a + 2 * r ≤ b then
        F a (b - 2 * r) * ((b - 2 * r).choose 2 : κ) * γ ^ 2 else 0 := by
  have hE := fun i (hi : Even i) ↦
    analyticCoeff_elementaryCoord_sub_of_even_mul r γ hb (i := i) (hi.mul_right _)
  have hO := fun i (hi : Odd i) ↦
    analyticCoeff_elementaryCoord_sub_of_odd_mul r γ hb (i := i) (hi.mul hr)
  have h4' : (if a + 4 * r ≤ b then
      F a (b - 4 * r) * (((b - 4 * r).choose 4 : κ) * γ ^ 4) else 0) = 0 := by
    rcases h4 with h4 | h4
    · exact ite_eq_right (by omega)
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, mul_zero, ite_self]
  rw [mulAnalyticCoeff_elementaryCoord_eq_sum F r γ 4 (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hE 0 (by decide), hO 1 odd_one,
    hE 2 even_two, hO 3 (by decide), hE 4 (by decide), h4']
  simp only [zero_mul, mul_zero, ite_self, add_zero, Nat.sub_zero, ite_eq_left hab,
    Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, mul_assoc]

variable [PerfectRing κ 2]

/-- Let `κ` be a perfect field of characteristic `2`, and let `1 ≤ M`. Let `F` be an array whose row
`1` is that of the identity array at the odd columns `a ≤ 4 * M - 3`, and whose row `3` is that of
the identity array at the odd columns `a` from `3` to `4 * M - 1`. Then some formal coordinate `φ`,
congruent to `X` modulo `X ^ (2 * M)`, sends `F` to an array whose rows `1` and `3` are those of the
identity array at the odd columns up to `4 * M + 1`, and which agrees with `F` at the entries `a`,
`b` with `a ≤ b`, `b < a + (4 * M - 2)` and `b` odd. The coordinate is a product of three elementary
coordinates, of shifts `4 * M - 2`, `2 * M - 1` and `4 * M`, and the second one requires a square
root. Here `F a b` stands for the coefficient α_ab0(f) of an admissible automorphism f, the new
array for that of f η*, and `4 * M` for the paper's w₀
([Abrashkin 2010, Prop. 2.6][Abrashkin2010]). -/
theorem exists_formalCoordinate_normalize_rows_one_three (F : ℕ → ℕ → κ) {M : ℕ} (hM : 1 ≤ M)
    (h1 : ∀ a, Odd a → a ≤ 4 * M - 3 → F 1 a = if a = 1 then 1 else 0)
    (h3 : ∀ a, Odd a → 3 ≤ a → a ≤ 4 * M - 1 → F 3 a = if a = 3 then 1 else 0) :
    ∃ φ : TauCeti.FormalCoordinate κ,
      (∀ a, Odd a → a ≤ 4 * M + 1 →
        mulAnalyticCoeff F φ.toPowerSeries 1 a = if a = 1 then 1 else 0) ∧
      (∀ a, Odd a → 3 ≤ a → a ≤ 4 * M + 1 →
        mulAnalyticCoeff F φ.toPowerSeries 3 a = if a = 3 then 1 else 0) ∧
      (∀ a b, a ≤ b → Odd b → b < a + (4 * M - 2) →
        mulAnalyticCoeff F φ.toPowerSeries a b = F a b) ∧
      X ^ (2 * M) ∣ φ.toPowerSeries - X := by
  obtain ⟨r₁, hr₁⟩ : ∃ r : ℕ+, (r : ℕ) = 4 * M - 2 := ⟨⟨4 * M - 2, by omega⟩, rfl⟩
  obtain ⟨r₂, hr₂⟩ : ∃ r : ℕ+, (r : ℕ) = 2 * M - 1 := ⟨⟨2 * M - 1, by omega⟩, rfl⟩
  obtain ⟨r₃, hr₃⟩ : ∃ r : ℕ+, (r : ℕ) = 4 * M := ⟨⟨4 * M, by omega⟩, rfl⟩
  have hr₁e : Even (r₁ : ℕ) := by rw [Nat.even_iff]; omega
  have hr₂o : Odd (r₂ : ℕ) := by rw [Nat.odd_iff]; omega
  have hr₃e : Even (r₃ : ℕ) := by rw [Nat.even_iff]; omega
  have htwo : (2 : κ) = 0 := CharTwo.two_eq_zero
  -- step 1: the shift `4 * M - 2` removes the entry of the row `1` at `4 * M - 1`
  obtain ⟨G₁, hG₁⟩ : ∃ G, G = mulAnalyticCoeff F
    (elementaryCoord r₁ (F 1 (4 * M - 1))).toPowerSeries := ⟨_, rfl⟩
  have s₁ : ∀ a b, Odd b → a ≤ b → b ≤ 4 * M + 1 → G₁ a b =
      F a b + if a + r₁ ≤ b then F a (b - r₁) * F 1 (4 * M - 1) else 0 :=
    fun a b hb hab hle ↦ by
      rw [hG₁]
      exact mulAnalyticCoeff_elementaryCoord_of_even F hr₁e _ hb hab (by omega) (by omega)
  have A1 : ∀ b, Odd b → b ≤ 4 * M - 1 → G₁ 1 b = if b = 1 then 1 else 0 := fun b hb hle ↦ by
    rw [s₁ 1 b hb hb.pos (by omega)]
    obtain rfl | h : b = 4 * M - 1 ∨ b ≤ 4 * M - 3 := by rw [Nat.odd_iff] at hb; omega
    · rw [ite_eq_left (by omega), show 4 * M - 1 - r₁ = 1 by omega, h1 1 odd_one (by omega),
        ite_eq_left rfl, one_mul, CharTwo.add_self_eq_zero, ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega), add_zero, h1 b hb h]
  have A3 : ∀ b, Odd b → 3 ≤ b → b ≤ 4 * M - 1 → G₁ 3 b = if b = 3 then 1 else 0 :=
    fun b hb h3b hle ↦ by
      rw [s₁ 3 b hb h3b (by omega), ite_eq_right (by omega), add_zero, h3 b hb h3b hle]
  -- step 2: the shift `2 * M - 1` removes the entry of the row `3` at `4 * M + 1`
  obtain ⟨γ₂, hγ₂⟩ : ∃ γ : κ, γ ^ 2 = G₁ 3 (4 * M + 1) := ⟨_, frobeniusEquiv_symm_pow_p κ 2 _⟩
  obtain ⟨G₂, hG₂⟩ : ∃ G, G = mulAnalyticCoeff G₁ (elementaryCoord r₂ γ₂).toPowerSeries :=
    ⟨_, rfl⟩
  have s₂ : ∀ a b, Odd b → 1 ≤ a → a ≤ b → b ≤ 4 * M + 1 → G₂ a b = G₁ a b +
      if a + 2 * r₂ ≤ b then G₁ a (b - 2 * r₂) * ((b - 2 * r₂).choose 2 : κ) * γ₂ ^ 2 else 0 :=
    fun a b hb ha hab hle ↦ by
      rw [hG₂]
      exact mulAnalyticCoeff_elementaryCoord_of_odd G₁ hr₂o γ₂ hb hab (by omega)
        (Or.inr (by omega))
  have B1 : ∀ b, Odd b → b ≤ 4 * M - 1 → G₂ 1 b = if b = 1 then 1 else 0 := fun b hb hle ↦ by
    rw [s₂ 1 b hb le_rfl hb.pos (by omega), Nat.choose_eq_zero_of_lt (by omega : b - 2 * r₂ < 2),
      Nat.cast_zero, mul_zero, zero_mul, ite_self, add_zero, A1 b hb hle]
  have B3 : ∀ b, Odd b → 3 ≤ b → b ≤ 4 * M + 1 → G₂ 3 b = if b = 3 then 1 else 0 :=
    fun b hb h3b hle ↦ by
      rw [s₂ 3 b hb (by omega) h3b hle]
      obtain rfl | h : b = 4 * M + 1 ∨ b ≤ 4 * M - 1 := by rw [Nat.odd_iff] at hb; omega
      · rw [ite_eq_left (by omega), show 4 * M + 1 - 2 * r₂ = 3 by omega,
          A3 3 (by decide) le_rfl (by omega), ite_eq_left rfl, one_mul, hγ₂,
          natCast_eq_one_of_odd_of_two_eq_zero (by decide : Odd (Nat.choose 3 2)) htwo, one_mul,
          CharTwo.add_self_eq_zero, ite_eq_right (by omega)]
      · rw [ite_eq_right (by omega), add_zero, A3 b hb h3b h]
  -- step 3: the shift `4 * M` removes the entry of the row `1` at `4 * M + 1`
  obtain ⟨G₃, hG₃⟩ : ∃ G, G = mulAnalyticCoeff G₂
    (elementaryCoord r₃ (G₂ 1 (4 * M + 1))).toPowerSeries := ⟨_, rfl⟩
  have s₃ : ∀ a b, Odd b → a ≤ b → b ≤ 4 * M + 1 → G₃ a b =
      G₂ a b + if a + r₃ ≤ b then G₂ a (b - r₃) * G₂ 1 (4 * M + 1) else 0 :=
    fun a b hb hab hle ↦ by
      rw [hG₃]
      exact mulAnalyticCoeff_elementaryCoord_of_even G₂ hr₃e _ hb hab (by omega) (by omega)
  have C1 : ∀ b, Odd b → b ≤ 4 * M + 1 → G₃ 1 b = if b = 1 then 1 else 0 := fun b hb hle ↦ by
    rw [s₃ 1 b hb hb.pos hle]
    obtain rfl | h : b = 4 * M + 1 ∨ b ≤ 4 * M - 1 := by rw [Nat.odd_iff] at hb; omega
    · rw [ite_eq_left (by omega), show 4 * M + 1 - r₃ = 1 by omega, B1 1 odd_one (by omega),
        ite_eq_left rfl, one_mul, CharTwo.add_self_eq_zero, ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega), add_zero, B1 b hb h]
  have C3 : ∀ b, Odd b → 3 ≤ b → b ≤ 4 * M + 1 → G₃ 3 b = if b = 3 then 1 else 0 :=
    fun b hb h3b hle ↦ by
      rw [s₃ 3 b hb h3b hle, ite_eq_right (by omega), add_zero, B3 b hb h3b hle]
  -- no step changes an entry at distance less than `4 * M - 2` from the diagonal
  have hpres : ∀ a b, a ≤ b → Odd b → b < a + (4 * M - 2) → G₃ a b = F a b :=
    fun a b hab hb h ↦ by
      have hb0 : (b : κ) ≠ 0 := by
        rw [natCast_eq_one_of_odd_of_two_eq_zero hb htwo]
        exact one_ne_zero
      rw [hG₃, mulAnalyticCoeff_elementaryCoord_of_lt G₂ r₃ _ hab hb0 (by omega), hG₂,
        mulAnalyticCoeff_elementaryCoord_of_odd G₁ hr₂o γ₂ hb hab (by omega) (Or.inl (by omega)),
        ite_eq_right (by omega), add_zero, hG₁,
        mulAnalyticCoeff_elementaryCoord_of_lt F r₁ _ hab hb0 (by omega)]
  have hφ : mulAnalyticCoeff F (elementaryCoord r₁ (F 1 (4 * M - 1)) * elementaryCoord r₂ γ₂ *
      elementaryCoord r₃ (G₂ 1 (4 * M + 1))).toPowerSeries = G₃ := by
    rw [← mulAnalyticCoeff_mul, ← mulAnalyticCoeff_mul, ← hG₁, ← hG₂, ← hG₃]
  have hjet : ∀ (r : ℕ+) (γ : κ), 2 * M ≤ r + 1 →
      elementaryCoord r γ ∈ TauCeti.FormalCoordinate.jetKernel κ (2 * M - 1) := fun r γ h ↦
    TauCeti.FormalCoordinate.mem_jetKernel.mpr
      ((pow_dvd_pow X (by omega)).trans (X_pow_dvd_toPowerSeries_elementaryCoord_sub r γ))
  have hdvd := TauCeti.FormalCoordinate.mem_jetKernel.mp (mul_mem (mul_mem
    (hjet r₁ (F 1 (4 * M - 1)) (by omega)) (hjet r₂ γ₂ (by omega)))
    (hjet r₃ (G₂ 1 (4 * M + 1)) (by omega)))
  rw [Nat.sub_add_cancel (by omega)] at hdvd
  exact ⟨_, by rwa [hφ], by rwa [hφ], by rwa [hφ], hdvd⟩

end CharTwo

end LocalFieldReconstruction
