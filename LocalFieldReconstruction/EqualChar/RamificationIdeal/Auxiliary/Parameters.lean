module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.RamificationIdeal.ExplicitGenerators
public import LocalFieldReconstruction.EqualChar.RamificationIdeal.Auxiliary.Series

/-!
# Admissible parameters of Abrashkin's auxiliary field

For a level `(C, M)` and a break `v0 > 0`, Abrashkin chooses the parameters `P.Nstar` and `P.mstar`
of the auxiliary field K₁ (`LocalFieldReconstruction.AuxData`) so that `N0` divides `P.Nstar`, the
corner point `P.rstar` lies below `v0`, and `P.mstar` exceeds three bounds a), b), c) built from two
separation constants δ₁ and δ₂ ([Abrashkin 2010, §4.3.4][Abrashkin2010]). This file packs these
conditions into `IsAuxAdmissible P N0 C M v0 δ`, proves that admissible parameters exist, and
derives the inequalities that the computation of the ramification of K₁ draws on: the positivity of
the exponents of the series E_s(a, ·) attached to the terms below `v0`, the case analysis of Lemma
4.8, and the bound `C * p ^ M / P.q < δ` of Lemma 4.9.

For a value `v0` of a term of Abrashkin's elements, the integer `P.breakIndex v0`, equal to
`P.q * v0 - P.mstar`, is the upper ramification break b of the final Artin–Schreier equation. When
`P.q * v0` is an integer divisible by `p`, which it is for every term that survives the cut of
`explicitGenCut`, b is prime to `p`, greater than `v0`, and equal to `P.psiStar v0`.

## Main definitions

* `LocalFieldReconstruction.IsAuxAdmissible`: the admissibility conditions on `P : AuxData p`.
* `LocalFieldReconstruction.AuxData.breakIndex`: the break `P.q * v0 - P.mstar`, as an integer.

## Main statements

* `LocalFieldReconstruction.exists_isAuxAdmissible`: admissible parameters exist.
* `LocalFieldReconstruction.IsAuxAdmissible.lt_exponent`,
  `LocalFieldReconstruction.IsAuxAdmissible.lt_exponent_two`,
  `LocalFieldReconstruction.IsAuxAdmissible.pos_exponent_of_le`: the exponents attached to the terms
  below `v0` are large.
* `LocalFieldReconstruction.IsAuxAdmissible.lt_of_exponent_nonpos`,
  `LocalFieldReconstruction.IsAuxAdmissible.two_mul_lt_of_exponent_nonpos`: a nonpositive exponent
  forces the term above `v0`, and above `2 * (v0 - δ)`.
* `LocalFieldReconstruction.IsAuxAdmissible.C_mul_lt_delta`: `C * p ^ M / P.q < δ`.
* `LocalFieldReconstruction.IsAuxAdmissible.rstar_lt`: the corner point lies below `v0`.
* `LocalFieldReconstruction.AuxData.q_mul_value1_eq`,
  `LocalFieldReconstruction.AuxData.q_mul_value2_eq`,
  `LocalFieldReconstruction.AuxData.q_mul_value3_eq`: `P.q` times the value of a term is an integer
  divisible by `p`.
* `LocalFieldReconstruction.AuxData.breakIndex_spec`,
  `LocalFieldReconstruction.AuxData.not_dvd_breakIndex`,
  `LocalFieldReconstruction.IsAuxAdmissible.lt_breakIndex`,
  `LocalFieldReconstruction.AuxData.breakIndex_eq_psiStar`: the break b.

## Implementation notes

* The paper's conditions a), b) and c) bound `P.mstar` from below by (v0 − δ₁)q + Cp^M, (v0 − δ₂)q
  and v0q/2, with q the degree `P.q`. They are packed into one, `IsAuxAdmissible.lt_mstar`, with a
  single `δ` that separates both kinds of values below `v0` and is at most `v0 / 2`; the existence
  proof takes the minimum of δ₁, δ₂ and `v0 / 2`.
* The existence proof needs an open interval of length at least `3`, not `2` as in the paper: an
  open interval of length `2` with integral endpoints holds a single integer, which may be divisible
  by `p`.
* The field `IsAuxAdmissible.lt_Nstar` is not in the paper, which takes `P.Nstar` large; the
  truncation of the Frobenius orbit of the auxiliary solution needs `M < P.Nstar`.
* The integrality of q times a value is stated once per kind of term, in
  `AuxData.q_mul_value1_eq`, `AuxData.q_mul_value2_eq` and `AuxData.q_mul_value3_eq`, since the
  three kinds of terms are separate types. They hold for every term, and only the commutator terms
  need a hypothesis: the cut `M - P.Nstar < x.n₂` of `explicitGenCut`.
* All inequalities are between real numbers, with `P.q` and `P.mstar` cast from `ℕ`.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

namespace LocalFieldReconstruction

variable {p : ℕ}

/-! ## The admissibility conditions -/

/-- The parameters `P` of the auxiliary field are admissible for the level `(C, M)`, the break `v0`
and the separation constant `δ`: `N0` divides `P.Nstar`, `M < P.Nstar`, `0 < δ`, `δ ≤ v0 / 2`, every
value `(p : ℝ) ^ s * a` and `(p : ℝ) ^ s₁ * a₁ + (p : ℝ) ^ s₂ * a₂` below `v0`, with the `a`'s
between `1` and `C`, is at most `v0 - δ`, `(v0 - δ) * P.q + C * p ^ M < P.mstar` and
`P.mstar < v0 * (P.q - 1)`. The paper's conditions a), b), c), with δ the minimum of δ₁, δ₂ and
`v0 / 2`, are packed into the single field `lt_mstar` ([Abrashkin 2010, §4.3.4][Abrashkin2010]). -/
structure IsAuxAdmissible (P : AuxData p) (N0 C M : ℕ) (v0 δ : ℝ) : Prop where
  /-- `N0` divides `P.Nstar`. -/
  dvd_Nstar : N0 ∣ P.Nstar
  /-- The separation constant is positive. -/
  delta_pos : 0 < δ
  /-- The separation constant is at most `v0 / 2`. -/
  delta_le : δ ≤ v0 / 2
  /-- The values `(p : ℝ) ^ s * a` below `v0` are at most `v0 - δ`. -/
  sep_one : ∀ a : ℕ, 1 ≤ a → a ≤ C → ∀ s : ℤ,
    (p : ℝ) ^ s * a < v0 → (p : ℝ) ^ s * a ≤ v0 - δ
  /-- The values `(p : ℝ) ^ s₁ * a₁ + (p : ℝ) ^ s₂ * a₂` below `v0` are at most `v0 - δ`. -/
  sep_two : ∀ a₁ a₂ : ℕ, 1 ≤ a₁ → a₁ ≤ C → 1 ≤ a₂ → a₂ ≤ C → ∀ s₁ s₂ : ℤ,
    (p : ℝ) ^ s₁ * a₁ + (p : ℝ) ^ s₂ * a₂ < v0 → (p : ℝ) ^ s₁ * a₁ + (p : ℝ) ^ s₂ * a₂ ≤ v0 - δ
  /-- The conditions a), b) and c) of the paper. -/
  lt_mstar : (v0 - δ) * P.q + C * (p : ℝ) ^ M < P.mstar
  /-- The corner point lies below `v0`. -/
  mstar_lt : (P.mstar : ℝ) < v0 * (P.q - 1)
  /-- `P.Nstar` exceeds `M`. -/
  lt_Nstar : M < P.Nstar

variable (p) in
/-- For `0 < v0` and `0 < N0`, there are admissible parameters: `P.Nstar` is a large multiple of
`N0`, and `P.mstar` is one of two consecutive integers in the open interval from
`(v0 - δ) * P.q + C * p ^ M` to `v0 * P.q - v0`, the one prime to `p`
([Abrashkin 2010, §4.3.4][Abrashkin2010]). -/
theorem exists_isAuxAdmissible [hp : Fact p.Prime] (C M : ℕ) {v0 : ℝ} (hv0 : 0 < v0) {N0 : ℕ}
    (hN0 : 0 < N0) : ∃ (P : AuxData p) (δ : ℝ), IsAuxAdmissible P N0 C M v0 δ := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_pos_forall_pow_mul_lt p C hv0
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_pos_forall_pow_mul_add_lt p C hv0
  set δ := min (min δ₁ δ₂) (v0 / 2)
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (half_pos hv0)
  have hδ₁' : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₂' : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδv : δ ≤ v0 / 2 := min_le_right _ _
  -- step 1: `N* := N0 * j` with `M < j` and `C * p ^ M + v0 + 3 ≤ δ * p ^ N*`
  set j := max (M + 1) ⌈(C * (p : ℝ) ^ M + v0 + 3) / δ⌉₊
  have hj : j ≤ N0 * j := Nat.le_mul_of_pos_left j hN0
  have hMj : M + 1 ≤ j := le_max_left _ _
  set q : ℝ := (p : ℝ) ^ (N0 * j)
  have hq : C * (p : ℝ) ^ M + v0 + 3 ≤ q * δ := by
    rw [← div_le_iff₀ hδ]
    calc _ ≤ (⌈(C * (p : ℝ) ^ M + v0 + 3) / δ⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ ((N0 * j : ℕ) : ℝ) := by exact_mod_cast (le_max_right _ _).trans hj
      _ ≤ q := by
        simp only [q]
        exact_mod_cast (Nat.lt_pow_self (n := N0 * j) hp.out.one_lt).le
  have hq0 : 0 ≤ q := by positivity
  -- step 2: the interval has length at least `3`, so it holds two consecutive integers
  set A := (v0 - δ) * q + C * (p : ℝ) ^ M
  have hA : 0 ≤ A := by
    have : 0 ≤ (v0 - δ) * q := mul_nonneg (by linarith) hq0
    positivity
  set k := ⌊A⌋₊ + 1
  have hk₁ : A < k := by simpa [k] using Nat.lt_floor_add_one A
  have hk₂ : (k : ℝ) ≤ A + 1 := by
    have := Nat.floor_le hA
    simp only [k, Nat.cast_add, Nat.cast_one]
    linarith
  -- step 3: one of `k` and `k + 1` is prime to `p`
  obtain ⟨m, hm₁, hm₂, hmp⟩ : ∃ m : ℕ, k ≤ m ∧ m ≤ k + 1 ∧ ¬ p ∣ m := by
    by_cases hk : p ∣ k
    · exact ⟨k + 1, by omega, le_rfl, fun h ↦ hp.out.not_dvd_one ((Nat.dvd_add_right hk).mp h)⟩
    · exact ⟨k, le_rfl, by omega, hk⟩
  obtain ⟨P, hPN, hPm⟩ : ∃ P : AuxData p, P.Nstar = N0 * j ∧ P.mstar = m :=
    ⟨⟨N0 * j, m, by omega, by omega, hmp⟩, rfl, rfl⟩
  have hPq : (P.q : ℝ) = q := by simp [AuxData.q, hPN, q]
  have hm₁' : (k : ℝ) ≤ m := by exact_mod_cast hm₁
  have hm₂' : (m : ℝ) ≤ k + 1 := by exact_mod_cast hm₂
  refine ⟨P, δ, ⟨hPN ▸ dvd_mul_right N0 j, hδ, hδv, fun a ha haC s hs ↦ ?_,
    fun a₁ a₂ ha₁ ha₁C ha₂ ha₂C s₁ s₂ hs ↦ ?_, ?_, ?_, by omega⟩⟩
  · linarith [h₁ a ha haC s hs]
  · linarith [h₂ a₁ a₂ ha₁ ha₁C ha₂ ha₂C s₁ s₂ hs]
  · rw [hPq, hPm]
    linarith
  · rw [hPq, hPm]
    linarith

/-! ## Consequences of the admissibility conditions -/

namespace IsAuxAdmissible

variable {P : AuxData p} {N0 C M : ℕ} {v0 δ : ℝ} (h : IsAuxAdmissible P N0 C M v0 δ)
include h

/-- The break `v0` is positive. -/
theorem v0_pos : 0 < v0 := by
  linarith [h.delta_pos, h.delta_le]

/-- The degree `P.q` is greater than `1`, since `0 ≤ P.mstar` and `P.mstar < v0 * (P.q - 1)`. -/
theorem one_lt_q : (1 : ℝ) < P.q := by
  have := pos_of_mul_pos_right ((Nat.cast_nonneg _).trans_lt h.mstar_lt) h.v0_pos.le
  linarith

/-- For a term `(p : ℝ) ^ s * a` below `v0`, with `a` between `1` and `C`, the exponent
`-a * (p : ℝ) ^ s * P.q + P.mstar` exceeds `C * p ^ M`: by condition a) of the paper, the series
attached to the term are divisible by the `C * p ^ M`-th power of the uniformizer of the auxiliary
field ([Abrashkin 2010, §4.5][Abrashkin2010]). -/
theorem lt_exponent {a : ℕ} {s : ℤ} (ha : 1 ≤ a) (haC : a ≤ C) (hs : (p : ℝ) ^ s * a < v0) :
    (C : ℝ) * (p : ℝ) ^ M < -a * (p : ℝ) ^ s * P.q + P.mstar := by
  have := mul_le_mul_of_nonneg_right (h.sep_one a ha haC s hs) (Nat.cast_nonneg P.q)
  linarith [h.lt_mstar]

/-- For two terms `(p : ℝ) ^ s * a₁` and `(p : ℝ) ^ s * a₂` below `v0`, with the `a`'s between `1`
and `C`, the exponent `-(a₁ + a₂) * (p : ℝ) ^ s * P.q + 2 * P.mstar` exceeds `2 * C * p ^ M`
([Abrashkin 2010, Lem. 4.6][Abrashkin2010]). -/
theorem lt_exponent_two {a₁ a₂ : ℕ} {s : ℤ} (ha₁ : 1 ≤ a₁) (ha₁C : a₁ ≤ C) (ha₂ : 1 ≤ a₂)
    (ha₂C : a₂ ≤ C) (h₁ : (p : ℝ) ^ s * a₁ < v0) (h₂ : (p : ℝ) ^ s * a₂ < v0) :
    2 * C * (p : ℝ) ^ M < -(a₁ + a₂) * (p : ℝ) ^ s * P.q + 2 * P.mstar := by
  linarith [h.lt_exponent ha₁ ha₁C h₁, h.lt_exponent ha₂ ha₂C h₂]

/-- If the exponent `-a * (p : ℝ) ^ s * P.q + k * P.mstar` of a term with `2 ≤ k` is not positive,
then `(p : ℝ) ^ s * a` exceeds `2 * (v0 - δ)`: so a value `(p : ℝ) ^ s * a` made of two summands at
most `v0 - δ` gives a positive exponent ([Abrashkin 2010, Lem. 4.8][Abrashkin2010]). -/
theorem two_mul_lt_of_exponent_nonpos {a k : ℕ} {s : ℤ} (hk : 2 ≤ k)
    (h0 : -a * (p : ℝ) ^ s * P.q + k * P.mstar ≤ 0) : 2 * (v0 - δ) < (p : ℝ) ^ s * a := by
  by_contra hc
  have h1 := mul_le_mul_of_nonneg_right (not_lt.1 hc) (Nat.cast_nonneg P.q)
  have h2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hk : (2 : ℝ) ≤ k)
    (Nat.cast_nonneg P.mstar)
  have : (0 : ℝ) ≤ C * (p : ℝ) ^ M := by positivity
  linarith [h.lt_mstar]

/-- If the exponent `-a * (p : ℝ) ^ s * P.q + k * P.mstar` of a term with `2 ≤ k` is not positive,
then `v0 < (p : ℝ) ^ s * a`, by condition c) of the paper
([Abrashkin 2010, Lem. 4.8][Abrashkin2010]). -/
theorem lt_of_exponent_nonpos {a k : ℕ} {s : ℤ} (hk : 2 ≤ k)
    (h0 : -a * (p : ℝ) ^ s * P.q + k * P.mstar ≤ 0) : v0 < (p : ℝ) ^ s * a := by
  linarith [h.two_mul_lt_of_exponent_nonpos hk h0, h.delta_le]

/-- `C * p ^ M / P.q < δ`, since `(v0 - δ) * P.q + C * p ^ M < P.mstar` and `P.mstar < v0 * P.q`
([Abrashkin 2010, Lem. 4.9][Abrashkin2010]). -/
theorem C_mul_lt_delta : (C : ℝ) * (p : ℝ) ^ M / P.q < δ := by
  rw [div_lt_iff₀ (zero_lt_one.trans h.one_lt_q)]
  linarith [h.lt_mstar, h.mstar_lt, h.v0_pos]

/-- For `γ ≤ v0 - δ`, the exponent `-P.q * γ + P.mstar` is positive
([Abrashkin 2010, §4.7][Abrashkin2010]). -/
theorem pos_exponent_of_le {γ : ℝ} (hγ : γ ≤ v0 - δ) : 0 < -P.q * γ + P.mstar := by
  have := mul_le_mul_of_nonneg_left hγ (Nat.cast_nonneg P.q)
  have : (0 : ℝ) ≤ C * (p : ℝ) ^ M := by positivity
  linarith [h.lt_mstar]

/-- The corner point `P.rstar` lies below `v0`, since `P.rstar * (P.q - 1) = P.mstar`. -/
theorem rstar_lt [Fact p.Prime] : (P.rstar : ℝ) < v0 := by
  have hr : (P.rstar : ℝ) * (P.q - 1) = P.mstar := by exact_mod_cast P.rstar_mul
  have hq := h.one_lt_q
  by_contra hc
  have := mul_le_mul_of_nonneg_right (not_lt.1 hc) (by linarith : (0 : ℝ) ≤ P.q - 1)
  linarith [h.mstar_lt]

end IsAuxAdmissible

/-! ## The break -/

namespace AuxData

variable (P : AuxData p)

/-- `P.q` times the value of a linear term is an integer divisible by `p`. -/
theorem q_mul_value1_eq (x : FTerm1 p) :
    ∃ k : ℤ, (P.q : ℝ) * (x.value : ℝ) = k ∧ (p : ℤ) ∣ k := by
  refine ⟨(p : ℤ) ^ (P.Nstar + x.s) * (x.a : ℕ), ?_,
    dvd_mul_of_dvd_left (dvd_pow_self _ (by have := P.one_le_Nstar; omega)) _⟩
  simp [AuxData.q, FTerm1.value, pow_add, mul_assoc]

/-- `P.q` times the value of a quadratic term is an integer divisible by `p`. -/
theorem q_mul_value2_eq (x : FTerm2 p) :
    ∃ k : ℤ, (P.q : ℝ) * (x.value : ℝ) = k ∧ (p : ℤ) ∣ k := by
  refine ⟨(p : ℤ) ^ (P.Nstar + x.n) * ((x.a₁ : ℕ) + (x.a₂ : ℕ)), ?_,
    dvd_mul_of_dvd_left (dvd_pow_self _ (by have := P.one_le_Nstar; omega)) _⟩
  simp [AuxData.q, FTerm2.value, pow_add, mul_assoc]

/-- `P.q` times the value of a commutator term `x` that survives the cut `M - P.Nstar < x.n₂` of
`explicitGenCut` is an integer divisible by `p`: its second summand is
`(p : ℝ) ^ (P.Nstar + x.n₂) * ((x.a₂ : ℕ) : ℝ)`, with `0 < P.Nstar + x.n₂`
([Abrashkin 2010, §4.7][Abrashkin2010]). -/
theorem q_mul_value3_eq [hp : Fact p.Prime] {M : ℕ} (x : FTerm3 p)
    (hx : (M : ℤ) - P.Nstar < x.n₂) : ∃ k : ℤ, (P.q : ℝ) * (x.value : ℝ) = k ∧ (p : ℤ) ∣ k := by
  obtain ⟨e, he⟩ : ∃ e : ℕ, (P.Nstar : ℤ) + x.n₂ = e := ⟨(P.Nstar + x.n₂).toNat, by omega⟩
  have hpe : (p : ℝ) ^ P.Nstar * (p : ℝ) ^ x.n₂ = (p : ℝ) ^ e := by
    rw [← zpow_natCast, ← zpow_add₀ (by exact_mod_cast hp.out.ne_zero), he, zpow_natCast]
  refine ⟨(p : ℤ) ^ (P.Nstar + x.n₁) * (x.a₁ : ℕ) + (p : ℤ) ^ e * (x.a₂ : ℕ), ?_,
    dvd_add (dvd_mul_of_dvd_left (dvd_pow_self _ (by have := P.one_le_Nstar; omega)) _)
      (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)⟩
  simp only [AuxData.q, FTerm3.value, Nat.cast_pow, Rat.cast_add, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_zpow, Rat.cast_natCast, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  rw [mul_add, ← mul_assoc, ← mul_assoc, hpe, pow_add]

/-- The break `P.q * v0 - P.mstar`, as an integer: the floor of `P.q * v0`, minus `P.mstar`. It is
meant for `v0` with `P.q * v0` an integer (`AuxData.breakIndex_spec`). -/
noncomputable def breakIndex (v0 : ℝ) : ℤ :=
  ⌊(P.q : ℝ) * v0⌋ - P.mstar

variable {P}

/-- If `P.q * v0` is the integer `k`, then `P.breakIndex v0 = k - P.mstar`. -/
theorem breakIndex_eq {v0 : ℝ} {k : ℤ} (hk : (P.q : ℝ) * v0 = k) :
    P.breakIndex v0 = k - P.mstar := by
  rw [breakIndex, hk, Int.floor_intCast]

/-- If `P.q * v0` is an integer, then `P.breakIndex v0` is `P.q * v0 - P.mstar`. -/
theorem breakIndex_spec {v0 : ℝ} (hk : ∃ k : ℤ, (P.q : ℝ) * v0 = k) :
    (P.breakIndex v0 : ℝ) = P.q * v0 - P.mstar := by
  obtain ⟨k, hk⟩ := hk
  rw [breakIndex_eq hk, hk]
  push_cast
  ring

/-- If `P.q * v0` is an integer divisible by `p`, then `P.breakIndex v0` is prime to `p`, since
`P.mstar` is ([Abrashkin 2010, §4.7][Abrashkin2010]). -/
theorem not_dvd_breakIndex {v0 : ℝ} (hk : ∃ k : ℤ, (P.q : ℝ) * v0 = k ∧ (p : ℤ) ∣ k) :
    ¬ (p : ℤ) ∣ P.breakIndex v0 := by
  obtain ⟨k, hk, hpk⟩ := hk
  rw [breakIndex_eq hk]
  intro h
  exact P.not_dvd_mstar (Int.natCast_dvd_natCast.mp (by simpa using dvd_sub hpk h))

/-- If `P.q * v0` is an integer, then `P.breakIndex v0` is `P.psiStar v0`. -/
theorem breakIndex_eq_psiStar [Fact p.Prime] {v0 : ℝ} (hk : ∃ k : ℤ, (P.q : ℝ) * v0 = k) :
    (P.breakIndex v0 : ℝ) = P.psiStar v0 := by
  rw [breakIndex_spec hk, P.psiStar_eq]

end AuxData

/-- For admissible parameters, if `P.q * v0` is an integer, then `v0 < P.breakIndex v0`: the
difference is `(P.q - 1) * (v0 - P.rstar)` ([Abrashkin 2010, §4.7][Abrashkin2010]). -/
theorem IsAuxAdmissible.lt_breakIndex [Fact p.Prime] {P : AuxData p} {N0 C M : ℕ} {v0 δ : ℝ}
    (h : IsAuxAdmissible P N0 C M v0 δ) (hk : ∃ k : ℤ, (P.q : ℝ) * v0 = k) :
    v0 < P.breakIndex v0 := by
  rw [AuxData.breakIndex_eq_psiStar hk]
  exact P.lt_psiStar h.rstar_lt

end LocalFieldReconstruction
