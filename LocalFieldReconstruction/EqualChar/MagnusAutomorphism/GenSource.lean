module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.MagnusAutomorphism.GenNormal

/-!
# The source of a word of two letters in the normalised elements

Let `p` be a prime and `k` a finite field with `p ^ N0` elements, `hN : Nat.card k = p ^ N0`. For a
positive rational `v`, every element of the extension of scalars of
`explicitIdeal hN v ⊔ filtration 3` is a combination of the Frobenius twists of the normalised
elements `explicitGenNormal hN v γ` with `v ≤ γ`, the paper's $F_\gamma (v)$
([Abrashkin 2010, §5.1][Abrashkin2010]), modulo `truncIdeal hN v` and a level ideal of level `3`.
This file reads these twists at the words of two letters `DLetter.mk b₁ ν₁` and `DLetter.mk b₂ ν₂`
with `b₁ < v` and `b₂ < v`, modulo `p`, and at the letters `DLetter.mk a ν`. The residue of a twist
at such a word is an explicit integer, `pairSourceValue p N0 b₁ b₂ ν₁ ν₂ m γ`, and it vanishes for
all twists but at most one, the *source* of the word, when `v` is small against its distance
`distBelow v` to the integers below it ([Abrashkin 2010, Prop. 5.3][Abrashkin2010]). The residue at
the word of an element `y` of the extension of scalars is then the residue of the coefficient of the
source in `y`, times that integer. Comparing two words with the same source, or a word and the
letter of the linear term of its source, gives the relations between the coefficients of an
automorphism that preserves the explicit ideals ([Abrashkin 2010, §5.3][Abrashkin2010]).

## Main definitions

* `LocalFieldReconstruction.distBelow v`: the distance from `v` to the largest integer below `v`.
* `LocalFieldReconstruction.pairSourceValue p N0 b₁ b₂ ν₁ ν₂ m γ`: the integer whose image in `k` is
  the residue, at the word of the letters `DLetter.mk b₁ ν₁` and `DLetter.mk b₂ ν₂`, of the
  `m.val`-th Frobenius twist of `explicitGenNormal hN v γ`, for `b₁ < v` and `b₂ < v`.
* `LocalFieldReconstruction.pairResidue hN x y g`: the zeroth coordinate, in `k`, of the coefficient
  of `g` at the word of the two letters `x` and `y`.

## Main statements

* `LocalFieldReconstruction.distBelow_natCast`, `LocalFieldReconstruction.distBelow_add_inv`:
  `distBelow v` is `1` at a natural number, and `(p : ℚ)⁻¹` at a natural number plus `(p : ℚ)⁻¹`.
* `LocalFieldReconstruction.pairSourceValue_eq_zero_of_eq`,
  `LocalFieldReconstruction.pairSourceValue_eq_zero_of_ne`: under a bound `v ≤ p ^ t * distBelow v`,
  the integer `pairSourceValue p N0 b₁ b₂ ν₁ ν₂ m γ` vanishes for `v ≤ γ`, unless `(m, γ)` is one
  explicit pair, at which `LocalFieldReconstruction.pairSourceValue_eq_of_eq` and
  `LocalFieldReconstruction.pairSourceValue_eq_of_ne` give its value.
* `LocalFieldReconstruction.pairResidue_eq_zero_of_mem`: `pairResidue hN` vanishes on
  `truncIdeal hN v` and on the level ideals of level `3`, at the words of two letters below `v`.
* `LocalFieldReconstruction.pairResidue_iterate_coeffFrobenius_explicitGenNormal`: the residue of a
  Frobenius twist of `explicitGenNormal hN v γ` is the image of `pairSourceValue`.
* `LocalFieldReconstruction.pairResidue_eq_sum`,
  `LocalFieldReconstruction.pairResidue_eq_of_unique`,
  `LocalFieldReconstruction.pairResidue_eq_zero_of_forall`: the residue of a combination of twists,
  as a sum over the twists, as the term of the only source, and as `0` without a source.
* `LocalFieldReconstruction.dCoeff_mk_iterate_coeffFrobenius_explicitGenNormal`,
  `LocalFieldReconstruction.dCoeff_mk_sub_mem_wittKer`,
  `LocalFieldReconstruction.coeff_zero_eq_of_dCoeff_mk`: the coefficient of a twist at a letter, and
  for `p ^ s * a < 2 * v` the coefficient of a combination of twists at the letter `DLetter.mk a ν`,
  modulo `p ^ (s + 1)`.

## Implementation notes

* The paper states its proposition for the products of two of its generators $\Delta_{an}$, the
  Frobenius twists of `explicitGen hN a` divided by `a`. Here the words are in the generators
  `D hN a n`, in which `explicitGen hN a` has quadratic terms. Hence the first summand of
  `pairSourceValue` also counts the pairs with `¬p ∣ b₁ + b₂`, which the paper's proposition
  excludes: for `a` prime to `p`, `explicitGen hN a` is `a` times the paper's generator of indices
  `a` and `0`, with no quadratic term in the paper's generators.
* Only the words with both letters below `v` are treated, and only the residue modulo `p` of their
  coefficients. In the paper's proposition these are the products with exponent `s = 0`.
* The bound is `v ≤ p ^ t * distBelow v`, as in the statement of the paper. The proof in the paper,
  and the remark after it, use the strict inequality, which is not needed: the letters are strictly
  below `v`. Equality holds at `v = p ^ N0`.
* That remark reads the twists modulo the module $\mathcal{A}_{\mathrm{adm}}^{(v)}$ of the paper,
  which contains the products it lists. It should read modulo the module of the truncated products,
  which `truncIdeal hN v` models and modulo which the twists are read here.
* The paper asserts that the source exists and is unique. Here the residue is shown to vanish away
  from one pair `(m, γ)`, and its value at that pair is computed, without asking `v ≤ γ` there: when
  that pair has `γ < v`, the word has no source.
* The statements on `pairSourceValue` are arithmetic. Those on the pairs with `ν₁ ≠ ν₂` take an
  instance `[NeZero N0]`, which `neZero_N0 hN` provides, and the bound with the exponent
  `(ν₂ - ν₁).val`. This is the bound of the paper when `(ν₁ - ν₂).val ≤ (ν₂ - ν₁).val`; the other
  case of its proposition, where the source comes from the second product of a commutator term, is
  not stated.
* No topology is put on the series over `𝕎 k`. An element `y` of the extension of scalars is
  represented by a finitely supported family `K` of coefficients with `y` congruent to the
  combination of twists with coefficients `K`, modulo `truncIdeal hN v` and the level ideal
  `levelIdeal (levelLetters c₀) (WittVector.wittKer p k M) 3`, as `exists_finsupp_explicitGenNormal`
  provides for all `c₀` and `M`. The statements hold for each such `K`.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

namespace LocalFieldReconstruction

open TauCeti (WordSeries)
open TauCeti.WordSeries

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## The distance to the integers below -/

/-- The distance from `v` to the largest integer strictly below `v`: the least `v - c` for `c` an
integer with `c < v` ([Abrashkin 2010, Prop. 5.3][Abrashkin2010]). -/
def distBelow (v : ℚ) : ℚ :=
  v - (⌈v⌉ - 1)

/-- `distBelow v` is positive. -/
theorem distBelow_pos (v : ℚ) : 0 < distBelow v := by
  have := Int.ceil_lt_add_one v
  rw [distBelow]
  linarith

/-- An integer `c` with `c < v` is at most `v - distBelow v`. -/
theorem le_sub_distBelow {v : ℚ} (c : ℤ) (h : (c : ℚ) < v) : (c : ℚ) ≤ v - distBelow v := by
  have hc : (c : ℚ) ≤ ((⌈v⌉ - 1 : ℤ) : ℚ) := Int.cast_le.2 (Int.le_sub_one_of_lt (Int.lt_ceil.2 h))
  rw [Int.cast_sub, Int.cast_one] at hc
  rw [distBelow]
  linarith

/-- `distBelow n = 1` for a natural number `n`. -/
theorem distBelow_natCast (n : ℕ) : distBelow n = 1 := by
  rw [distBelow, Int.ceil_natCast, Int.cast_natCast, sub_sub_cancel]

/-- `distBelow (c + (p : ℚ)⁻¹) = (p : ℚ)⁻¹` for a natural number `c`. -/
theorem distBelow_add_inv (c : ℕ) : distBelow (c + (p : ℚ)⁻¹) = (p : ℚ)⁻¹ := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
  have h0 : (0 : ℚ) < (p : ℚ)⁻¹ := inv_pos.2 (zero_lt_one.trans hp1)
  have h1 : (p : ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hc : ⌈(c : ℚ) + (p : ℚ)⁻¹⌉ = (c : ℤ) + 1 := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  rw [distBelow, hc]
  push_cast
  ring

/-- If `v ≤ p ^ t * distBelow v`, `n ≤ -t` and `b < v`, then `p ^ n * b < distBelow v`. -/
theorem pow_mul_lt_distBelow {v : ℚ} {t : ℕ} {n : ℤ} {b : PrimeToPNat p}
    (ht : v ≤ (p : ℚ) ^ t * distBelow v) (hn : n ≤ -(t : ℤ)) (hb : ((b : ℕ) : ℚ) < v) :
    (p : ℚ) ^ n * ((b : ℕ) : ℚ) < distBelow v := by
  have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  have hpt : (0 : ℚ) < (p : ℚ) ^ t := pow_pos (zero_lt_one.trans_le hp1) t
  have h1 : (p : ℚ) ^ n ≤ ((p : ℚ) ^ t)⁻¹ := by
    rw [← zpow_natCast, ← zpow_neg]
    exact zpow_le_zpow_right₀ hp1 hn
  calc (p : ℚ) ^ n * ((b : ℕ) : ℚ) ≤ ((p : ℚ) ^ t)⁻¹ * ((b : ℕ) : ℚ) :=
        mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
    _ < ((p : ℚ) ^ t)⁻¹ * v := mul_lt_mul_of_pos_left hb (inv_pos.2 hpt)
    _ ≤ ((p : ℚ) ^ t)⁻¹ * ((p : ℚ) ^ t * distBelow v) :=
        mul_le_mul_of_nonneg_left ht (inv_pos.2 hpt).le
    _ = distBelow v := inv_mul_cancel_left₀ hpt.ne' _

/-- If `c` is a natural number with `c < v` and `x < distBelow v`, then `c + x < v`. -/
theorem add_lt_of_lt_distBelow {v x : ℚ} (c : ℕ) (hc : (c : ℚ) < v) (h : x < distBelow v) :
    (c : ℚ) + x < v := by
  have := le_sub_distBelow (c : ℤ) (by rwa [Int.cast_natCast])
  rw [Int.cast_natCast] at this
  linarith

/-- A negative integer `n` congruent to `-j` modulo `N0`, for a natural number `j ≤ N0`, is `-j` or
is at most `-j - N0`. -/
theorem eq_neg_or_le_of_intCast_eq_neg_natCast {N0 : ℕ} {n : ℤ} {j : ℕ} (hj : j ≤ N0) (hn : n < 0)
    (h : (n : ZMod N0) = -(j : ZMod N0)) : n = -(j : ℤ) ∨ n ≤ -(j : ℤ) - N0 := by
  have h0 : ((n + j : ℤ) : ZMod N0) = 0 := by
    rw [Int.cast_add, Int.cast_natCast, h, neg_add_cancel]
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0
  have hj' : (j : ℤ) ≤ N0 := Int.ofNat_le.2 hj
  rcases lt_trichotomy q 0 with hq0 | rfl | hq0
  · have := mul_le_mul_of_nonneg_left (Int.le_sub_one_of_lt hq0) (Int.natCast_nonneg N0)
    exact Or.inr (by linarith)
  · exact Or.inl (by linarith)
  · have := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hq0) (Int.natCast_nonneg N0)
    exact absurd hq (by linarith)

/-! ## The source values -/

open Classical in
/-- The integer whose image in `k` is the residue modulo `p` of the coefficient, at the word of the
two letters `DLetter.mk b₁ ν₁` and `DLetter.mk b₂ ν₂`, of the `m.val`-th Frobenius twist of
`explicitGenNormal hN v γ`, when `b₁ < v` and `b₂ < v`. It is the sum of three contributions: `-b₁`
if `ν₁ = m`, `ν₂ = m` and `γ = b₁ + b₂`, from a quadratic term; `-b₁` if `ν₁ = m` and
`γ = b₁ + p ^ n * b₂` for a negative integer `n` congruent to `ν₂ - ν₁` modulo `N0`, from the first
product of a commutator term; and `b₂` if `ν₂ = m` and `γ = b₂ + p ^ n * b₁` for a negative integer
`n` congruent to `ν₁ - ν₂`, from the second product of a commutator term. The first contribution
also occurs when `p` does not divide `b₁ + b₂`: then `γ` is prime to `p`, and the quadratic term is
one of `explicitGen hN γ` in the generators `D hN a n`, whose `m.val`-th Frobenius twist is `γ`
times the paper's generator $\Delta_{\gamma m}$ ([Abrashkin 2010, §5.1][Abrashkin2010]). -/
def pairSourceValue (p N0 : ℕ) (b₁ b₂ : PrimeToPNat p) (ν₁ ν₂ m : ZMod N0) (γ : ℚ) : ℤ :=
  (if ν₁ = m ∧ ν₂ = m ∧ γ = ((b₁ : ℕ) : ℚ) + ((b₂ : ℕ) : ℚ) then -((b₁ : ℕ) : ℤ) else 0) +
    (if ν₁ = m ∧ ∃ n : ℤ, n < 0 ∧ (n : ZMod N0) = ν₂ - ν₁ ∧
      γ = ((b₁ : ℕ) : ℚ) + (p : ℚ) ^ n * ((b₂ : ℕ) : ℚ) then -((b₁ : ℕ) : ℤ) else 0) +
    (if ν₂ = m ∧ ∃ n : ℤ, n < 0 ∧ (n : ZMod N0) = ν₁ - ν₂ ∧
      γ = ((b₂ : ℕ) : ℚ) + (p : ℚ) ^ n * ((b₁ : ℕ) : ℚ) then ((b₂ : ℕ) : ℤ) else 0)

section SourceValue

variable {N0 : ℕ} {v γ : ℚ} {b₁ b₂ : PrimeToPNat p} {ν₁ ν₂ m : ZMod N0}

omit hp in
open Classical in
/-- `pairSourceValue` depends on `ν₁`, `ν₂` and `m` only through `ν₁ - m` and `ν₂ - m`. -/
private theorem pairSourceValue_sub (b₁ b₂ : PrimeToPNat p) (ν₁ ν₂ m : ZMod N0) (γ : ℚ) :
    pairSourceValue p N0 b₁ b₂ (ν₁ - m) (ν₂ - m) 0 γ = pairSourceValue p N0 b₁ b₂ ν₁ ν₂ m γ := by
  simp only [pairSourceValue, sub_eq_zero, sub_sub_sub_cancel_right]

/-- If `ν₁ = ν₂`, `b₁ < v`, `b₂ < v` and `v ≤ p ^ N0 * distBelow v`, then
`pairSourceValue p N0 b₁ b₂ ν₁ ν₂ m γ = 0` for every `γ` with `v ≤ γ` and every `m`, unless `m = ν₁`
and `γ = b₁ + b₂`: the word of the letters `DLetter.mk b₁ ν₁` and `DLetter.mk b₂ ν₁` occurs at most
in the `ν₁`-th Frobenius twist of the normalised element of index `b₁ + b₂`. The paper has this
bound in its statement and the strict one in its proof; the bound stated here suffices
([Abrashkin 2010, Prop. 5.3][Abrashkin2010]). -/
theorem pairSourceValue_eq_zero_of_eq (hb₁ : ((b₁ : ℕ) : ℚ) < v) (hb₂ : ((b₂ : ℕ) : ℚ) < v)
    (hγ : v ≤ γ) (hν : ν₁ = ν₂) (hv : v ≤ (p : ℚ) ^ N0 * distBelow v)
    (hne : (m, γ) ≠ (ν₁, ((b₁ : ℕ) : ℚ) + ((b₂ : ℕ) : ℚ))) :
    pairSourceValue p N0 b₁ b₂ ν₁ ν₂ m γ = 0 := by
  subst hν
  have key : ∀ {b c : PrimeToPNat p}, ((b : ℕ) : ℚ) < v → ((c : ℕ) : ℚ) < v →
      ¬∃ n : ℤ, n < 0 ∧ (n : ZMod N0) = ν₁ - ν₁ ∧
        γ = ((c : ℕ) : ℚ) + (p : ℚ) ^ n * ((b : ℕ) : ℚ) := by
    rintro b c hb hc ⟨n, hn, hnν, rfl⟩
    have h0 : (n : ZMod N0) = -((0 : ℕ) : ZMod N0) := by rw [hnν, sub_self, Nat.cast_zero, neg_zero]
    have hn' : n ≤ -(N0 : ℤ) := by
      rcases eq_neg_or_le_of_intCast_eq_neg_natCast (Nat.zero_le N0) hn h0 with h | h <;> omega
    exact hγ.not_gt (add_lt_of_lt_distBelow _ hc (pow_mul_lt_distBelow hv hn' hb))
  rw [pairSourceValue, ite_eq_right, ite_eq_right, ite_eq_right, add_zero, add_zero]
  · exact fun h ↦ key hb₁ hb₂ h.2
  · exact fun h ↦ key hb₂ hb₁ h.2
  · exact fun h ↦ hne (Prod.ext h.1.symm h.2.2)

/-- `pairSourceValue p N0 b₁ b₂ ν ν ν (b₁ + b₂) = -b₁`: the value at the source of the word of the
letters `DLetter.mk b₁ ν` and `DLetter.mk b₂ ν`. -/
theorem pairSourceValue_eq_of_eq (b₁ b₂ : PrimeToPNat p) (ν : ZMod N0) :
    pairSourceValue p N0 b₁ b₂ ν ν ν (((b₁ : ℕ) : ℚ) + ((b₂ : ℕ) : ℚ)) = -((b₁ : ℕ) : ℤ) := by
  have key : ∀ (b c : PrimeToPNat p) (γ : ℚ), γ = ((c : ℕ) : ℚ) + ((b : ℕ) : ℚ) →
      ¬∃ n : ℤ, n < 0 ∧ (n : ZMod N0) = ν - ν ∧
        γ = ((c : ℕ) : ℚ) + (p : ℚ) ^ n * ((b : ℕ) : ℚ) := by
    rintro b c γ rfl ⟨n, hn, -, h⟩
    have h1 : (p : ℚ) ^ n < 1 := zpow_lt_one_of_neg₀ (by exact_mod_cast hp.out.one_lt) hn
    linarith [mul_lt_of_lt_one_left (Nat.cast_pos.2 b.coe_pos : (0 : ℚ) < ((b : ℕ) : ℚ)) h1]
  rw [pairSourceValue, ite_eq_left, ite_eq_right, ite_eq_right, add_zero, add_zero]
  · exact fun h ↦ key b₁ b₂ _ (add_comm _ _) h.2
  · exact fun h ↦ key b₂ b₁ _ rfl h.2
  · exact ⟨rfl, rfl, rfl⟩

/-- For `b₁ < v`, `b₂ < v`, `v ≤ γ` and `v ≤ p ^ (ν₂ - ν₁).val * distBelow v`, neither commutator
contribution to `pairSourceValue p N0 b₁ b₂ ν₁ ν₂ m γ` occurs, unless `m = ν₁` and
`γ = b₁ + b₂ / p ^ (ν₁ - ν₂).val`. -/
private theorem not_exists_of_ne [NeZero N0] (hb₁ : ((b₁ : ℕ) : ℚ) < v) (hb₂ : ((b₂ : ℕ) : ℚ) < v)
    (hγ : v ≤ γ) (hv : v ≤ (p : ℚ) ^ (ν₂ - ν₁).val * distBelow v)
    (hne : (m, γ) ≠ (ν₁, ((b₁ : ℕ) : ℚ) + ((b₂ : ℕ) : ℚ) / (p : ℚ) ^ (ν₁ - ν₂).val)) :
    ¬(ν₁ = m ∧ ∃ n : ℤ, n < 0 ∧ (n : ZMod N0) = ν₂ - ν₁ ∧
        γ = ((b₁ : ℕ) : ℚ) + (p : ℚ) ^ n * ((b₂ : ℕ) : ℚ)) ∧
      ¬(ν₂ = m ∧ ∃ n : ℤ, n < 0 ∧ (n : ZMod N0) = ν₁ - ν₂ ∧
        γ = ((b₂ : ℕ) : ℚ) + (p : ℚ) ^ n * ((b₁ : ℕ) : ℚ)) := by
  have h21 := ZMod.val_le (ν₂ - ν₁)
  constructor
  · rintro ⟨rfl, n, hn, hnν, rfl⟩
    rcases eq_neg_or_le_of_intCast_eq_neg_natCast (ZMod.val_le (ν₁ - ν₂)) hn
      (by rw [hnν, ZMod.natCast_zmod_val, neg_sub]) with h | h
    · refine hne (Prod.ext rfl ?_)
      rw [h, zpow_neg, zpow_natCast, div_eq_mul_inv, mul_comm]
    · exact hγ.not_gt (add_lt_of_lt_distBelow _ hb₁ (pow_mul_lt_distBelow hv (by omega) hb₂))
  · rintro ⟨rfl, n, hn, hnν, rfl⟩
    rcases eq_neg_or_le_of_intCast_eq_neg_natCast h21 hn
      (by rw [hnν, ZMod.natCast_zmod_val, neg_sub]) with h | h <;>
    exact hγ.not_gt (add_lt_of_lt_distBelow _ hb₂ (pow_mul_lt_distBelow hv (by omega) hb₁))

/-- If `N0 ≠ 0`, `ν₁ ≠ ν₂`, `b₁ < v`, `b₂ < v` and `v ≤ p ^ (ν₂ - ν₁).val * distBelow v`, then
`pairSourceValue p N0 b₁ b₂ ν₁ ν₂ m γ = 0` for every `γ` with `v ≤ γ` and every `m`, unless `m = ν₁`
and `γ = b₁ + b₂ / p ^ (ν₁ - ν₂).val`. When `(ν₁ - ν₂).val ≤ (ν₂ - ν₁).val`, this is the uniqueness
of the source of the word of the letters `DLetter.mk b₁ ν₁` and `DLetter.mk b₂ ν₂`, with the bound
of the statement of the paper; the strict bound of its proof is not needed
([Abrashkin 2010, Prop. 5.3][Abrashkin2010]). -/
theorem pairSourceValue_eq_zero_of_ne [NeZero N0] (hb₁ : ((b₁ : ℕ) : ℚ) < v)
    (hb₂ : ((b₂ : ℕ) : ℚ) < v) (hγ : v ≤ γ) (hν : ν₁ ≠ ν₂)
    (hv : v ≤ (p : ℚ) ^ (ν₂ - ν₁).val * distBelow v)
    (hne : (m, γ) ≠ (ν₁, ((b₁ : ℕ) : ℚ) + ((b₂ : ℕ) : ℚ) / (p : ℚ) ^ (ν₁ - ν₂).val)) :
    pairSourceValue p N0 b₁ b₂ ν₁ ν₂ m γ = 0 := by
  have h := not_exists_of_ne hb₁ hb₂ hγ hv hne
  rw [pairSourceValue, ite_eq_right, ite_eq_right h.1, ite_eq_right h.2, add_zero, add_zero]
  exact fun h ↦ hν (h.1.trans h.2.1.symm)

omit hp in
/-- For `N0 ≠ 0` and `ν₁ ≠ ν₂`,
`pairSourceValue p N0 b₁ b₂ ν₁ ν₂ ν₁ (b₁ + b₂ / p ^ (ν₁ - ν₂).val) = -b₁`: the value at the pair
that `pairSourceValue_eq_zero_of_ne` excepts. -/
theorem pairSourceValue_eq_of_ne [NeZero N0] (b₁ b₂ : PrimeToPNat p) (hν : ν₁ ≠ ν₂) :
    pairSourceValue p N0 b₁ b₂ ν₁ ν₂ ν₁
      (((b₁ : ℕ) : ℚ) + ((b₂ : ℕ) : ℚ) / (p : ℚ) ^ (ν₁ - ν₂).val) = -((b₁ : ℕ) : ℤ) := by
  have hval : (ν₁ - ν₂).val ≠ 0 := (ZMod.val_ne_zero _).2 (sub_ne_zero.2 hν)
  rw [pairSourceValue, ite_eq_right, ite_eq_left, ite_eq_right, zero_add, add_zero]
  · exact fun h ↦ hν h.1.symm
  · refine ⟨rfl, -((ν₁ - ν₂).val : ℤ), by omega, ?_, ?_⟩
    · rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val, neg_sub]
    · rw [zpow_neg, zpow_natCast, div_eq_mul_inv, mul_comm]
  · exact fun h ↦ hν h.2.1.symm

end SourceValue

local notation "𝕎" => WittVector p

variable {k : Type*} [Field k] [Finite k] [CharP k p] {N0 : ℕ} (hN : Nat.card k = p ^ N0)

local notation "σ" => coeffFrobenius (p := p) (MagnusLetter p N0) k

/-! ## The residue functional at the words of two letters -/

/-- The residue functional at the word of the two letters `x` and `y`: the zeroth coordinate, in
`k`, of the coefficient `dCoeff hN (FreeMonoid.of x * FreeMonoid.of y) g` of the series `g` in the
generators `D hN a n`. For letters `DLetter.mk b₁ ν₁` and `DLetter.mk b₂ ν₂` with `b₁ < v` and
`b₂ < v` it vanishes on `truncIdeal hN v`, and is the linear form through which the paper compares
the coefficients of a product of two generators ([Abrashkin 2010, §5.3][Abrashkin2010]). -/
def pairResidue (x y : DLetter p N0) (g : WordSeries (MagnusLetter p N0) (𝕎 k)) : k :=
  (dCoeff hN (FreeMonoid.of x * FreeMonoid.of y) g).coeff 0

section PairResidue

variable (x y : DLetter p N0)

/-- `pairResidue hN x y` vanishes at `0`. -/
theorem pairResidue_zero : pairResidue hN x y 0 = 0 := by
  simp only [pairResidue, dCoeff_zero, WittVector.zero_coeff]

/-- `pairResidue hN x y` is additive. -/
theorem pairResidue_add (g h : WordSeries (MagnusLetter p N0) (𝕎 k)) :
    pairResidue hN x y (g + h) = pairResidue hN x y g + pairResidue hN x y h := by
  simp only [pairResidue, dCoeff_add, WittVector.add_coeff_zero]

/-- `pairResidue hN x y` of a difference is the difference of the values. -/
theorem pairResidue_sub (g h : WordSeries (MagnusLetter p N0) (𝕎 k)) :
    pairResidue hN x y (g - h) = pairResidue hN x y g - pairResidue hN x y h := by
  rw [eq_sub_iff_add_eq, ← pairResidue_add, sub_add_cancel]

/-- `pairResidue hN x y` of a finite sum is the sum of the values. -/
theorem pairResidue_finset_sum {α : Type*} (s : Finset α)
    (g : α → WordSeries (MagnusLetter p N0) (𝕎 k)) :
    pairResidue hN x y (∑ i ∈ s, g i) = ∑ i ∈ s, pairResidue hN x y (g i) := by
  simp only [pairResidue, dCoeff_finset_sum]
  exact map_sum WittVector.constantCoeff _ s

/-- `pairResidue hN x y (C c * g)` is the zeroth coordinate of `c` times `pairResidue hN x y g`. -/
theorem pairResidue_C_mul (c : 𝕎 k) (g : WordSeries (MagnusLetter p N0) (𝕎 k)) :
    pairResidue hN x y (C c * g) = c.coeff 0 * pairResidue hN x y g := by
  simp only [pairResidue, dCoeff_C_mul, WittVector.mul_coeff_zero]

/-- `pairResidue hN x y` vanishes at the multiples of `C p`. -/
theorem pairResidue_C_p_mul (c : 𝕎 k) (g : WordSeries (MagnusLetter p N0) (𝕎 k)) :
    pairResidue hN x y (C ((p : 𝕎 k) * c) * g) = 0 := by
  rw [pairResidue_C_mul, WittVector.mul_coeff_zero, WittVector.coeff_p_zero, zero_mul, zero_mul]

end PairResidue

variable {v : ℚ} {c₀ M : ℕ}

/-- The coefficient of an element of the supremum of `truncIdeal hN v` and of the level ideal of
level `3`, at a word `w` of length less than `3` in the letters of `dLevel c₀`, lies in
`WittVector.wittKer p k n` for `n ≤ truncExp v w` and `n ≤ M`. -/
private theorem dCoeff_mem_wittKer_of_mem_sup {n : ℕ} {g : WordSeries (MagnusLetter p N0) (𝕎 k)}
    (hg : g ∈ truncIdeal hN v ⊔ levelIdeal (levelLetters c₀) (WittVector.wittKer p k M) 3)
    {w : FreeMonoid (DLetter p N0)} (hw : w.toList.length < 3)
    (hS : ∀ x ∈ w.toList, x ∈ dLevel c₀) (hn : (n : ℕ∞) ≤ truncExp v w) (hM : n ≤ M) :
    dCoeff hN w g ∈ WittVector.wittKer p k n := by
  obtain ⟨t, ht, l, hl, rfl⟩ := Submodule.mem_sup.1 hg
  rw [dCoeff_add]
  exact add_mem (mem_truncIdeal.1 ht w n hn)
    (WittVector.wittKer_antitone p k hM (dCoeff_mem_wittKer_of_mem_levelIdeal hN hl hw hS))

variable {b₁ b₂ : PrimeToPNat p} {ν₁ ν₂ : ZMod N0}

/-- For `b₁ < v` and `b₂ < v`, the residue functional at the word of the letters `DLetter.mk b₁ ν₁`
and `DLetter.mk b₂ ν₂` vanishes on the supremum of `truncIdeal hN v` and of the level ideal of level
`3` in the letters of level at most `c₀` modulo `WittVector.wittKer p k M`, if `b₁ ≤ c₀`, `b₂ ≤ c₀`
and `1 ≤ M`. -/
theorem pairResidue_eq_zero_of_mem (hb₁ : ((b₁ : ℕ) : ℚ) < v) (hb₂ : ((b₂ : ℕ) : ℚ) < v)
    (hc : (b₁ : ℕ) ≤ c₀ ∧ (b₂ : ℕ) ≤ c₀) (hM : 1 ≤ M)
    {g : WordSeries (MagnusLetter p N0) (𝕎 k)}
    (hg : g ∈ truncIdeal hN v ⊔ levelIdeal (levelLetters c₀) (WittVector.wittKer p k M) 3) :
    pairResidue hN (DLetter.mk b₁ ν₁) (DLetter.mk b₂ ν₂) g = 0 := by
  refine WittVector.mem_wittKer_one_iff.1
    (dCoeff_mem_wittKer_of_mem_sup hN hg (by simp) (fun z hz ↦ ?_) ?_ hM)
  · rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, FreeMonoid.toList_of, List.singleton_append,
      List.mem_cons, List.mem_singleton] at hz
    rcases hz with rfl | rfl
    exacts [mk_mem_dLevel.2 hc.1, mk_mem_dLevel.2 hc.2]
  · rw [truncExp_of_mk_mul_of_mk, Nat.cast_le, Nat.one_le_iff_ne_zero, Ne, powIndex_eq_zero_iff,
      not_le]
    rcases max_choice b₁ b₂ with h | h <;> rw [h] <;> assumption

/-! ## The residues of the normalised elements -/

omit [Finite k] in
/-- The zeroth coordinate of `p ^ n * c`, for a natural number `c`, is `c` if `n = 0` and `0`
otherwise. -/
private theorem coeff_zero_p_pow_mul_natCast (n c : ℕ) :
    ((p : 𝕎 k) ^ n * (c : 𝕎 k)).coeff 0 = if n = 0 then (c : k) else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero, one_mul, ite_eq_left rfl]
    exact map_natCast WittVector.constantCoeff c
  · rw [ite_eq_right hn.ne', WittVector.coeff_p_pow_mul_of_lt _ hn]

/-- The residue functional at a word of two letters vanishes at the multiples of a generator. -/
private theorem pairResidue_C_mul_D (x y : DLetter p N0) (c : 𝕎 k) (a : PrimeToPNat p)
    (n : ZMod N0) : pairResidue hN x y (C c * D hN a n) = 0 := by
  have h : FreeMonoid.of x * FreeMonoid.of y ≠ FreeMonoid.of (DLetter.mk a n) := fun h ↦ by
    simpa using congrArg (fun w ↦ w.toList.length) h
  rw [pairResidue_C_mul, pairResidue, dCoeff_D, ite_eq_right h, WittVector.zero_coeff, mul_zero]

/-- The residue functional at the word of the letters `x`, `y` of `p ^ n * c` times a product of two
generators is `c` if `n = 0` and the two generators are those of `x` and `y`, and `0` otherwise. -/
private theorem pairResidue_C_mul_D_mul_D (x y : DLetter p N0) (n c : ℕ) (a₁ a₂ : PrimeToPNat p)
    (n₁ n₂ : ZMod N0) :
    pairResidue hN x y (C ((p : 𝕎 k) ^ n * (c : 𝕎 k)) * (D hN a₁ n₁ * D hN a₂ n₂)) =
      if n = 0 ∧ x = DLetter.mk a₁ n₁ ∧ y = DLetter.mk a₂ n₂ then (c : k) else 0 := by
  have hD : ∀ (a : PrimeToPNat p) (m : ZMod N0), dCoeff hN 1 (D hN a m) = 0 := fun a m ↦ by
    rw [dCoeff_D, ite_eq_right (FreeMonoid.one_ne_of _)]
  rw [pairResidue_C_mul, pairResidue, dCoeff_of_mul_of_mul_of_dCoeff_one hN (hD _ _) (hD _ _),
    dCoeff_D, dCoeff_D, coeff_zero_p_pow_mul_natCast]
  by_cases hn : n = 0 <;> by_cases hx : x = DLetter.mk a₁ n₁ <;>
    by_cases hy : y = DLetter.mk a₂ n₂ <;> simp [hn, hx, hy, FreeMonoid.of_injective.eq_iff]

/-- A sum of terms `f x` over the `x` in `s` satisfying `P`, when these `x` are at most one, exist
if and only if `Q` holds, and have `f x = c`. -/
private theorem sum_ite_eq_of_unique {α A : Type*} [AddCommMonoid A] {s : Finset α} {P : α → Prop}
    [DecidablePred P] {f : α → A} {Q : Prop} [Decidable Q] {c : A} (hQ : Q → ∃ x ∈ s, P x)
    (hP : ∀ x ∈ s, P x → Q ∧ f x = c ∧ ∀ y ∈ s, P y → y = x) :
    ∑ x ∈ s, (if P x then f x else 0) = if Q then c else 0 := by
  by_cases h : Q
  · obtain ⟨x, hx, hPx⟩ := hQ h
    obtain ⟨-, hf, hu⟩ := hP x hx hPx
    rw [ite_eq_left h, Finset.sum_eq_single_of_mem x hx fun y hy hyx ↦
      ite_eq_right fun hPy ↦ hyx (hu y hy hPy), ite_eq_left hPx, hf]
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun x hx ↦ ite_eq_right fun hPx ↦ h (hP x hx hPx).1

/-- The sum of the residues of the quadratic terms of value `γ` at the word of the letters
`DLetter.mk b₁ ν₁` and `DLetter.mk b₂ ν₂`. -/
private theorem sum_pairResidue_fTerm2 (b₁ b₂ : PrimeToPNat p) (ν₁ ν₂ : ZMod N0) (γ : ℚ) :
    ∑ x ∈ FTerm2.fiber p γ,
        pairResidue hN (DLetter.mk b₁ ν₁) (DLetter.mk b₂ ν₂) (fTerm2 hN x) =
      if ν₁ = 0 ∧ ν₂ = 0 ∧ γ = ((b₁ : ℕ) : ℚ) + ((b₂ : ℕ) : ℚ) then ((b₁ : ℕ) : k) else 0 := by
  simp only [fTerm2, pairResidue_C_mul_D_mul_D]
  refine sum_ite_eq_of_unique (fun ⟨h₁, h₂, hγ⟩ ↦ ⟨⟨b₁, b₂, 0⟩, FTerm2.mem_fiber.2 ?_, rfl, ?_, ?_⟩)
    fun x hx ⟨hn, h₁, h₂⟩ ↦ ?_
  · rw [hγ, FTerm2.value, pow_zero, one_mul]
  · rw [h₁, Nat.cast_zero]
  · rw [h₂, Nat.cast_zero]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj h₁)
    obtain ⟨rfl, hν₂⟩ := Prod.mk.inj (Sum.inl.inj h₂)
    rw [FTerm2.mem_fiber, FTerm2.value, hn, pow_zero, one_mul] at hx
    refine ⟨⟨by rw [hn, Nat.cast_zero], by rw [hν₂, hn, Nat.cast_zero], hx.symm⟩, rfl,
      fun y _ ⟨hn', h₁', h₂'⟩ ↦ ?_⟩
    exact FTerm2.ext (Prod.mk.inj (Sum.inl.inj h₁')).1.symm (Prod.mk.inj (Sum.inl.inj h₂')).1.symm
      (hn'.trans hn.symm)

omit [Finite k] [CharP k p] in
open Classical in
/-- The sum, over the commutator terms `x` of value `γ`, of the residues of the first product of `x`
at the word of the letters `DLetter.mk b₁ ν₁` and `DLetter.mk b₂ ν₂`. -/
private theorem sum_fiber_fTerm3_ite (b₁ b₂ : PrimeToPNat p) (ν₁ ν₂ : ZMod N0) (γ : ℚ) :
    ∑ x ∈ FTerm3.fiber p γ, (if x.n₁ = 0 ∧ DLetter.mk b₁ ν₁ = DLetter.mk x.a₁ (x.n₁ : ZMod N0) ∧
        DLetter.mk b₂ ν₂ = DLetter.mk x.a₂ (x.n₂ : ZMod N0) then ((x.a₁ : ℕ) : k) else 0) =
      if ν₁ = 0 ∧ ∃ n : ℤ, n < 0 ∧ (n : ZMod N0) = ν₂ - ν₁ ∧
        γ = ((b₁ : ℕ) : ℚ) + (p : ℚ) ^ n * ((b₂ : ℕ) : ℚ) then ((b₁ : ℕ) : k) else 0 := by
  refine sum_ite_eq_of_unique ?_ fun x hx ⟨hn, h₁, h₂⟩ ↦ ?_
  · rintro ⟨h₁, n, hn, hnν, hγ⟩
    refine ⟨⟨b₁, b₂, 0, n, by simpa using hn⟩, FTerm3.mem_fiber.2 ?_, rfl, ?_, ?_⟩
    · rw [hγ, FTerm3.value, pow_zero, one_mul]
    · simp only [h₁, Nat.cast_zero]
    · simp only [hnν, h₁, sub_zero]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj h₁)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj h₂)
    have hlt := x.lt
    rw [FTerm3.mem_fiber, FTerm3.value, hn, pow_zero, one_mul] at hx
    refine ⟨⟨by rw [hn, Nat.cast_zero], x.n₂, by omega, by rw [hn, Nat.cast_zero, sub_zero],
      hx.symm⟩, rfl, fun y hy ⟨hn', h₁', h₂'⟩ ↦ ?_⟩
    have ha₁ := (Prod.mk.inj (Sum.inl.inj h₁')).1
    have ha₂ := (Prod.mk.inj (Sum.inl.inj h₂')).1
    rw [FTerm3.mem_fiber, FTerm3.value, hn', pow_zero, one_mul, ← hx, ← ha₁, ← ha₂] at hy
    have h := zpow_mul_injective p (a₁ := (y.n₂, x.a₂)) (a₂ := (x.n₂, x.a₂)) (add_left_cancel hy)
    exact FTerm3.ext ha₁.symm ha₂.symm (hn'.trans hn.symm) (Prod.ext_iff.1 h).1

/-- For `b₁ < v` and `b₂ < v`, the residue of `explicitGenNormal hN v γ` at the word of the letters
`DLetter.mk b₁ ν₁` and `DLetter.mk b₂ ν₂` is the image of `pairSourceValue p N0 b₁ b₂ ν₁ ν₂ 0 γ`. -/
private theorem pairResidue_explicitGenNormal (hb₁ : ((b₁ : ℕ) : ℚ) < v) (hb₂ : ((b₂ : ℕ) : ℚ) < v)
    (ν₁ ν₂ : ZMod N0) (γ : ℚ) :
    pairResidue hN (DLetter.mk b₁ ν₁) (DLetter.mk b₂ ν₂) (explicitGenNormal hN v γ) =
      ((pairSourceValue p N0 b₁ b₂ ν₁ ν₂ 0 γ : ℤ) : k) := by
  have h3 : ∀ x : FTerm3 p, pairResidue hN (DLetter.mk b₁ ν₁) (DLetter.mk b₂ ν₂) (fTerm3 hN x) =
      (if x.n₁ = 0 ∧ DLetter.mk b₁ ν₁ = DLetter.mk x.a₁ (x.n₁ : ZMod N0) ∧
        DLetter.mk b₂ ν₂ = DLetter.mk x.a₂ (x.n₂ : ZMod N0) then ((x.a₁ : ℕ) : k) else 0) -
      (if x.n₁ = 0 ∧ DLetter.mk b₂ ν₂ = DLetter.mk x.a₁ (x.n₁ : ZMod N0) ∧
        DLetter.mk b₁ ν₁ = DLetter.mk x.a₂ (x.n₂ : ZMod N0) then ((x.a₁ : ℕ) : k) else 0) := by
    intro x
    rw [fTerm3, mul_sub, pairResidue_sub, pairResidue_C_mul_D_mul_D, pairResidue_C_mul_D_mul_D]
    exact congrArg _ (if_congr (and_congr_right fun _ ↦ and_comm) rfl rfl)
  have h1 : ∀ x : FTerm1 p,
      pairResidue hN (DLetter.mk b₁ ν₁) (DLetter.mk b₂ ν₂) (fTerm1 hN x) = 0 := fun x ↦ by
    rw [fTerm1, pairResidue_C_mul_D]
  have key : pairResidue hN (DLetter.mk b₁ ν₁) (DLetter.mk b₂ ν₂) (explicitGenNormal hN v γ) =
      0 - ∑ x ∈ FTerm2.fiber p γ,
          pairResidue hN (DLetter.mk b₁ ν₁) (DLetter.mk b₂ ν₂) (fTerm2 hN x) -
        ∑ x ∈ FTerm3.fiber p γ,
          pairResidue hN (DLetter.mk b₁ ν₁) (DLetter.mk b₂ ν₂) (fTerm3 hN x) := by
    rcases lt_or_ge γ 1 with h | h
    · rw [explicitGenNormal, FTerm1.fiber_eq_empty_of_lt_one h,
        FTerm2.fiber_eq_empty_of_lt_one h, FTerm3.fiber_eq_empty_of_lt_one h]
      simp [pairResidue_zero]
    · have hγ : 0 < γ := zero_lt_one.trans_le h
      have h0 := pairResidue_eq_zero_of_mem hN hb₁ hb₂ ⟨le_max_left _ _, le_max_right _ _⟩ le_rfl
        (Ideal.mem_sup_left (explicitGen_sub_explicitGenNormal_mem_truncIdeal hN hγ))
        (ν₁ := ν₁) (ν₂ := ν₂)
      rw [pairResidue_sub, sub_eq_zero] at h0
      rw [← h0, explicitGen_of_ne_zero hN hγ.ne', explicitGenOf, pairResidue_sub, pairResidue_sub,
        pairResidue_finset_sum, pairResidue_finset_sum, pairResidue_finset_sum,
        Finset.sum_eq_zero fun x _ ↦ h1 x]
  rw [key, sum_pairResidue_fTerm2, Finset.sum_congr rfl fun x _ ↦ h3 x, Finset.sum_sub_distrib,
    sum_fiber_fTerm3_ite, sum_fiber_fTerm3_ite, pairSourceValue]
  push_cast
  split_ifs <;> ring

/-- If the residue of `g` at the word of the letters `DLetter.mk b₁ ν₁` and `DLetter.mk b₂ ν₂` is
the image of an integer `z`, then so is the residue of the `j`-th Frobenius twist of `g` at the word
of the letters `DLetter.mk b₁ (ν₁ + j)` and `DLetter.mk b₂ (ν₂ + j)`. -/
private theorem pairResidue_iterate_coeffFrobenius {g : WordSeries (MagnusLetter p N0) (𝕎 k)}
    {z : ℤ} (h : pairResidue hN (DLetter.mk b₁ ν₁) (DLetter.mk b₂ ν₂) g = (z : k)) (j : ℕ) :
    pairResidue hN (DLetter.mk b₁ (ν₁ + j)) (DLetter.mk b₂ (ν₂ + j)) ((⇑σ)^[j] g) = (z : k) := by
  induction j with
  | zero => rwa [Nat.cast_zero, add_zero, add_zero]
  | succ j ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, ← add_assoc, ← add_assoc, pairResidue,
      ← DLetter.shift_mk, ← DLetter.shift_mk, ← FreeMonoid.map_of (⇑DLetter.shift),
      ← FreeMonoid.map_of (⇑DLetter.shift), ← map_mul, dCoeff_coeffFrobenius,
      WittVector.coeff_frobenius_charP, ← pairResidue, ih]
    exact (frobenius_def p _).symm.trans (map_intCast (frobenius k p) z)

/-- For `b₁ < v` and `b₂ < v`, the residue of the `m.val`-th Frobenius twist of the normalised
element `explicitGenNormal hN v γ` at the word of the letters `DLetter.mk b₁ ν₁` and
`DLetter.mk b₂ ν₂` is the image in `k` of `pairSourceValue p N0 b₁ b₂ ν₁ ν₂ m γ`, for every rational
`γ`. The quadratic and the commutator terms with a power of `p` in their coefficient do not
contribute, and the others are truncated in `explicitGenNormal hN v γ` only when one of their
letters is not below `v`. -/
theorem pairResidue_iterate_coeffFrobenius_explicitGenNormal (hb₁ : ((b₁ : ℕ) : ℚ) < v)
    (hb₂ : ((b₂ : ℕ) : ℚ) < v) (m : ZMod N0) (γ : ℚ) :
    pairResidue hN (DLetter.mk b₁ ν₁) (DLetter.mk b₂ ν₂)
        ((⇑σ)^[m.val] (explicitGenNormal hN v γ)) =
      ((pairSourceValue p N0 b₁ b₂ ν₁ ν₂ m γ : ℤ) : k) := by
  have := neZero_N0 hN
  have h := pairResidue_iterate_coeffFrobenius hN
    (pairResidue_explicitGenNormal hN hb₁ hb₂ (ν₁ - m) (ν₂ - m) γ) m.val
  rwa [ZMod.natCast_zmod_val, sub_add_cancel, sub_add_cancel, pairSourceValue_sub] at h

/-! ## The residue of a combination of twists -/

section Combination

variable {y : WordSeries (MagnusLetter p N0) (WittVector p k)}
  (K : ZMod N0 × ℚ →₀ WittVector p k)

/-- Let `y` be congruent to the combination of the Frobenius twists of the normalised elements with
coefficients `K`, modulo `truncIdeal hN v` and the level ideal of level `3` in the letters of level
at most `c₀` modulo `WittVector.wittKer p k M` (`hK`). For `b₁ < v`, `b₂ < v`, `b₁ ≤ c₀`, `b₂ ≤ c₀`
and `1 ≤ M`, the residue of `y` at the word of the letters `DLetter.mk b₁ ν₁` and `DLetter.mk b₂ ν₂`
is the sum, over the twists `q` in the support of `K`, of the residue of `K q` times the image of
`pairSourceValue p N0 b₁ b₂ ν₁ ν₂ q.1 q.2`. -/
theorem pairResidue_eq_sum
    (hK : y - K.sum (fun q c ↦ C c * (⇑σ)^[q.1.val] (explicitGenNormal hN v q.2)) ∈
      truncIdeal hN v ⊔ levelIdeal (levelLetters c₀) (WittVector.wittKer p k M) 3)
    (hb₁ : ((b₁ : ℕ) : ℚ) < v) (hb₂ : ((b₂ : ℕ) : ℚ) < v)
    (hc : (b₁ : ℕ) ≤ c₀ ∧ (b₂ : ℕ) ≤ c₀) (hM : 1 ≤ M) :
    pairResidue hN (DLetter.mk b₁ ν₁) (DLetter.mk b₂ ν₂) y = ∑ q ∈ K.support,
      (K q).coeff 0 * ((pairSourceValue p N0 b₁ b₂ ν₁ ν₂ q.1 q.2 : ℤ) : k) := by
  have h := pairResidue_eq_zero_of_mem hN hb₁ hb₂ hc hM hK (ν₁ := ν₁) (ν₂ := ν₂)
  rw [pairResidue_sub, sub_eq_zero] at h
  rw [h, Finsupp.sum, pairResidue_finset_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [pairResidue_C_mul, pairResidue_iterate_coeffFrobenius_explicitGenNormal hN hb₁ hb₂]

/-- Let `y` be congruent to the combination of the Frobenius twists of the normalised elements
`explicitGenNormal hN v γ` with `v ≤ γ` (`hKv`) with coefficients `K`, modulo `truncIdeal hN v` and
the level ideal of level `3` in the letters of level at most `c₀` modulo `WittVector.wittKer p k M`
(`hK`). Let `b₁ < v`, `b₂ < v`, `b₁ ≤ c₀`, `b₂ ≤ c₀` and `1 ≤ M`. If
`pairSourceValue p N0 b₁ b₂ ν₁ ν₂ m γ = 0` for all `γ` with `v ≤ γ` and all `m` with `(m, γ) ≠ src`
(`hsrc`), then the residue of `y` at the word of the letters `DLetter.mk b₁ ν₁` and
`DLetter.mk b₂ ν₂` is the residue of `K src` times the image of
`pairSourceValue p N0 b₁ b₂ ν₁ ν₂ src.1 src.2`: two words with the same only source have
proportional residues. -/
theorem pairResidue_eq_of_unique (hKv : ∀ q ∈ K.support, v ≤ q.2)
    (hK : y - K.sum (fun q c ↦ C c * (⇑σ)^[q.1.val] (explicitGenNormal hN v q.2)) ∈
      truncIdeal hN v ⊔ levelIdeal (levelLetters c₀) (WittVector.wittKer p k M) 3)
    (hb₁ : ((b₁ : ℕ) : ℚ) < v) (hb₂ : ((b₂ : ℕ) : ℚ) < v)
    (hc : (b₁ : ℕ) ≤ c₀ ∧ (b₂ : ℕ) ≤ c₀) (hM : 1 ≤ M) (src : ZMod N0 × ℚ)
    (hsrc : ∀ (m : ZMod N0) (γ : ℚ), v ≤ γ → (m, γ) ≠ src →
      pairSourceValue p N0 b₁ b₂ ν₁ ν₂ m γ = 0) :
    pairResidue hN (DLetter.mk b₁ ν₁) (DLetter.mk b₂ ν₂) y =
      (K src).coeff 0 * ((pairSourceValue p N0 b₁ b₂ ν₁ ν₂ src.1 src.2 : ℤ) : k) := by
  rw [pairResidue_eq_sum hN K hK hb₁ hb₂ hc hM]
  refine Finset.sum_eq_single src (fun q hq hne ↦ ?_) fun h ↦ ?_
  · rw [hsrc q.1 q.2 (hKv q hq) hne, Int.cast_zero, mul_zero]
  · rw [Finsupp.notMem_support_iff.1 h, WittVector.zero_coeff, zero_mul]

/-- Let `y` be congruent to the combination of the Frobenius twists of the normalised elements
`explicitGenNormal hN v γ` with `v ≤ γ` (`hKv`) with coefficients `K`, modulo `truncIdeal hN v` and
the level ideal of level `3` in the letters of level at most `c₀` modulo `WittVector.wittKer p k M`
(`hK`). Let `b₁ < v`, `b₂ < v`, `b₁ ≤ c₀`, `b₂ ≤ c₀` and `1 ≤ M`. If
`pairSourceValue p N0 b₁ b₂ ν₁ ν₂ m γ = 0` for all `m` and all `γ` with `v ≤ γ` (`hsrc`), then the
residue of `y` at the word of the letters `DLetter.mk b₁ ν₁` and `DLetter.mk b₂ ν₂` vanishes. -/
theorem pairResidue_eq_zero_of_forall (hKv : ∀ q ∈ K.support, v ≤ q.2)
    (hK : y - K.sum (fun q c ↦ C c * (⇑σ)^[q.1.val] (explicitGenNormal hN v q.2)) ∈
      truncIdeal hN v ⊔ levelIdeal (levelLetters c₀) (WittVector.wittKer p k M) 3)
    (hb₁ : ((b₁ : ℕ) : ℚ) < v) (hb₂ : ((b₂ : ℕ) : ℚ) < v)
    (hc : (b₁ : ℕ) ≤ c₀ ∧ (b₂ : ℕ) ≤ c₀) (hM : 1 ≤ M)
    (hsrc : ∀ (m : ZMod N0) (γ : ℚ), v ≤ γ → pairSourceValue p N0 b₁ b₂ ν₁ ν₂ m γ = 0) :
    pairResidue hN (DLetter.mk b₁ ν₁) (DLetter.mk b₂ ν₂) y = 0 := by
  rw [pairResidue_eq_sum hN K hK hb₁ hb₂ hc hM]
  exact Finset.sum_eq_zero fun q hq ↦ by rw [hsrc q.1 q.2 (hKv q hq), Int.cast_zero, mul_zero]

end Combination

/-! ## The coefficients at a letter -/

/-- The coefficient at a letter of a Frobenius twist of an element of `filtration 2` vanishes. -/
private theorem dCoeff_of_iterate_coeffFrobenius_eq_zero
    {g : WordSeries (MagnusLetter p N0) (𝕎 k)} (hg : g ∈ filtration 2) (x : DLetter p N0) (n : ℕ) :
    dCoeff hN (FreeMonoid.of x) ((⇑σ)^[n] g) = 0 := by
  have hn : (⇑σ)^[n] g ∈ filtration 2 := by
    induction n with
    | zero => exact hg
    | succ n ih => rw [Function.iterate_succ_apply']; exact map_mem_filtration _ ih
  have h : (dEquiv hN).symm ((⇑σ)^[n] g) ∈ filtration 2 :=
    (dEquiv_mem_filtration_iff hN).1 (by rwa [RingEquiv.apply_symm_apply])
  rw [dCoeff]
  exact (mem_filtration _ _).1 h _ (by simp)

open Classical in
/-- For `γ = p ^ s * a`, the coefficient of the `n`-th Frobenius twist of `explicitGenNormal hN v γ`
at a letter `x` is `p ^ s * a` if `x = DLetter.mk a (s + n)`, and `0` otherwise. -/
private theorem dCoeff_of_iterate_coeffFrobenius_explicitGenNormal {γ : ℚ} {a : PrimeToPNat p}
    {s : ℕ} (hγ : γ = (p : ℚ) ^ s * ((a : ℕ) : ℚ)) (x : DLetter p N0) (n : ℕ) :
    dCoeff hN (FreeMonoid.of x) ((⇑σ)^[n] (explicitGenNormal hN v γ)) =
      if x = DLetter.mk a ((s : ZMod N0) + (n : ZMod N0)) then (p : 𝕎 k) ^ s * ((a : ℕ) : 𝕎 k)
      else 0 := by
  have h := dCoeff_of_iterate_coeffFrobenius_eq_zero hN
    (iterate_coeffFrobenius_explicitGenNormal_sub_mem_filtration_two hN (v := v) hγ n) x 0
  rw [Function.iterate_zero_apply, dCoeff_sub, sub_eq_zero, dCoeff_C_mul, dCoeff_D] at h
  rw [h, mul_ite, mul_one, mul_zero]
  exact if_congr FreeMonoid.of_injective.eq_iff rfl rfl

/-- For `γ = p ^ s * a` with `a` prime to `p` (`hγ`), the coefficient of the `m.val`-th Frobenius
twist of `explicitGenNormal hN v γ` at the letter `DLetter.mk a ν` is `p ^ s * a` if `m + s = ν` in
`ZMod N0`, and `0` otherwise: only the linear term of `explicitGenNormal hN v γ` has a coefficient
at a letter. -/
theorem dCoeff_mk_iterate_coeffFrobenius_explicitGenNormal {γ : ℚ} {a : PrimeToPNat p} {s : ℕ}
    (hγ : γ = (p : ℚ) ^ s * ((a : ℕ) : ℚ)) (ν m : ZMod N0) :
    dCoeff hN (FreeMonoid.of (DLetter.mk a ν)) ((⇑σ)^[m.val] (explicitGenNormal hN v γ)) =
      if ((m.val + s : ℕ) : ZMod N0) = ν then (p : 𝕎 k) ^ s * ((a : ℕ) : 𝕎 k) else 0 := by
  rw [dCoeff_of_iterate_coeffFrobenius_explicitGenNormal hN hγ]
  refine if_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ rfl rfl
  · rw [(Prod.mk.inj (Sum.inl.inj h)).2, Nat.cast_add, add_comm]
  · rw [← h, Nat.cast_add, add_comm]

/-- If `γ ≠ p ^ s * b` for every natural number `s` (`hγ`), then the coefficient of the `m.val`-th
Frobenius twist of `explicitGenNormal hN v γ` at the letter `DLetter.mk b ν` vanishes. -/
theorem dCoeff_mk_iterate_coeffFrobenius_explicitGenNormal_eq_zero {γ : ℚ} {b : PrimeToPNat p}
    (hγ : ∀ s : ℕ, γ ≠ (p : ℚ) ^ s * ((b : ℕ) : ℚ)) (ν m : ZMod N0) :
    dCoeff hN (FreeMonoid.of (DLetter.mk b ν)) ((⇑σ)^[m.val] (explicitGenNormal hN v γ)) = 0 := by
  rcases (FTerm1.fiber p γ).eq_empty_or_nonempty with h | ⟨⟨a, s⟩, hx⟩
  · refine dCoeff_of_iterate_coeffFrobenius_eq_zero hN ?_ _ _
    rw [explicitGenNormal, h, Finset.sum_empty, zero_sub]
    exact sub_mem (neg_mem (sum_mem fun x _ ↦ fTerm2_mem_filtration_two hN x))
      (sum_mem fun x _ ↦ fTerm3_mem_filtration_two hN x)
  · have hγ' : γ = (p : ℚ) ^ s * ((a : ℕ) : ℚ) := (FTerm1.mem_fiber.1 hx).symm
    rw [dCoeff_of_iterate_coeffFrobenius_explicitGenNormal hN hγ']
    exact ite_eq_right fun h ↦ hγ s (by rw [hγ', (Prod.mk.inj (Sum.inl.inj h)).1])

/-- For `p ^ s * a < 2 * v` and `v ≤ q.2`, the coefficient of the twist of index `q` at the letter
`DLetter.mk a ν` is congruent modulo `WittVector.wittKer p k (s + 1)` to `p ^ s * a` if
`q = (ν - s, p ^ s * a)`, and to `0` otherwise. -/
private theorem dCoeff_mk_iterate_sub_ite_mem_wittKer {a : PrimeToPNat p} {s : ℕ}
    (hs2 : (p : ℚ) ^ s * ((a : ℕ) : ℚ) < 2 * v) (ν : ZMod N0) (q : ZMod N0 × ℚ) (hq : v ≤ q.2) :
    dCoeff hN (FreeMonoid.of (DLetter.mk a ν)) ((⇑σ)^[q.1.val] (explicitGenNormal hN v q.2)) -
        (if q = (ν - (s : ZMod N0), (p : ℚ) ^ s * ((a : ℕ) : ℚ)) then
          (p : 𝕎 k) ^ s * ((a : ℕ) : 𝕎 k) else 0) ∈ WittVector.wittKer p k (s + 1) := by
  have := neZero_N0 hN
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.out.two_le
  have ha0 : (0 : ℚ) < ((a : ℕ) : ℚ) := Nat.cast_pos.2 a.coe_pos
  by_cases h : ∃ s' : ℕ, q.2 = (p : ℚ) ^ s' * ((a : ℕ) : ℚ)
  · obtain ⟨s', hs'⟩ := h
    rw [dCoeff_mk_iterate_coeffFrobenius_explicitGenNormal hN hs']
    have hle : s ≤ s' := by
      by_contra hlt
      have h3 : 2 * ((p : ℚ) ^ s' * ((a : ℕ) : ℚ)) ≤ p * ((p : ℚ) ^ s' * ((a : ℕ) : ℚ)) :=
        mul_le_mul_of_nonneg_right hp2 (by positivity)
      have h4 : (p : ℚ) * ((p : ℚ) ^ s' * ((a : ℕ) : ℚ)) ≤ (p : ℚ) ^ s * ((a : ℕ) : ℚ) := by
        rw [← mul_assoc, ← pow_succ']
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp1.le (by omega)) ha0.le
      rw [hs'] at hq
      linarith
    rcases hle.eq_or_lt with rfl | hlt
    · rw [if_congr (P := ((q.1.val + s : ℕ) : ZMod N0) = ν)
        (Q := q = (ν - (s : ZMod N0), (p : ℚ) ^ s * ((a : ℕ) : ℚ))) ?_ rfl rfl, sub_self]
      · exact zero_mem _
      · rw [Prod.ext_iff, Nat.cast_add, ZMod.natCast_zmod_val]
        exact ⟨fun h ↦ ⟨eq_sub_of_add_eq h, hs'⟩, fun h ↦ eq_sub_iff_add_eq.1 h.1⟩
    · have hne : q ≠ (ν - (s : ZMod N0), (p : ℚ) ^ s * ((a : ℕ) : ℚ)) := fun h ↦
        (mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hp1 hlt) ha0).ne'
          (hs'.symm.trans (Prod.ext_iff.1 h).2)
      rw [ite_eq_right hne, sub_zero]
      split_ifs
      · exact Ideal.mul_mem_right _ _ (WittVector.wittKer_antitone p k (Nat.succ_le_of_lt hlt)
          (WittVector.p_pow_mem_wittKer s'))
      · exact zero_mem _
  · rw [dCoeff_mk_iterate_coeffFrobenius_explicitGenNormal_eq_zero hN fun s' hs' ↦ h ⟨s', hs'⟩,
      ite_eq_right fun hq' ↦ h ⟨s, (Prod.ext_iff.1 hq').2⟩, sub_zero]
    exact zero_mem _

section LetterCombination

variable {y : WordSeries (MagnusLetter p N0) (WittVector p k)}
  (K : ZMod N0 × ℚ →₀ WittVector p k)

/-- Let `y` be congruent to the combination of the Frobenius twists of the normalised elements
`explicitGenNormal hN v γ` with `v ≤ γ` (`hKv`) with coefficients `K`, modulo `truncIdeal hN v` and
the level ideal of level `3` in the letters of level at most `c₀` modulo `WittVector.wittKer p k M`
(`hK`). For `a` prime to `p` with `p ^ s * a < 2 * v`, `a ≤ c₀` and `s + 1 ≤ M`, the coefficient of
`y` at the letter `DLetter.mk a ν` is congruent to `p ^ s * a` times the coefficient
`K (ν - s, p ^ s * a)` modulo `WittVector.wittKer p k (s + 1)`: the twists of the elements
`explicitGenNormal hN v (p ^ s' * a)` with `s < s'` contribute multiples of `p ^ (s + 1)`, and
`p ^ s' * a < v` for `s' < s`. -/
theorem dCoeff_mk_sub_mem_wittKer (hKv : ∀ q ∈ K.support, v ≤ q.2)
    (hK : y - K.sum (fun q c ↦ C c * (⇑σ)^[q.1.val] (explicitGenNormal hN v q.2)) ∈
      truncIdeal hN v ⊔ levelIdeal (levelLetters c₀) (WittVector.wittKer p k M) 3)
    {a : PrimeToPNat p} {s : ℕ} (hs2 : (p : ℚ) ^ s * ((a : ℕ) : ℚ) < 2 * v) (ha : (a : ℕ) ≤ c₀)
    (hM : s + 1 ≤ M) (ν : ZMod N0) :
    dCoeff hN (FreeMonoid.of (DLetter.mk a ν)) y - (p : 𝕎 k) ^ s * ((a : ℕ) : 𝕎 k) *
      K (ν - (s : ZMod N0), (p : ℚ) ^ s * ((a : ℕ) : ℚ)) ∈ WittVector.wittKer p k (s + 1) := by
  have h1 := dCoeff_mem_wittKer_of_mem_sup hN hK (w := FreeMonoid.of (DLetter.mk a ν))
    (n := s + 1) (by simp) (fun z hz ↦ ?_) ?_ hM
  · have h2 := sum_mem (t := K.support) fun q hq ↦ Ideal.mul_mem_left
      (WittVector.wittKer p k (s + 1)) (K q)
      (dCoeff_mk_iterate_sub_ite_mem_wittKer hN hs2 ν q (hKv q hq))
    rw [dCoeff_sub, Finsupp.sum, dCoeff_finset_sum] at h1
    convert add_mem h1 h2 using 1
    simp only [dCoeff_C_mul, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq']
    split_ifs with h0
    · ring
    · rw [Finsupp.notMem_support_iff.1 h0]
      ring
  · rw [FreeMonoid.toList_of, List.mem_singleton] at hz
    rw [hz]
    exact mk_mem_dLevel.2 ha
  · rw [truncExp_of_mk, Nat.cast_le]
    exact Nat.lt_of_not_ge fun h ↦ hs2.not_ge (powIndex_le_iff.1 h)

/-- Under the hypotheses of `dCoeff_mk_sub_mem_wittKer` (`hKv`, `hK`, `p ^ s * a < 2 * v`, `a ≤ c₀`
and `s + 1 ≤ M`), if the coefficient of `y` at the letter `DLetter.mk a ν` is congruent to
`p ^ s * z` modulo `WittVector.wittKer p k (s + 1)` (`hz`), then the residue of `z` is `a` times the
residue of the coefficient `K (ν - s, p ^ s * a)`. -/
theorem coeff_zero_eq_of_dCoeff_mk (hKv : ∀ q ∈ K.support, v ≤ q.2)
    (hK : y - K.sum (fun q c ↦ C c * (⇑σ)^[q.1.val] (explicitGenNormal hN v q.2)) ∈
      truncIdeal hN v ⊔ levelIdeal (levelLetters c₀) (WittVector.wittKer p k M) 3)
    {a : PrimeToPNat p} {s : ℕ} (hs2 : (p : ℚ) ^ s * ((a : ℕ) : ℚ) < 2 * v) (ha : (a : ℕ) ≤ c₀)
    (hM : s + 1 ≤ M) (ν : ZMod N0) (z : 𝕎 k)
    (hz : dCoeff hN (FreeMonoid.of (DLetter.mk a ν)) y - (p : 𝕎 k) ^ s * z ∈
      WittVector.wittKer p k (s + 1)) :
    z.coeff 0 =
      ((a : ℕ) : k) * (K (ν - (s : ZMod N0), (p : ℚ) ^ s * ((a : ℕ) : ℚ))).coeff 0 := by
  have h := sub_mem (dCoeff_mk_sub_mem_wittKer hN K hKv hK hs2 ha hM ν) hz
  rw [sub_sub_sub_cancel_left, mul_assoc, ← mul_sub, add_comm s 1,
    WittVector.p_pow_mul_mem_wittKer_add_iff, WittVector.mem_wittKer_one_iff,
    ← WittVector.constantCoeff_apply, map_sub, map_mul, map_natCast, sub_eq_zero] at h
  exact h

end LetterCombination

end LocalFieldReconstruction
