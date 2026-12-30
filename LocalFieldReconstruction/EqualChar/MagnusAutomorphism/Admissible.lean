module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.MagnusAutomorphism.Diagonal

/-!
# Vanishing and periodicity of the coefficients of an automorphism preserving the explicit ideals

Let `p` be a prime, `k` a finite field with `p ^ N0` elements, `hN : Nat.card k = p ^ N0`, and `f` a
`ℤ_[p]`-algebra automorphism of Abrashkin's algebra that preserves the explicit ideals,
`hf : PreservesExplicitIdeals hN f`, with `3 ≤ N0`. If `residueMatrix hN f 1 1 ≠ 0`, the array
`residueArray hN f` vanishes below its twisted diagonals:
`residueArray hN f a b (-(m : ZMod N0)) = 0` for `m < N0`, `(b : ℕ) < p ^ (N0 - 2)` and
`(b : ℕ) < a * p ^ m` ([Abrashkin 2010, Prop. 5.6][Abrashkin2010]). If `residueMatrix hN f 1 1 = 1`
and `residueMatrix hN f` vanishes strictly between its diagonal and the `r`-th diagonal above it, in
the columns below `p ^ (N0 - 2)`, then the entries `residueMatrix hN f b (b + r)` of that `r`-th
diagonal are periodic in `b` in these columns, of period `p` for `p ≠ 2` and of period `4` for
`p = 2` ([Abrashkin 2010, Prop. 5.7][Abrashkin2010]).

## Main definitions

* `LocalFieldReconstruction.NearDiagonalVanishes hN f r`: `residueMatrix hN f a b = 0` for all
  natural numbers `a < b` with `b < a + r` and `b < p ^ (N0 - 2)`.

## Main statements

* `LocalFieldReconstruction.residueArray_eq_zero_of_lt_mul_pow`: for `3 ≤ N0` and
  `residueMatrix hN f 1 1 ≠ 0`, `residueArray hN f a b (-(m : ZMod N0)) = 0` when `m < N0`,
  `(b : ℕ) < p ^ (N0 - 2)` and `(b : ℕ) < a * p ^ m`.
* `LocalFieldReconstruction.residueArray_neg_one_eq_zero`: its case `m = 1`,
  `residueArray hN f a c (-1) = 0` for `(c : ℕ) < p ^ (N0 - 2)` and `(c : ℕ) < a * p`
  ([Abrashkin 2010, Lem. 5.8][Abrashkin2010]).
* `LocalFieldReconstruction.residueMatrix_eq_zero_of_dvd_left`,
  `LocalFieldReconstruction.residueMatrix_eq_zero_of_dvd_right`: `residueMatrix hN f a b = 0` when
  `p` divides `a` or `b`.
* `LocalFieldReconstruction.nearDiagonalVanishes_succ_iff`: for `1 ≤ r`,
  `NearDiagonalVanishes hN f (r + 1)` holds if and only if `NearDiagonalVanishes hN f r` does and
  `residueMatrix hN f a (a + r) = 0` for `a + r < p ^ (N0 - 2)`.
* `LocalFieldReconstruction.FTerm3.n₂_eq_neg_one_of_value_eq`: a commutator term `x` with `x.n₁ = 0`
  and value `(c : ℚ) + (b : ℚ) / p`, for natural numbers `c` and `b`, has `x.n₂ = -1` and
  `(x.a₂ : ℕ) + p * x.a₁ = p * c + b`.
* `LocalFieldReconstruction.residueMatrix_add_period_of_ne_two`,
  `LocalFieldReconstruction.residueMatrix_add_period_of_two`: for `3 ≤ N0`,
  `residueMatrix hN f 1 1 = 1`, `NearDiagonalVanishes hN f r` and `1 ≤ r`,
  `residueMatrix hN f (b + p) (b + p + r) = residueMatrix hN f b (b + r)` when `p ≠ 2` and
  `b + r + p < p ^ (N0 - 2)`, and
  `residueMatrix hN f (b + 4) (b + 4 + r) = residueMatrix hN f b (b + r)` when `p = 2` and
  `b + r + 4 < p ^ (N0 - 2)`.
* `LocalFieldReconstruction.residueMatrix_band_eq_of_modEq_of_ne_two`,
  `LocalFieldReconstruction.residueMatrix_band_eq_of_modEq_of_two`: under the same hypotheses,
  `residueMatrix hN f a (a + r)` only depends on the class of `a` modulo `p`, resp. modulo `4`, for
  `a + r < p ^ (N0 - 2)`.

## Implementation notes

* The vanishing below the twisted diagonals is proved for fixed `b` and `m` with `0 < m`, by
  induction downwards on `a`. Let `v` be the rational number `p ^ (N0 - 1)`. The residue of the
  image of `explicitGenNormal hN v v` at the word of the letters of index `p ^ (N0 - 1) - a` and
  `0`, and of index `b` and `-(m : ZMod N0)`, is a non-zero multiple of
  `residueArray hN f a b (-(m : ZMod N0))`. It is also `0`, because no Frobenius twist of a
  normalised element of index at least `v` has a non-zero residue at this word: the uniqueness of
  the source of a word is not used. The paper takes `2 ^ N0` for `v` when `p = 2`; here
  `p ^ (N0 - 1)` serves for every `p`.
* To see that the second product of a commutator term is not a source of that word, the paper bounds
  its index through a chain of strict inequalities that contains
  `p ^ (N0 - 1) / p + p ^ (N0 - 2) < 2 * p ^ (N0 - 2)` and
  `2 * p ^ (N0 - 2) < p ^ (N0 - 1) - p ^ (N0 - 2)`. The first is an equality, and the second is an
  equality for `p = 3`. The paper then compares that index with the index of the first product,
  which needs `(a : ℕ) < p ^ (N0 - 2)`. Here the index of the second product is below
  `2 * p ^ (N0 - 2)`, which is at most `p ^ (N0 - 1)`, so that this product is excluded without the
  comparison, and `(a : ℕ) < p ^ (N0 - 2)` is not asked.
* The paper asks the entries in the row `a` and the column `b` to vanish for `a < b`, `b < a + r`
  and `a + r < p ^ (N0 - 2)`. This does not cover the entries in the column `p ^ (N0 - 2) - 1` that
  its proof of the periodicity uses. `NearDiagonalVanishes hN f r` bounds the column only, by
  `b < p ^ (N0 - 2)`, which is also how the paper introduces `r` in the proof of its Prop. 5.9.
* For `p ≠ 2` the paper states the periodicity as the equality of the entry in the row `b` and the
  column `b + r` and the entry in the row `b - p` and the column `b + r - p`, under the bound
  `b + r + p < p ^ (N0 - 2)`. Its proof shows, under that bound, the equality with the entry in the
  row `b + p` and the column `b + r + p`, which is what is stated here; likewise for `p = 2`, with
  `4` in place of `p`.
* The periodicity compares two words whose second letter has second index `-1`. In the image of a
  commutator term whose second generator has second index `-1`, that generator is the Frobenius
  twist of order `(-1 : ZMod N0).val`, which is `N0 - 1`, of a generator `D hN a 0`, so that the
  entries of `residueMatrix hN f` appear to the power `p ^ (-1 : ZMod N0).val`. The comparison gives
  the equality of these powers of the two entries, and the Frobenius of `k` is injective.
* `NearDiagonalVanishes hN f r` and the periodicity are stated with `residueMatrix hN f`, indexed by
  natural numbers and with value `0` when an index is not prime to `p`. The hypotheses on the first
  diagonal entry are stated with `residueMatrix hN f 1 1`.
* The hypothesis `3 ≤ N0` of the paper is kept in the statements, although the bounds on the indices
  imply it.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

namespace LocalFieldReconstruction

variable {p : ℕ} [Fact p.Prime]

/-! ## Arithmetic of the sources and of the commutator terms -/

/-- Let `0 < m` and `m < N0`, and let `a`, `b₁` and `b` be prime to `p` with `(b : ℕ) < a * p ^ m`
and `p * (b : ℕ) + b₁ < p * (b₁ + a)`. Then `pairSourceValue p N0 b₁ b 0 (-(m : ZMod N0)) m' γ = 0`
for every `m'` and every `γ` with `((b₁ : ℕ) : ℚ) + ((a : ℕ) : ℚ) ≤ γ`: no Frobenius twist of a
normalised element of index at least the sum of `b₁` and `a` has a non-zero residue at the word of
the letters `DLetter.mk b₁ 0` and `DLetter.mk b (-(m : ZMod N0))`. A quadratic term would need
`(m : ZMod N0) = 0`; the first product of a commutator term has index at most `b₁` plus `b` divided
by `p ^ m`, and the second has index at most `b` plus `b₁` divided by `p`. -/
private theorem pairSourceValue_neg_natCast_eq_zero {N0 m : ℕ} {a b₁ b : PrimeToPNat p} {γ : ℚ}
    {m' : ZMod N0} (hm0 : 0 < m) (hm : m < N0) (hlt : (b : ℕ) < a * p ^ m)
    (hb : p * (b : ℕ) + b₁ < p * (b₁ + a)) (hγ : ((b₁ : ℕ) : ℚ) + ((a : ℕ) : ℚ) ≤ γ) :
    pairSourceValue p N0 b₁ b 0 (-(m : ZMod N0)) m' γ = 0 := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℚ) < p := zero_lt_one.trans hp1
  rw [pairSourceValue, ite_eq_right, ite_eq_right, ite_eq_right, add_zero, add_zero]
  · -- The second product of a commutator term.
    rintro ⟨-, n, hn, -, rfl⟩
    have h1 : (p : ℚ) ^ n ≤ (p : ℚ)⁻¹ := by
      rw [← zpow_neg_one]
      exact zpow_le_zpow_right₀ hp1.le (by omega)
    have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (b₁ : ℕ))
    have h3 := mul_le_mul_of_nonneg_left
      (by linarith : ((b₁ : ℕ) : ℚ) + ((a : ℕ) : ℚ) ≤ (b : ℕ) + (p : ℚ)⁻¹ * (b₁ : ℕ)) hp0.le
    rw [mul_add (p : ℚ) ((b : ℕ) : ℚ), mul_inv_cancel_left₀ hp0.ne'] at h3
    exact hb.not_ge (by exact_mod_cast h3)
  · -- The first product of a commutator term.
    rintro ⟨-, n, hn, hnν, rfl⟩
    rw [sub_zero] at hnν
    have hn' : n ≤ -(m : ℤ) := by
      rcases eq_neg_or_le_of_intCast_eq_neg_natCast hm.le hn hnν with h | h <;> omega
    have h1 : (p : ℚ) ^ n ≤ ((p : ℚ) ^ m)⁻¹ := by
      rw [← zpow_natCast, ← zpow_neg]
      exact zpow_le_zpow_right₀ hp1.le hn'
    have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (b : ℕ))
    have h3 := mul_le_mul_of_nonneg_left (by linarith : ((a : ℕ) : ℚ) ≤ ((p : ℚ) ^ m)⁻¹ * (b : ℕ))
      (pow_pos hp0 m).le
    rw [mul_inv_cancel_left₀ (pow_pos hp0 m).ne'] at h3
    exact hlt.not_ge (by rw [mul_comm]; exact_mod_cast h3)
  · -- A quadratic term.
    rintro ⟨h0, hm', -⟩
    have hdvd := (ZMod.natCast_eq_zero_iff m N0).1 (neg_eq_zero.1 (hm'.trans h0.symm))
    exact hm.not_ge (Nat.le_of_dvd hm0 hdvd)

/-- A commutator term `x` with `x.n₁ = 0` (`hn`) whose value is `(c : ℚ) + (b : ℚ) / p` for natural
numbers `c` and `b` (`h`) has `x.n₂ = -1` and `(x.a₂ : ℕ) + p * x.a₁ = p * c + b`. Indeed `x.n₂` is
negative, and if `x.n₂ ≤ -2`, the equality of the values, multiplied by the power of `p` of exponent
`-x.n₂`, shows that `p` divides `x.a₂`. No hypothesis on `b` is needed; the conclusion implies that
`b` is prime to `p`. -/
theorem FTerm3.n₂_eq_neg_one_of_value_eq {x : FTerm3 p} {c b : ℕ} (hn : x.n₁ = 0)
    (h : x.value = (c : ℚ) + (b : ℚ) / p) : x.n₂ = -1 ∧ (x.a₂ : ℕ) + p * x.a₁ = p * c + b := by
  have hpr := (Fact.out : p.Prime)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hpr.ne_zero
  obtain ⟨e, he⟩ : ∃ e : ℕ, x.n₂ = -((e + 1 : ℕ) : ℤ) :=
    ⟨(-x.n₂ - 1).toNat, by have := x.lt; omega⟩
  have key : (x.a₂ : ℕ) + p ^ (e + 1) * x.a₁ = p ^ e * (p * c + b) := by
    have h1 : (p : ℚ) ^ (e + 1) * ((p : ℚ) ^ (e + 1))⁻¹ = 1 :=
      mul_inv_cancel₀ (pow_ne_zero _ hp0)
    have h2 : (p : ℚ) ^ (e + 1) * ((b : ℚ) / p) = (p : ℚ) ^ e * b := by
      rw [pow_succ]
      field_simp
    rw [FTerm3.value, hn, pow_zero, one_mul, he, zpow_neg, zpow_natCast] at h
    have : (((x.a₂ : ℕ) + p ^ (e + 1) * x.a₁ : ℕ) : ℚ) = ((p ^ e * (p * c + b) : ℕ) : ℚ) := by
      push_cast
      linear_combination (p : ℚ) ^ (e + 1) * h - ((x.a₂ : ℕ) : ℚ) * h1 + h2
    exact_mod_cast this
  rcases Nat.eq_zero_or_pos e with rfl | he0
  · exact ⟨by rw [he]; rfl, by simpa using key⟩
  · exact absurd ((Nat.dvd_add_left (Dvd.dvd.mul_right (dvd_pow_self p e.succ_ne_zero) _)).1
      (key ▸ Dvd.dvd.mul_right (dvd_pow_self p he0.ne') _)) x.a₂.not_dvd

variable {k : Type*} [Field k] [Finite k] [CharP k p] {N0 : ℕ} {hN : Nat.card k = p ^ N0}
  {f : magnusAlgebra p N0 ≃ₐ[ℤ_[p]] magnusAlgebra p N0}

/-! ## Vanishing below the twisted diagonals -/

/-- Let `f` preserve the explicit ideals (`hf`), with `3 ≤ N0` (`h3`) and
`residueMatrix hN f 1 1 ≠ 0` (`h1`). For `a` and `b` prime to `p` and a natural number `m` with
`(b : ℕ) < p ^ (N0 - 2)` (`hb`), `m < N0` (`hm`) and `(b : ℕ) < a * p ^ m` (`hlt`),
`residueArray hN f a b (-(m : ZMod N0)) = 0`: the coefficient at the letter
`DLetter.mk b (-(m : ZMod N0))` of the image of the generator `D hN a 0` vanishes modulo `p`. For
`m = 0` this is the triangularity `LocalFieldReconstruction.residueArray_eq_zero_of_lt`. The paper
also asks `(a : ℕ) < p ^ (N0 - 2)`, which is not needed. In its proof, one step of a chain of strict
inequalities is an equality for `p = 3`; the proof here does not use that chain, and bounds the
index of the second product of a commutator term by `2 * p ^ (N0 - 2)`, which is at most
`p ^ (N0 - 1)` ([Abrashkin 2010, Prop. 5.6][Abrashkin2010]). -/
theorem residueArray_eq_zero_of_lt_mul_pow (hf : PreservesExplicitIdeals hN f) (h3 : 3 ≤ N0)
    (h1 : residueMatrix hN f 1 1 ≠ 0) {a b : PrimeToPNat p} (hb : (b : ℕ) < p ^ (N0 - 2)) {m : ℕ}
    (hm : m < N0) (hlt : (b : ℕ) < a * p ^ m) : residueArray hN f a b (-(m : ZMod N0)) = 0 := by
  have hpr := (Fact.out : p.Prime)
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rw [Nat.cast_zero, neg_zero]
    exact residueArray_eq_zero_of_lt hf (by rwa [pow_zero, mul_one] at hlt) 0
  have hV : p ^ (N0 - 1) = p * p ^ (N0 - 2) := by
    rw [← pow_succ']
    congr 1
    omega
  have hP2 : 2 * p ^ (N0 - 2) ≤ p ^ (N0 - 1) := by
    rw [hV]
    exact Nat.mul_le_mul_right _ hpr.two_le
  have h2V : 2 * p ^ (N0 - 1) ≤ p * p ^ (N0 - 1) := Nat.mul_le_mul_right _ hpr.two_le
  have hpb : p * (b : ℕ) < p * p ^ (N0 - 2) := Nat.mul_lt_mul_of_pos_left hb hpr.pos
  obtain ⟨u, hu⟩ : ∃ u : PrimeToPNat p, (u : ℕ) = 1 := ⟨⟨1, Nat.one_pos, hpr.not_dvd_one⟩, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℚ, v = (p : ℚ) ^ (N0 - 1) * ((u : ℕ) : ℚ) := ⟨_, rfl⟩
  have hvn : v = ((p ^ (N0 - 1) : ℕ) : ℚ) := by rw [hv, hu, Nat.cast_one, mul_one, Nat.cast_pow]
  have hbv : ((b : ℕ) : ℚ) < v := by
    rw [hvn]
    exact_mod_cast (by omega : (b : ℕ) < p ^ (N0 - 1))
  have hv0 : 0 < v := (Nat.cast_nonneg _).trans_lt hbv
  obtain ⟨K, hKv, hK⟩ := exists_finsupp_explicitGenNormal hN hv0
    (hf.baseChange_mem_extendIdeal_explicitIdeal_sup (by exact_mod_cast hv0) le_rfl
      (explicitGenNormal_mem_extendIdeal hN hv0 le_rfl)) (p ^ (N0 - 1)) 1
  -- Induction downwards on `a`, the claim being the triangularity for `b < a`.
  have key : ∀ (n : ℕ) (a : PrimeToPNat p), (b : ℕ) + 1 - a = n → (b : ℕ) < a * p ^ m →
      residueArray hN f a b (-(m : ZMod N0)) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a hn hlt
      rcases Nat.lt_or_ge b a with hba | hab
      · exact residueArray_eq_zero_of_lt hf hba _
      have IH : ∀ a' : PrimeToPNat p, (a : ℕ) < a' →
          residueArray hN f a' b (-(m : ZMod N0)) = 0 := by
        intro a' ha'
        rcases Nat.lt_or_ge b a' with h | h
        · exact residueArray_eq_zero_of_lt hf h _
        · exact ih _ (by omega) a' rfl (hlt.trans_le (Nat.mul_le_mul_right _ ha'.le))
      by_contra hne
      -- The index `b₁ = p ^ (N0 - 1) - a`.
      obtain ⟨b₁, hb₁⟩ : ∃ b₁ : PrimeToPNat p, (b₁ : ℕ) + a = p ^ (N0 - 1) := by
        obtain ⟨c, hc⟩ : ∃ c : ℕ, c + a = p ^ (N0 - 1) :=
          ⟨p ^ (N0 - 1) - a, Nat.sub_add_cancel (by omega)⟩
        exact ⟨⟨c, by omega, fun h ↦ a.not_dvd
          ((Nat.dvd_add_right h).1 (hc ▸ dvd_pow_self p (by omega)))⟩, hc⟩
      have ha0 := a.coe_pos
      have hsum : ((b₁ : ℕ) : ℚ) + ((a : ℕ) : ℚ) = v := by rw [hvn, ← hb₁, Nat.cast_add]
      have hb₁v : ((b₁ : ℕ) : ℚ) < v := by
        rw [hvn]
        exact_mod_cast (by omega : (b₁ : ℕ) < p ^ (N0 - 1))
      -- The word of the letters of `b₁` and of `b` has no source.
      have h0 : pairResidue hN (DLetter.mk b₁ 0) (DLetter.mk b (-(m : ZMod N0)))
          (baseChange hN f.toAlgHom (explicitGenNormal hN v v)) = 0 :=
        pairResidue_eq_zero_of_forall hN K hKv hK hb₁v hbv ⟨by omega, by omega⟩ le_rfl
          fun m' γ hγ ↦ pairSourceValue_neg_natCast_eq_zero hm0 hm hlt (by rw [hb₁]; omega)
            (hsum.trans_le hγ)
      -- Its residue is the term of `b₁` and `a`.
      have hS : ∑ x ∈ FTerm2.fiber p v with x.n = 0, ((x.a₁ : ℕ) : k) *
          residueArray hN f x.a₁ b₁ 0 * residueArray hN f x.a₂ b (-(m : ZMod N0)) =
            ((b₁ : ℕ) : k) * residueArray hN f b₁ b₁ 0 *
              residueArray hN f a b (-(m : ZMod N0)) := by
        refine Finset.sum_eq_single_of_mem (⟨b₁, a, 0⟩ : FTerm2 p) (Finset.mem_filter.2
          ⟨FTerm2.mem_fiber.2 (by rw [FTerm2.value, pow_zero, one_mul, hsum]), rfl⟩)
          fun t ht hne' ↦ ?_
        obtain ⟨ht, hn⟩ := Finset.mem_filter.1 ht
        rw [FTerm2.mem_fiber, FTerm2.value, hn, pow_zero, one_mul, ← hsum] at ht
        have ht' : (t.a₁ : ℕ) + t.a₂ = b₁ + a := by exact_mod_cast ht
        rcases Nat.lt_or_ge b₁ t.a₁ with h | h
        · rw [residueArray_eq_zero_of_lt hf h, mul_zero, zero_mul]
        · rcases Nat.lt_or_ge a t.a₂ with h' | h'
          · rw [IH _ h', mul_zero]
          · have e₁ : (t.a₁ : ℕ) = b₁ := by omega
            have e₂ : (t.a₂ : ℕ) = a := by omega
            exact absurd (FTerm2.ext (PrimeToPNat.ext e₁) (PrimeToPNat.ext e₂) hn) hne'
      rw [pairResidue_baseChange_explicitGenNormal_of_dvd hf hb₁v hbv (by omega : 1 ≤ N0 - 1) hv,
        hS, neg_eq_zero] at h0
      have hb₁k : ((b₁ : ℕ) : k) ≠ 0 := fun h ↦ b₁.not_dvd ((CharP.cast_eq_zero_iff k p _).1 h)
      exact mul_ne_zero (mul_ne_zero hb₁k (residueArray_self_ne_zero hf h1 (Or.inl (by omega))))
        hne h0
  exact key _ a rfl hlt

/-- Let `f` preserve the explicit ideals (`hf`), with `3 ≤ N0` (`h3`) and
`residueMatrix hN f 1 1 ≠ 0` (`h1`). For `a` and `c` prime to `p` with `(c : ℕ) < p ^ (N0 - 2)`
(`hc`) and `(c : ℕ) < a * p` (`hca`), `residueArray hN f a c (-1) = 0`. This is the case `m = 1` of
`LocalFieldReconstruction.residueArray_eq_zero_of_lt_mul_pow`, in the form used for the periodicity
([Abrashkin 2010, Lem. 5.8][Abrashkin2010]). -/
theorem residueArray_neg_one_eq_zero (hf : PreservesExplicitIdeals hN f) (h3 : 3 ≤ N0)
    (h1 : residueMatrix hN f 1 1 ≠ 0) {a c : PrimeToPNat p} (hc : (c : ℕ) < p ^ (N0 - 2))
    (hca : (c : ℕ) < a * p) : residueArray hN f a c (-1) = 0 := by
  have h := residueArray_eq_zero_of_lt_mul_pow hf h3 h1 hc (m := 1) (by omega) (by rwa [pow_one])
  rwa [Nat.cast_one] at h

/-! ## Vanishing near the diagonal -/

section NearDiagonal

variable (hN f) in
/-- `residueMatrix hN f a b = 0` if `p` divides `a`. -/
theorem residueMatrix_eq_zero_of_dvd_left {a : ℕ} (h : p ∣ a) (b : ℕ) :
    residueMatrix hN f a b = 0 := by
  rw [residueMatrix, dite_eq_right fun h' ↦ h'.1.2 h]

variable (hN f) in
/-- `residueMatrix hN f a b = 0` if `p` divides `b`. -/
theorem residueMatrix_eq_zero_of_dvd_right (a : ℕ) {b : ℕ} (h : p ∣ b) :
    residueMatrix hN f a b = 0 := by
  rw [residueMatrix, dite_eq_right fun h' ↦ h'.2.2 h]

variable (hN f) in
/-- `residueMatrix hN f a b = 0` for all natural numbers `a < b` with `b < a + r` and
`b < p ^ (N0 - 2)`: the array vanishes strictly between its diagonal and the `r`-th diagonal above
it, in the columns below `p ^ (N0 - 2)`. The paper asks this for `a + r < p ^ (N0 - 2)` only
([Abrashkin 2010, §5.4][Abrashkin2010]), which does not cover the entries in the column
`p ^ (N0 - 2) - 1` that the proof of its Prop. 5.7 uses; the range here is the one that the paper
takes when it defines `r` in the proof of its central proposition
([Abrashkin 2010, Prop. 5.9][Abrashkin2010]). -/
def NearDiagonalVanishes (r : ℕ) : Prop :=
  ∀ a b : ℕ, a < b → b < a + r → b < p ^ (N0 - 2) → residueMatrix hN f a b = 0

variable (hN f) in
/-- `NearDiagonalVanishes hN f 0` holds: it asks nothing. -/
theorem nearDiagonalVanishes_zero : NearDiagonalVanishes hN f 0 :=
  fun _ _ hab hb _ ↦ absurd hb (by omega)

variable (hN f) in
/-- `NearDiagonalVanishes hN f 1` holds: it asks nothing. -/
theorem nearDiagonalVanishes_one : NearDiagonalVanishes hN f 1 :=
  fun _ _ hab hb _ ↦ absurd hb (by omega)

variable {r s : ℕ}

/-- `NearDiagonalVanishes hN f s` implies `NearDiagonalVanishes hN f r` for `r ≤ s`. -/
theorem NearDiagonalVanishes.mono (h : NearDiagonalVanishes hN f s) (hrs : r ≤ s) :
    NearDiagonalVanishes hN f r :=
  fun a b hab hb hbP ↦ h a b hab (by omega) hbP

/-- For `1 ≤ r`, `NearDiagonalVanishes hN f (r + 1)` holds if and only if
`NearDiagonalVanishes hN f r` holds and `residueMatrix hN f a (a + r) = 0` for every `a` with
`a + r < p ^ (N0 - 2)`. -/
theorem nearDiagonalVanishes_succ_iff (hr : 1 ≤ r) :
    NearDiagonalVanishes hN f (r + 1) ↔ NearDiagonalVanishes hN f r ∧
      ∀ a, a + r < p ^ (N0 - 2) → residueMatrix hN f a (a + r) = 0 := by
  refine ⟨fun h ↦ ⟨h.mono (Nat.le_succ r), fun a ha ↦ h a (a + r) (by omega) (by omega) ha⟩,
    fun ⟨h, h'⟩ a b hab hb hbP ↦ ?_⟩
  rcases Nat.lt_or_ge b (a + r) with hlt | hge
  · exact h a b hab hlt hbP
  · obtain rfl : b = a + r := by omega
    exact h' a hbP

end NearDiagonal

/-! ## Periodicity of the first diagonal that does not vanish -/

section Period

variable {r : ℕ}

/-- Let `f` preserve the explicit ideals (`hf`), with `3 ≤ N0`, `residueMatrix hN f 1 1 = 1`,
`NearDiagonalVanishes hN f r` and `1 ≤ r`. Let `a0 + 1 = p ^ (N0 - 2)`, let `b` be a natural number
prime to `p`, and let `A`, `B` and `c` be prime to `p` with `(A : ℕ) + j = a0`,
`(B : ℕ) = b + j * p`, `(c : ℕ) = B + r` and `(c : ℕ) ≤ a0`. The residue at the word of the letters
`DLetter.mk A 0` and `DLetter.mk c (-1)` of the image of the normalised element of index
`(a0 : ℚ) + (b : ℚ) / p`, truncated at `(a0 : ℚ) + (p : ℚ)⁻¹`, is minus `A` times
`residueArray hN f B c 0 ^ p ^ (-1 : ZMod N0).val`. A commutator term `x` of that element with
`x.n₁ = 0` has `x.n₂ = -1`. Its second product does not contribute, by the triangularity or by
`LocalFieldReconstruction.residueArray_neg_one_eq_zero`; its first product contributes only if
`x.a₁` is `A`, by the triangularity and the vanishing near the diagonal, and then `x.a₂` is `B`. -/
private theorem pairResidue_baseChange_explicitGenNormal_add_div (hf : PreservesExplicitIdeals hN f)
    (h3 : 3 ≤ N0) (h1 : residueMatrix hN f 1 1 = 1) (hH : NearDiagonalVanishes hN f r)
    (hr : 1 ≤ r) {a0 b j : ℕ} (ha0 : a0 + 1 = p ^ (N0 - 2)) (hbd : ¬p ∣ b) {A B c : PrimeToPNat p}
    (hA : (A : ℕ) + j = a0) (hB : (B : ℕ) = b + j * p) (hc : (c : ℕ) = B + r)
    (hca : (c : ℕ) ≤ a0) :
    pairResidue hN (DLetter.mk A 0) (DLetter.mk c (-1)) (baseChange hN f.toAlgHom
        (explicitGenNormal hN ((a0 : ℚ) + (p : ℚ)⁻¹) ((a0 : ℚ) + (b : ℚ) / p))) =
      -(((A : ℕ) : k) * residueArray hN f B c 0 ^ p ^ (-1 : ZMod N0).val) := by
  have hpr := (Fact.out : p.Prime)
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hpr.pos
  have hinv : (0 : ℚ) < (p : ℚ)⁻¹ := inv_pos.2 hp0
  have hb0 : 0 < b := Nat.pos_of_ne_zero fun h ↦ hbd (h ▸ dvd_zero p)
  have h2a : 2 * a0 ≤ p * a0 := Nat.mul_le_mul_right _ hpr.two_le
  have h2r : 2 * r ≤ p * r := Nat.mul_le_mul_right _ hpr.two_le
  have hpa : p * a0 = p * A + j * p := by
    rw [← hA]
    ring
  have hP : p ^ (N0 - 2) ≤ p ^ (N0 - 1) := Nat.pow_le_pow_right hpr.pos (by omega)
  have hAv : ((A : ℕ) : ℚ) < (a0 : ℚ) + (p : ℚ)⁻¹ := by
    have : ((A : ℕ) : ℚ) ≤ (a0 : ℚ) := by exact_mod_cast (by omega : (A : ℕ) ≤ a0)
    linarith
  have hcv : ((c : ℕ) : ℚ) < (a0 : ℚ) + (p : ℚ)⁻¹ := by
    have : ((c : ℕ) : ℚ) ≤ (a0 : ℚ) := by exact_mod_cast hca
    linarith
  have hγ : ∀ n : ℕ, (a0 : ℚ) + (b : ℚ) / p ≠ n := by
    intro n h
    have h' : ((p * a0 + b : ℕ) : ℚ) = ((p * n : ℕ) : ℚ) := by
      push_cast
      rw [← h]
      field_simp
    exact hbd ((Nat.dvd_add_right (dvd_mul_right p a0)).1
      ((Nat.cast_injective h') ▸ dvd_mul_right p n))
  rw [pairResidue_baseChange_explicitGenNormal_of_not_nat hf hAv hcv hγ, neg_inj]
  trans ∑ x ∈ FTerm3.fiber p ((a0 : ℚ) + (b : ℚ) / p) with x.n₁ = 0, ((x.a₁ : ℕ) : k) *
    (residueArray hN f x.a₁ A 0 * residueArray hN f x.a₂ c 0 ^ p ^ (-1 : ZMod N0).val)
  · -- The second products of the commutator terms do not contribute.
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    obtain ⟨ht, hn⟩ := Finset.mem_filter.1 ht
    obtain ⟨hn₂, hsum⟩ := FTerm3.n₂_eq_neg_one_of_value_eq hn (FTerm3.mem_fiber.1 ht)
    have hrev : residueArray hN f t.a₂ A (0 - (t.n₂ : ZMod N0)) ^ p ^ (t.n₂ : ZMod N0).val *
        residueArray hN f t.a₁ c (-1) = 0 := by
      rcases Nat.lt_or_ge A t.a₂ with h | h
      · rw [residueArray_eq_zero_of_lt hf h, zero_pow (pow_pos hpr.pos _).ne', zero_mul]
      · rw [residueArray_neg_one_eq_zero hf h3 (by rw [h1]; exact one_ne_zero) (by omega)
          (by rw [mul_comm]; omega), mul_zero]
    rw [hrev, sub_zero, hn₂, Int.cast_neg, Int.cast_one, sub_self]
  · trans ((A : ℕ) : k) *
      (residueArray hN f A A 0 * residueArray hN f B c 0 ^ p ^ (-1 : ZMod N0).val)
    swap
    · rw [residueArray_self_eq_one hf h1 (Or.inl (by omega)), one_mul]
    refine Finset.sum_eq_single_of_mem (⟨A, B, 0, -1, by norm_num⟩ : FTerm3 p)
      (Finset.mem_filter.2 ⟨FTerm3.mem_fiber.2 ?_, rfl⟩) fun t ht hne ↦ ?_
    · rw [FTerm3.value, pow_zero, one_mul, zpow_neg_one, hB, ← hA]
      push_cast
      field_simp
      ring
    · obtain ⟨ht, hn⟩ := Finset.mem_filter.1 ht
      obtain ⟨hn₂, hsum⟩ := FTerm3.n₂_eq_neg_one_of_value_eq hn (FTerm3.mem_fiber.1 ht)
      rcases lt_trichotomy (t.a₁ : ℕ) A with h | h | h
      · by_cases hlt : (A : ℕ) < t.a₁ + r
        · have h0 := hH t.a₁ A h hlt (by omega)
          rw [residueMatrix_coe] at h0
          rw [h0, zero_mul, mul_zero]
        · have h5 : p * t.a₁ + p * r ≤ p * A := by
            rw [← mul_add]
            exact Nat.mul_le_mul_left p (not_lt.1 hlt)
          rw [residueArray_eq_zero_of_lt hf (a := t.a₂) (b := c) (by omega),
            zero_pow (pow_pos hpr.pos _).ne', mul_zero, mul_zero]
      · have h5 : p * (t.a₁ : ℕ) = p * A := by rw [h]
        have e₂ : (t.a₂ : ℕ) = B := by omega
        exact absurd (FTerm3.ext (PrimeToPNat.ext h) (PrimeToPNat.ext e₂) hn hn₂) hne
      · rw [residueArray_eq_zero_of_lt hf h, zero_mul, mul_zero]

/-- Let `f` preserve the explicit ideals (`hf`), with `3 ≤ N0`, `residueMatrix hN f 1 1 = 1`,
`NearDiagonalVanishes hN f r` and `1 ≤ r`. If `p` does not divide `p ^ (N0 - 2) - 1 - j` and
`b + j * p + r < p ^ (N0 - 2)`, then
`residueMatrix hN f (b + j * p) (b + j * p + r) = residueMatrix hN f b (b + r)`. Both sides are `0`
unless `b` and `b + r` are prime to `p`. In that case the word of the letters of index
`p ^ (N0 - 2) - 1 - j` and `0`, and of index `b + j * p + r` and `-1`, has the same source for `j`
and for `0`; its residues in the image of one normalised element give the same power of the two
entries, and the Frobenius of `k` is injective. -/
private theorem residueMatrix_add_mul_period (hf : PreservesExplicitIdeals hN f) (h3 : 3 ≤ N0)
    (h1 : residueMatrix hN f 1 1 = 1) (hH : NearDiagonalVanishes hN f r) (hr : 1 ≤ r) {b j : ℕ}
    (hj : ¬p ∣ p ^ (N0 - 2) - 1 - j) (hb : b + j * p + r < p ^ (N0 - 2)) :
    residueMatrix hN f (b + j * p) (b + j * p + r) = residueMatrix hN f b (b + r) := by
  have hpr := (Fact.out : p.Prime)
  have := neZero_N0 hN
  by_cases hbd : p ∣ b
  · rw [residueMatrix_eq_zero_of_dvd_left hN f hbd,
      residueMatrix_eq_zero_of_dvd_left hN f (dvd_add hbd (dvd_mul_left p j))]
  by_cases hbr : p ∣ b + r
  · rw [residueMatrix_eq_zero_of_dvd_right hN f _ hbr, residueMatrix_eq_zero_of_dvd_right hN f _
      (by rw [add_right_comm]; exact dvd_add hbr (dvd_mul_left p j))]
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hpr.one_lt
  have hp0 : (0 : ℚ) < p := zero_lt_one.trans hp1
  have hinv : (0 : ℚ) < (p : ℚ)⁻¹ := inv_pos.2 hp0
  have hb0 : 0 < b := Nat.pos_of_ne_zero fun h ↦ hbd (h ▸ dvd_zero p)
  obtain ⟨a0, ha0⟩ : ∃ a0 : ℕ, a0 + 1 = p ^ (N0 - 2) :=
    ⟨p ^ (N0 - 2) - 1, Nat.sub_add_cancel (pow_pos hpr.pos _)⟩
  have hv0 : (0 : ℚ) < (a0 : ℚ) + (p : ℚ)⁻¹ := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hinv
  have hvγ : (a0 : ℚ) + (p : ℚ)⁻¹ ≤ (a0 : ℚ) + (b : ℚ) / p := by
    rw [div_eq_mul_inv]
    have : (1 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb0
    nlinarith
  obtain ⟨K, hKv, hK⟩ := exists_finsupp_explicitGenNormal hN hv0
    (hf.baseChange_mem_extendIdeal_explicitIdeal_sup (by exact_mod_cast hv0) le_rfl
      (explicitGenNormal_mem_extendIdeal hN hv0 hvγ)) a0 1
  have hval : (-1 - 0 : ZMod N0).val = N0 - 1 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N0)
    rw [sub_zero, ZMod.val_neg_one, Nat.succ_sub_one]
  have hval' : (0 - -1 : ZMod N0).val = 1 := by
    rw [sub_neg_eq_add, zero_add, ZMod.val_one'' (by omega)]
  have hν : (0 : ZMod N0) ≠ -1 := fun h ↦ by
    rw [h, sub_self, ZMod.val_zero] at hval'
    exact zero_ne_one hval'
  have hdist : (a0 : ℚ) + (p : ℚ)⁻¹ ≤
      (p : ℚ) ^ (-1 - 0 : ZMod N0).val * distBelow ((a0 : ℚ) + (p : ℚ)⁻¹) := by
    have hpow : (p : ℚ) ^ (N0 - 1) * (p : ℚ)⁻¹ = ((a0 + 1 : ℕ) : ℚ) := by
      rw [ha0, Nat.cast_pow, show N0 - 1 = N0 - 2 + 1 by omega, pow_succ,
        mul_inv_cancel_right₀ hp0.ne']
    rw [hval, distBelow_add_inv, hpow, Nat.cast_add, Nat.cast_one]
    linarith [inv_lt_one_of_one_lt₀ hp1]
  -- The residue of the coefficient of the common source is the power of each of the two entries.
  have key : ∀ i : ℕ, ¬p ∣ p ^ (N0 - 2) - 1 - i → b + i * p + r < p ^ (N0 - 2) →
      residueMatrix hN f (b + i * p) (b + i * p + r) ^ p ^ (-1 : ZMod N0).val =
        (K (0, (a0 : ℚ) + ((b + r : ℕ) : ℚ) / p)).coeff 0 := by
    intro i hi hlt
    have h2i : 2 * i ≤ i * p := by
      rw [mul_comm i]
      exact Nat.mul_le_mul_right _ hpr.two_le
    obtain ⟨A, hA⟩ : ∃ A : PrimeToPNat p, (A : ℕ) + i = a0 :=
      ⟨⟨p ^ (N0 - 2) - 1 - i, by omega, hi⟩, by change p ^ (N0 - 2) - 1 - i + i = a0; omega⟩
    obtain ⟨B, hB⟩ : ∃ B : PrimeToPNat p, (B : ℕ) = b + i * p :=
      ⟨⟨b + i * p, by omega, fun h ↦ hbd ((Nat.dvd_add_left (dvd_mul_left p i)).1 h)⟩, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c : PrimeToPNat p, (c : ℕ) = B + r :=
      ⟨⟨B + r, by omega, fun h ↦ hbr ((Nat.dvd_add_left (dvd_mul_left p i)).1
        (by rwa [hB, add_right_comm] at h))⟩, rfl⟩
    have hAv : ((A : ℕ) : ℚ) < (a0 : ℚ) + (p : ℚ)⁻¹ := by
      have : ((A : ℕ) : ℚ) ≤ (a0 : ℚ) := by exact_mod_cast (by omega : (A : ℕ) ≤ a0)
      linarith
    have hcv : ((c : ℕ) : ℚ) < (a0 : ℚ) + (p : ℚ)⁻¹ := by
      have : ((c : ℕ) : ℚ) ≤ (a0 : ℚ) := by exact_mod_cast (by omega : (c : ℕ) ≤ a0)
      linarith
    have hsrc : ((A : ℕ) : ℚ) + ((c : ℕ) : ℚ) / (p : ℚ) ^ (0 - -1 : ZMod N0).val =
        (a0 : ℚ) + ((b + r : ℕ) : ℚ) / p := by
      rw [hval', pow_one, hc, hB, ← hA]
      push_cast
      field_simp
      ring
    have hq := pairResidue_eq_of_unique hN K hKv hK hAv hcv ⟨by omega, by omega⟩ le_rfl
      (ν₁ := 0) (ν₂ := -1) (0, (a0 : ℚ) + ((b + r : ℕ) : ℚ) / p) fun m γ hγ hne ↦
        pairSourceValue_eq_zero_of_ne hAv hcv hγ hν hdist (by rwa [hsrc])
    rw [pairResidue_baseChange_explicitGenNormal_add_div hf h3 h1 hH hr ha0 hbd hA hB hc
      (by omega), ← hsrc, pairSourceValue_eq_of_ne A c hν, Int.cast_neg, Int.cast_natCast,
      hsrc] at hq
    have hAk : ((A : ℕ) : k) ≠ 0 := fun h ↦ A.not_dvd ((CharP.cast_eq_zero_iff k p _).1 h)
    have e : b + i * p + r = c := by rw [hc, hB]
    rw [e, ← hB, residueMatrix_coe]
    exact mul_left_cancel₀ hAk (by linear_combination -hq)
  have e0 := key 0 (fun h ↦ hpr.not_dvd_one ((Nat.dvd_add_right h).1 (by
    rw [Nat.sub_zero, Nat.sub_add_cancel (pow_pos hpr.pos _)]
    exact dvd_pow_self p (by omega)))) (by omega)
  rw [zero_mul, add_zero] at e0
  refine iterateFrobenius_inj k p (-1 : ZMod N0).val ?_
  rw [iterateFrobenius_def, iterateFrobenius_def, key j hj hb, e0]

/-- For `p ≠ 2`, let `f` preserve the explicit ideals (`hf`), with `3 ≤ N0` (`h3`),
`residueMatrix hN f 1 1 = 1` (`h1`), `NearDiagonalVanishes hN f r` (`hH`) and `1 ≤ r` (`hr`). Then
`residueMatrix hN f (b + p) (b + p + r) = residueMatrix hN f b (b + r)` for every natural number `b`
with `b + r + p < p ^ (N0 - 2)` (`hb`): the first diagonal of `residueMatrix hN f` that is not known
to vanish has period `p`. The paper states the equality of the entry in the row `b` and the column
`b + r` and the entry in the row `b - p` and the column `b + r - p` under the same bound, while its
proof shows the one stated here ([Abrashkin 2010, Prop. 5.7][Abrashkin2010]). -/
theorem residueMatrix_add_period_of_ne_two (hp : p ≠ 2) (hf : PreservesExplicitIdeals hN f)
    (h3 : 3 ≤ N0) (h1 : residueMatrix hN f 1 1 = 1) (hH : NearDiagonalVanishes hN f r)
    (hr : 1 ≤ r) {b : ℕ} (hb : b + r + p < p ^ (N0 - 2)) :
    residueMatrix hN f (b + p) (b + p + r) = residueMatrix hN f b (b + r) := by
  have hpr := (Fact.out : p.Prime)
  have hd : p ∣ p ^ (N0 - 2) := dvd_pow_self p (by omega)
  have h := residueMatrix_add_mul_period hf h3 h1 hH hr (b := b) (j := 1) (fun h ↦ hp
    ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).1 ((Nat.dvd_add_right h).1
      (by rwa [show p ^ (N0 - 2) - 1 - 1 + 2 = p ^ (N0 - 2) by omega])))) (by omega)
  rwa [one_mul] at h

/-- For `p = 2`, let `f` preserve the explicit ideals (`hf`), with `3 ≤ N0` (`h3`),
`residueMatrix hN f 1 1 = 1` (`h1`), `NearDiagonalVanishes hN f r` (`hH`) and `1 ≤ r` (`hr`). Then
`residueMatrix hN f (b + 4) (b + 4 + r) = residueMatrix hN f b (b + r)` for every natural number `b`
with `b + r + 4 < p ^ (N0 - 2)` (`hb`): the first diagonal of `residueMatrix hN f` that is not known
to vanish has period `4`. The paper states the equality of the entry in the row `b` and the column
`b + r` and the entry in the row `b - 4` and the column `b + r - 4` under the same bound, while its
proof shows the one stated here ([Abrashkin 2010, Prop. 5.7][Abrashkin2010]). -/
theorem residueMatrix_add_period_of_two (hp : p = 2) (hf : PreservesExplicitIdeals hN f)
    (h3 : 3 ≤ N0) (h1 : residueMatrix hN f 1 1 = 1) (hH : NearDiagonalVanishes hN f r)
    (hr : 1 ≤ r) {b : ℕ} (hb : b + r + 4 < p ^ (N0 - 2)) :
    residueMatrix hN f (b + 4) (b + 4 + r) = residueMatrix hN f b (b + r) := by
  have hd : p ∣ p ^ (N0 - 2) := dvd_pow_self p (by omega)
  have e : 2 * p = 4 := by omega
  have h := residueMatrix_add_mul_period hf h3 h1 hH hr (b := b) (j := 2) (fun h ↦ by
    have h' := (Nat.dvd_add_right h).1
      (by rwa [show p ^ (N0 - 2) - 1 - 2 + 3 = p ^ (N0 - 2) by omega])
    rw [hp] at h'
    omega) (by omega)
  rwa [e] at h

/-- A function `F` on the natural numbers with `F (b + δ) = F b` for `b + r + δ < P` takes the same
value at `a` and `a'` congruent modulo `δ` with `a + r < P` and `a' + r < P`. -/
private theorem eq_of_modEq_of_add_period {α : Type*} {F : ℕ → α} {δ P : ℕ}
    (hper : ∀ b, b + r + δ < P → F (b + δ) = F b) {a a' : ℕ} (hmod : a ≡ a' [MOD δ])
    (ha : a + r < P) (ha' : a' + r < P) : F a = F a' := by
  have key : ∀ n a' : ℕ, a' + δ * n + r < P → F (a' + δ * n) = F a' := by
    intro n a' h
    induction n with
    | zero => rw [mul_zero, add_zero]
    | succ n ih =>
      rw [Nat.mul_succ, ← add_assoc] at h ⊢
      rw [hper _ (by omega)]
      exact ih (by omega)
  rcases le_total a' a with hle | hle
  · obtain ⟨n, hn⟩ := (Nat.modEq_iff_dvd' hle).1 hmod.symm
    obtain rfl : a = a' + δ * n := by omega
    exact key n a' ha
  · obtain ⟨n, hn⟩ := (Nat.modEq_iff_dvd' hle).1 hmod
    obtain rfl : a' = a + δ * n := by omega
    exact (key n a ha').symm

/-- For `p ≠ 2`, let `f` preserve the explicit ideals (`hf`), with `3 ≤ N0` (`h3`),
`residueMatrix hN f 1 1 = 1` (`h1`), `NearDiagonalVanishes hN f r` (`hH`) and `1 ≤ r` (`hr`). Then
`residueMatrix hN f a (a + r) = residueMatrix hN f a' (a' + r)` for natural numbers `a` and `a'`
congruent modulo `p` (`hmod`) with `a + r < p ^ (N0 - 2)` (`ha`) and `a' + r < p ^ (N0 - 2)`
(`ha'`): this is the periodicity `LocalFieldReconstruction.residueMatrix_add_period_of_ne_two`,
iterated. -/
theorem residueMatrix_band_eq_of_modEq_of_ne_two (hp : p ≠ 2) (hf : PreservesExplicitIdeals hN f)
    (h3 : 3 ≤ N0) (h1 : residueMatrix hN f 1 1 = 1) (hH : NearDiagonalVanishes hN f r)
    (hr : 1 ≤ r) {a a' : ℕ} (hmod : a ≡ a' [MOD p]) (ha : a + r < p ^ (N0 - 2))
    (ha' : a' + r < p ^ (N0 - 2)) :
    residueMatrix hN f a (a + r) = residueMatrix hN f a' (a' + r) :=
  eq_of_modEq_of_add_period (F := fun a ↦ residueMatrix hN f a (a + r))
    (fun _ hb ↦ residueMatrix_add_period_of_ne_two hp hf h3 h1 hH hr hb) hmod ha ha'

/-- For `p = 2`, let `f` preserve the explicit ideals (`hf`), with `3 ≤ N0` (`h3`),
`residueMatrix hN f 1 1 = 1` (`h1`), `NearDiagonalVanishes hN f r` (`hH`) and `1 ≤ r` (`hr`). Then
`residueMatrix hN f a (a + r) = residueMatrix hN f a' (a' + r)` for natural numbers `a` and `a'`
congruent modulo `4` (`hmod`) with `a + r < p ^ (N0 - 2)` (`ha`) and `a' + r < p ^ (N0 - 2)`
(`ha'`): this is the periodicity `LocalFieldReconstruction.residueMatrix_add_period_of_two`,
iterated. -/
theorem residueMatrix_band_eq_of_modEq_of_two (hp : p = 2) (hf : PreservesExplicitIdeals hN f)
    (h3 : 3 ≤ N0) (h1 : residueMatrix hN f 1 1 = 1) (hH : NearDiagonalVanishes hN f r)
    (hr : 1 ≤ r) {a a' : ℕ} (hmod : a ≡ a' [MOD 4]) (ha : a + r < p ^ (N0 - 2))
    (ha' : a' + r < p ^ (N0 - 2)) :
    residueMatrix hN f a (a + r) = residueMatrix hN f a' (a' + r) :=
  eq_of_modEq_of_add_period (F := fun a ↦ residueMatrix hN f a (a + r))
    (fun _ hb ↦ residueMatrix_add_period_of_two hp hf h3 h1 hH hr hb) hmod ha ha'

end Period

end LocalFieldReconstruction
