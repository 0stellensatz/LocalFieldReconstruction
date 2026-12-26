module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.MagnusAutomorphism.Admissible

/-!
# The vanishing of the next diagonal of the residue matrix of an automorphism

Let `p` be a prime, `k` a finite field with `p ^ N0` elements, `hN : Nat.card k = p ^ N0`, and `f` a
`ℤ_[p]`-algebra automorphism of Abrashkin's algebra that preserves the explicit ideals,
`hf : PreservesExplicitIdeals hN f`, with `3 ≤ N0` and `residueMatrix hN f 1 1 = 1`. Suppose that
`residueMatrix hN f` vanishes strictly between its diagonal and its `r`-th diagonal above it, in the
columns below `p ^ (N0 - 2)` (`NearDiagonalVanishes hN f r`), with `1 ≤ r` and
`r + 2 ≤ p ^ (N0 - 3)`. This file shows that the entries `residueMatrix hN f a (a + r)` of the
`r`-th diagonal all vanish in these columns, so that `NearDiagonalVanishes hN f (r + 1)` holds, as
soon as they vanish at one or two entries: for `p ≠ 2`, at the row `1` if `r` is not `-1` modulo
`p`, and at the row `2` otherwise; for `p = 2`, at the rows `1` and `3` if `r` is `2` modulo `4`,
and at the row `1` if `r` is `0` modulo `4`. This is the induction step of the proof of the central
proposition of the paper ([Abrashkin 2010, Prop. 5.9][Abrashkin2010]); the vanishing at those
entries is obtained there by composing `f` with an automorphism of the field.

## Main statements

* `LocalFieldReconstruction.residueMatrix_band_eq_mod_add_of_ne_two`: for `p ≠ 2`, the entry
  `residueMatrix hN f a (a + r)` is the one at the row `a % p + p`.
* `LocalFieldReconstruction.residueMatrix_pow_add_band_eq`: the paper's relation (5.5), between the
  entries of the `r`-th diagonal at the rows `(p - 1) * r + p + j` and `(p - 1) * r + p + (j - 1)`,
  for `2 ≤ j` and `j ≤ p - 1`.
* `LocalFieldReconstruction.residueMatrix_band_eq_zero_of_ne_two_of_not_dvd`,
  `LocalFieldReconstruction.residueMatrix_band_eq_zero_of_ne_two_of_dvd`,
  `LocalFieldReconstruction.residueMatrix_band_eq_zero_of_two`: the vanishing of the `r`-th
  diagonal, for `p ≠ 2` and `r` prime to `p`, for `p ≠ 2` and `p ∣ r`, and for `p = 2`.
* `LocalFieldReconstruction.NearDiagonalVanishes.succ_of_ne_two`,
  `LocalFieldReconstruction.NearDiagonalVanishes.succ_of_two`: the induction step,
  `NearDiagonalVanishes hN f (r + 1)`.

## Implementation notes

* For `1 ≤ j` and `j ≤ p - 1`, the paper's term of index `j` is `((j : k) - r) / j` times the entry
  of the `r`-th diagonal at the row `(p - 1) * r + p + j`. Let `c = p * (r + 1) + j`, so that
  `(p - 1) * r + p + j = c - r`. The relation (5.5) compares, in the image of the normalised element
  of index `(c : ℚ) + 1 / p`, the word of the letters of index `c` and `0`, and of index
  `1 + r * p` and `-1`, with the word of the letters of index `c - 1` and `0`, and of index
  `1 + (r + 1) * p` and `-1`, which has the same source. The paper states it for all `j` from `1`
  to `p - 1`; for `j = 1`, `p` divides `c - 1`, and the second word is not defined, so that the
  relation holds for `j` from `2` to `p - 1` only, which is what the paper uses.
* In that comparison the second letter has second index `-1`, so that the entries
  `residueMatrix hN f 1 (1 + r * p)` and `residueMatrix hN f (1 + p) (1 + (r + 1) * p)` appear to
  the power `p ^ (N0 - 1)`, the inverse of the Frobenius of `k`. The paper writes this twist on the
  second entry only; it is on both.
* For `p ≠ 2` and `r` prime to `p`, the progression of these terms has a zero at the index `r % p`.
  If `r` is not `-1` modulo `p`, it has a second zero at the next index `r % p + 1`, and if `r` is
  `-1` modulo `p`, at the index `1`, which the paper writes as `r + 2`, read modulo `p`. In the
  second case the two zeros are at the indices `1` and `p - 1`, so that `p - 2` times the difference
  of the progression vanishes, and `p - 2` is prime to `p` since `p` is odd.
* The paper first excludes the case `r = p ^ (N0 - 3) - 2`, where only one entry of the `r`-th
  diagonal has its column below `p ^ (N0 - 3)`. This is not needed: the bound
  `p * (r + 1) + j < p ^ (N0 - 2)` that the comparison uses holds for `r + 2 ≤ p ^ (N0 - 3)`, and
  the conclusion here covers all the columns below `p ^ (N0 - 2)`.
* For `p ≠ 2` and `p ∣ r`, and for `p = 2` and `r` divisible by `4`, the paper compares the residues
  at a word of two letters of second index `0` in the image of a normalised element of natural index
  `v`, and the coefficient at a letter of second index `1`, resp. `2`, of the same source. Here both
  comparisons are made in one lemma: the coefficient at the letter vanishes by the vanishing near
  the diagonal, and so does the residue at the word, which is then a multiple of one entry of the
  `r`-th diagonal. In the case `p = 2` the paper states that the image of the generator of index
  `r / 2 + 1` cannot contain the generator of index `r / 4 + 1`; the roles are the other way round.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

namespace LocalFieldReconstruction

variable {p : ℕ} [Fact p.Prime]

/-! ## Arithmetic of the indices -/

omit [Fact p.Prime] in
/-- From `1 ≤ r` and `r + 2 ≤ p ^ (N0 - 3)` follows `4 ≤ N0`. -/
private theorem four_le_of_add_two_le_pow {N0 r : ℕ} (hr : 1 ≤ r) (hrN : r + 2 ≤ p ^ (N0 - 3)) :
    4 ≤ N0 := by
  by_contra h
  rw [show N0 - 3 = 0 by omega, pow_zero] at hrN
  omega

omit [Fact p.Prime] in
/-- `p ^ (N0 - 2) = p * p ^ (N0 - 3)` for `3 ≤ N0`. -/
private theorem pow_sub_two_eq_mul {N0 : ℕ} (h3 : 3 ≤ N0) : p ^ (N0 - 2) = p * p ^ (N0 - 3) := by
  rw [← pow_succ']
  congr 1
  omega

omit [Fact p.Prime] in
/-- `p * r + 2 * p ≤ p ^ (N0 - 2)` for `3 ≤ N0` and `r + 2 ≤ p ^ (N0 - 3)`. -/
private theorem mul_add_two_mul_le_pow {N0 r : ℕ} (h3 : 3 ≤ N0) (hrN : r + 2 ≤ p ^ (N0 - 3)) :
    p * r + 2 * p ≤ p ^ (N0 - 2) :=
  calc p * r + 2 * p = p * (r + 2) := by ring
    _ ≤ p * p ^ (N0 - 3) := Nat.mul_le_mul_left p hrN
    _ = p ^ (N0 - 2) := (pow_sub_two_eq_mul h3).symm

/-- `(p - 1) * r + r = p * r`. -/
private theorem sub_one_mul_add_self (r : ℕ) : (p - 1) * r + r = p * r := by
  rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (Fact.out : p.Prime).one_le]

variable {k : Type*} [Field k] [Finite k] [CharP k p] {N0 : ℕ} {hN : Nat.card k = p ^ N0}
  {f : magnusAlgebra p N0 ≃ₐ[ℤ_[p]] magnusAlgebra p N0} {r : ℕ}

/-! ## The residue classes along the `r`-th diagonal -/

/-- For `p ≠ 2`, let `f` preserve the explicit ideals (`hf`), with `3 ≤ N0` (`h3`),
`residueMatrix hN f 1 1 = 1` (`h1`), `NearDiagonalVanishes hN f r` (`hH`), `1 ≤ r` (`hr`) and
`r + 2 ≤ p ^ (N0 - 3)` (`hrN`). Then `residueMatrix hN f a (a + r)` is the entry at the row
`a % p + p` for every `a` with `a + r < p ^ (N0 - 2)` (`ha`): the representative `a % p + p` of the
class of `a` modulo `p` has its column in the range of the periodicity
([Abrashkin 2010, Prop. 5.7][Abrashkin2010]). -/
theorem residueMatrix_band_eq_mod_add_of_ne_two (hp : p ≠ 2) (hf : PreservesExplicitIdeals hN f)
    (h3 : 3 ≤ N0) (h1 : residueMatrix hN f 1 1 = 1) (hH : NearDiagonalVanishes hN f r)
    (hr : 1 ≤ r) (hrN : r + 2 ≤ p ^ (N0 - 3)) {a : ℕ} (ha : a + r < p ^ (N0 - 2)) :
    residueMatrix hN f a (a + r) = residueMatrix hN f (a % p + p) (a % p + p + r) := by
  have hpr := (Fact.out : p.Prime)
  have h2 := mul_add_two_mul_le_pow h3 hrN
  have hlt := Nat.mod_lt a hpr.pos
  have hrp : r ≤ p * r := Nat.le_mul_of_pos_left r hpr.pos
  refine residueMatrix_band_eq_of_modEq_of_ne_two hp hf h3 h1 hH hr ?_ ha (by omega)
  unfold Nat.ModEq
  rw [Nat.add_mod_right, Nat.mod_mod]

/-! ## The relation between consecutive residue classes -/

/-- Let `f` preserve the explicit ideals (`hf`), with `3 ≤ N0`, `residueMatrix hN f 1 1 = 1` and
`NearDiagonalVanishes hN f r` and `1 ≤ r`. Let `A`, `c'` and `e` be prime to `p`, with `A + i = c`,
`c' = 1 + p * (r + i)`, `e = 1 + p * i`, `p * r + A < p * A`, `c' ≤ c` and `c < p ^ (N0 - 2)`. The
residue at the word of the letters `DLetter.mk A 0` and `DLetter.mk c' (-1)` of the image of the
normalised element of index `(c : ℚ) + 1 / p` is minus the sum of `A` times
`residueMatrix hN f e c' ^ p ^ (-1 : ZMod N0).val` and of `A - r` times
`residueMatrix hN f (A - r) A`. Of the commutator terms `x` with `x.n₁ = 0`, which have `x.n₂ = -1`,
the second products do not contribute, by the triangularity or by
`LocalFieldReconstruction.residueArray_neg_one_eq_zero`, and the first products contribute only for
`x.a₁ = A` and `x.a₁ = A - r`, by the triangularity and the vanishing near the diagonal. -/
private theorem pairResidue_baseChange_explicitGenNormal_add_inv
    (hf : PreservesExplicitIdeals hN f) (h3 : 3 ≤ N0) (h1 : residueMatrix hN f 1 1 = 1)
    (hH : NearDiagonalVanishes hN f r) (hr : 1 ≤ r) {c i : ℕ} {A c' e : PrimeToPNat p}
    (hA : (A : ℕ) + i = c)
    (hc' : (c' : ℕ) = 1 + p * (r + i)) (he : (e : ℕ) = 1 + p * i) (hAr : p * r + A < p * A)
    (hc'c : (c' : ℕ) ≤ c) (hc : c < p ^ (N0 - 2)) :
    pairResidue hN (DLetter.mk A 0) (DLetter.mk c' (-1)) (baseChange hN f.toAlgHom
        (explicitGenNormal hN ((c : ℚ) + (p : ℚ)⁻¹) ((c : ℚ) + (p : ℚ)⁻¹))) =
      -(((A : ℕ) : k) * residueMatrix hN f e c' ^ p ^ (-1 : ZMod N0).val +
        (((A : ℕ) - r : ℕ) : k) * residueMatrix hN f ((A : ℕ) - r) A) := by
  have hpr := (Fact.out : p.Prime)
  have hppos := hpr.pos
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hpr.pos
  have hinv : (0 : ℚ) < (p : ℚ)⁻¹ := inv_pos.2 hp0
  have hP : p ^ (N0 - 2) ≤ p ^ (N0 - 1) := Nat.pow_le_pow_right hpr.pos (by omega)
  have hrA : r < A := (Nat.mul_lt_mul_left hpr.pos).1 (by omega)
  have hpc : p * c = p * A + p * i := by rw [← hA, mul_add]
  have hpri : p * (r + i) = p * r + p * i := mul_add _ _ _
  have hAv : ((A : ℕ) : ℚ) < (c : ℚ) + (p : ℚ)⁻¹ := by
    have : ((A : ℕ) : ℚ) ≤ (c : ℚ) := by exact_mod_cast (by omega : (A : ℕ) ≤ c)
    linarith
  have hcv : ((c' : ℕ) : ℚ) < (c : ℚ) + (p : ℚ)⁻¹ := by
    have : ((c' : ℕ) : ℚ) ≤ (c : ℚ) := by exact_mod_cast hc'c
    linarith
  have hγ : ∀ n : ℕ, (c : ℚ) + (p : ℚ)⁻¹ ≠ n := by
    intro n h
    have h' : ((p * c + 1 : ℕ) : ℚ) = ((p * n : ℕ) : ℚ) := by
      push_cast
      rw [← h]
      field_simp
    exact hpr.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right p c)).1
      ((Nat.cast_injective h') ▸ dvd_mul_right p n))
  have hval : ∀ t ∈ FTerm3.fiber p ((c : ℚ) + (p : ℚ)⁻¹), t.n₁ = 0 →
      t.n₂ = -1 ∧ (t.a₂ : ℕ) + p * t.a₁ = p * c + 1 := fun t ht hn ↦
    FTerm3.n₂_eq_neg_one_of_value_eq hn (by rw [FTerm3.mem_fiber.1 ht, Nat.cast_one, one_div])
  rw [pairResidue_baseChange_explicitGenNormal_of_not_nat hf hAv hcv hγ, neg_inj]
  trans ∑ x ∈ FTerm3.fiber p ((c : ℚ) + (p : ℚ)⁻¹) with x.n₁ = 0, ((x.a₁ : ℕ) : k) *
    (residueArray hN f x.a₁ A 0 * residueArray hN f x.a₂ c' 0 ^ p ^ (-1 : ZMod N0).val)
  · -- The second products of the commutator terms do not contribute.
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    obtain ⟨ht, hn⟩ := Finset.mem_filter.1 ht
    obtain ⟨hn₂, hsum⟩ := hval t ht hn
    have hrev : residueArray hN f t.a₂ A (0 - (t.n₂ : ZMod N0)) ^ p ^ (t.n₂ : ZMod N0).val *
        residueArray hN f t.a₁ c' (-1) = 0 := by
      rcases Nat.lt_or_ge A t.a₂ with h | h
      · rw [residueArray_eq_zero_of_lt hf h, zero_pow (pow_pos hpr.pos _).ne', zero_mul]
      · rw [residueArray_neg_one_eq_zero hf h3 (by rw [h1]; exact one_ne_zero) (by omega)
          (by rw [mul_comm]; omega), mul_zero]
    rw [hrev, sub_zero, hn₂, Int.cast_neg, Int.cast_one, sub_self]
  -- The first products contribute for `x.a₁ = A` and `x.a₁ = A - r` only.
  have hother : ∀ t ∈ FTerm3.fiber p ((c : ℚ) + (p : ℚ)⁻¹), t.n₁ = 0 → (t.a₁ : ℕ) ≠ A →
      (t.a₁ : ℕ) + r ≠ A → ((t.a₁ : ℕ) : k) * (residueArray hN f t.a₁ A 0 *
        residueArray hN f t.a₂ c' 0 ^ p ^ (-1 : ZMod N0).val) = 0 := by
    intro t ht hn hA₁ hAr₁
    obtain ⟨-, hsum⟩ := hval t ht hn
    rcases lt_or_gt_of_ne hA₁ with h | h
    · by_cases hlt : (A : ℕ) < t.a₁ + r
      · have h0 := hH t.a₁ A h hlt (by omega)
        rw [residueMatrix_coe] at h0
        rw [h0, zero_mul, mul_zero]
      · have h5 : p * t.a₁ + p * r + p ≤ p * A := by
          have := Nat.mul_le_mul_left p (by omega : (t.a₁ : ℕ) + r + 1 ≤ A)
          rwa [mul_add, mul_add, mul_one] at this
        rw [residueArray_eq_zero_of_lt hf (a := t.a₂) (b := c') (by omega),
          zero_pow (pow_pos hpr.pos _).ne', mul_zero, mul_zero]
    · rw [residueArray_eq_zero_of_lt hf h, zero_mul, mul_zero]
  have hA0 : residueArray hN f A A 0 = 1 := residueArray_self_eq_one hf h1 (Or.inl (by omega))
  have hc'0 : residueArray hN f c' c' 0 = 1 := residueArray_self_eq_one hf h1 (Or.inl (by omega))
  have hmemA : (⟨A, e, 0, -1, by norm_num⟩ : FTerm3 p) ∈
      (FTerm3.fiber p ((c : ℚ) + (p : ℚ)⁻¹)).filter (fun x ↦ x.n₁ = 0) := by
    refine Finset.mem_filter.2 ⟨FTerm3.mem_fiber.2 ?_, rfl⟩
    rw [FTerm3.value, pow_zero, one_mul, zpow_neg_one, he, ← hA]
    push_cast
    field_simp
    ring
  have hneA : ∀ t ∈ FTerm3.fiber p ((c : ℚ) + (p : ℚ)⁻¹), t.n₁ = 0 →
      t ≠ ⟨A, e, 0, -1, by norm_num⟩ → (t.a₁ : ℕ) ≠ A := by
    intro t ht hn hne h
    obtain ⟨hn₂, hsum⟩ := hval t ht hn
    have h5 : p * (t.a₁ : ℕ) = p * A := by rw [h]
    exact hne (FTerm3.ext (PrimeToPNat.ext h) (PrimeToPNat.ext (by dsimp only; omega)) hn hn₂)
  by_cases hdvd : p ∣ (A : ℕ) - r
  · rw [residueMatrix_eq_zero_of_dvd_left hN f hdvd, mul_zero, add_zero]
    trans ((A : ℕ) : k) *
      (residueArray hN f A A 0 * residueArray hN f e c' 0 ^ p ^ (-1 : ZMod N0).val)
    · refine Finset.sum_eq_single_of_mem _ hmemA fun t ht hne ↦ ?_
      obtain ⟨ht, hn⟩ := Finset.mem_filter.1 ht
      refine hother t ht hn (hneA t ht hn hne) fun h ↦ t.a₁.not_dvd ?_
      rwa [show (t.a₁ : ℕ) = A - r by omega]
    · rw [hA0, one_mul, residueMatrix_coe]
  · obtain ⟨B, hB⟩ : ∃ B : PrimeToPNat p, (B : ℕ) = A - r := ⟨⟨A - r, by omega, hdvd⟩, rfl⟩
    have hmemB : (⟨B, c', 0, -1, by norm_num⟩ : FTerm3 p) ∈
        (FTerm3.fiber p ((c : ℚ) + (p : ℚ)⁻¹)).filter (fun x ↦ x.n₁ = 0) := by
      refine Finset.mem_filter.2 ⟨FTerm3.mem_fiber.2 ?_, rfl⟩
      rw [FTerm3.value, pow_zero, one_mul, zpow_neg_one, hB, hc', ← hA, Nat.cast_sub hrA.le]
      push_cast
      field_simp
      ring
    have hAB : (⟨A, e, 0, -1, by norm_num⟩ : FTerm3 p) ≠ ⟨B, c', 0, -1, by norm_num⟩ := by
      intro h
      have h' := congrArg (fun x : FTerm3 p ↦ (x.a₁ : ℕ)) h
      simp only [hB] at h'
      omega
    trans ((A : ℕ) : k) *
        (residueArray hN f A A 0 * residueArray hN f e c' 0 ^ p ^ (-1 : ZMod N0).val) +
      ((B : ℕ) : k) * (residueArray hN f B A 0 * residueArray hN f c' c' 0 ^ p ^ (-1 : ZMod N0).val)
    · refine Finset.sum_eq_add_of_mem _ _ hmemA hmemB hAB fun t ht hne ↦ ?_
      obtain ⟨ht, hn⟩ := Finset.mem_filter.1 ht
      refine hother t ht hn (hneA t ht hn hne.1) fun h ↦ hne.2 ?_
      obtain ⟨hn₂, hsum⟩ := hval t ht hn
      have h5 : p * (t.a₁ : ℕ) + p * r = p * A := by rw [← mul_add, h]
      exact FTerm3.ext (PrimeToPNat.ext (by dsimp only; omega))
        (PrimeToPNat.ext (by dsimp only; omega)) hn hn₂
    · rw [hA0, hc'0, one_pow, mul_one, one_mul, ← residueMatrix_coe, ← residueMatrix_coe, hB]

/-- Let `f` preserve the explicit ideals (`hf`), with `3 ≤ N0` (`h3`), `residueMatrix hN f 1 1 = 1`
(`h1`), `NearDiagonalVanishes hN f r` (`hH`), `1 ≤ r` (`hr`) and `r + 2 ≤ p ^ (N0 - 3)` (`hrN`). For
`2 ≤ j` (`hj`) and `j ≤ p - 1` (`hjp`), the sum of `residueMatrix hN f 1 (1 + r * p) ^ p ^ (N0 - 1)`
and of `((j : k) - r) / j` times the entry of the `r`-th diagonal at the row `(p - 1) * r + p + j`
equals the sum of `residueMatrix hN f (1 + p) (1 + (r + 1) * p) ^ p ^ (N0 - 1)` and of the same
expression for `j - 1`. This is the relation (5.5) of the paper, with `c = p * (r + 1) + j`. The
paper states it for `1 ≤ j`, where for `j = 1` the second word of its proof is not defined, and it
omits the power `p ^ (N0 - 1)`, the inverse of the Frobenius of `k`, on the first entry
([Abrashkin 2010, Prop. 5.9][Abrashkin2010]). -/
theorem residueMatrix_pow_add_band_eq (hf : PreservesExplicitIdeals hN f) (h3 : 3 ≤ N0)
    (h1 : residueMatrix hN f 1 1 = 1) (hH : NearDiagonalVanishes hN f r) (hr : 1 ≤ r)
    (hrN : r + 2 ≤ p ^ (N0 - 3)) {j : ℕ} (hj : 2 ≤ j) (hjp : j ≤ p - 1) :
    residueMatrix hN f 1 (1 + r * p) ^ p ^ (N0 - 1) +
        ((j : k) - r) / j * residueMatrix hN f ((p - 1) * r + p + j) ((p - 1) * r + p + j + r) =
      residueMatrix hN f (1 + p) (1 + (r + 1) * p) ^ p ^ (N0 - 1) +
        (((j - 1 : ℕ) : k) - r) / ((j - 1 : ℕ) : k) *
          residueMatrix hN f ((p - 1) * r + p + (j - 1)) ((p - 1) * r + p + (j - 1) + r) := by
  have hpr := (Fact.out : p.Prime)
  have := neZero_N0 hN
  have hN4 := four_le_of_add_two_le_pow hr hrN
  have hbd := mul_add_two_mul_le_pow h3 hrN
  have hpr1 := sub_one_mul_add_self (p := p) r
  obtain ⟨c, hc⟩ : ∃ c, c = (p - 1) * r + p + j + r := ⟨_, rfl⟩
  have hcj : c = j + p * (r + 1) := by rw [mul_add, mul_one]; omega
  have hcP : c < p ^ (N0 - 2) := by omega
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hpr.pos
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hpr.one_lt
  have hinv : (0 : ℚ) < (p : ℚ)⁻¹ := inv_pos.2 hp0
  have hv0 : (0 : ℚ) < (c : ℚ) + (p : ℚ)⁻¹ := by positivity
  obtain ⟨K, hKv, hK⟩ := exists_finsupp_explicitGenNormal hN hv0
    (hf.baseChange_mem_extendIdeal_explicitIdeal_sup (by exact_mod_cast hv0) le_rfl
      (explicitGenNormal_mem_extendIdeal hN hv0 le_rfl)) c 1
  have hval1 : (-1 : ZMod N0).val = N0 - 1 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N0)
    rw [ZMod.val_neg_one, Nat.succ_sub_one]
  have hval' : (0 - -1 : ZMod N0).val = 1 := by
    rw [sub_neg_eq_add, zero_add, ZMod.val_one'' (by omega)]
  have hν : (0 : ZMod N0) ≠ -1 := fun h ↦ by
    rw [h, sub_self, ZMod.val_zero] at hval'
    exact zero_ne_one hval'
  have hdist : (c : ℚ) + (p : ℚ)⁻¹ ≤
      (p : ℚ) ^ (-1 - 0 : ZMod N0).val * distBelow ((c : ℚ) + (p : ℚ)⁻¹) := by
    have hpow : (p : ℚ) ^ (N0 - 1) * (p : ℚ)⁻¹ = (p : ℚ) ^ (N0 - 2) := by
      rw [show N0 - 1 = N0 - 2 + 1 by omega, pow_succ, mul_inv_cancel_right₀ hp0.ne']
    rw [sub_zero, hval1, distBelow_add_inv, hpow]
    have : ((c + 1 : ℕ) : ℚ) ≤ ((p ^ (N0 - 2) : ℕ) : ℚ) := by exact_mod_cast hcP
    push_cast at this
    linarith [inv_lt_one_of_one_lt₀ hp1]
  -- The residues at the two words are multiples of the coefficient of their common source.
  have key : ∀ i A : ℕ, A + i = c → i ≤ 1 → ¬p ∣ A →
      (A : k) * (K (0, ((c + r : ℕ) : ℚ) + (p : ℚ)⁻¹)).coeff 0 =
        (A : k) * residueMatrix hN f (1 + p * i) (1 + p * (r + i)) ^ p ^ (N0 - 1) +
          ((A - r : ℕ) : k) * residueMatrix hN f (A - r) A := by
    intro i A hAi hi hAp
    have hpi : p * i ≤ p := by have := Nat.mul_le_mul_left p hi; rwa [mul_one] at this
    have hpri : p * (r + i) = p * r + p * i := mul_add _ _ _
    have h2A : 2 * A ≤ p * A := Nat.mul_le_mul_right A hpr.two_le
    obtain ⟨A', hA'⟩ : ∃ A' : PrimeToPNat p, (A' : ℕ) = A := ⟨⟨A, by omega, hAp⟩, rfl⟩
    obtain ⟨c', hc'⟩ : ∃ c' : PrimeToPNat p, (c' : ℕ) = 1 + p * (r + i) :=
      ⟨⟨1 + p * (r + i), by omega, fun h ↦ hpr.not_dvd_one
        ((Nat.dvd_add_left (dvd_mul_right p _)).1 h)⟩, rfl⟩
    obtain ⟨e, he⟩ : ∃ e : PrimeToPNat p, (e : ℕ) = 1 + p * i :=
      ⟨⟨1 + p * i, by omega, fun h ↦ hpr.not_dvd_one
        ((Nat.dvd_add_left (dvd_mul_right p _)).1 h)⟩, rfl⟩
    have hAv : ((A' : ℕ) : ℚ) < (c : ℚ) + (p : ℚ)⁻¹ := by
      have : ((A' : ℕ) : ℚ) ≤ (c : ℚ) := by exact_mod_cast (by omega : (A' : ℕ) ≤ c)
      linarith
    have hcv : ((c' : ℕ) : ℚ) < (c : ℚ) + (p : ℚ)⁻¹ := by
      have : ((c' : ℕ) : ℚ) ≤ (c : ℚ) := by exact_mod_cast (by omega : (c' : ℕ) ≤ c)
      linarith
    have hsrc : ((A' : ℕ) : ℚ) + ((c' : ℕ) : ℚ) / (p : ℚ) ^ (0 - -1 : ZMod N0).val =
        ((c + r : ℕ) : ℚ) + (p : ℚ)⁻¹ := by
      rw [hval', pow_one, hc', hA', ← hAi]
      push_cast
      field_simp
      ring
    have hq := pairResidue_eq_of_unique hN K hKv hK hAv hcv ⟨by omega, by omega⟩ le_rfl
      (ν₁ := 0) (ν₂ := -1) (0, ((c + r : ℕ) : ℚ) + (p : ℚ)⁻¹) fun m γ hγ hne ↦
        pairSourceValue_eq_zero_of_ne hAv hcv hγ hν hdist (by rwa [hsrc])
    rw [pairResidue_baseChange_explicitGenNormal_add_inv hf h3 h1 hH hr
      (by omega : (A' : ℕ) + i = c) hc' he (by rw [hA']; omega) (by omega) hcP, ← hsrc,
      pairSourceValue_eq_of_ne A' c' hν, Int.cast_neg, Int.cast_natCast, hsrc, hval1, hA', hc',
      he] at hq
    linear_combination hq
  have hcp : ¬p ∣ c := by
    intro h
    rw [hcj] at h
    have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_left (dvd_mul_right p (r + 1))).1 h)
    omega
  have hcp1 : ¬p ∣ c - 1 := by
    intro h
    rw [show c - 1 = j - 1 + p * (r + 1) by omega] at h
    have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_left (dvd_mul_right p (r + 1))).1 h)
    omega
  have e0 := key 0 c (add_zero c) (Nat.zero_le 1) hcp
  have e1 := key 1 (c - 1) (by omega) le_rfl hcp1
  simp only [mul_zero, add_zero] at e0
  simp only [mul_one] at e1
  have hcr : c - r = (p - 1) * r + p + j := by omega
  have hc1 : c - 1 = (p - 1) * r + p + (j - 1) + r := by omega
  have hc1r : c - 1 - r = (p - 1) * r + p + (j - 1) := by omega
  rw [mul_comm r p, mul_comm (r + 1) p, ← hc, ← hc1, ← hcr, ← hc1r]
  -- The images of the indices in `k`.
  have hck : (c : k) = j := by
    rw [hcj, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero k p, zero_mul, add_zero]
  have hcrk : ((c - r : ℕ) : k) = j - r := by
    rw [← hck, eq_sub_iff_add_eq, ← Nat.cast_add, Nat.sub_add_cancel (by omega)]
  have hc1k : ((c - 1 : ℕ) : k) = ((j - 1 : ℕ) : k) := by
    rw [show c - 1 = j - 1 + p * (r + 1) by omega, Nat.cast_add, Nat.cast_mul,
      CharP.cast_eq_zero k p, zero_mul, add_zero]
  have hc1rk : ((c - 1 - r : ℕ) : k) = ((j - 1 : ℕ) : k) - r := by
    rw [← hc1k, eq_sub_iff_add_eq, ← Nat.cast_add, Nat.sub_add_cancel (by omega)]
  have hj0 : (j : k) ≠ 0 := fun h ↦
    absurd (Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff k p j).1 h)) (by omega)
  have hj10 : ((j - 1 : ℕ) : k) ≠ 0 := fun h ↦
    absurd (Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff k p _).1 h)) (by omega)
  rw [hck, hcrk] at e0
  rw [hc1k, hc1rk] at e1
  have g0 : residueMatrix hN f 1 (1 + p * r) ^ p ^ (N0 - 1) +
      ((j : k) - r) / j * residueMatrix hN f (c - r) c =
        (K (0, ((c + r : ℕ) : ℚ) + (p : ℚ)⁻¹)).coeff 0 := by
    rw [div_mul_eq_mul_div, add_div' _ _ _ hj0, div_eq_iff hj0]
    linear_combination -e0
  have g1 : residueMatrix hN f (1 + p) (1 + p * (r + 1)) ^ p ^ (N0 - 1) +
      (((j - 1 : ℕ) : k) - r) / ((j - 1 : ℕ) : k) * residueMatrix hN f (c - 1 - r) (c - 1) =
        (K (0, ((c + r : ℕ) : ℚ) + (p : ℚ)⁻¹)).coeff 0 := by
    rw [div_mul_eq_mul_div, add_div' _ _ _ hj10, div_eq_iff hj10]
    linear_combination -e1
  exact g0.trans g1.symm

/-- Under the hypotheses of `LocalFieldReconstruction.residueMatrix_pow_add_band_eq`, the terms
`((j : k) - r) / j` times the entry of the `r`-th diagonal at the row `(p - 1) * r + p + j`, for
`j` from `1` to `p - 1`, form an arithmetic progression, whose difference is the difference of the
powers `p ^ (N0 - 1)` of `residueMatrix hN f (1 + p) (1 + (r + 1) * p)` and of
`residueMatrix hN f 1 (1 + r * p)`. -/
private theorem residueMatrix_band_div_mul_eq_add_mul (hf : PreservesExplicitIdeals hN f)
    (h3 : 3 ≤ N0) (h1 : residueMatrix hN f 1 1 = 1) (hH : NearDiagonalVanishes hN f r)
    (hr : 1 ≤ r) (hrN : r + 2 ≤ p ^ (N0 - 3)) {j : ℕ} (hj : 1 ≤ j) (hjp : j ≤ p - 1) :
    ((j : k) - r) / j * residueMatrix hN f ((p - 1) * r + p + j) ((p - 1) * r + p + j + r) =
      (1 - (r : k)) * residueMatrix hN f ((p - 1) * r + p + 1) ((p - 1) * r + p + 1 + r) +
        ((j : k) - 1) * (residueMatrix hN f (1 + p) (1 + (r + 1) * p) ^ p ^ (N0 - 1) -
          residueMatrix hN f 1 (1 + r * p) ^ p ^ (N0 - 1)) := by
  induction j, hj using Nat.le_induction with
  | base => rw [Nat.cast_one, div_one, sub_self, zero_mul, add_zero]
  | succ j hj ih =>
    have h := residueMatrix_pow_add_band_eq hf h3 h1 hH hr hrN (j := j + 1) (by omega) hjp
    rw [Nat.add_sub_cancel, ih (by omega)] at h
    push_cast at h ⊢
    linear_combination h

/-- For `p ≠ 2`, under the hypotheses of `LocalFieldReconstruction.residueMatrix_pow_add_band_eq`,
if `((j : k) - r) / j` times the entry of the `r`-th diagonal at the row `(p - 1) * r + p + j`
vanishes for every `j` from `1` to `p - 1` (`hβ`), then the entry `residueMatrix hN f a (a + r)`
vanishes for every `a` with `a + r < p ^ (N0 - 2)` (`ha`): the rows `(p - 1) * r + p + j` meet
every class modulo `p` whose entries are not `0` by definition. -/
private theorem residueMatrix_band_eq_zero_of_forall (hp : p ≠ 2)
    (hf : PreservesExplicitIdeals hN f) (h3 : 3 ≤ N0) (h1 : residueMatrix hN f 1 1 = 1)
    (hH : NearDiagonalVanishes hN f r) (hr : 1 ≤ r) (hrN : r + 2 ≤ p ^ (N0 - 3))
    (hβ : ∀ j, 1 ≤ j → j ≤ p - 1 → ((j : k) - r) / j *
      residueMatrix hN f ((p - 1) * r + p + j) ((p - 1) * r + p + j + r) = 0)
    {a : ℕ} (ha : a + r < p ^ (N0 - 2)) : residueMatrix hN f a (a + r) = 0 := by
  have hpr := (Fact.out : p.Prime)
  by_cases hpa : p ∣ a
  · exact residueMatrix_eq_zero_of_dvd_left hN f hpa _
  by_cases hpar : p ∣ a + r
  · exact residueMatrix_eq_zero_of_dvd_right hN f _ hpar
  have hbd := mul_add_two_mul_le_pow h3 hrN
  have hpr1 := sub_one_mul_add_self (p := p) r
  obtain ⟨j, hj⟩ : ∃ j, j = (a + r) % p := ⟨_, rfl⟩
  have hj1 : 1 ≤ j := Nat.pos_of_ne_zero fun h ↦ hpar (Nat.dvd_of_mod_eq_zero (hj ▸ h))
  have hjp : j ≤ p - 1 := by have := Nat.mod_lt (a + r) hpr.pos; omega
  have hmod : a ≡ (p - 1) * r + p + j [MOD p] := by
    refine Nat.ModEq.add_right_cancel' r ?_
    unfold Nat.ModEq
    rw [show (p - 1) * r + p + j + r = j + p * (r + 1) by rw [mul_add]; omega,
      Nat.add_mul_mod_self_left, hj, Nat.mod_mod]
  have hjk : (j : k) ≠ 0 := fun h ↦
    absurd (Nat.le_of_dvd hj1 ((CharP.cast_eq_zero_iff k p j).1 h)) (by omega)
  have hjr : (j : k) - r ≠ 0 := by
    intro h
    have h' := (CharP.natCast_eq_natCast k p).1 (sub_eq_zero.1 h)
    have h'' : a + r ≡ 0 + r [MOD p] := by
      rw [zero_add]
      exact (hj ▸ Nat.mod_modEq (a + r) p).symm.trans h'
    exact hpa (Nat.dvd_of_mod_eq_zero (Eq.trans (Nat.ModEq.add_right_cancel' r h'')
      (Nat.zero_mod p)))
  rw [residueMatrix_band_eq_of_modEq_of_ne_two hp hf h3 h1 hH hr hmod ha (by omega)]
  exact (mul_eq_zero.1 (hβ j hj1 hjp)).resolve_left (div_ne_zero hjr hjk)

/-- For `p ≠ 2`, let `f` preserve the explicit ideals (`hf`), with `3 ≤ N0` (`h3`),
`residueMatrix hN f 1 1 = 1` (`h1`), `NearDiagonalVanishes hN f r` (`hH`), `1 ≤ r` (`hr`) and
`r + 2 ≤ p ^ (N0 - 3)` (`hrN`), and let `r` be prime to `p` (`hrp`). Suppose that
`residueMatrix hN f 1 (1 + r) = 0` if `r` is not `-1` modulo `p` (`hn1`), and
`residueMatrix hN f 2 (2 + r) = 0` if it is (`hn2`). Then `residueMatrix hN f a (a + r) = 0` for
every `a` with `a + r < p ^ (N0 - 2)` (`ha`). The progression of the terms `((j : k) - r) / j` times
the entry at the row `(p - 1) * r + p + j` vanishes at the index `r % p`, and also at the next
index if `r` is not `-1` modulo `p`, and at the index `1` otherwise, which the paper writes as
`r + 2`, read modulo `p`. In the second case the zeros are at the indices `1` and `p - 1`, so that
`p - 2` times the difference of the progression vanishes, and `p - 2` is prime to `p`
([Abrashkin 2010, Prop. 5.9][Abrashkin2010]). -/
theorem residueMatrix_band_eq_zero_of_ne_two_of_not_dvd (hp : p ≠ 2)
    (hf : PreservesExplicitIdeals hN f) (h3 : 3 ≤ N0) (h1 : residueMatrix hN f 1 1 = 1)
    (hH : NearDiagonalVanishes hN f r) (hr : 1 ≤ r) (hrN : r + 2 ≤ p ^ (N0 - 3)) (hrp : ¬p ∣ r)
    (hn1 : ¬(r : ZMod p) = -1 → residueMatrix hN f 1 (1 + r) = 0)
    (hn2 : (r : ZMod p) = -1 → residueMatrix hN f 2 (2 + r) = 0) {a : ℕ}
    (ha : a + r < p ^ (N0 - 2)) : residueMatrix hN f a (a + r) = 0 := by
  have hpr := (Fact.out : p.Prime)
  have hp3 : 3 ≤ p := by have := hpr.two_le; omega
  have hbd := mul_add_two_mul_le_pow h3 hrN
  have hpr1 := sub_one_mul_add_self (p := p) r
  have hrpr : r ≤ p * r := Nat.le_mul_of_pos_left r hpr.pos
  have hlin := fun j (hj : 1 ≤ j) (hjp : j ≤ p - 1) ↦
    residueMatrix_band_div_mul_eq_add_mul (k := k) hf h3 h1 hH hr hrN hj hjp
  refine residueMatrix_band_eq_zero_of_forall hp hf h3 h1 hH hr hrN ?_ ha
  obtain ⟨X, hX⟩ : ∃ X : k, X = residueMatrix hN f (1 + p) (1 + (r + 1) * p) ^ p ^ (N0 - 1) -
      residueMatrix hN f 1 (1 + r * p) ^ p ^ (N0 - 1) := ⟨_, rfl⟩
  have hrk : (r : k) = ((r % p : ℕ) : k) := CharP.cast_eq_mod k p r
  have hr1 : 1 ≤ r % p := Nat.pos_of_ne_zero fun h ↦ hrp (Nat.dvd_of_mod_eq_zero h)
  have hrp1 : r % p ≤ p - 1 := by have := Nat.mod_lt r hpr.pos; omega
  -- The zero at the class of `r`.
  have hzero := hlin (r % p) hr1 hrp1
  rw [← hrk, sub_self, zero_div, zero_mul, ← hX] at hzero
  have h2k : (2 : k) ≠ 0 := fun h ↦ hp ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).1
    ((CharP.cast_eq_zero_iff k p 2).1 (by exact_mod_cast h)))
  suffices hX0 : X = 0 by
    intro j hj hjp
    rw [hlin j hj hjp, ← hX, hX0, mul_zero, add_zero]
    rw [hX0, mul_zero, add_zero] at hzero
    exact hzero.symm
  by_cases hm : (r : ZMod p) = -1
  · -- The second zero is at the index `1`.
    obtain ⟨m, hm'⟩ : p ∣ r + 1 := (ZMod.natCast_eq_zero_iff (r + 1) p).1 (by
      rw [Nat.cast_add, Nat.cast_one, hm, neg_add_cancel])
    have hmod : (p - 1) * r + p + 1 ≡ 2 [MOD p] := by
      refine Nat.ModEq.add_right_cancel' r ?_
      unfold Nat.ModEq
      rw [show (p - 1) * r + p + 1 + r = 1 + p * (r + 1) by rw [mul_add]; omega,
        show 2 + r = 1 + p * m by omega, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
    have hT1 := residueMatrix_band_eq_of_modEq_of_ne_two hp hf h3 h1 hH hr hmod (by omega)
      (by omega)
    rw [hn2 hm] at hT1
    have hrk' : (r : k) = -1 := by
      have h := congrArg (ZMod.castHom (dvd_refl p) k) hm
      rwa [map_natCast, map_neg, map_one] at h
    rw [hT1, mul_zero, zero_add, hrk'] at hzero
    exact (mul_eq_zero.1 (by linear_combination hzero : (2 : k) * X = 0)).resolve_left h2k
  · -- The second zero is at the next index.
    have hne : r % p ≠ p - 1 := fun h ↦ hm (by
      rw [← ZMod.natCast_mod, h, Nat.cast_sub hpr.one_le, ZMod.natCast_self, zero_sub,
        Nat.cast_one])
    have hmod : (p - 1) * r + p + (r % p + 1) ≡ 1 [MOD p] := by
      refine Nat.ModEq.add_right_cancel' r ?_
      rw [show (p - 1) * r + p + (r % p + 1) + r = r % p + 1 + p * (r + 1) by rw [mul_add]; omega,
        add_comm 1 r]
      exact Eq.trans (Nat.add_mul_mod_self_left _ _ _)
        (Nat.ModEq.add_right 1 (Nat.mod_modEq r p))
    have hT := residueMatrix_band_eq_of_modEq_of_ne_two hp hf h3 h1 hH hr hmod (by omega)
      (by omega)
    rw [hn1 hm] at hT
    have h2 := hlin (r % p + 1) (by omega) (by omega)
    rw [hT, mul_zero, ← hX, Nat.cast_add, Nat.cast_one, ← hrk] at h2
    linear_combination hzero - h2

/-- Let `f` preserve the explicit ideals (`hf`), with `residueMatrix hN f 1 1 = 1` (`h1`),
`NearDiagonalVanishes hN f r` (`hH`) and `1 ≤ r` (`hr`). Let `v = p ^ m₀ * a₀` (`hv`) with `1 ≤ m₀`
(`hm₀`), `d + r + 1 = v` (`hd`) and `v ≤ p ^ (N0 - 2)` (`hvN`), with `r + 1` (`hr1`) and `d + r`
(`hdr`) prime to `p`, and `v + r = p ^ s * a` with `s ≤ m₀` (`hs`, `hva`). Suppose that
`residueMatrix hN f 1 (1 + r) = 0` (`hn`), and that `residueMatrix hN f a₀ a = 0` if `m₀ = s`
(`h0`). Then `residueMatrix hN f d (d + r) = 0`. In the image of the normalised element of index
`v`, the residue at the word of the letters of index `r + 1` and `0`, and of index `d + r` and `0`,
and the coefficient at the letter `DLetter.mk a s` have the same source; the coefficient vanishes,
by `h0` if `m₀ = s` and as a multiple of `p ^ (s + 1)` otherwise, so the residue vanishes, and the
residue is `r + 1` times `residueMatrix hN f d (d + r)`
([Abrashkin 2010, Prop. 5.9][Abrashkin2010]). -/
private theorem residueMatrix_band_eq_zero_of_linear (hf : PreservesExplicitIdeals hN f)
    (h1 : residueMatrix hN f 1 1 = 1) (hH : NearDiagonalVanishes hN f r) (hr : 1 ≤ r)
    {v d s m₀ : ℕ} {a₀ a : PrimeToPNat p} (hd : d + r + 1 = v) (hv : v = p ^ m₀ * a₀)
    (hm₀ : 1 ≤ m₀) (hs : s ≤ m₀) (hva : v + r = p ^ s * a) (hr1 : ¬p ∣ r + 1)
    (hdr : ¬p ∣ d + r) (hvN : v ≤ p ^ (N0 - 2)) (hn : residueMatrix hN f 1 (1 + r) = 0)
    (h0 : m₀ = s → residueMatrix hN f a₀ a = 0) : residueMatrix hN f d (d + r) = 0 := by
  have hpr := (Fact.out : p.Prime)
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · exact residueMatrix_eq_zero_of_dvd_left hN f (dvd_zero p) _
  by_cases hdp : p ∣ d
  · exact residueMatrix_eq_zero_of_dvd_left hN f hdp _
  have hP : p ^ (N0 - 2) ≤ p ^ (N0 - 1) := Nat.pow_le_pow_right hpr.pos (by omega)
  obtain ⟨b₁, hb₁⟩ : ∃ b₁ : PrimeToPNat p, (b₁ : ℕ) = r + 1 := ⟨⟨r + 1, by omega, hr1⟩, rfl⟩
  obtain ⟨b₂, hb₂⟩ : ∃ b₂ : PrimeToPNat p, (b₂ : ℕ) = d + r := ⟨⟨d + r, by omega, hdr⟩, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : PrimeToPNat p, (D : ℕ) = d := ⟨⟨d, hd0, hdp⟩, rfl⟩
  have hb₁v : ((b₁ : ℕ) : ℚ) < (v : ℚ) := by exact_mod_cast (by omega : (b₁ : ℕ) < v)
  have hb₂v : ((b₂ : ℕ) : ℚ) < (v : ℚ) := by exact_mod_cast (by omega : (b₂ : ℕ) < v)
  have hv0 : (0 : ℚ) < v := (Nat.cast_nonneg _).trans_lt hb₁v
  have hγ : (v : ℚ) = (p : ℚ) ^ m₀ * ((a₀ : ℕ) : ℚ) := by rw [hv]; push_cast; ring
  obtain ⟨K, hKv, hK⟩ := exists_finsupp_explicitGenNormal hN hv0
    (hf.baseChange_mem_extendIdeal_explicitIdeal_sup (by exact_mod_cast hv0) le_rfl
      (explicitGenNormal_mem_extendIdeal hN hv0 le_rfl)) (v + r) (s + 1)
  have hsa : (p : ℚ) ^ s * ((a : ℕ) : ℚ) = ((b₁ : ℕ) : ℚ) + ((b₂ : ℕ) : ℚ) := by
    rw [hb₁, hb₂]
    exact_mod_cast (show p ^ s * (a : ℕ) = r + 1 + (d + r) by omega)
  -- The coefficient at the letter `DLetter.mk a s` gives that of the common source.
  have hK0 : (K (0, ((b₁ : ℕ) : ℚ) + ((b₂ : ℕ) : ℚ))).coeff 0 = 0 := by
    have hs2 : (p : ℚ) ^ s * ((a : ℕ) : ℚ) < 2 * v := by
      rw [hsa, hb₁, hb₂]
      exact_mod_cast (by omega : r + 1 + (d + r) < 2 * v)
    have ha : (a : ℕ) ≤ v + r := by
      have := Nat.le_mul_of_pos_left (a : ℕ) (pow_pos hpr.pos s)
      omega
    have hz := coeff_zero_eq_of_dCoeff_mk hN K hKv hK hs2 ha le_rfl (s : ZMod N0)
      ((p : WittVector p k) ^ (m₀ - s) * ((a₀ : ℕ) : WittVector p k) *
        WittVector.frobenius^[m₀] (magnusArray hN f a₀ a ((s : ZMod N0) - (m₀ : ZMod N0)))) (by
          rw [dCoeff_mk_baseChange_explicitGenNormal hf (v := (v : ℚ)) hγ, ← mul_assoc,
            ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hs, sub_self]
          exact zero_mem _)
    rw [sub_self, hsa] at hz
    have hz0 : ((p : WittVector p k) ^ (m₀ - s) * ((a₀ : ℕ) : WittVector p k) *
        WittVector.frobenius^[m₀] (magnusArray hN f a₀ a ((s : ZMod N0) - (m₀ : ZMod N0)))).coeff
          0 = 0 := by
      rcases hs.eq_or_lt with rfl | hlt
      · have h0' : residueArray hN f a₀ a 0 = 0 := by rw [← residueMatrix_coe]; exact h0 rfl
        simp only [residueArray] at h0'
        rw [Nat.sub_self, pow_zero, one_mul, sub_self, WittVector.mul_coeff_zero,
          WittVector.iterate_frobenius_coeff, h0', zero_pow (pow_pos hpr.pos _).ne', mul_zero]
      · rw [mul_assoc, WittVector.coeff_p_pow_mul_of_lt _ (by omega : 0 < m₀ - s)]
    rw [hz0] at hz
    have hak : ((a : ℕ) : k) ≠ 0 := fun h ↦ a.not_dvd ((CharP.cast_eq_zero_iff k p _).1 h)
    exact (mul_eq_zero.1 hz.symm).resolve_left hak
  -- The residue at the word of the letters `DLetter.mk b₁ 0` and `DLetter.mk b₂ 0`.
  have hdist : (v : ℚ) ≤ (p : ℚ) ^ N0 * distBelow (v : ℚ) := by
    rw [distBelow_natCast, mul_one]
    exact_mod_cast hvN.trans (Nat.pow_le_pow_right hpr.pos (Nat.sub_le N0 2))
  have hq := pairResidue_eq_of_unique hN K hKv hK hb₁v hb₂v ⟨by omega, by omega⟩ (by omega)
    (ν₁ := 0) (ν₂ := 0) (0, ((b₁ : ℕ) : ℚ) + ((b₂ : ℕ) : ℚ)) fun m γ hγ hne ↦
      pairSourceValue_eq_zero_of_eq hb₁v hb₂v hγ rfl hdist hne
  rw [hK0, zero_mul, pairResidue_baseChange_explicitGenNormal_of_dvd hf hb₁v hb₂v hm₀ hγ,
    neg_eq_zero] at hq
  have hS : ∑ x ∈ FTerm2.fiber p (v : ℚ) with x.n = 0, ((x.a₁ : ℕ) : k) *
      residueArray hN f x.a₁ b₁ 0 * residueArray hN f x.a₂ b₂ 0 =
        ((b₁ : ℕ) : k) * residueArray hN f b₁ b₁ 0 * residueArray hN f D b₂ 0 := by
    refine Finset.sum_eq_single_of_mem (⟨b₁, D, 0⟩ : FTerm2 p) (Finset.mem_filter.2
      ⟨FTerm2.mem_fiber.2 ?_, rfl⟩) fun t ht hne ↦ ?_
    · rw [FTerm2.value, pow_zero, one_mul, hb₁, hD, ← hd]
      push_cast
      ring
    · obtain ⟨ht, htn⟩ := Finset.mem_filter.1 ht
      rw [FTerm2.mem_fiber, FTerm2.value, htn, pow_zero, one_mul] at ht
      have ht' : (t.a₁ : ℕ) + t.a₂ = v := by exact_mod_cast ht
      rcases lt_trichotomy (t.a₁ : ℕ) b₁ with h | h | h
      · rcases Nat.lt_or_ge 1 t.a₁ with h' | h'
        · have h0 := hH t.a₁ b₁ h (by omega) (by omega)
          rw [residueMatrix_coe] at h0
          rw [h0, mul_zero, zero_mul]
        · have e₁ : (t.a₁ : ℕ) = 1 := by have := t.a₁.coe_pos; omega
          have h0 : residueArray hN f t.a₁ b₁ 0 = 0 := by
            rw [← residueMatrix_coe, e₁, hb₁, add_comm, hn]
          rw [h0, mul_zero, zero_mul]
      · exact absurd (FTerm2.ext (PrimeToPNat.ext h) (PrimeToPNat.ext (by dsimp only; omega)) htn)
          hne
      · rw [residueArray_eq_zero_of_lt hf h, mul_zero, zero_mul]
  rw [hS, residueArray_self_eq_one hf h1 (a := b₁) (Or.inl (by omega)), mul_one,
    ← residueMatrix_coe, hb₂, hD] at hq
  have hbk : ((b₁ : ℕ) : k) ≠ 0 := fun h ↦ b₁.not_dvd ((CharP.cast_eq_zero_iff k p _).1 h)
  exact (mul_eq_zero.1 hq).resolve_left hbk

/-- For `p ≠ 2`, let `f` preserve the explicit ideals (`hf`), with `3 ≤ N0` (`h3`),
`residueMatrix hN f 1 1 = 1` (`h1`), `NearDiagonalVanishes hN f r` (`hH`), `1 ≤ r` (`hr`) and
`r + 2 ≤ p ^ (N0 - 3)` (`hrN`), and let `p` divide `r` (`hrp`). If
`residueMatrix hN f 1 (1 + r) = 0` (`hn1`), then `residueMatrix hN f a (a + r) = 0` for every `a`
with `a + r < p ^ (N0 - 2)` (`ha`). The progression of the terms `((j : k) - r) / j` times the entry
at the row `(p - 1) * r + p + j` vanishes at the index `1`, and at the index `p - 1` by the
comparison, in the image of the normalised element of index `(p - 1) * r + p`, of the residue at the
word of the letters of index `r + 1` and `0`, and of index `(p - 1) * (r + 1)` and `0`, with the
coefficient at the letter of index `r + 1` and `1` ([Abrashkin 2010, Prop. 5.9][Abrashkin2010]). -/
theorem residueMatrix_band_eq_zero_of_ne_two_of_dvd (hp : p ≠ 2)
    (hf : PreservesExplicitIdeals hN f) (h3 : 3 ≤ N0) (h1 : residueMatrix hN f 1 1 = 1)
    (hH : NearDiagonalVanishes hN f r) (hr : 1 ≤ r) (hrN : r + 2 ≤ p ^ (N0 - 3)) (hrp : p ∣ r)
    (hn1 : residueMatrix hN f 1 (1 + r) = 0) {a : ℕ} (ha : a + r < p ^ (N0 - 2)) :
    residueMatrix hN f a (a + r) = 0 := by
  have hpr := (Fact.out : p.Prime)
  have hp3 : 3 ≤ p := by have := hpr.two_le; omega
  have hbd := mul_add_two_mul_le_pow h3 hrN
  have hpr1 := sub_one_mul_add_self (p := p) r
  have hrpr : r ≤ (p - 1) * r := Nat.le_mul_of_pos_left r (by omega)
  have hpr2 : p * (r + 1) = p * r + p := by rw [mul_add, mul_one]
  have hlin := fun j (hj : 1 ≤ j) (hjp : j ≤ p - 1) ↦
    residueMatrix_band_div_mul_eq_add_mul (k := k) hf h3 h1 hH hr hrN hj hjp
  refine residueMatrix_band_eq_zero_of_forall hp hf h3 h1 hH hr hrN ?_ ha
  obtain ⟨X, hX⟩ : ∃ X : k, X = residueMatrix hN f (1 + p) (1 + (r + 1) * p) ^ p ^ (N0 - 1) -
      residueMatrix hN f 1 (1 + r * p) ^ p ^ (N0 - 1) := ⟨_, rfl⟩
  -- The zero at the index `1`.
  have hmod1 : (p - 1) * r + p + 1 ≡ 1 [MOD p] := by
    obtain ⟨m, rfl⟩ := hrp
    unfold Nat.ModEq
    rw [show (p - 1) * (p * m) + p + 1 = 1 + p * ((p - 1) * m + 1) by ring,
      Nat.add_mul_mod_self_left]
  have hT1 := residueMatrix_band_eq_of_modEq_of_ne_two hp hf h3 h1 hH hr hmod1 (by omega)
    (by omega)
  rw [hn1] at hT1
  suffices hX0 : X = 0 by
    intro j hj hjp
    rw [hlin j hj hjp, ← hX, hX0, hT1, mul_zero, mul_zero, add_zero]
  -- The zero at the index `p - 1`, by the comparison with the coefficient at a letter.
  have hpv : p ∣ (p - 1) * r + p := dvd_add (Dvd.dvd.mul_left hrp _) (dvd_refl p)
  obtain ⟨a₀, m₀, hv⟩ := PrimeToPNat.exists_eq_mul_pow (p := p) ((p - 1) * r + p) (by omega)
  have hm₀ : 1 ≤ m₀ := by
    by_contra h
    rw [show m₀ = 0 by omega, pow_zero, mul_one] at hv
    exact a₀.not_dvd (hv ▸ hpv)
  obtain ⟨b, hb⟩ : ∃ b : PrimeToPNat p, (b : ℕ) = r + 1 :=
    ⟨⟨r + 1, by omega, fun h ↦ hpr.not_dvd_one ((Nat.dvd_add_right hrp).1 h)⟩, rfl⟩
  have hd := residueMatrix_band_eq_zero_of_linear hf h1 hH hr (v := (p - 1) * r + p)
    (d := (p - 1) * r + p - r - 1) (s := 1) (m₀ := m₀) (a₀ := a₀) (a := b) (by omega)
    (by rw [hv, mul_comm]) hm₀ hm₀ (by rw [hb, pow_one]; omega)
    (fun h ↦ hpr.not_dvd_one ((Nat.dvd_add_right hrp).1 h))
    (fun h ↦ hpr.not_dvd_one ((Nat.dvd_add_right h).1
      (by rwa [show (p - 1) * r + p - r - 1 + r + 1 = (p - 1) * r + p by omega])))
    (by omega) hn1 (fun hm ↦ by
      subst hm
      rw [pow_one, mul_comm (a₀ : ℕ) p] at hv
      rw [hb]
      exact hH a₀ (r + 1) ((Nat.mul_lt_mul_left hpr.pos).1 (by omega))
        (by have := (Nat.mul_lt_mul_left hpr.pos).1 (by omega : p * 1 < p * a₀); omega)
        (by omega))
  have hmod : (p - 1) * r + p + (p - 1) ≡ (p - 1) * r + p - r - 1 [MOD p] := by
    refine Nat.ModEq.add_right_cancel' (r + 1) ?_
    unfold Nat.ModEq
    rw [show (p - 1) * r + p + (p - 1) + (r + 1) = p * (r + 2) by rw [mul_add]; omega,
      show (p - 1) * r + p - r - 1 + (r + 1) = (p - 1) * r + p by omega, Nat.mul_mod_right,
      Nat.mod_eq_zero_of_dvd hpv]
  have hlast := hlin (p - 1) (by omega) le_rfl
  rw [residueMatrix_band_eq_of_modEq_of_ne_two hp hf h3 h1 hH hr hmod (by omega) (by omega), hd,
    mul_zero, hT1, mul_zero, zero_add, ← hX, Nat.cast_sub hpr.one_le, CharP.cast_eq_zero k p,
    Nat.cast_one] at hlast
  have h2k : (2 : k) ≠ 0 := fun h ↦ hp ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).1
    ((CharP.cast_eq_zero_iff k p 2).1 (by exact_mod_cast h)))
  exact (mul_eq_zero.1 (by linear_combination hlast : (2 : k) * X = 0)).resolve_left h2k

/-- For `p = 2`, let `f` preserve the explicit ideals (`hf`), with `3 ≤ N0` (`h3`),
`residueMatrix hN f 1 1 = 1` (`h1`), `NearDiagonalVanishes hN f r` (`hH`), `1 ≤ r` (`hr`) and
`r + 2 ≤ p ^ (N0 - 3)` (`hrN`). Suppose that `residueMatrix hN f 1 (1 + r) = 0` and
`residueMatrix hN f 3 (3 + r) = 0` if `r % 4 = 2` (`hn`), and that
`residueMatrix hN f 1 (1 + r) = 0` if `r % 4 = 0` (`hn'`). Then `residueMatrix hN f a (a + r) = 0`
for every `a` with `a + r < 2 ^ (N0 - 2)` (`ha`). For odd `r` this holds by definition, since `a` or
`a + r` is even, and otherwise by the periodicity modulo `4`. For `r % 4 = 0` the entry at the row
`3` vanishes by the comparison, in the image of the normalised element of index `r + 4`, of the
residue at the word of the letters of index `r + 1` and `0`, and of index `r + 3` and `0`, with the
coefficient at the letter of index `r / 2 + 1` and `2`. The paper states that the image of the
generator of index `r / 2 + 1` cannot contain the generator of index `r / 4 + 1`; the roles are the
other way round ([Abrashkin 2010, Prop. 5.9][Abrashkin2010]). -/
theorem residueMatrix_band_eq_zero_of_two (hp : p = 2) (hf : PreservesExplicitIdeals hN f)
    (h3 : 3 ≤ N0) (h1 : residueMatrix hN f 1 1 = 1) (hH : NearDiagonalVanishes hN f r)
    (hr : 1 ≤ r) (hrN : r + 2 ≤ p ^ (N0 - 3))
    (hn : r % 4 = 2 → residueMatrix hN f 1 (1 + r) = 0 ∧ residueMatrix hN f 3 (3 + r) = 0)
    (hn' : r % 4 = 0 → residueMatrix hN f 1 (1 + r) = 0) {a : ℕ} (ha : a + r < 2 ^ (N0 - 2)) :
    residueMatrix hN f a (a + r) = 0 := by
  have hP2 := pow_sub_two_eq_mul (p := p) h3
  subst hp
  by_cases hodd : r % 2 = 1
  · by_cases ha2 : 2 ∣ a
    · exact residueMatrix_eq_zero_of_dvd_left hN f ha2 _
    · exact residueMatrix_eq_zero_of_dvd_right hN f _ (by omega)
  -- The entries at the rows `1` and `3` vanish.
  have h13 : residueMatrix hN f 1 (1 + r) = 0 ∧ residueMatrix hN f 3 (3 + r) = 0 := by
    rcases (by omega : r % 4 = 2 ∨ r % 4 = 0) with h4 | h4
    · exact hn h4
    refine ⟨hn' h4, ?_⟩
    obtain ⟨a₀, m₀, hv⟩ := PrimeToPNat.exists_eq_mul_pow (p := 2) (r + 4) (by omega)
    have hm₀ : 2 ≤ m₀ := by
      by_contra h
      have ha₀ := a₀.not_dvd
      have hm2 : m₀ < 2 := by omega
      interval_cases m₀ <;> simp only [pow_zero, pow_one, mul_one] at hv <;> omega
    obtain ⟨b, hb⟩ : ∃ b : PrimeToPNat 2, (b : ℕ) = r / 2 + 1 :=
      ⟨⟨r / 2 + 1, by omega, by omega⟩, rfl⟩
    exact residueMatrix_band_eq_zero_of_linear hf h1 hH hr (v := r + 4) (d := 3) (s := 2)
      (m₀ := m₀) (a₀ := a₀) (a := b) (by omega) (by rw [hv, mul_comm]) (by omega) hm₀
      (by rw [hb, show (2 : ℕ) ^ 2 = 4 by norm_num]; omega) (by omega) (by omega)
      (by omega) (hn' h4) (fun hm ↦ by
        subst hm
        norm_num at hv
        rw [hb]
        exact hH a₀ (r / 2 + 1) (by omega) (by omega) (by omega))
  by_cases ha2 : 2 ∣ a
  · exact residueMatrix_eq_zero_of_dvd_left hN f ha2 _
  rcases (by omega : a % 4 = 1 ∨ a % 4 = 3) with h4 | h4
  · rw [residueMatrix_band_eq_of_modEq_of_two rfl hf h3 h1 hH hr (a' := 1) (by
      unfold Nat.ModEq; omega) ha (by omega)]
    exact h13.1
  · rw [residueMatrix_band_eq_of_modEq_of_two rfl hf h3 h1 hH hr (a' := 3) (by
      unfold Nat.ModEq; omega) ha (by omega)]
    exact h13.2

/-! ## The induction step -/

/-- For `p ≠ 2`, let `f` preserve the explicit ideals (`hf`), with `3 ≤ N0` (`h3`),
`residueMatrix hN f 1 1 = 1` (`h1`), `NearDiagonalVanishes hN f r` (`hH`), `1 ≤ r` (`hr`) and
`r + 2 ≤ p ^ (N0 - 3)` (`hrN`). Suppose that `residueMatrix hN f 1 (1 + r) = 0` if `r` is not `-1`
modulo `p` (`hn1`), and `residueMatrix hN f 2 (2 + r) = 0` if it is (`hn2`). Then
`NearDiagonalVanishes hN f (r + 1)` holds. The paper first excludes the case `r = p ^ (N0 - 3) - 2`,
which is not needed here ([Abrashkin 2010, Prop. 5.9][Abrashkin2010]). -/
theorem NearDiagonalVanishes.succ_of_ne_two (hp : p ≠ 2) (hf : PreservesExplicitIdeals hN f)
    (h3 : 3 ≤ N0) (h1 : residueMatrix hN f 1 1 = 1) (hH : NearDiagonalVanishes hN f r)
    (hr : 1 ≤ r) (hrN : r + 2 ≤ p ^ (N0 - 3))
    (hn1 : ¬(r : ZMod p) = -1 → residueMatrix hN f 1 (1 + r) = 0)
    (hn2 : (r : ZMod p) = -1 → residueMatrix hN f 2 (2 + r) = 0) :
    NearDiagonalVanishes hN f (r + 1) := by
  refine (nearDiagonalVanishes_succ_iff hr).2 ⟨hH, fun a ha ↦ ?_⟩
  by_cases hrp : p ∣ r
  · refine residueMatrix_band_eq_zero_of_ne_two_of_dvd hp hf h3 h1 hH hr hrN hrp
      (hn1 fun h ↦ ?_) ha
    rw [(ZMod.natCast_eq_zero_iff r p).2 hrp] at h
    exact one_ne_zero (neg_eq_zero.1 h.symm)
  · exact residueMatrix_band_eq_zero_of_ne_two_of_not_dvd hp hf h3 h1 hH hr hrN hrp hn1 hn2 ha

/-- For `p = 2`, let `f` preserve the explicit ideals (`hf`), with `3 ≤ N0` (`h3`),
`residueMatrix hN f 1 1 = 1` (`h1`), `NearDiagonalVanishes hN f r` (`hH`), `1 ≤ r` (`hr`) and
`r + 2 ≤ p ^ (N0 - 3)` (`hrN`). Suppose that `residueMatrix hN f 1 (1 + r) = 0` and
`residueMatrix hN f 3 (3 + r) = 0` if `r % 4 = 2` (`hn`), and that
`residueMatrix hN f 1 (1 + r) = 0` if `r % 4 = 0` (`hn'`). Then `NearDiagonalVanishes hN f (r + 1)`
holds ([Abrashkin 2010, Prop. 5.9][Abrashkin2010]). -/
theorem NearDiagonalVanishes.succ_of_two (hp : p = 2) (hf : PreservesExplicitIdeals hN f)
    (h3 : 3 ≤ N0) (h1 : residueMatrix hN f 1 1 = 1) (hH : NearDiagonalVanishes hN f r)
    (hr : 1 ≤ r) (hrN : r + 2 ≤ p ^ (N0 - 3))
    (hn : r % 4 = 2 → residueMatrix hN f 1 (1 + r) = 0 ∧ residueMatrix hN f 3 (3 + r) = 0)
    (hn' : r % 4 = 0 → residueMatrix hN f 1 (1 + r) = 0) :
    NearDiagonalVanishes hN f (r + 1) :=
  (nearDiagonalVanishes_succ_iff hr).2 ⟨hH, fun _ ha ↦
    residueMatrix_band_eq_zero_of_two hp hf h3 h1 hH hr hrN hn hn' (by rwa [hp] at ha)⟩

end LocalFieldReconstruction
