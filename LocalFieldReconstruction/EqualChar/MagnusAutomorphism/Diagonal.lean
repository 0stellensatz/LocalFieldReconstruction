module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.MagnusAutomorphism.GenSource

/-!
# The diagonal coefficients of an automorphism preserving the explicit ideals

Let `p` be a prime, `k` a finite field with `p ^ N0` elements, `hN : Nat.card k = p ^ N0`, and `f` a
`ℤ_[p]`-algebra automorphism of Abrashkin's algebra that preserves the explicit ideals,
`hf : PreservesExplicitIdeals hN f`. This file computes, for the image under the extension of
scalars of `f` of a normalised element `explicitGenNormal hN v γ`, the paper's $F_\gamma (v)$, the
residues at the words of two letters below `v`, in terms of the array `residueArray hN f`, and the
coefficients at the letters, in terms of the array `magnusArray hN f`. Comparing, in the image of
the normalised element of index `v = p ^ s * a`, the word of the letters `DLetter.mk a₁ 0` and
`DLetter.mk a₂ 0` with `a₁ + a₂ = v` and the letter `DLetter.mk a s`, which have the same source,
gives the relation (5.1) of the paper between the diagonal coefficients. From it the diagonal is
determined by its first entry: `residueArray hN f a a 0 = residueMatrix hN f 1 1 ^ (a : ℕ)`
([Abrashkin 2010, Prop. 5.4][Abrashkin2010]).

## Main statements

* `LocalFieldReconstruction.pairResidue_baseChange_explicitGenNormal_of_dvd`,
  `LocalFieldReconstruction.pairResidue_baseChange_explicitGenNormal_of_not_nat`: the residue of the
  image of `explicitGenNormal hN v γ` at a word of two letters below `v`, for `γ = p ^ m₀ * a₀` with
  `1 ≤ m₀` and for `γ` not a natural number, as a sum of products of two entries of
  `residueArray hN f`.
* `LocalFieldReconstruction.dCoeff_mk_baseChange_explicitGenNormal`,
  `LocalFieldReconstruction.dCoeff_mk_baseChange_explicitGenNormal_of_not_nat`: the coefficient of
  that image at a letter, for `γ = p ^ m₀ * a₀` and for `γ` not a natural number.
* `LocalFieldReconstruction.residueArray_mul_residueArray_eq_pow`: the relation (5.1),
  `residueArray hN f a₁ a₁ 0 * residueArray hN f a₂ a₂ 0 = residueArray hN f a a 0 ^ p ^ s` for
  `a₁ + a₂ = p ^ s * a`, `1 ≤ s` and `p ^ s * a ≤ p ^ N0`.
* `LocalFieldReconstruction.residueArray_self_eq_pow_of_ne_two`,
  `LocalFieldReconstruction.residueArray_self_eq_pow_of_two`,
  `LocalFieldReconstruction.residueArray_self_eq_pow`: if `residueMatrix hN f 1 1 ≠ 0`, then
  `residueArray hN f a a 0 = residueMatrix hN f 1 1 ^ (a : ℕ)` for `(a : ℕ) < p ^ (N0 - 1)` and,
  when `p = 2`, for `(a : ℕ) < 2 ^ N0`.
* `LocalFieldReconstruction.residueArray_self_eq_one`,
  `LocalFieldReconstruction.residueArray_self_ne_zero`,
  `LocalFieldReconstruction.residueMatrix_self_eq_one`: in the same range, the diagonal is `1` if
  `residueMatrix hN f 1 1 = 1` ([Abrashkin 2010, Cor. 5.5][Abrashkin2010]), and does not vanish if
  `residueMatrix hN f 1 1 ≠ 0`.

## Implementation notes

* Only the normalised elements themselves are computed, not their Frobenius twists: every relation
  drawn from them compares words whose source is an untwisted normalised element.
* In the image of a quadratic or of a commutator term, the terms of degree two of the images of the
  generators contribute to the words of three letters only. The truncation of
  `explicitGenNormal hN v γ` to the generators of index below `v` disappears from the residues: by
  the triangularity `LocalFieldReconstruction.residueArray_eq_zero_of_lt`, a term with a generator
  of index at least `v` has residue `0` at a word of two letters below `v`.
* The proof of the paper sets $\gamma (a)$ to be
  `residueMatrix hN f a a * (residueMatrix hN f 1 1)⁻¹`; for its relations to hold this must be
  `residueMatrix hN f a a * (residueMatrix hN f 1 1 ^ a)⁻¹`. It then shows
  $\gamma (n) = \gamma (2)^{n - 1}$ for `n < p ^ (N0 - 1)` and deduces $\gamma (2) = 1$ from the
  values at `p - 1` and `p ^ 2 - 1`, the second of which is not in that range when `N0 = 2`. Here
  `residueMatrix hN f n n` is compared with `residueMatrix hN f 1 1 ^ n` directly, by induction on
  `n`, with no quotient and no discrete logarithm, so that no diagonal entry has to be known to be
  non-zero beforehand.
* The induction uses the relation (5.1) in two ways. Say that the diagonal is *known* at `n` when
  `residueMatrix hN f n n = residueMatrix hN f 1 1 ^ n`. For `a₁ + a₂ = p ^ s * a`, the diagonal is
  known at `a` if it is known at `a₁` and `a₂`, since the Frobenius of `k` is injective
  (`LocalFieldReconstruction.residueMatrix_self_eq_pow_of_add`), and it is known at `a₂` if it is
  known at `a₁` and `a` and `residueMatrix hN f 1 1 ≠ 0`
  (`LocalFieldReconstruction.residueMatrix_self_eq_pow_of_add_left`). For `p ≠ 2` the sums
  `1 + (p - 1) = p`, `1 + (p ^ 2 - p - 1) = p * (p - 1)`, `(p ^ 2 - p - 1) + (p + 1) = p ^ 2` and
  `(p - 1) + (p + 1) = p * 2` make it known at `2`. Then let `m` be the largest natural number prime
  to `p` below `n`, which is `n - 1` or `n - 2`: the diagonal is known at `p * m - 1` by
  `1 + (p * m - 1) = p * m`, and at `n` by `(p * m - 1) + (p + 1) = p * n` or by
  `(p * m - 1) + (2 * p + 1) = p * n`; in the second case it is known at `2 * p + 1` by
  `(p - 1) + (2 * p + 1) = p * 3`, or by `2 + 7 = 3 ^ 2` when `p = 3`. For `p = 2` it is known at
  `n` by `1 + n = 2 ^ s * a` with `a < n`.
* For `p = 2` the paper asks `3 ≤ N0`, which is not needed. For `p ≠ 2` it asks `2 ≤ N0`; here the
  range `a < p ^ (N0 - 1)` is empty when `N0 ≤ 1`.
* The hypotheses on the first diagonal entry are stated with `residueMatrix hN f 1 1`, indexed by
  natural numbers, and the induction is run on `residueMatrix hN f n n`.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

namespace LocalFieldReconstruction

open TauCeti (WordSeries)
open TauCeti.WordSeries

variable {p : ℕ} [Fact p.Prime]

local notation "𝕎" => WittVector p

variable {k : Type*} [Field k] [Finite k] [CharP k p] {N0 : ℕ} {hN : Nat.card k = p ^ N0}
  {f : magnusAlgebra p N0 ≃ₐ[ℤ_[p]] magnusAlgebra p N0}

/-! ## The residues of the images of the normalised elements -/

section Computation

variable {v γ : ℚ} {b₁ b₂ : PrimeToPNat p} {ν₁ ν₂ : ZMod N0}

/-- If `f` preserves the explicit ideals, the residue at the word of the letters `DLetter.mk b₁ ν₁`
and `DLetter.mk b₂ ν₂` of the image of `p ^ n * c` times a product of two generators is `0` for
`n ≠ 0`, and for `n = 0` it is `c` times the product of the residues of the coefficients of the
images of the two generators at the two letters. -/
private theorem pairResidue_baseChange_C_mul_D_mul_D (hf : PreservesExplicitIdeals hN f) (n c : ℕ)
    (a₁ a₂ b₁ b₂ : PrimeToPNat p) (n₁ n₂ ν₁ ν₂ : ZMod N0) :
    pairResidue hN (DLetter.mk b₁ ν₁) (DLetter.mk b₂ ν₂) (baseChange hN f.toAlgHom
        (C ((p : 𝕎 k) ^ n * (c : 𝕎 k)) * (D hN a₁ n₁ * D hN a₂ n₂))) =
      if n = 0 then (c : k) * (residueArray hN f a₁ b₁ (ν₁ - n₁) ^ p ^ n₁.val *
        residueArray hN f a₂ b₂ (ν₂ - n₂) ^ p ^ n₂.val) else 0 := by
  rw [map_mul (baseChange hN f.toAlgHom), map_mul (baseChange hN f.toAlgHom), baseChange_C,
    pairResidue_C_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [ite_eq_left rfl, pow_zero, one_mul, pairResidue,
      dCoeff_of_mul_of_mul_of_dCoeff_one hN (dCoeff_one_baseChange_D hf _ _)
        (dCoeff_one_baseChange_D hf _ _),
      dCoeff_baseChange_D hN f a₁ b₁ n₁ ν₁, dCoeff_baseChange_D hN f a₂ b₂ n₂ ν₂,
      WittVector.mul_coeff_zero, WittVector.iterate_frobenius_coeff,
      WittVector.iterate_frobenius_coeff, residueArray, residueArray,
      show ((c : 𝕎 k)).coeff 0 = (c : k) from map_natCast WittVector.constantCoeff c]
  · rw [ite_eq_right hn.ne', WittVector.coeff_p_pow_mul_of_lt _ hn, zero_mul]

/-- Let `f` preserve the explicit ideals, and let `γ = p ^ m₀ * a₀` with `1 ≤ m₀` and `a₀` prime to
`p`. For `b₁ < v` and `b₂ < v`, the residue at the word of the letters `DLetter.mk b₁ ν₁` and
`DLetter.mk b₂ ν₂` of the image of the normalised element `explicitGenNormal hN v γ` under the
extension of scalars of `f` is minus the sum, over the pairs `x.a₁`, `x.a₂` in Z(p) with
`x.a₁ + x.a₂ = γ`, of `x.a₁` times `residueArray hN f x.a₁ b₁ ν₁ * residueArray hN f x.a₂ b₂ ν₂`.
The linear term and the quadratic terms with `x.n ≠ 0` have a coefficient divisible by `p`, and the
terms of degree two of the images of the generators do not contribute to a word of two letters. The
sum runs over all pairs, although `explicitGenNormal hN v γ` only has those below `v`: the others
have `residueArray hN f x.a₁ b₁ ν₁ = 0` or `residueArray hN f x.a₂ b₂ ν₂ = 0`
([Abrashkin 2010, §5.3][Abrashkin2010]). -/
theorem pairResidue_baseChange_explicitGenNormal_of_dvd (hf : PreservesExplicitIdeals hN f)
    (hb₁ : ((b₁ : ℕ) : ℚ) < v) (hb₂ : ((b₂ : ℕ) : ℚ) < v) {m₀ : ℕ} {a₀ : PrimeToPNat p}
    (hm₀ : 1 ≤ m₀) (hγ : γ = (p : ℚ) ^ m₀ * ((a₀ : ℕ) : ℚ)) :
    pairResidue hN (DLetter.mk b₁ ν₁) (DLetter.mk b₂ ν₂)
        (baseChange hN f.toAlgHom (explicitGenNormal hN v γ)) =
      -∑ x ∈ FTerm2.fiber p γ with x.n = 0,
        ((x.a₁ : ℕ) : k) * residueArray hN f x.a₁ b₁ ν₁ * residueArray hN f x.a₂ b₂ ν₂ := by
  subst hγ
  have h3 : (FTerm3.fiber p ((p : ℚ) ^ m₀ * ((a₀ : ℕ) : ℚ))).filter (fun x ↦ x.n₂ < 0 ∧
      ((p : ℚ) ^ x.n₁ * ((x.a₁ : ℕ) : ℚ) < v ∧ (p : ℚ) ^ x.n₁ * ((x.a₂ : ℕ) : ℚ) < v)) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun x hx h ↦ h.1.not_ge ((FTerm3.value_mem_range_natCast_iff x).1
      ⟨p ^ m₀ * a₀, by rw [FTerm3.mem_fiber.1 hx, Nat.cast_mul, Nat.cast_pow]⟩)
  rw [explicitGenNormal, h3, Finset.sum_empty, sub_zero, FTerm1.fiber_pow_mul,
    Finset.sum_singleton, map_sub, map_mul, baseChange_C, map_sum, pairResidue_sub,
    pairResidue_C_mul, WittVector.coeff_p_pow_eq_zero p k (by omega : 0 ≠ m₀), zero_mul, zero_sub,
    neg_inj, pairResidue_finset_sum, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [fTerm2, pairResidue_baseChange_C_mul_D_mul_D hf]
  by_cases hn : x.n = 0
  · have hdvd : p ∣ (x.a₁ : ℕ) + x.a₂ := by
      by_contra h
      exact (by omega : x.n ≠ m₀) ((FTerm2.n_eq_iff_of_value_eq (FTerm2.mem_fiber.1 hx)).2 h)
    rw [ite_eq_left hn, ite_eq_left hn]
    simp only [hn, Nat.cast_zero, sub_zero, ZMod.val_zero, pow_zero, pow_one, one_mul, ← mul_assoc]
    split_ifs with h
    · rfl
    · rcases not_and_or.1 fun h' ↦ h ⟨hdvd, h'⟩ with h₁ | h₂
      · rw [residueArray_eq_zero_of_lt hf (a := x.a₁) (b := b₁)
          (by exact_mod_cast hb₁.trans_le (not_lt.1 h₁)), mul_zero, zero_mul]
      · rw [residueArray_eq_zero_of_lt hf (a := x.a₂) (b := b₂)
          (by exact_mod_cast hb₂.trans_le (not_lt.1 h₂)), mul_zero]
  · rw [ite_eq_right hn, ite_eq_right hn, ite_self]

/-- Let `f` preserve the explicit ideals, and let `γ` be a rational number that is not a natural
number (`hγ`). For `b₁ < v` and `b₂ < v`, the residue at the word of the letters `DLetter.mk b₁ ν₁`
and `DLetter.mk b₂ ν₂` of the image of the normalised element `explicitGenNormal hN v γ` under the
extension of scalars of `f` is minus the sum, over the commutator terms `x` of value `γ` with
`x.n₁ = 0`, of `x.a₁` times the difference of the residues of the two products of the commutator:
the image of the generator of index `x.a₂` and `x.n₂` has residue
`residueArray hN f x.a₂ b₁ (ν₁ - x.n₂) ^ p ^ (x.n₂ : ZMod N0).val` at the letter `DLetter.mk b₁ ν₁`,
and likewise at the letter `DLetter.mk b₂ ν₂`. The commutator terms with `x.n₁ ≠ 0` have a
coefficient divisible by `p`. The sum runs over all terms with `x.n₁ = 0`, although
`explicitGenNormal hN v γ` only has those with `x.a₁ < v` and `x.a₂ < v`: the others have residue
`0` by triangularity ([Abrashkin 2010, §5.3][Abrashkin2010]). -/
theorem pairResidue_baseChange_explicitGenNormal_of_not_nat (hf : PreservesExplicitIdeals hN f)
    (hb₁ : ((b₁ : ℕ) : ℚ) < v) (hb₂ : ((b₂ : ℕ) : ℚ) < v) (hγ : ∀ n : ℕ, γ ≠ n) :
    pairResidue hN (DLetter.mk b₁ ν₁) (DLetter.mk b₂ ν₂)
        (baseChange hN f.toAlgHom (explicitGenNormal hN v γ)) =
      -∑ x ∈ FTerm3.fiber p γ with x.n₁ = 0, ((x.a₁ : ℕ) : k) *
        (residueArray hN f x.a₁ b₁ ν₁ *
            residueArray hN f x.a₂ b₂ (ν₂ - (x.n₂ : ZMod N0)) ^ p ^ (x.n₂ : ZMod N0).val -
          residueArray hN f x.a₂ b₁ (ν₁ - (x.n₂ : ZMod N0)) ^ p ^ (x.n₂ : ZMod N0).val *
            residueArray hN f x.a₁ b₂ ν₂) := by
  have hpr := (Fact.out : p.Prime)
  have hγ' : γ ∉ Set.range (Nat.cast : ℕ → ℚ) := fun ⟨n, hn⟩ ↦ hγ n hn.symm
  rw [explicitGenNormal, FTerm1.fiber_eq_empty_of_not_nat hγ',
    FTerm2.fiber_eq_empty_of_not_nat hγ', Finset.sum_empty, Finset.filter_empty, Finset.sum_empty,
    sub_zero, map_sub, map_zero, pairResidue_sub, pairResidue_zero, zero_sub, neg_inj, map_sum,
    pairResidue_finset_sum, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [fTerm3, mul_sub, map_sub, pairResidue_sub, pairResidue_baseChange_C_mul_D_mul_D hf,
    pairResidue_baseChange_C_mul_D_mul_D hf]
  by_cases hn : x.n₁ = 0
  · rw [ite_eq_left hn, ite_eq_left hn, ite_eq_left hn]
    simp only [hn, Nat.cast_zero, sub_zero, ZMod.val_zero, pow_zero, pow_one, one_mul]
    split_ifs with h
    · rw [mul_sub]
    · have hn₂ : x.n₂ < 0 := by
        have := x.lt
        rw [hn] at this
        exact_mod_cast this
      rcases not_and_or.1 fun h' ↦ h ⟨hn₂, h'⟩ with h₁ | h₂
      · rw [residueArray_eq_zero_of_lt hf (a := x.a₁) (b := b₁)
            (by exact_mod_cast hb₁.trans_le (not_lt.1 h₁)),
          residueArray_eq_zero_of_lt hf (a := x.a₁) (b := b₂)
            (by exact_mod_cast hb₂.trans_le (not_lt.1 h₁)),
          zero_mul, mul_zero, sub_zero, mul_zero]
      · rw [residueArray_eq_zero_of_lt hf (a := x.a₂) (b := b₂)
            (by exact_mod_cast hb₂.trans_le (not_lt.1 h₂)),
          residueArray_eq_zero_of_lt hf (a := x.a₂) (b := b₁)
            (by exact_mod_cast hb₁.trans_le (not_lt.1 h₂)),
          zero_pow (pow_pos hpr.pos _).ne', mul_zero, zero_mul, sub_zero, mul_zero]
  · rw [ite_eq_right hn, ite_eq_right hn, ite_eq_right hn, sub_zero, ite_self]

/-- If `f` preserves the explicit ideals, the image of an element of `filtration 2` under the
extension of scalars of `f` has coefficient `0` at every letter. -/
private theorem dCoeff_of_baseChange_eq_zero (hf : PreservesExplicitIdeals hN f)
    {g : WordSeries (MagnusLetter p N0) (𝕎 k)} (hg : g ∈ filtration 2) (x : DLetter p N0) :
    dCoeff hN (FreeMonoid.of x) (baseChange hN f.toAlgHom g) = 0 := by
  have h : (dEquiv hN).symm (baseChange hN f.toAlgHom g) ∈ filtration 2 :=
    (dEquiv_mem_filtration_iff hN).1 (by
      rw [RingEquiv.apply_symm_apply]
      exact hf.baseChange_mem_filtration hg)
  rw [dCoeff]
  exact (mem_filtration _ _).1 h _ (by simp)

/-- Let `f` preserve the explicit ideals, and let `γ = p ^ m₀ * a₀` with `a₀` prime to `p` (`hγ`).
The coefficient at the letter `DLetter.mk b ν` of the image of the normalised element
`explicitGenNormal hN v γ` under the extension of scalars of `f` is `p ^ m₀ * a₀` times the `m₀`-th
Frobenius twist of `magnusArray hN f a₀ b (ν - m₀)`: only the linear term `p ^ m₀ * a₀` times the
generator of index `a₀` and `m₀` has an image with a coefficient at a letter
([Abrashkin 2010, §5.3][Abrashkin2010]). -/
theorem dCoeff_mk_baseChange_explicitGenNormal (hf : PreservesExplicitIdeals hN f) {m₀ : ℕ}
    {a₀ b : PrimeToPNat p} {ν : ZMod N0} (hγ : γ = (p : ℚ) ^ m₀ * ((a₀ : ℕ) : ℚ)) :
    dCoeff hN (FreeMonoid.of (DLetter.mk b ν))
        (baseChange hN f.toAlgHom (explicitGenNormal hN v γ)) =
      (p : 𝕎 k) ^ m₀ * ((a₀ : ℕ) : 𝕎 k) *
        WittVector.frobenius^[m₀] (magnusArray hN f a₀ b (ν - (m₀ : ZMod N0))) := by
  have h := dCoeff_of_baseChange_eq_zero hf
    (explicitGenNormal_sub_mem_filtration_two hN (v := v) hγ) (DLetter.mk b ν)
  rwa [map_sub, dCoeff_sub, sub_eq_zero, map_mul, baseChange_C, dCoeff_C_mul,
    dCoeff_baseChange_D_natCast] at h

/-- Let `f` preserve the explicit ideals, and let `γ` be a rational number that is not a natural
number (`hγ`). The image of the normalised element `explicitGenNormal hN v γ` under the extension of
scalars of `f` has coefficient `0` at every letter `DLetter.mk b ν`: the element has no linear
term. -/
theorem dCoeff_mk_baseChange_explicitGenNormal_of_not_nat (hf : PreservesExplicitIdeals hN f)
    {b : PrimeToPNat p} {ν : ZMod N0} (hγ : ∀ n : ℕ, γ ≠ n) :
    dCoeff hN (FreeMonoid.of (DLetter.mk b ν))
      (baseChange hN f.toAlgHom (explicitGenNormal hN v γ)) = 0 :=
  dCoeff_of_baseChange_eq_zero hf
    (explicitGenNormal_mem_filtration_two_of_not_nat hN fun ⟨n, hn⟩ ↦ hγ n hn.symm) _

end Computation

/-! ## The relation between the diagonal coefficients -/

/-- Let `f` preserve the explicit ideals, and let `a₁`, `a₂` and `a` be prime to `p` with
`a₁ + a₂ = p ^ s * a`, `1 ≤ s` and `p ^ s * a ≤ p ^ N0`. Then
`residueArray hN f a₁ a₁ 0 * residueArray hN f a₂ a₂ 0 = residueArray hN f a a 0 ^ p ^ s`. In the
image of the normalised element of index `p ^ s * a`, the word of the letters `DLetter.mk a₁ 0` and
`DLetter.mk a₂ 0` and the letter `DLetter.mk a s` have the same source, that element itself, so that
their coefficients, the first divided by minus `a₁` and the second by `p ^ s * a`, have the same
residue; this is the relation (5.1) in the proof of the paper
([Abrashkin 2010, Prop. 5.4][Abrashkin2010]). -/
theorem residueArray_mul_residueArray_eq_pow (hf : PreservesExplicitIdeals hN f)
    {a₁ a₂ a : PrimeToPNat p} {s : ℕ} (hs : 1 ≤ s) (hsum : (a₁ : ℕ) + a₂ = p ^ s * a)
    (hle : p ^ s * (a : ℕ) ≤ p ^ N0) :
    residueArray hN f a₁ a₁ 0 * residueArray hN f a₂ a₂ 0 = residueArray hN f a a 0 ^ p ^ s := by
  have hpr := (Fact.out : p.Prime)
  obtain ⟨v, hv⟩ : ∃ v : ℚ, v = (p : ℚ) ^ s * ((a : ℕ) : ℚ) := ⟨_, rfl⟩
  have hvn : v = ((p ^ s * (a : ℕ) : ℕ) : ℚ) := by rw [hv, Nat.cast_mul, Nat.cast_pow]
  have hsum' : ((a₁ : ℕ) : ℚ) + ((a₂ : ℕ) : ℚ) = v := by rw [hvn, ← hsum, Nat.cast_add]
  have h₁ : (0 : ℚ) < ((a₁ : ℕ) : ℚ) := Nat.cast_pos.2 a₁.coe_pos
  have h₂ : (0 : ℚ) < ((a₂ : ℕ) : ℚ) := Nat.cast_pos.2 a₂.coe_pos
  have hb₁ : ((a₁ : ℕ) : ℚ) < v := by linarith
  have hb₂ : ((a₂ : ℕ) : ℚ) < v := by linarith
  have hv0 : 0 < v := by linarith
  have ha₁ : ((a₁ : ℕ) : k) ≠ 0 := fun h ↦ a₁.not_dvd ((CharP.cast_eq_zero_iff k p _).1 h)
  have ha : ((a : ℕ) : k) ≠ 0 := fun h ↦ a.not_dvd ((CharP.cast_eq_zero_iff k p _).1 h)
  obtain ⟨K, hKv, hK⟩ := exists_finsupp_explicitGenNormal hN hv0
    (hf.baseChange_mem_extendIdeal_explicitIdeal_sup (by exact_mod_cast hv0) le_rfl
      (explicitGenNormal_mem_extendIdeal hN hv0 le_rfl)) (p ^ s * a) (s + 1)
  -- The word of the letters of `a₁` and `a₂`: its only source is the element of index `v`.
  have hq : pairResidue hN (DLetter.mk a₁ 0) (DLetter.mk a₂ 0)
        (baseChange hN f.toAlgHom (explicitGenNormal hN v v)) =
      (K (0, v)).coeff 0 * ((pairSourceValue p N0 a₁ a₂ 0 0 0 v : ℤ) : k) :=
    pairResidue_eq_of_unique hN K hKv hK hb₁ hb₂ ⟨by omega, by omega⟩ (Nat.le_add_left 1 s) (0, v)
      fun m γ hγ hne ↦ pairSourceValue_eq_zero_of_eq hb₁ hb₂ hγ rfl
        (by rw [hvn, distBelow_natCast, mul_one]; exact_mod_cast hle) (by rw [hsum']; exact hne)
  have hsv : pairSourceValue p N0 a₁ a₂ 0 0 0 v = -((a₁ : ℕ) : ℤ) := by
    rw [← hsum']
    exact pairSourceValue_eq_of_eq a₁ a₂ 0
  have hS : ∑ x ∈ FTerm2.fiber p v with x.n = 0,
      ((x.a₁ : ℕ) : k) * residueArray hN f x.a₁ a₁ 0 * residueArray hN f x.a₂ a₂ 0 =
        ((a₁ : ℕ) : k) * residueArray hN f a₁ a₁ 0 * residueArray hN f a₂ a₂ 0 := by
    refine Finset.sum_eq_single_of_mem (⟨a₁, a₂, 0⟩ : FTerm2 p) (Finset.mem_filter.2
      ⟨FTerm2.mem_fiber.2 (by rw [FTerm2.value, pow_zero, one_mul, hsum']), rfl⟩) fun t ht hne ↦ ?_
    obtain ⟨ht, hn⟩ := Finset.mem_filter.1 ht
    rw [FTerm2.mem_fiber, FTerm2.value, hn, pow_zero, one_mul, ← hsum'] at ht
    have ht' : (t.a₁ : ℕ) + t.a₂ = a₁ + a₂ := by exact_mod_cast ht
    rcases Nat.lt_or_ge a₁ t.a₁ with h | h
    · rw [residueArray_eq_zero_of_lt hf h, mul_zero, zero_mul]
    · rcases Nat.lt_or_ge a₂ t.a₂ with h' | h'
      · rw [residueArray_eq_zero_of_lt hf h', mul_zero]
      · have e₁ : (t.a₁ : ℕ) = a₁ := by omega
        have e₂ : (t.a₂ : ℕ) = a₂ := by omega
        exact absurd (FTerm2.ext (PrimeToPNat.ext e₁) (PrimeToPNat.ext e₂) hn) hne
  rw [pairResidue_baseChange_explicitGenNormal_of_dvd hf hb₁ hb₂ hs hv, hS, hsv, Int.cast_neg,
    Int.cast_natCast] at hq
  have hK₁ : (K (0, v)).coeff 0 = residueArray hN f a₁ a₁ 0 * residueArray hN f a₂ a₂ 0 :=
    mul_left_cancel₀ ha₁ (by linear_combination hq)
  -- The letter of `a` and `s`: its coefficient comes from the element of index `v` only.
  have hl := coeff_zero_eq_of_dCoeff_mk hN K hKv hK (a := a) (s := s) (by rw [← hv]; linarith)
    (Nat.le_mul_of_pos_left _ (pow_pos hpr.pos s)) le_rfl (s : ZMod N0)
    (((a : ℕ) : 𝕎 k) * WittVector.frobenius^[s] (magnusArray hN f a a 0)) (by
      rw [dCoeff_mk_baseChange_explicitGenNormal hf hv, sub_self (s : ZMod N0), mul_assoc, sub_self]
      exact zero_mem _)
  rw [sub_self, ← hv, hK₁, WittVector.mul_coeff_zero, WittVector.iterate_frobenius_coeff,
    show (((a : ℕ) : 𝕎 k)).coeff 0 = ((a : ℕ) : k) from
      map_natCast WittVector.constantCoeff _] at hl
  exact (mul_left_cancel₀ ha hl).symm

/-- The relation `LocalFieldReconstruction.residueArray_mul_residueArray_eq_pow` for natural numbers
`a₁`, `a₂` and `a` prime to `p`, in terms of the diagonal of `residueMatrix hN f`. -/
private theorem residueMatrix_mul_residueMatrix_eq_pow (hf : PreservesExplicitIdeals hN f)
    {a₁ a₂ a s : ℕ} (h₁ : ¬p ∣ a₁) (h₂ : ¬p ∣ a₂) (h : ¬p ∣ a) (hs : 1 ≤ s)
    (hsum : a₁ + a₂ = p ^ s * a) (hle : p ^ s * a ≤ p ^ N0) :
    residueMatrix hN f a₁ a₁ * residueMatrix hN f a₂ a₂ = residueMatrix hN f a a ^ p ^ s := by
  have pos : ∀ {n : ℕ}, ¬p ∣ n → 0 < n := fun hn ↦
    Nat.pos_of_ne_zero fun h0 ↦ hn (h0 ▸ dvd_zero p)
  have e₁ : residueMatrix hN f a₁ a₁ = residueArray hN f ⟨a₁, pos h₁, h₁⟩ ⟨a₁, pos h₁, h₁⟩ 0 :=
    residueMatrix_coe hN f ⟨a₁, pos h₁, h₁⟩ ⟨a₁, pos h₁, h₁⟩
  have e₂ : residueMatrix hN f a₂ a₂ = residueArray hN f ⟨a₂, pos h₂, h₂⟩ ⟨a₂, pos h₂, h₂⟩ 0 :=
    residueMatrix_coe hN f ⟨a₂, pos h₂, h₂⟩ ⟨a₂, pos h₂, h₂⟩
  have e : residueMatrix hN f a a = residueArray hN f ⟨a, pos h, h⟩ ⟨a, pos h, h⟩ 0 :=
    residueMatrix_coe hN f ⟨a, pos h, h⟩ ⟨a, pos h, h⟩
  rw [e₁, e₂, e]
  exact residueArray_mul_residueArray_eq_pow hf hs hsum hle

/-! ## The diagonal -/

/-- Let `f` preserve the explicit ideals (`hf`), and let `a₁`, `a₂` and `a` be natural numbers prime
to `p` with `a₁ + a₂ = p ^ s * a`, `1 ≤ s` and `p ^ s * a ≤ p ^ N0`. If
`residueMatrix hN f a₁ a₁ = residueMatrix hN f 1 1 ^ a₁` and
`residueMatrix hN f a₂ a₂ = residueMatrix hN f 1 1 ^ a₂`, then
`residueMatrix hN f a a = residueMatrix hN f 1 1 ^ a`: by the relation
`LocalFieldReconstruction.residueArray_mul_residueArray_eq_pow` the two sides have the same
`p ^ s`-th power, and the Frobenius of `k` is injective. -/
theorem residueMatrix_self_eq_pow_of_add (hf : PreservesExplicitIdeals hN f)
    {a₁ a₂ a s : ℕ} (h₁ : ¬p ∣ a₁) (h₂ : ¬p ∣ a₂) (h : ¬p ∣ a) (hs : 1 ≤ s)
    (hsum : a₁ + a₂ = p ^ s * a) (hle : p ^ s * a ≤ p ^ N0)
    (e₁ : residueMatrix hN f a₁ a₁ = residueMatrix hN f 1 1 ^ a₁)
    (e₂ : residueMatrix hN f a₂ a₂ = residueMatrix hN f 1 1 ^ a₂) :
    residueMatrix hN f a a = residueMatrix hN f 1 1 ^ a := by
  have key := residueMatrix_mul_residueMatrix_eq_pow hf h₁ h₂ h hs hsum hle
  rw [e₁, e₂, ← pow_add, hsum, mul_comm (p ^ s), pow_mul] at key
  refine (iterateFrobenius_inj k p s ?_).symm
  rw [iterateFrobenius_def, iterateFrobenius_def]
  exact key

/-- Let `f` preserve the explicit ideals (`hf`) with `residueMatrix hN f 1 1 ≠ 0` (`hα`), and let
`a₁`, `a₂` and `a` be natural numbers prime to `p` with `a₁ + a₂ = p ^ s * a`, `1 ≤ s` and
`p ^ s * a ≤ p ^ N0`. If `residueMatrix hN f a₁ a₁ = residueMatrix hN f 1 1 ^ a₁` and
`residueMatrix hN f a a = residueMatrix hN f 1 1 ^ a`, then
`residueMatrix hN f a₂ a₂ = residueMatrix hN f 1 1 ^ a₂`: by the relation
`LocalFieldReconstruction.residueArray_mul_residueArray_eq_pow` the two sides have the same product
with `residueMatrix hN f 1 1 ^ a₁`, which is not `0`. -/
theorem residueMatrix_self_eq_pow_of_add_left (hf : PreservesExplicitIdeals hN f)
    (hα : residueMatrix hN f 1 1 ≠ 0) {a₁ a₂ a s : ℕ} (h₁ : ¬p ∣ a₁) (h₂ : ¬p ∣ a₂) (h : ¬p ∣ a)
    (hs : 1 ≤ s) (hsum : a₁ + a₂ = p ^ s * a) (hle : p ^ s * a ≤ p ^ N0)
    (e₁ : residueMatrix hN f a₁ a₁ = residueMatrix hN f 1 1 ^ a₁)
    (e : residueMatrix hN f a a = residueMatrix hN f 1 1 ^ a) :
    residueMatrix hN f a₂ a₂ = residueMatrix hN f 1 1 ^ a₂ := by
  have key := residueMatrix_mul_residueMatrix_eq_pow hf h₁ h₂ h hs hsum hle
  rw [e₁, e, ← pow_mul, mul_comm a, ← hsum, pow_add] at key
  exact mul_left_cancel₀ (pow_ne_zero _ hα) key

/-- For `p ≠ 2`, if `f` preserves the explicit ideals and the entry of `residueMatrix hN f` at `1`,
`1` is not `0`, then its diagonal entry at a natural number `n` prime to `p` with `n < p ^ (N0 - 1)`
is the `n`-th power of the entry at `1`, `1`. -/
private theorem residueMatrix_self_eq_pow_of_ne_two (hp : p ≠ 2)
    (hf : PreservesExplicitIdeals hN f) (hα : residueMatrix hN f 1 1 ≠ 0) {n : ℕ} (hn : ¬p ∣ n)
    (hlt : n < p ^ (N0 - 1)) : residueMatrix hN f n n = residueMatrix hN f 1 1 ^ n := by
  have hpr := (Fact.out : p.Prime)
  have hp3 : 3 ≤ p := by have := hpr.two_le; omega
  have hN1 : N0 - 1 ≠ 0 := fun h ↦ by
    rw [h, pow_zero, Nat.lt_one_iff] at hlt
    exact hn (hlt ▸ dvd_zero p)
  have hpow : p ^ N0 = p * p ^ (N0 - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hpp : p ≤ p ^ (N0 - 1) := Nat.le_self_pow hN1 p
  have hb : ∀ {x : ℕ}, x ≤ p ^ (N0 - 1) → p ^ 1 * x ≤ p ^ N0 := fun hx ↦ by
    rw [pow_one, hpow]
    exact Nat.mul_le_mul_left p hx
  have hb2 : p ^ 2 * 1 ≤ p ^ N0 := by
    rw [mul_one, hpow, pow_two]
    exact Nat.mul_le_mul_left p hpp
  have hd : ∀ {x m : ℕ}, x = p * m + 1 → ¬p ∣ x := fun hx h ↦
    hpr.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right p _)).1 (hx ▸ h))
  have hd' : ∀ {x m : ℕ}, x + 1 = p * m → ¬p ∣ x := fun hx h ↦
    hpr.not_dvd_one ((Nat.dvd_add_right h).1 (hx ▸ dvd_mul_right p _))
  obtain ⟨c, hc⟩ : ∃ c, c + 1 = p := ⟨p - 1, by omega⟩
  obtain ⟨e, he⟩ : ∃ e, e + 1 = p * c :=
    ⟨p * c - 1, Nat.sub_add_cancel (Nat.mul_pos hpr.pos (by omega))⟩
  have hpc : p * c + p = p * p := by rw [← hc]; ring
  have hdc : ¬p ∣ c := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hd2 : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt two_pos (by omega)
  have P1 : residueMatrix hN f 1 1 = residueMatrix hN f 1 1 ^ 1 := (pow_one _).symm
  -- The diagonal entries at `p - 1`, `p ^ 2 - p - 1`, `p + 1` and `2`.
  have Pc := residueMatrix_self_eq_pow_of_add_left hf hα (a₁ := 1) (a₂ := c) (a := 1) (s := 1)
    hpr.not_dvd_one hdc hpr.not_dvd_one le_rfl (by rw [pow_one]; omega) (hb (by omega)) P1 P1
  have Pe := residueMatrix_self_eq_pow_of_add_left hf hα (a₁ := 1) (a₂ := e) (a := c) (s := 1)
    hpr.not_dvd_one (hd' he) hdc le_rfl (by rw [pow_one]; omega) (hb (by omega)) P1 Pc
  have Pp := residueMatrix_self_eq_pow_of_add_left hf hα (a₁ := e) (a₂ := p + 1) (a := 1) (s := 2)
    (hd' he) (hd (m := 1) (by omega)) hpr.not_dvd_one one_le_two
    (by rw [pow_two, mul_one]; omega) hb2 Pe P1
  have P2 := residueMatrix_self_eq_pow_of_add hf (a₁ := c) (a₂ := p + 1) (a := 2) (s := 1)
    hdc (hd (m := 1) (by omega)) hd2 le_rfl (by rw [pow_one]; omega) (hb (by omega)) Pc Pp
  -- From the entry at `m`, the entry at `p * m - 1`.
  have step : ∀ {m : ℕ}, 0 < m → ¬p ∣ m → m ≤ p ^ (N0 - 1) →
      residueMatrix hN f m m = residueMatrix hN f 1 1 ^ m →
      ∃ u, u + 1 = p * m ∧ ¬p ∣ u ∧ residueMatrix hN f u u = residueMatrix hN f 1 1 ^ u := by
    intro m hm0 hm hmle Pm
    obtain ⟨u, hu⟩ : ∃ u, u + 1 = p * m := ⟨p * m - 1, Nat.sub_add_cancel (Nat.mul_pos hpr.pos hm0)⟩
    exact ⟨u, hu, hd' hu, residueMatrix_self_eq_pow_of_add_left hf hα (a₁ := 1) (a₂ := u)
      (a := m) (s := 1) hpr.not_dvd_one (hd' hu) hm le_rfl (by rw [pow_one]; omega) (hb hmle) P1 Pm⟩
  have key : ∀ m : ℕ, ¬p ∣ m → m < p ^ (N0 - 1) →
      residueMatrix hN f m m = residueMatrix hN f 1 1 ^ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm hmlt
      have hm0 : m ≠ 0 := fun h0 ↦ hm (h0 ▸ dvd_zero p)
      rcases Nat.lt_or_ge m 3 with h3 | h3
      · obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
        exacts [P1, P2]
      · by_cases hdiv : p ∣ m - 1
        · -- The element of Z(p) before `m` is `m - 2`.
          obtain ⟨n', rfl⟩ : ∃ n', m = n' + 2 := ⟨m - 2, by omega⟩
          obtain ⟨q, hq⟩ : p ∣ n' + 1 := hdiv
          have hpn : p ≤ n' + 1 := Nat.le_of_dvd n'.succ_pos ⟨q, hq⟩
          obtain ⟨u, hu, hdu, Pu⟩ := step (by omega) (hd' hq) (by omega)
            (ih n' (by omega) (hd' hq) (by omega))
          have P2p : residueMatrix hN f (2 * p + 1) (2 * p + 1) =
              residueMatrix hN f 1 1 ^ (2 * p + 1) := by
            by_cases h3' : p = 3
            · exact residueMatrix_self_eq_pow_of_add_left hf hα (a₁ := 2) (a₂ := 2 * p + 1)
                (a := 1) (s := 2) hd2 (hd (m := 2) (by omega)) hpr.not_dvd_one one_le_two
                (by norm_num [h3']) hb2 P2 P1
            · have hd3 : ¬p ∣ 3 := fun h ↦
                h3' ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_three).1 h)
              exact residueMatrix_self_eq_pow_of_add_left hf hα (a₁ := c) (a₂ := 2 * p + 1)
                (a := 3) (s := 1) hdc (hd (m := 2) (by omega)) hd3 le_rfl
                (by rw [pow_one]; omega) (hb (by omega)) Pc (ih 3 (by omega) hd3 (by omega))
          exact residueMatrix_self_eq_pow_of_add hf (a₁ := u) (a₂ := 2 * p + 1) (a := n' + 2)
            (s := 1) hdu (hd (m := 2) (by omega)) hm le_rfl
            (by rw [pow_one, mul_add]; omega) (hb hmlt.le) Pu P2p
        · -- The element of Z(p) before `m` is `m - 1`.
          obtain ⟨n', rfl⟩ : ∃ n', m = n' + 1 := ⟨m - 1, by omega⟩
          rw [Nat.add_sub_cancel] at hdiv
          obtain ⟨u, hu, hdu, Pu⟩ := step (by omega) hdiv (by omega)
            (ih n' (by omega) hdiv (by omega))
          exact residueMatrix_self_eq_pow_of_add hf (a₁ := u) (a₂ := p + 1) (a := n' + 1)
            (s := 1) hdu (hd (m := 1) (by omega)) hm le_rfl
            (by rw [pow_one, mul_add, mul_one]; omega) (hb hmlt.le) Pu Pp
  exact key n hn hlt

/-- For `p = 2`, if `f` preserves the explicit ideals and the entry of `residueMatrix hN f` at `1`,
`1` is not `0`, then its diagonal entry at a natural number `n` prime to `p` with `n < p ^ N0` is
the `n`-th power of the entry at `1`, `1`. -/
private theorem residueMatrix_self_eq_pow_of_two (hp : p = 2) (hf : PreservesExplicitIdeals hN f)
    (hα : residueMatrix hN f 1 1 ≠ 0) (n : ℕ) (hn : ¬p ∣ n) (hlt : n < p ^ N0) :
    residueMatrix hN f n n = residueMatrix hN f 1 1 ^ n := by
  have hpr := (Fact.out : p.Prime)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h1 : n = 1
    · rw [h1, pow_one]
    · obtain ⟨⟨m, hm0, hm⟩, s, hns⟩ := PrimeToPNat.exists_eq_mul_pow p (n + 1) n.succ_ne_zero
      have hns : n + 1 = m * p ^ s := hns
      have hn2 : ¬2 ∣ n := hp ▸ hn
      have hm2 : ¬2 ∣ m := hp ▸ hm
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · rw [pow_zero, mul_one] at hns
        omega
      · have h2 : m * 2 ≤ m * p ^ s :=
          Nat.mul_le_mul_left m (hpr.two_le.trans (Nat.le_self_pow hs.ne' p))
        have hmn : m < n := by omega
        exact residueMatrix_self_eq_pow_of_add_left hf hα (a₁ := 1) (a₂ := n) (a := m) (s := s)
          hpr.not_dvd_one hn hm hs (by rw [mul_comm, ← hns, add_comm])
          (by rw [mul_comm, ← hns]; omega) (pow_one _).symm (ih m hmn hm (hmn.trans hlt))

/-- For `p ≠ 2`, if `f` preserves the explicit ideals (`hf`) and `residueMatrix hN f 1 1 ≠ 0`
(`hα`), then `residueArray hN f a a 0 = residueMatrix hN f 1 1 ^ (a : ℕ)` for every `a` prime to `p`
with `(a : ℕ) < p ^ (N0 - 1)`: the diagonal coefficients of `f` are the powers of the first. The
paper also asks `2 ≤ N0`; for `N0 ≤ 1` no `a` is in the range. Its proof divides the diagonal
coefficient at `a` by the first one, where it must divide by the `a`-th power of the first one
([Abrashkin 2010, Prop. 5.4][Abrashkin2010]). -/
theorem residueArray_self_eq_pow_of_ne_two (hp : p ≠ 2) (hf : PreservesExplicitIdeals hN f)
    (hα : residueMatrix hN f 1 1 ≠ 0) {a : PrimeToPNat p} (ha : (a : ℕ) < p ^ (N0 - 1)) :
    residueArray hN f a a 0 = residueMatrix hN f 1 1 ^ (a : ℕ) := by
  rw [← residueMatrix_coe]
  exact residueMatrix_self_eq_pow_of_ne_two hp hf hα a.not_dvd ha

/-- For `p = 2`, if `f` preserves the explicit ideals (`hf`) and `residueMatrix hN f 1 1 ≠ 0`
(`hα`), then `residueArray hN f a a 0 = residueMatrix hN f 1 1 ^ (a : ℕ)` for every odd `a` with
`(a : ℕ) < 2 ^ N0`. The paper also asks `3 ≤ N0`, which is not needed
([Abrashkin 2010, Prop. 5.4][Abrashkin2010]). -/
theorem residueArray_self_eq_pow_of_two (hp : p = 2) (hf : PreservesExplicitIdeals hN f)
    (hα : residueMatrix hN f 1 1 ≠ 0) {a : PrimeToPNat p} (ha : (a : ℕ) < 2 ^ N0) :
    residueArray hN f a a 0 = residueMatrix hN f 1 1 ^ (a : ℕ) := by
  rw [← residueMatrix_coe]
  exact residueMatrix_self_eq_pow_of_two hp hf hα _ a.not_dvd (ha.trans_eq (by rw [hp]))

variable {a : PrimeToPNat p}

/-- If `f` preserves the explicit ideals (`hf`) and `residueMatrix hN f 1 1 ≠ 0` (`hα`), then
`residueArray hN f a a 0 = residueMatrix hN f 1 1 ^ (a : ℕ)` for every `a` prime to `p` with
`(a : ℕ) < p ^ (N0 - 1)`, or with `p = 2` and `(a : ℕ) < 2 ^ N0` (`ha`)
([Abrashkin 2010, Prop. 5.4][Abrashkin2010]). -/
theorem residueArray_self_eq_pow (hf : PreservesExplicitIdeals hN f)
    (hα : residueMatrix hN f 1 1 ≠ 0)
    (ha : (a : ℕ) < p ^ (N0 - 1) ∨ (p = 2 ∧ (a : ℕ) < 2 ^ N0)) :
    residueArray hN f a a 0 = residueMatrix hN f 1 1 ^ (a : ℕ) := by
  by_cases hp : p = 2
  · refine residueArray_self_eq_pow_of_two hp hf hα ?_
    rcases ha with h | h
    · exact h.trans_le (by rw [hp]; exact Nat.pow_le_pow_right two_pos (Nat.sub_le N0 1))
    · exact h.2
  · exact residueArray_self_eq_pow_of_ne_two hp hf hα (ha.resolve_right fun h ↦ hp h.1)

/-- If `f` preserves the explicit ideals (`hf`) and `residueMatrix hN f 1 1 = 1` (`h1`), then
`residueArray hN f a a 0 = 1` for every `a` prime to `p` with `(a : ℕ) < p ^ (N0 - 1)`, or with
`p = 2` and `(a : ℕ) < 2 ^ N0` (`ha`) ([Abrashkin 2010, Cor. 5.5][Abrashkin2010]). -/
theorem residueArray_self_eq_one (hf : PreservesExplicitIdeals hN f)
    (h1 : residueMatrix hN f 1 1 = 1)
    (ha : (a : ℕ) < p ^ (N0 - 1) ∨ (p = 2 ∧ (a : ℕ) < 2 ^ N0)) :
    residueArray hN f a a 0 = 1 := by
  rw [residueArray_self_eq_pow hf (by rw [h1]; exact one_ne_zero) ha, h1, one_pow]

/-- If `f` preserves the explicit ideals (`hf`) and `residueMatrix hN f 1 1 ≠ 0` (`hα`), then
`residueArray hN f a a 0 ≠ 0` for every `a` prime to `p` with `(a : ℕ) < p ^ (N0 - 1)`, or with
`p = 2` and `(a : ℕ) < 2 ^ N0` (`ha`). Nothing is asserted outside this range: the relation between
the diagonal coefficients is only available for the sums that are at most `p ^ N0`. -/
theorem residueArray_self_ne_zero (hf : PreservesExplicitIdeals hN f)
    (hα : residueMatrix hN f 1 1 ≠ 0)
    (ha : (a : ℕ) < p ^ (N0 - 1) ∨ (p = 2 ∧ (a : ℕ) < 2 ^ N0)) :
    residueArray hN f a a 0 ≠ 0 := by
  rw [residueArray_self_eq_pow hf hα ha]
  exact pow_ne_zero _ hα

/-- If `f` preserves the explicit ideals (`hf`) and `residueMatrix hN f 1 1 = 1` (`h1`), then
`residueMatrix hN f a a = 1` for every positive natural number `a` prime to `p` with
`a < p ^ (N0 - 1)`, or with `p = 2` and `a < 2 ^ N0` (`ha`)
([Abrashkin 2010, Cor. 5.5][Abrashkin2010]). -/
theorem residueMatrix_self_eq_one (hf : PreservesExplicitIdeals hN f)
    (h1 : residueMatrix hN f 1 1 = 1) {a : ℕ} (ha₀ : 0 < a) (hpa : ¬p ∣ a)
    (ha : a < p ^ (N0 - 1) ∨ (p = 2 ∧ a < 2 ^ N0)) : residueMatrix hN f a a = 1 :=
  (residueMatrix_coe hN f ⟨a, ha₀, hpa⟩ ⟨a, ha₀, hpa⟩).trans (residueArray_self_eq_one hf h1 ha)

end LocalFieldReconstruction
