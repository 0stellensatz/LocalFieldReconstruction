module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.Magnus.Descent

/-!
# The generators `D hN a n` of Abrashkin's algebra and its finite levels

Let `p` be a prime and `k` a finite field with `p ^ N0` elements, `hN : Nat.card k = p ^ N0`. The
extension of scalars to `𝕎 k` of Abrashkin's algebra A, the word series
`WordSeries (MagnusLetter p N0) (𝕎 k)`, has the pro-free generators `D hN a n`, for `a` in Z(p) and
`n : ZMod N0`, and `X MagnusLetter.zero`: `D hN a n` is the sum over `r` of
`C (WittVector.frobenius^[n.val] (traceBasis hN r)) * X (MagnusLetter.mk a r)`
([Abrashkin 2010, §1.2][Abrashkin2010]). This file makes the change of variables an isomorphism
`dEquiv hN` from the word series in the letters `DLetter p N0` (the letters `DLetter.mk a n` and
`DLetter.zero`), a block-diagonal linear substitution whose inverse is given by `traceDualBasis hN`.
The coefficientwise Frobenius raises the index `n` by one, and becomes the Frobenius of the
coefficients followed by the shift `DLetter.shift` of the letters. The coefficients in the new
letters are `dCoeff hN w g`.

The finite level `levelRing C M n`, the power series in the generators `D hN a n` with `a ≤ C` and
in `X MagnusLetter.zero` with coefficients in the Witt vectors of length `M`, modulo the `n`-th
power of their augmentation ideal, is the quotient of the word series in the letters of `dLevel C`
with coefficients in `𝕎 k ⧸ WittVector.wittKer p k M` by `filtration n`; the paper's working object
$B_k$ is `levelRing C (M + 1) 3`. It carries the Frobenius `levelSigma`, and `toLevelRing hN C M n`
maps the word series over `𝕎 k` onto it, with kernel the level ideal in the letters of level at most
`C`. Its elements fixed by `levelSigma` are the images of A.

## Main definitions

* `LocalFieldReconstruction.DLetter p N0`, `LocalFieldReconstruction.DLetter.shift`,
  `LocalFieldReconstruction.dLevel C`: the letters of the generators `D hN a n`, their shift, and
  those of level at most `C`.
* `LocalFieldReconstruction.dEquiv hN`: the change of variables.
* `LocalFieldReconstruction.D hN a n`, `LocalFieldReconstruction.D0n hN n`: the generators, and the
  multiples of the generator `X MagnusLetter.zero` by Frobenius iterates of `traceOne`.
* `LocalFieldReconstruction.dCoeff hN w g`: the coefficients in the letters `DLetter p N0`.
* `LocalFieldReconstruction.levelRing C M n`, `LocalFieldReconstruction.levelSigma`,
  `LocalFieldReconstruction.toLevelRing hN C M n`: the finite levels, their Frobenius and the
  projections onto them, and `LocalFieldReconstruction.levelRingBase hN C M n`, the inclusion of the
  finite quotients of A.

## Main statements

* `LocalFieldReconstruction.D_eq_sum`, `LocalFieldReconstruction.X_eq_sum_D`,
  `LocalFieldReconstruction.dEquiv_X_zero`: the generators in the letters of A and back.
* `LocalFieldReconstruction.coeffFrobenius_D`, `LocalFieldReconstruction.coeffFrobenius_dEquiv`: the
  Frobenius raises the index of `D hN a n`.
* `LocalFieldReconstruction.dEquiv_mem_filtration_iff`,
  `LocalFieldReconstruction.comap_dEquiv_levelIdeal`: the change of variables keeps the filtration
  and the level ideals.
* `LocalFieldReconstruction.dCoeff_of_mk`, `LocalFieldReconstruction.dCoeff_of_zero`,
  `LocalFieldReconstruction.dCoeff_coeffFrobenius`: the coefficients at one letter, and their
  symmetry under the Frobenius.
* `LocalFieldReconstruction.ker_toLevelRing`, `LocalFieldReconstruction.toLevelRing_coeffFrobenius`,
  `LocalFieldReconstruction.levelRingBase_injective`: the finite levels as quotients.
* `LocalFieldReconstruction.iterate_levelSigma`, `LocalFieldReconstruction.levelSigma_eq_self_iff`:
  the `N0`-th iterate of the Frobenius at a finite level is the identity, and its fixed elements.

## Notation

* `𝕎 R`: the Witt vectors `WittVector p R`, as a local notation.

## Implementation notes

* A is defined on the letters `MagnusLetter p N0`, whose `X (MagnusLetter.mk a r)` are the paper's
  $D_a^{(r)}$, so that it is pro-free over `ℤ_[p]` by definition and the coefficientwise Frobenius
  fixes its letters. The generators `D hN a n` are elements of the extension of scalars, and the
  letters `DLetter p N0` are a second set of letters of it, through `dEquiv hN`. The index `n` lies
  in `ZMod N0`, not in `Fin N0`, so that the shift `n ↦ n + 1` is additive.
* The paper's $D_{0n}$, here `D0n hN n`, are multiples of the generator `X MagnusLetter.zero` by
  units of `𝕎 k`, Frobenius iterates of `traceOne`, and not further generators: `D0n hN n` is an
  element, and the paper's $D_0$ is the letter `DLetter.zero`, sent by `dEquiv hN` to
  `X MagnusLetter.zero`.
* The coefficients of the finite levels, the Witt vectors of length `M`, are realized as
  `𝕎 k ⧸ WittVector.wittKer p k M`, not as the truncated Witt vectors, which carry no Frobenius in
  Mathlib; the quotient inherits it as `levelCoeffFrobenius M`. A finite level always contains the
  letter `DLetter.zero`.
* The Frobenius at a finite level is not coefficientwise in the letters `DLetter p N0`, since it
  shifts them, so the descent `levelSigma_eq_self_iff` is proved in the letters of A, through
  `toLevelRing hN C M n`.
* Four statements take an instance `[NeZero N0]`, which `neZero_N0 hN` provides:
  `dEquiv_symm_X_mk` and `X_eq_sum_D`, which sum over `ZMod N0`, and `finite_dLevel` and
  `instFiniteLevelRing`, which need `N0 ≠ 0` and have no `hN` to obtain it from. The others obtain
  it from `hN` in their proofs.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

namespace LocalFieldReconstruction

open Function
open TauCeti (WordSeries)
open TauCeti.WordSeries

/-! ## The letters `DLetter p N0` of the generators -/

/-- The letters of the generators of the extension of scalars of Abrashkin's algebra: a letter
`DLetter.mk a n` for each `a` in Z(p) and `n : ZMod N0`, that of the generator `D` at `a` and `n`,
and the letter `DLetter.zero`, that of the generator `X MagnusLetter.zero`
([Abrashkin 2010, §1.2][Abrashkin2010]). -/
abbrev DLetter (p N0 : ℕ) : Type := PrimeToPNat p × ZMod N0 ⊕ Unit

namespace DLetter

variable {p N0 : ℕ}

/-- The letter of the generator `D` at `a` and `n`, for `a` in Z(p) and `n : ZMod N0`. -/
@[match_pattern]
abbrev mk (a : PrimeToPNat p) (n : ZMod N0) : DLetter p N0 := Sum.inl (a, n)

/-- The letter of the generator `X MagnusLetter.zero`. -/
@[match_pattern]
abbrev zero : DLetter p N0 := Sum.inr ()

/-- The shift of the letters, taking `DLetter.mk a n` to `DLetter.mk a (n + 1)` and fixing
`DLetter.zero`: the action of the paper's σ on the generators
([Abrashkin 2010, §1.2][Abrashkin2010]). -/
def shift : DLetter p N0 ≃ DLetter p N0 where
  toFun
    | Sum.inl (a, n) => Sum.inl (a, n + 1)
    | Sum.inr u => Sum.inr u
  invFun
    | Sum.inl (a, n) => Sum.inl (a, n - 1)
    | Sum.inr u => Sum.inr u
  left_inv := by rintro (⟨a, n⟩ | u) <;> simp
  right_inv := by rintro (⟨a, n⟩ | u) <;> simp

/-- The shift raises the index of `DLetter.mk a n` by one. -/
@[simp]
theorem shift_mk (a : PrimeToPNat p) (n : ZMod N0) : shift (mk a n) = mk a (n + 1) :=
  rfl

/-- The shift fixes `DLetter.zero`. -/
@[simp]
theorem shift_zero : shift (zero : DLetter p N0) = zero :=
  rfl

/-- The inverse of the shift lowers the index of `DLetter.mk a n` by one. -/
@[simp]
theorem shift_symm_mk (a : PrimeToPNat p) (n : ZMod N0) : shift.symm (mk a n) = mk a (n - 1) :=
  rfl

end DLetter

section Letters

variable {p N0 : ℕ}

/-- The letters of level at most `C`: the letters `DLetter.mk a n` with `(a : ℕ) ≤ C`, and the
letter `DLetter.zero`. -/
def dLevel (C : ℕ) : Set (DLetter p N0) :=
  {x | Sum.elim (fun an ↦ (an.1 : ℕ) ≤ C) (fun _ ↦ True) x}

/-- `DLetter.mk a n` is a letter of level at most `C` if and only if `(a : ℕ) ≤ C`. -/
@[simp]
theorem mk_mem_dLevel {C : ℕ} {a : PrimeToPNat p} {n : ZMod N0} :
    DLetter.mk a n ∈ dLevel C ↔ (a : ℕ) ≤ C :=
  Iff.rfl

/-- `DLetter.zero` is a letter of every level. -/
@[simp]
theorem zero_mem_dLevel (C : ℕ) : (DLetter.zero : DLetter p N0) ∈ dLevel C :=
  trivial

/-- The letters of level at most `C` grow with `C`. -/
theorem dLevel_mono : Monotone (dLevel (p := p) (N0 := N0)) := by
  rintro C C' h (⟨a, n⟩ | u) hx
  · exact le_trans hx h
  · trivial

/-- There are finitely many letters of level at most `C`. -/
theorem finite_dLevel [NeZero N0] (C : ℕ) : (dLevel (p := p) (N0 := N0) C).Finite := by
  refine ((((PrimeToPNat.finite_setOf_le p C).prod (Set.finite_univ (α := ZMod N0))).image
    Sum.inl).union (Set.finite_range (Sum.inr : Unit → DLetter p N0))).subset ?_
  rintro (⟨a, n⟩ | u) hx
  · exact Or.inl ⟨(a, n), ⟨hx, trivial⟩, rfl⟩
  · exact Or.inr ⟨u, rfl⟩

/-- The levels are stable under the shift. -/
@[simp]
theorem shift_mem_dLevel_iff {C : ℕ} {x : DLetter p N0} :
    DLetter.shift x ∈ dLevel C ↔ x ∈ dLevel C := by
  rcases x with ⟨a, n⟩ | ⟨⟨⟩⟩ <;> exact Iff.rfl

/-- The shift of the letters of level at most `C`. -/
def dLevelShift (C : ℕ) : dLevel (p := p) (N0 := N0) C ≃ dLevel (p := p) (N0 := N0) C :=
  DLetter.shift.subtypeEquiv fun _ ↦ shift_mem_dLevel_iff.symm

/-- `dLevelShift C` is the shift on the underlying letters. -/
@[simp]
theorem coe_dLevelShift (C : ℕ) (x : dLevel (p := p) (N0 := N0) C) :
    (dLevelShift C x : DLetter p N0) = DLetter.shift x :=
  rfl

/-- The finite sum of a function on the letters `DLetter p N0` vanishing outside the letters
`DLetter.mk a n`, for one `a`, is its sum over these letters. -/
private theorem finsum_dLetter [NeZero N0] {R : Type*} [AddCommMonoid R] (a : PrimeToPNat p)
    {f : DLetter p N0 → R} (hf : ∀ y, f y ≠ 0 → ∃ n, y = DLetter.mk a n) :
    ∑ᶠ y, f y = ∑ n, f (DLetter.mk a n) := by
  have hinj : Injective (DLetter.mk (p := p) (N0 := N0) a) := fun n m h ↦
    (Prod.ext_iff.1 (Sum.inl_injective h)).2
  have hsub : support f ⊆ (Finset.univ.map ⟨_, hinj⟩ : Finset (DLetter p N0)) := fun y hy ↦ by
    obtain ⟨n, rfl⟩ := hf y hy
    exact Finset.mem_map_of_mem _ (Finset.mem_univ n)
  rw [finsum_eq_sum_of_support_subset f hsub, Finset.sum_map]
  rfl

/-- The finite sum of a function on the letters `MagnusLetter p N0` vanishing outside the letters
`MagnusLetter.mk a r`, for one `a`, is its sum over these letters. -/
private theorem finsum_magnusLetter {R : Type*} [AddCommMonoid R] (a : PrimeToPNat p)
    {f : MagnusLetter p N0 → R} (hf : ∀ x, f x ≠ 0 → ∃ r, x = MagnusLetter.mk a r) :
    ∑ᶠ x, f x = ∑ r, f (MagnusLetter.mk a r) := by
  have hinj : Injective (MagnusLetter.mk (p := p) (N0 := N0) a) := fun r s h ↦
    (MagnusLetter.mk_inj.1 h).2
  have hsub : support f ⊆ (Finset.univ.map ⟨_, hinj⟩ : Finset (MagnusLetter p N0)) := fun x hx ↦ by
    obtain ⟨r, rfl⟩ := hf x hx
    exact Finset.mem_map_of_mem _ (Finset.mem_univ r)
  rw [finsum_eq_sum_of_support_subset f hsub, Finset.sum_map]
  rfl

/-- A sum over the finitely many nonzero entries of a row of a matrix is a finite sum. -/
private theorem sum_toFinset_mul_eq_finsum {ι κ R : Type*} [CommRing R] {m : ι → κ → R}
    (hm : ∀ x, {y | m x y ≠ 0}.Finite) (x : ι) (F : κ → R) :
    ∑ y ∈ (hm x).toFinset, m x y * F y = ∑ᶠ y, m x y * F y :=
  (finsum_eq_sum_of_support_subset _ fun _ hy ↦ (hm x).mem_toFinset.2 (left_ne_zero_of_mul hy)).symm

end Letters

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕎" => WittVector p

/-! ## The change of variables -/

section Change

variable {k : Type*} [Field k] [Finite k] [CharP k p] {N0 : ℕ} (hN : Nat.card k = p ^ N0)

/-- `WittVector.frobenius^[n.val]`, followed by the Frobenius, is
`WittVector.frobenius^[(n + 1).val]`. -/
private theorem frobenius_iterate_val (hN : Nat.card k = p ^ N0) (n : ZMod N0) (x : 𝕎 k) :
    WittVector.frobenius (WittVector.frobenius^[n.val] x) =
      WittVector.frobenius^[(n + 1).val] x := by
  have := neZero_N0 hN
  have h := congrFun (iterate_frobenius_eq_iterate_val hN (n.val + 1)) x
  rw [iterate_succ_apply', Nat.cast_succ, ZMod.natCast_zmod_val] at h
  exact h

/-- The sum over `n : ZMod N0` of the `WittVector.frobenius^[n.val] x` is the trace of `x`. -/
private theorem sum_iterate_frobenius_val [NeZero N0] (x : 𝕎 k) :
    ∑ n : ZMod N0, WittVector.frobenius^[n.val] x =
      algebraMap ℤ_[p] (𝕎 k) (WittVector.trace hN x) := by
  rw [WittVector.algebraMap_trace]
  exact Finset.sum_nbij' ZMod.val (fun j ↦ (j : ZMod N0))
    (fun n _ ↦ Finset.mem_range.2 (ZMod.val_lt n)) (fun _ _ ↦ Finset.mem_univ _)
    (fun n _ ↦ ZMod.natCast_zmod_val n) (fun j hj ↦ ZMod.val_cast_of_lt (Finset.mem_range.1 hj))
    fun _ _ ↦ rfl

/-- The matrix of the change of variables: the entry at `MagnusLetter.mk a r` and `DLetter.mk b n`
is `WittVector.frobenius^[n.val] (traceBasis hN r)` if `a = b` and `0` otherwise, the entry at
`MagnusLetter.zero` and `DLetter.zero` is `1`, and the others are `0`. -/
def dMatrix (hN : Nat.card k = p ^ N0) : MagnusLetter p N0 → DLetter p N0 → 𝕎 k
  | Sum.inl (a, r), Sum.inl (b, n) =>
    if a = b then WittVector.frobenius^[n.val] (traceBasis hN r) else 0
  | Sum.inl _, Sum.inr _ => 0
  | Sum.inr _, Sum.inl _ => 0
  | Sum.inr _, Sum.inr _ => 1

/-- The matrix of the inverse change of variables: the entry at `DLetter.mk a n` and
`MagnusLetter.mk b r` is `WittVector.frobenius^[n.val] (traceDualBasis hN r)` if `a = b` and `0`
otherwise, the entry at `DLetter.zero` and `MagnusLetter.zero` is `1`, and the others are `0`. -/
def dInvMatrix (hN : Nat.card k = p ^ N0) : DLetter p N0 → MagnusLetter p N0 → 𝕎 k
  | Sum.inl (a, n), Sum.inl (b, r) =>
    if a = b then WittVector.frobenius^[n.val] (traceDualBasis hN r) else 0
  | Sum.inl _, Sum.inr _ => 0
  | Sum.inr _, Sum.inl _ => 0
  | Sum.inr _, Sum.inr _ => 1

/-- The entries of `dMatrix hN` in the blocks of the letters `MagnusLetter.mk a r`. -/
@[simp]
theorem dMatrix_mk_mk (a b : PrimeToPNat p) (r : Fin N0) (n : ZMod N0) :
    dMatrix hN (MagnusLetter.mk a r) (DLetter.mk b n) =
      if a = b then WittVector.frobenius^[n.val] (traceBasis hN r) else 0 :=
  rfl

/-- The entry of `dMatrix hN` at `MagnusLetter.zero` and `DLetter.zero` is `1`. -/
@[simp]
theorem dMatrix_zero_zero : dMatrix hN MagnusLetter.zero DLetter.zero = 1 :=
  rfl

/-- The entries of `dMatrix hN` at `MagnusLetter.mk a r` and `DLetter.zero` are `0`. -/
@[simp]
theorem dMatrix_mk_zero (a : PrimeToPNat p) (r : Fin N0) :
    dMatrix hN (MagnusLetter.mk a r) DLetter.zero = 0 :=
  rfl

/-- The entries of `dMatrix hN` at `MagnusLetter.zero` and `DLetter.mk b n` are `0`. -/
@[simp]
theorem dMatrix_zero_mk (b : PrimeToPNat p) (n : ZMod N0) :
    dMatrix hN MagnusLetter.zero (DLetter.mk b n) = 0 :=
  rfl

/-- The entries of `dInvMatrix hN` in the blocks of the letters `DLetter.mk a n`. -/
@[simp]
theorem dInvMatrix_mk_mk (a b : PrimeToPNat p) (n : ZMod N0) (r : Fin N0) :
    dInvMatrix hN (DLetter.mk a n) (MagnusLetter.mk b r) =
      if a = b then WittVector.frobenius^[n.val] (traceDualBasis hN r) else 0 :=
  rfl

/-- The entry of `dInvMatrix hN` at `DLetter.zero` and `MagnusLetter.zero` is `1`. -/
@[simp]
theorem dInvMatrix_zero_zero : dInvMatrix hN DLetter.zero MagnusLetter.zero = 1 :=
  rfl

/-- The entries of `dInvMatrix hN` at `DLetter.mk a n` and `MagnusLetter.zero` are `0`. -/
@[simp]
theorem dInvMatrix_mk_zero (a : PrimeToPNat p) (n : ZMod N0) :
    dInvMatrix hN (DLetter.mk a n) MagnusLetter.zero = 0 :=
  rfl

/-- The entries of `dInvMatrix hN` at `DLetter.zero` and `MagnusLetter.mk b r` are `0`. -/
@[simp]
theorem dInvMatrix_zero_mk (b : PrimeToPNat p) (r : Fin N0) :
    dInvMatrix hN DLetter.zero (MagnusLetter.mk b r) = 0 :=
  rfl

private theorem eq_mk_of_dMatrix_ne_zero {a : PrimeToPNat p} {r : Fin N0} {y : DLetter p N0}
    (h : dMatrix hN (MagnusLetter.mk a r) y ≠ 0) : ∃ n, y = DLetter.mk a n := by
  rcases y with ⟨b, n⟩ | ⟨⟨⟩⟩
  · refine ⟨n, ?_⟩
    by_cases hab : a = b
    · rw [hab]
    · exact absurd (by rw [dMatrix_mk_mk, ite_eq_right hab]) h
  · exact absurd rfl h

private theorem eq_zero_of_dMatrix_ne_zero {y : DLetter p N0}
    (h : dMatrix hN MagnusLetter.zero y ≠ 0) : y = DLetter.zero := by
  rcases y with ⟨b, n⟩ | ⟨⟨⟩⟩
  · exact absurd rfl h
  · rfl

private theorem eq_mk_of_dInvMatrix_ne_zero {a : PrimeToPNat p} {n : ZMod N0}
    {x : MagnusLetter p N0} (h : dInvMatrix hN (DLetter.mk a n) x ≠ 0) :
    ∃ r, x = MagnusLetter.mk a r := by
  rcases x with ⟨b, r⟩ | ⟨⟨⟩⟩
  · refine ⟨r, ?_⟩
    by_cases hab : a = b
    · rw [hab]
    · exact absurd (by rw [dInvMatrix_mk_mk, ite_eq_right hab]) h
  · exact absurd rfl h

private theorem eq_zero_of_dInvMatrix_ne_zero {x : MagnusLetter p N0}
    (h : dInvMatrix hN DLetter.zero x ≠ 0) : x = MagnusLetter.zero := by
  rcases x with ⟨b, r⟩ | ⟨⟨⟩⟩
  · exact absurd rfl h
  · rfl

/-- The rows of `dMatrix hN` are finite. -/
theorem finite_dMatrix (x : MagnusLetter p N0) : {y | dMatrix hN x y ≠ 0}.Finite := by
  have := neZero_N0 hN
  rcases x with ⟨a, r⟩ | ⟨⟨⟩⟩
  · refine (Set.finite_range (DLetter.mk (N0 := N0) a)).subset fun y hy ↦ ?_
    obtain ⟨n, rfl⟩ := eq_mk_of_dMatrix_ne_zero hN hy
    exact ⟨n, rfl⟩
  · exact (Set.finite_singleton DLetter.zero).subset fun y hy ↦ eq_zero_of_dMatrix_ne_zero hN hy

/-- The rows of `dInvMatrix hN` are finite. -/
theorem finite_dInvMatrix (y : DLetter p N0) : {x | dInvMatrix hN y x ≠ 0}.Finite := by
  rcases y with ⟨a, n⟩ | ⟨⟨⟩⟩
  · refine (Set.finite_range (MagnusLetter.mk (N0 := N0) a)).subset fun x hx ↦ ?_
    obtain ⟨r, rfl⟩ := eq_mk_of_dInvMatrix_ne_zero hN hx
    exact ⟨r, rfl⟩
  · exact (Set.finite_singleton MagnusLetter.zero).subset fun x hx ↦
      eq_zero_of_dInvMatrix_ne_zero hN hx

/-- `dInvMatrix hN` is a right inverse of `dMatrix hN`: in each block, the sum over `n` of the
`WittVector.frobenius^[n.val] (traceBasis hN r * traceDualBasis hN s)` is the trace of
`traceBasis hN r * traceDualBasis hN s`. -/
theorem finsum_dMatrix_mul_dInvMatrix (x z : MagnusLetter p N0) :
    ∑ᶠ y, dMatrix hN x y * dInvMatrix hN y z = if x = z then 1 else 0 := by
  have := neZero_N0 hN
  rcases x with ⟨a, r⟩ | ⟨⟨⟩⟩
  · rw [finsum_dLetter a fun y hy ↦ eq_mk_of_dMatrix_ne_zero hN (left_ne_zero_of_mul hy)]
    rcases z with ⟨b, s⟩ | ⟨⟨⟩⟩
    · by_cases hab : a = b
      · subst hab
        simp only [dMatrix_mk_mk, dInvMatrix_mk_mk, ↓reduceIte, ← iterate_map_mul]
        rw [sum_iterate_frobenius_val hN, trace_traceBasis_mul_traceDualBasis]
        by_cases hrs : r = s
        · simp [hrs]
        · simp [hrs]
      · simp [hab]
    · simp
  · have h0 : ∀ y, y ≠ DLetter.zero → dMatrix hN MagnusLetter.zero y * dInvMatrix hN y z = 0 :=
      fun y hy ↦ by_contra fun h ↦ hy (eq_zero_of_dMatrix_ne_zero hN (left_ne_zero_of_mul h))
    rw [finsum_eq_single _ DLetter.zero h0, dMatrix_zero_zero, one_mul]
    rcases z with ⟨b, s⟩ | ⟨⟨⟩⟩ <;> simp

/-- `dInvMatrix hN` is a left inverse of `dMatrix hN`: in each block, the sum over `r` of the
`WittVector.frobenius^[m.val] (traceBasis hN r)` times the
`WittVector.frobenius^[n.val] (traceDualBasis hN r)` is `1` if `m = n` and `0` otherwise. -/
theorem finsum_dInvMatrix_mul_dMatrix (y w : DLetter p N0) :
    ∑ᶠ x, dInvMatrix hN y x * dMatrix hN x w = if y = w then 1 else 0 := by
  have := neZero_N0 hN
  rcases y with ⟨a, n⟩ | ⟨⟨⟩⟩
  · rw [finsum_magnusLetter a fun x hx ↦ eq_mk_of_dInvMatrix_ne_zero hN (left_ne_zero_of_mul hx)]
    rcases w with ⟨b, m⟩ | ⟨⟨⟩⟩
    · by_cases hab : a = b
      · subst hab
        simp only [dInvMatrix_mk_mk, dMatrix_mk_mk, ↓reduceIte]
        rw [(Finset.sum_congr rfl fun r _ ↦ mul_comm _ _).trans
          (WittVector.sum_iterate_frobenius_mul_iterate_frobenius hN
            (trace_traceBasis_mul_traceDualBasis hN) m.val n.val),
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        by_cases hnm : n = m
        · simp [hnm]
        · simp [hnm, Ne.symm hnm]
      · simp [hab]
    · simp
  · have h0 : ∀ x, x ≠ MagnusLetter.zero → dInvMatrix hN DLetter.zero x * dMatrix hN x w = 0 :=
      fun x hx ↦ by_contra fun h ↦ hx (eq_zero_of_dInvMatrix_ne_zero hN (left_ne_zero_of_mul h))
    rw [finsum_eq_single _ MagnusLetter.zero h0, dInvMatrix_zero_zero, one_mul]
    rcases w with ⟨b, m⟩ | ⟨⟨⟩⟩ <;> simp

/-- The Frobenius of an entry of `dMatrix hN` is the entry at the shifted letter. -/
theorem frobenius_dMatrix (x : MagnusLetter p N0) (y : DLetter p N0) :
    WittVector.frobenius (dMatrix hN x y) = dMatrix hN x (DLetter.shift y) := by
  rcases x with ⟨a, r⟩ | ⟨⟨⟩⟩ <;> rcases y with ⟨b, n⟩ | ⟨⟨⟩⟩
  · rw [DLetter.shift_mk, dMatrix_mk_mk, dMatrix_mk_mk]
    split_ifs
    · exact frobenius_iterate_val hN n _
    · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact map_one _

/-- The change of variables from the word series in the letters `DLetter p N0` to the extension of
scalars of Abrashkin's algebra, sending `X (DLetter.mk a n)` to `D hN a n` and `X DLetter.zero` to
`X MagnusLetter.zero`: the `D hN a n` and `X MagnusLetter.zero` are pro-free generators
([Abrashkin 2010, §1.2][Abrashkin2010]). -/
def dEquiv : WordSeries (DLetter p N0) (𝕎 k) ≃+* WordSeries (MagnusLetter p N0) (𝕎 k) :=
  linearSubstEquiv (dMatrix hN) (dInvMatrix hN) (finite_dMatrix hN) (finite_dInvMatrix hN)
    (finsum_dMatrix_mul_dInvMatrix hN) (finsum_dInvMatrix_mul_dMatrix hN)

/-- `dEquiv hN` is the linear substitution by `dMatrix hN`. -/
theorem dEquiv_apply (f : WordSeries (DLetter p N0) (𝕎 k)) :
    dEquiv hN f = linearSubst (dMatrix hN) (finite_dMatrix hN) f :=
  rfl

/-- The inverse of `dEquiv hN` is the linear substitution by `dInvMatrix hN`. -/
theorem dEquiv_symm_apply (g : WordSeries (MagnusLetter p N0) (𝕎 k)) :
    (dEquiv hN).symm g = linearSubst (dInvMatrix hN) (finite_dInvMatrix hN) g :=
  rfl

/-- `dEquiv hN` fixes the constants. -/
@[simp]
theorem dEquiv_C (x : 𝕎 k) : dEquiv hN (C x) = C x :=
  linearSubst_C _ _ x

/-- The inverse of `dEquiv hN` fixes the constants. -/
@[simp]
theorem dEquiv_symm_C (x : 𝕎 k) : (dEquiv hN).symm (C x) = C x :=
  linearSubst_C _ _ x

/-- The generator of the extension of scalars to `𝕎 k` of Abrashkin's algebra at `a` in Z(p) and
`n : ZMod N0`, the paper's $D_{an}$ ([Abrashkin 2010, §1.2][Abrashkin2010]). -/
def D (a : PrimeToPNat p) (n : ZMod N0) : WordSeries (MagnusLetter p N0) (𝕎 k) :=
  dEquiv hN (X (DLetter.mk a n))

/-- `dEquiv hN` sends `X (DLetter.mk a n)` to `D hN a n`. -/
theorem dEquiv_X_mk (a : PrimeToPNat p) (n : ZMod N0) : dEquiv hN (X (DLetter.mk a n)) = D hN a n :=
  rfl

/-- The inverse of `dEquiv hN` sends `D hN a n` to `X (DLetter.mk a n)`. -/
@[simp]
theorem dEquiv_symm_D (a : PrimeToPNat p) (n : ZMod N0) :
    (dEquiv hN).symm (D hN a n) = X (DLetter.mk a n) :=
  (dEquiv hN).symm_apply_apply _

/-- `D hN a n` is the sum of the
`C (WittVector.frobenius^[n.val] (traceBasis hN r)) * X (MagnusLetter.mk a r)`
([Abrashkin 2010, §1.2][Abrashkin2010]). -/
theorem D_eq_sum (a : PrimeToPNat p) (n : ZMod N0) :
    D hN a n =
      ∑ r, C (WittVector.frobenius^[n.val] (traceBasis hN r)) * X (MagnusLetter.mk a r) := by
  have hinj : Injective (MagnusLetter.mk (p := p) (N0 := N0) a) := fun r s h ↦
    (MagnusLetter.mk_inj.1 h).2
  have hs : ∀ x ∉ Finset.univ.map ⟨_, hinj⟩, dMatrix hN x (DLetter.mk a n) = 0 := by
    rintro (⟨b, r⟩ | ⟨⟨⟩⟩) hx
    · rw [dMatrix_mk_mk, ite_eq_right]
      rintro rfl
      exact hx (Finset.mem_map_of_mem _ (Finset.mem_univ r))
    · rfl
  rw [← dEquiv_X_mk, dEquiv_apply, linearSubst_X _ _ _ _ hs, Finset.sum_map]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Embedding.coeFn_mk, dMatrix_mk_mk, ite_eq_left rfl]

/-- `dEquiv hN` sends `X DLetter.zero` to `X MagnusLetter.zero`: the generator `X DLetter.zero`, the
paper's $D_0$, is the letter `MagnusLetter.zero` of Abrashkin's algebra. -/
theorem dEquiv_X_zero : dEquiv hN (X DLetter.zero) = X MagnusLetter.zero := by
  have hs : ∀ x ∉ ({MagnusLetter.zero} : Finset (MagnusLetter p N0)),
      dMatrix hN x DLetter.zero = 0 := by
    rintro (⟨b, r⟩ | ⟨⟨⟩⟩) hx
    · rfl
    · exact absurd (Finset.mem_singleton_self _) hx
  rw [dEquiv_apply, linearSubst_X _ _ _ _ hs, Finset.sum_singleton, dMatrix_zero_zero, map_one,
    one_mul]

/-- The inverse of `dEquiv hN` sends `X (MagnusLetter.mk a r)` to the sum of the
`C (WittVector.frobenius^[n.val] (traceDualBasis hN r)) * X (DLetter.mk a n)`. -/
theorem dEquiv_symm_X_mk [NeZero N0] (a : PrimeToPNat p) (r : Fin N0) :
    (dEquiv hN).symm (X (MagnusLetter.mk a r)) =
      ∑ n, C (WittVector.frobenius^[n.val] (traceDualBasis hN r)) * X (DLetter.mk a n) := by
  have hinj : Injective (DLetter.mk (p := p) (N0 := N0) a) := fun n m h ↦
    (Prod.ext_iff.1 (Sum.inl_injective h)).2
  have hs : ∀ y ∉ Finset.univ.map ⟨_, hinj⟩, dInvMatrix hN y (MagnusLetter.mk a r) = 0 := by
    rintro (⟨b, n⟩ | ⟨⟨⟩⟩) hy
    · rw [dInvMatrix_mk_mk, ite_eq_right]
      rintro rfl
      exact hy (Finset.mem_map_of_mem _ (Finset.mem_univ n))
    · rfl
  rw [dEquiv_symm_apply, linearSubst_X _ _ _ _ hs, Finset.sum_map]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Embedding.coeFn_mk, dInvMatrix_mk_mk, ite_eq_left rfl]

/-- The inverse of `dEquiv hN` sends `X MagnusLetter.zero` to `X DLetter.zero`. -/
theorem dEquiv_symm_X_zero : (dEquiv hN).symm (X MagnusLetter.zero) = X DLetter.zero :=
  (dEquiv hN).symm_apply_eq.2 (dEquiv_X_zero hN).symm

/-- `X (MagnusLetter.mk a r)` is the sum of the
`C (WittVector.frobenius^[n.val] (traceDualBasis hN r)) * D hN a n`
([Abrashkin 2010, §1.2][Abrashkin2010]). -/
theorem X_eq_sum_D [NeZero N0] (a : PrimeToPNat p) (r : Fin N0) :
    X (MagnusLetter.mk a r) =
      ∑ n, C (WittVector.frobenius^[n.val] (traceDualBasis hN r)) * D hN a n := by
  rw [← (dEquiv hN).apply_symm_apply (X _), dEquiv_symm_X_mk, map_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [map_mul, dEquiv_C, dEquiv_X_mk]

/-- The element `C (WittVector.frobenius^[n.val] traceOne) * X DLetter.zero` in the letters
`DLetter p N0`, the paper's $D_{0n}$. It is not a generator: it is a multiple of the generator
`X MagnusLetter.zero` by a unit of `𝕎 k` ([Abrashkin 2010, §1.3][Abrashkin2010]). -/
def D0n (n : ZMod N0) : WordSeries (MagnusLetter p N0) (𝕎 k) :=
  dEquiv hN (C (WittVector.frobenius^[n.val] (traceOne : 𝕎 k)) * X DLetter.zero)

/-- `D0n hN n` is `C (WittVector.frobenius^[n.val] traceOne) * X MagnusLetter.zero`. -/
theorem D0n_eq (n : ZMod N0) :
    D0n hN n = C (WittVector.frobenius^[n.val] (traceOne : 𝕎 k)) * X MagnusLetter.zero := by
  rw [D0n, map_mul, dEquiv_C, dEquiv_X_zero]

/-- The coefficientwise Frobenius raises the index of `D0n hN n` by one. -/
theorem coeffFrobenius_D0n (n : ZMod N0) : coeffFrobenius _ k (D0n hN n) = D0n hN (n + 1) := by
  rw [D0n_eq, D0n_eq, map_mul, coeffFrobenius_C, coeffFrobenius_X, frobenius_iterate_val hN]

/-- The coefficientwise Frobenius raises the index of `D hN a n` by one, as the paper's σ does
([Abrashkin 2010, §1.2][Abrashkin2010]). -/
theorem coeffFrobenius_D (a : PrimeToPNat p) (n : ZMod N0) :
    coeffFrobenius _ k (D hN a n) = D hN a (n + 1) := by
  rw [D_eq_sum, D_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_mul, coeffFrobenius_C, coeffFrobenius_X, frobenius_iterate_val hN]

/-- Through `dEquiv hN`, the coefficientwise Frobenius is the Frobenius of the coefficients followed
by the shift of the letters. -/
theorem coeffFrobenius_dEquiv (f : WordSeries (DLetter p N0) (𝕎 k)) :
    coeffFrobenius _ k (dEquiv hN f) =
      dEquiv hN (rename DLetter.shift (map WittVector.frobenius f)) := by
  rw [dEquiv_apply, dEquiv_apply, coeffFrobenius_eq_map, map_linearSubst, linearSubst_rename]
  exact RingHom.congr_fun (linearSubst_congr _ _ fun x y ↦ frobenius_dMatrix hN x y) _

/-- `coeffFrobenius_dEquiv` as an identity of ring homomorphisms. -/
theorem coeffFrobenius_comp_dEquiv :
    (coeffFrobenius _ k).comp (dEquiv hN).toRingHom =
      (dEquiv hN).toRingHom.comp ((rename DLetter.shift).toRingHom.comp
        (map (WittVector.frobenius : 𝕎 k →+* 𝕎 k))) :=
  RingHom.ext (coeffFrobenius_dEquiv hN)

/-- In the letters `DLetter p N0`, the coefficientwise Frobenius is the Frobenius of the
coefficients followed by the shift of the letters. -/
theorem dEquiv_symm_coeffFrobenius (g : WordSeries (MagnusLetter p N0) (𝕎 k)) :
    (dEquiv hN).symm (coeffFrobenius _ k g) =
      rename DLetter.shift (map WittVector.frobenius ((dEquiv hN).symm g)) :=
  (dEquiv hN).symm_apply_eq.2 (by rw [← coeffFrobenius_dEquiv, RingEquiv.apply_symm_apply])

/-- `dEquiv hN f` lies in `filtration n` if and only if `f` does. -/
theorem dEquiv_mem_filtration_iff {f : WordSeries (DLetter p N0) (𝕎 k)} {n : ℕ} :
    dEquiv hN f ∈ filtration n ↔ f ∈ filtration n := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [dEquiv_apply]; exact linearSubst_mem_filtration _ _ h⟩
  have := linearSubst_mem_filtration (dInvMatrix hN) (finite_dInvMatrix hN) h
  rwa [← dEquiv_symm_apply, RingEquiv.symm_apply_apply] at this

/-- The generators `D hN a n` lie in the augmentation ideal. -/
theorem D_mem_filtration_one (a : PrimeToPNat p) (n : ZMod N0) : D hN a n ∈ filtration 1 :=
  (dEquiv_mem_filtration_iff hN).2 (X_mem_filtration_one _)

/-- The preimage under `dEquiv hN` of the level ideal in the letters of level at most `C` is the
level ideal in the letters of `dLevel C`. -/
theorem comap_dEquiv_levelIdeal (C : ℕ) (I : Ideal (𝕎 k)) (n : ℕ) :
    (levelIdeal (levelLetters C) I n).comap (dEquiv hN).toRingHom = levelIdeal (dLevel C) I n := by
  ext f
  rw [Ideal.mem_comap, RingEquiv.coe_toRingHom]
  constructor
  · intro h
    have := linearSubst_mem_levelIdeal (dInvMatrix hN) (finite_dInvMatrix hN) (S := dLevel C)
      (fun y hy x hx ↦ ?_) h
    · rwa [← dEquiv_symm_apply, RingEquiv.symm_apply_apply] at this
    rcases y with ⟨a, n'⟩ | ⟨⟨⟩⟩
    · obtain ⟨r, rfl⟩ := eq_mk_of_dInvMatrix_ne_zero hN hx
      exact hy
    · rw [eq_zero_of_dInvMatrix_ne_zero hN hx]
      exact zero_mem_levelLetters C
  · intro h
    rw [dEquiv_apply]
    refine linearSubst_mem_levelIdeal _ _ (fun x hx y hy ↦ ?_) h
    rcases x with ⟨a, r⟩ | ⟨⟨⟩⟩
    · obtain ⟨n', rfl⟩ := eq_mk_of_dMatrix_ne_zero hN hy
      exact hx
    · rw [eq_zero_of_dMatrix_ne_zero hN hy]
      exact zero_mem_dLevel C

end Change

/-! ## Coefficients in the letters of the generators -/

section Coeff

variable {k : Type*} [Field k] [Finite k] [CharP k p] {N0 : ℕ} (hN : Nat.card k = p ^ N0)

/-- The coefficient at a word `w` in the letters `DLetter p N0` of a word series `g` over `𝕎 k`, in
the generators `D hN a n` and `X MagnusLetter.zero` ([Abrashkin 2010, §1.2][Abrashkin2010]). -/
def dCoeff (w : FreeMonoid (DLetter p N0)) (g : WordSeries (MagnusLetter p N0) (𝕎 k)) : 𝕎 k :=
  coeff w ((dEquiv hN).symm g)

/-- The coefficients of `dEquiv hN f` in the letters `DLetter p N0` are those of `f`. -/
@[simp]
theorem dCoeff_dEquiv (w : FreeMonoid (DLetter p N0)) (f : WordSeries (DLetter p N0) (𝕎 k)) :
    dCoeff hN w (dEquiv hN f) = coeff w f := by
  rw [dCoeff, RingEquiv.symm_apply_apply]

/-- The coefficient at the empty word is the constant coefficient. -/
theorem dCoeff_one (g : WordSeries (MagnusLetter p N0) (𝕎 k)) :
    dCoeff hN 1 g = constantCoeff g := by
  rw [dCoeff, ← constantCoeff_apply, dEquiv_symm_apply, constantCoeff_linearSubst]

/-- The coefficient at the letter `DLetter.mk a n` is the sum of the
`WittVector.frobenius^[n.val] (traceDualBasis hN r)` times the coefficients at the letters
`MagnusLetter.mk a r`. -/
theorem dCoeff_of_mk (a : PrimeToPNat p) (n : ZMod N0) (g : WordSeries (MagnusLetter p N0) (𝕎 k)) :
    dCoeff hN (FreeMonoid.of (DLetter.mk a n)) g = ∑ r,
      WittVector.frobenius^[n.val] (traceDualBasis hN r) *
        coeff (FreeMonoid.of (MagnusLetter.mk a r)) g := by
  rw [dCoeff, dEquiv_symm_apply, coeff_linearSubst_of, sum_toFinset_mul_eq_finsum,
    finsum_magnusLetter a fun x hx ↦ eq_mk_of_dInvMatrix_ne_zero hN (left_ne_zero_of_mul hx)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [dInvMatrix_mk_mk, ite_eq_left rfl]

/-- The coefficient at the letter `DLetter.zero` is the coefficient at `MagnusLetter.zero`. -/
theorem dCoeff_of_zero (g : WordSeries (MagnusLetter p N0) (𝕎 k)) :
    dCoeff hN (FreeMonoid.of DLetter.zero) g = coeff (FreeMonoid.of MagnusLetter.zero) g := by
  have h0 : ∀ x, x ≠ MagnusLetter.zero →
      dInvMatrix hN DLetter.zero x * coeff (FreeMonoid.of x) g = 0 :=
    fun x hx ↦ by_contra fun h ↦ hx (eq_zero_of_dInvMatrix_ne_zero hN (left_ne_zero_of_mul h))
  rw [dCoeff, dEquiv_symm_apply, coeff_linearSubst_of, sum_toFinset_mul_eq_finsum,
    finsum_eq_single _ MagnusLetter.zero h0, dInvMatrix_zero_zero, one_mul]

/-- The coefficient of a product at a letter `x`. -/
theorem dCoeff_of_mul (x : DLetter p N0) (g h : WordSeries (MagnusLetter p N0) (𝕎 k)) :
    dCoeff hN (FreeMonoid.of x) (g * h) =
      constantCoeff g * dCoeff hN (FreeMonoid.of x) h +
        dCoeff hN (FreeMonoid.of x) g * constantCoeff h := by
  simp only [dCoeff, map_mul, coeff_of_mul, dEquiv_symm_apply, constantCoeff_linearSubst]

/-- The coefficients are symmetric under the Frobenius: the coefficient of the image of `g` under
the coefficientwise Frobenius at the shifted word is the Frobenius of that of `g`. -/
theorem dCoeff_coeffFrobenius (w : FreeMonoid (DLetter p N0))
    (g : WordSeries (MagnusLetter p N0) (𝕎 k)) :
    dCoeff hN (FreeMonoid.map DLetter.shift w) (coeffFrobenius _ k g) =
      WittVector.frobenius (dCoeff hN w g) := by
  rw [dCoeff, dEquiv_symm_coeffFrobenius, coeff_rename, FreeMonoid.map_symm_apply_map_eq,
    coeff_map]
  rfl

/-- On the image of Abrashkin's algebra, the coefficients at the shifted word are the Frobenius of
those at the word: the indices of the generators are read modulo `N0`
([Abrashkin 2010, §1.2][Abrashkin2010]). -/
theorem dCoeff_extendCoeff_shift (w : FreeMonoid (DLetter p N0)) (g : magnusAlgebra p N0) :
    dCoeff hN (FreeMonoid.map DLetter.shift w) (extendCoeff (p := p) _ (𝕎 k) g) =
      WittVector.frobenius (dCoeff hN w (extendCoeff (p := p) _ (𝕎 k) g)) := by
  rw [← dCoeff_coeffFrobenius, coeffFrobenius_extendCoeff]

end Coeff

/-! ## The finite levels -/

section Level

variable {k : Type*} [Field k] [Finite k] [CharP k p] {N0 : ℕ}

omit [CharP k p] in
/-- The Witt vectors of length `M` over a finite field are finite. -/
instance instFiniteQuotientWittKer (M : ℕ) : Finite (𝕎 k ⧸ WittVector.wittKer p k M) := by
  have := Fintype.ofFinite k
  exact Finite.of_equiv _ (RingHom.quotientKerEquivOfSurjective
    (_root_.WittVector.truncate_surjective p M k)).symm.toEquiv

/-- The Frobenius of the Witt vectors of length `M`, on `𝕎 k ⧸ WittVector.wittKer p k M`. -/
def levelCoeffFrobenius (M : ℕ) :
    𝕎 k ⧸ WittVector.wittKer p k M →+* 𝕎 k ⧸ WittVector.wittKer p k M :=
  Ideal.quotientMap _ WittVector.frobenius fun _ hx ↦ WittVector.frobenius_mem_wittKer hx

omit [Finite k] in
/-- `levelCoeffFrobenius M` is induced by the Frobenius. -/
@[simp]
theorem levelCoeffFrobenius_mk (M : ℕ) (x : 𝕎 k) :
    levelCoeffFrobenius M (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (WittVector.frobenius x) :=
  Ideal.quotientMap_mk

/-- A finite level of the extension of scalars of Abrashkin's algebra: the word series in the
letters of `dLevel C`, the letters `DLetter.mk a n` with `(a : ℕ) ≤ C` and `DLetter.zero`, with
coefficients in the Witt vectors `𝕎 k ⧸ WittVector.wittKer p k M` of length `M`, modulo
`filtration n`. It is the paper's $A_{C,M,k}$ modulo the `n`-th power of its augmentation ideal
([Abrashkin 2010, §1.2][Abrashkin2010]). The working object $B_k$ of the paper's §4 is
`levelRing C (M + 1) 3` ([Abrashkin 2010, §4.3.3][Abrashkin2010]). -/
abbrev levelRing (C M n : ℕ) : Type _ :=
  WordSeries (dLevel (p := p) (N0 := N0) C) (𝕎 k ⧸ WittVector.wittKer p k M) ⧸
    filtration (ι := dLevel (p := p) (N0 := N0) C) (R := 𝕎 k ⧸ WittVector.wittKer p k M) n

/-- The finite levels are finite. -/
instance instFiniteLevelRing [NeZero N0] (C M n : ℕ) :
    Finite (levelRing (p := p) (N0 := N0) (k := k) C M n) :=
  have := finite_quotient_levelIdeal (I := WittVector.wittKer p k M)
    (finite_dLevel (p := p) (N0 := N0) C) n
  Finite.of_equiv _ (levelQuotientEquiv (dLevel C) (WittVector.wittKer p k M) n).toEquiv

/-- The Frobenius of a finite level: the Frobenius of the coefficients followed by the shift of the
letters ([Abrashkin 2010, §1.2][Abrashkin2010]). -/
def levelSigma {C M n : ℕ} :
    levelRing (p := p) (N0 := N0) (k := k) C M n →+* levelRing (p := p) (N0 := N0) (k := k) C M n :=
  Ideal.quotientMap _ ((rename (dLevelShift (p := p) (N0 := N0) C)).toRingHom.comp
    (map (levelCoeffFrobenius (p := p) (k := k) M))) fun _ hf ↦ Ideal.mem_comap.2
      ((rename_mem_filtration_iff (dLevelShift C)).2 (map_mem_filtration _ hf))

omit [Finite k] in
/-- `levelSigma` takes the class of `f` to that of the series obtained from `f` by the Frobenius of
the coefficients and the shift of the letters. -/
theorem levelSigma_mk {C M n : ℕ}
    (f : WordSeries (dLevel (p := p) (N0 := N0) C) (𝕎 k ⧸ WittVector.wittKer p k M)) :
    levelSigma (C := C) (M := M) (n := n) (Ideal.Quotient.mk _ f) =
      Ideal.Quotient.mk _ (rename (dLevelShift C) (map (levelCoeffFrobenius M) f)) :=
  Ideal.quotientMap_mk

variable (hN : Nat.card k = p ^ N0)

/-- The projection of the extension of scalars of Abrashkin's algebra onto the finite level
`levelRing C M n`, through the letters `DLetter p N0`. -/
def toLevelRing (C M n : ℕ) :
    WordSeries (MagnusLetter p N0) (𝕎 k) →+* levelRing (p := p) (N0 := N0) (k := k) C M n :=
  (toLevelQuotient (dLevel C) (WittVector.wittKer p k M) n).comp (dEquiv hN).symm.toRingHom

/-- `toLevelRing hN C M n` is the projection onto a finite level in the letters `DLetter p N0`. -/
theorem toLevelRing_apply (C M n : ℕ) (g : WordSeries (MagnusLetter p N0) (𝕎 k)) :
    toLevelRing hN C M n g =
      toLevelQuotient (dLevel C) (WittVector.wittKer p k M) n ((dEquiv hN).symm g) :=
  rfl

/-- The projection onto a finite level is surjective. -/
theorem toLevelRing_surjective (C M n : ℕ) : Surjective (toLevelRing hN C M n) :=
  (toLevelQuotient_surjective _ _ _).comp (dEquiv hN).symm.surjective

/-- The kernel of the projection onto a finite level is the level ideal in the letters of level at
most `C`, modulo `WittVector.wittKer p k M` ([Abrashkin 2010, §1.2][Abrashkin2010]). -/
theorem ker_toLevelRing (C M n : ℕ) :
    RingHom.ker (toLevelRing hN C M n) =
      levelIdeal (levelLetters C) (WittVector.wittKer p k M) n := by
  ext g
  rw [RingHom.mem_ker, toLevelRing_apply, ← RingHom.mem_ker, ker_toLevelQuotient,
    ← comap_dEquiv_levelIdeal hN, Ideal.mem_comap, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply]

/-- The projection onto a finite level takes the coefficientwise Frobenius to `levelSigma`. -/
theorem toLevelRing_coeffFrobenius (C M n : ℕ) (g : WordSeries (MagnusLetter p N0) (𝕎 k)) :
    toLevelRing hN C M n (coeffFrobenius _ k g) = levelSigma (toLevelRing hN C M n g) := by
  rw [toLevelRing_apply, toLevelRing_apply, toLevelQuotient_apply, toLevelQuotient_apply,
    levelSigma_mk, dEquiv_symm_coeffFrobenius]
  congr 1
  ext w
  have hcomp : (Subtype.val ∘ ⇑(dLevelShift (p := p) (N0 := N0) C).symm) =
      ⇑DLetter.shift.symm ∘ Subtype.val := rfl
  simp only [coeff_map, coeff_restrictLetters, coeff_rename, levelCoeffFrobenius_mk,
    FreeMonoid.map_map, hcomp]

/-- The `N0`-th iterate of `levelSigma` is the identity. -/
theorem iterate_levelSigma (hN : Nat.card k = p ^ N0) (C M n : ℕ) :
    (⇑(levelSigma (p := p) (N0 := N0) (k := k) (C := C) (M := M) (n := n)))^[N0] = id := by
  have hs : Semiconj (toLevelRing hN C M n) (coeffFrobenius _ k) levelSigma :=
    toLevelRing_coeffFrobenius hN C M n
  funext b
  obtain ⟨g, rfl⟩ := toLevelRing_surjective hN C M n b
  rw [← hs.iterate_right N0 g, iterate_coeffFrobenius hN]
  rfl

/-- The kernel of the projection of Abrashkin's algebra onto a finite level is
`magnusLevelIdeal C M n`. -/
theorem ker_toLevelRing_comp_extendCoeff (C M n : ℕ) :
    RingHom.ker ((toLevelRing hN C M n).comp (extendCoeff (p := p) _ (𝕎 k))) =
      magnusLevelIdeal C M n := by
  rw [← RingHom.comap_ker, ker_toLevelRing, comap_extendCoeff_levelIdeal]
  rfl

/-- The inclusion of the finite quotient of Abrashkin's algebra into the finite level of its
extension of scalars; for `levelRing C (M + 1) 3` it is the paper's $B \subseteq B_k$
([Abrashkin 2010, §4.3.3][Abrashkin2010]). -/
def levelRingBase (C M n : ℕ) :
    magnusAlgebra p N0 ⧸ magnusLevelIdeal C M n →+* levelRing (p := p) (N0 := N0) (k := k) C M n :=
  (RingHom.kerLift ((toLevelRing hN C M n).comp (extendCoeff (p := p) _ (𝕎 k)))).comp
    (Ideal.quotEquivOfEq (ker_toLevelRing_comp_extendCoeff hN C M n).symm).toRingHom

/-- `levelRingBase hN C M n` takes the class of `g` to the projection of its extension of
coefficients. -/
@[simp]
theorem levelRingBase_mk (C M n : ℕ) (g : magnusAlgebra p N0) :
    levelRingBase hN C M n (Ideal.Quotient.mk _ g) =
      toLevelRing hN C M n (extendCoeff (p := p) _ (𝕎 k) g) :=
  rfl

/-- The inclusion of the finite quotient of Abrashkin's algebra into the finite level is
injective. -/
theorem levelRingBase_injective (C M n : ℕ) : Injective (levelRingBase hN C M n) := by
  rw [levelRingBase, RingHom.coe_comp]
  exact (RingHom.kerLift_injective _).comp (RingEquiv.injective _)

/-- An element of a finite level is fixed by `levelSigma` if and only if it is the image of an
element of Abrashkin's algebra: the finite level of the paper's `A = A_k|σ=id`
([Abrashkin 2010, §1.2][Abrashkin2010]). -/
theorem levelSigma_eq_self_iff {C M n : ℕ} (b : levelRing (p := p) (N0 := N0) (k := k) C M n) :
    levelSigma b = b ↔ b ∈ ((toLevelRing hN C M n).comp (extendCoeff (p := p) _ (𝕎 k))).range := by
  obtain ⟨g, rfl⟩ := toLevelRing_surjective hN C M n b
  constructor
  · intro h
    rw [← toLevelRing_coeffFrobenius, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker,
      ker_toLevelRing] at h
    have hw : ∀ w : FreeMonoid (MagnusLetter p N0), ∃ m : ℤ, w.toList.length < n →
        (∀ x ∈ w.toList, x ∈ levelLetters C) →
          coeff w g - (m : 𝕎 k) ∈ WittVector.wittKer p k M := fun w ↦ by
      by_cases hw : w.toList.length < n ∧ ∀ x ∈ w.toList, x ∈ levelLetters C
      · have hσ := mem_levelIdeal.1 h w hw.1 hw.2
        rw [coeff_sub, coeff_coeffFrobenius] at hσ
        obtain ⟨m, hm⟩ := WittVector.frobenius_sub_self_mem_wittKer_iff.1 hσ
        exact ⟨m, fun _ _ ↦ hm⟩
      · exact ⟨0, fun h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ hw⟩
    choose m hm using hw
    refine RingHom.mem_range.2 ⟨(mk fun w ↦ ((m w : ℤ) : ℤ_[p]) : magnusAlgebra p N0), ?_⟩
    rw [RingHom.comp_apply, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, ker_toLevelRing]
    refine mem_levelIdeal.2 fun w h₁ h₂ ↦ ?_
    rw [coeff_sub, coeff_extendCoeff, coeff_mk, map_intCast, ← neg_sub]
    exact neg_mem (hm w h₁ h₂)
  · rintro ⟨h, hh⟩
    rw [← hh, RingHom.comp_apply, ← toLevelRing_coeffFrobenius, coeffFrobenius_extendCoeff]

end Level

end LocalFieldReconstruction
