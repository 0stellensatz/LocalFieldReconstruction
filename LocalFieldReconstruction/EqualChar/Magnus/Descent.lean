module

public import Mathlib
public import LocalFieldReconstruction.WittVector.FiniteField
public import LocalFieldReconstruction.EqualChar.Magnus.Algebra

/-!
# Descent of word series along the Witt vectors of a finite field

Let `p` be a prime and `k` a finite field with `p ^ N0` elements, `hN : Nat.card k = p ^ N0`. The
ring `𝕎 k` of Witt vectors is free of rank `N0` over `ℤ_[p]`, with trace-dual bases `traceBasis hN`
and `traceDualBasis hN` ([Abrashkin 2010, §1.2][Abrashkin2010]). This file uses them to descend from
the word series `WordSeries ι (𝕎 k)`, the extension of scalars to `𝕎 k` of the word series
`WordSeries ι ℤ_[p]` (for Abrashkin's algebra A, the algebra A_k), to the word series over `ℤ_[p]`,
with no Galois theory of the field obtained by inverting `p` in `𝕎 k`.

The descent is first made abstract. In a ring `B` with a ring homomorphism `c : 𝕎 k →+* B` and a
ring endomorphism `σ` with `σ (c x) = c (WittVector.frobenius x)`, the components
`traceComponent hN c σ r b`, the sums over `n < N0` of the `σ^[n] (c (traceDualBasis hN r) * b)`,
recover `b` as the sum of the `c (traceBasis hN r) * traceComponent hN c σ r b`, and are fixed by
`σ` when `σ^[N0] = id`. An additive subgroup of `B` stable under multiplication by `c` and under `σ`
therefore contains `b` if and only if it contains its components.

For A_k, with `c = C` and `σ` the coefficientwise Frobenius `coeffFrobenius ι k`, the component
`extendCoeff ι (𝕎 k) (component hN r g)` is that of `g`, for the `ℤ_[p]`-linear map
`component hN r : WordSeries ι (𝕎 k) →ₗ[ℤ_[p]] WordSeries ι ℤ_[p]` taking the trace of the
coefficients of `g` times `traceDualBasis hN r`. Every `g` is uniquely the sum of the
`C (traceBasis hN r) * extendCoeff ι (𝕎 k) (component hN r g)`. An ideal `𝔞` of the word series over
`ℤ_[p]` extends to the ideal `extendIdeal hN 𝔞` of the series whose components lie in `𝔞`, and
`extendIdeal hN` is a bijection, two-sided to two-sided, from the ideals over `ℤ_[p]` onto the
ideals over `𝕎 k` stable under the Frobenius. It takes the level ideals modulo `p ^ M` to the level
ideals modulo `WittVector.wittKer p k M`. Finally a `ℤ_[p]`-algebra map `φ` between word series
extends `𝕎 k`-linearly to the ring homomorphism `baseChange hN φ` between their extensions of
scalars.

## Main definitions

* `LocalFieldReconstruction.traceBasis hN`, `LocalFieldReconstruction.traceDualBasis hN`: trace-dual
  families `Fin N0 → 𝕎 k`, and `LocalFieldReconstruction.traceBasisBasis hN`, the first as a
  `ℤ_[p]`-basis of `𝕎 k`.
* `LocalFieldReconstruction.traceOne`: a Witt vector of trace `1`.
* `LocalFieldReconstruction.traceComponent hN c σ r b`: the abstract components.
* `LocalFieldReconstruction.component hN r`: the components of a word series over `𝕎 k`.
* `LocalFieldReconstruction.structConst hN r s t`: the structure constants of `𝕎 k` in the basis.
* `LocalFieldReconstruction.extendIdeal hN 𝔞`: the extension of scalars of an ideal `𝔞`.
* `LocalFieldReconstruction.baseChange hN φ`: the extension of scalars of an algebra map `φ`.

## Main statements

* `LocalFieldReconstruction.trace_traceOne`, `LocalFieldReconstruction.coe_traceBasisBasis`,
  `LocalFieldReconstruction.sum_trace_mul_traceDualBasis_smul`,
  `LocalFieldReconstruction.sum_trace_mul_traceBasis_smul`: the trace-dual bases and their
  expansions.
* `LocalFieldReconstruction.iterate_coeffFrobenius`: the `N0`-th iterate of the coefficientwise
  Frobenius is the identity.
* `LocalFieldReconstruction.sum_mul_traceComponent`,
  `LocalFieldReconstruction.apply_traceComponent`,
  `LocalFieldReconstruction.mem_iff_forall_traceComponent_mem`,
  `LocalFieldReconstruction.exists_eq_sum_of_mem`: the abstract descent.
* `LocalFieldReconstruction.sum_C_mul_extendCoeff_component`,
  `LocalFieldReconstruction.component_sum_C_mul_extendCoeff`,
  `LocalFieldReconstruction.component_mul`, `LocalFieldReconstruction.component_coeffFrobenius`: the
  decomposition of a word series over `𝕎 k`, its uniqueness, and the rules for products and the
  Frobenius.
* `LocalFieldReconstruction.mem_iff_forall_extendCoeff_component_mem`,
  `LocalFieldReconstruction.extendIdeal_comap_extendCoeff`,
  `LocalFieldReconstruction.comap_extendCoeff_extendIdeal`: the descent of the additive subgroups
  and ideals stable under the Frobenius ([Abrashkin 2010, §4.2][Abrashkin2010]).
* `LocalFieldReconstruction.extendIdeal_levelIdeal`, `LocalFieldReconstruction.extendIdeal_iInf`:
  the extension of the level ideals and of infima.
* `LocalFieldReconstruction.baseChange_C_mul_extendCoeff`,
  `LocalFieldReconstruction.component_baseChange`, `LocalFieldReconstruction.baseChange_comp`,
  `LocalFieldReconstruction.baseChange_coeffFrobenius`,
  `LocalFieldReconstruction.baseChange_unique`,
  `LocalFieldReconstruction.baseChange_mem_extendIdeal`: the extension of scalars of algebra maps.

## Notation

* `𝕎 R`: the Witt vectors `WittVector p R`, as a local notation.

## Implementation notes

* `LocalFieldReconstruction.WittVector.FiniteField` names no trace-dual families, and states only
  that some exist. `traceBasis hN` and `traceDualBasis hN` are chosen from
  `LocalFieldReconstruction.WittVector.exists_trace_mul_eq_ite`, and every statement here holds for
  that choice. `traceOne` is chosen once for `k`, with no `hN`, from the number of elements of `k`:
  `trace_traceOne` holds for every `hN`, since the exponent `N0` is determined by `k`.
* The abstract descent takes a ring homomorphism `c : 𝕎 k →+* B` rather than an instance
  `Algebra (𝕎 k) B`, so that it applies to quotients and to the rings of a finite level without
  instance plumbing. Its image need not be central: the argument multiplies by `c x` on the left
  only.
* `extendIdeal hN 𝔞` is defined through the components, as the series whose components lie in `𝔞`,
  rather than as the ideal generated by the image of `𝔞` (which it is, by
  `sum_C_mul_extendCoeff_component`). The components are `ℤ_[p]`-linear and are computed
  coefficientwise, so membership is a statement about each component, and the descent
  `extendIdeal_comap_extendCoeff` is the abstract descent for the ideal.
* There is no topology on `𝕎 k` here. The paper's closed ideals of A_k stable under σ are read as
  the ideals `extendIdeal hN 𝔞` with `𝔞` closed in `WordSeries ι ℤ_[p]`; by
  `extendIdeal_comap_extendCoeff` every ideal stable under the Frobenius is of this form, and
  `extendIdeal_iInf` carries the description of a closure as an intersection of ideals
  (`LocalFieldReconstruction.closure_eq_iInter_sup_magnusLevelIdeal`) to A_k.
* The paper defines A_k(v) as A(v) ⊗ W(k) and uses, without proof, that it is the smallest closed
  ideal of A_k stable under σ containing given elements ([Abrashkin 2010, §4.2][Abrashkin2010]).
  That is `extendIdeal_comap_extendCoeff` and `comap_extendCoeff_extendIdeal`.
* `baseChange hN φ` is defined by its formula on the decomposition, with no tensor product: its
  multiplicativity comes from the expansion `C x * extendCoeff ι (𝕎 k) g` of each product of two
  terms, and needs no continuity of `φ`.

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

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕎" => WittVector p

/-! ## Trace-dual bases of `𝕎 k` -/

section Trace

variable {k : Type*} [Field k] [Finite k] [CharP k p] {N0 : ℕ}

/-- A family `Fin N0 → 𝕎 k` with a trace-dual family `traceDualBasis hN`, the paper's `α`
([Abrashkin 2010, §1.2][Abrashkin2010]). -/
def traceBasis (hN : Nat.card k = p ^ N0) : Fin N0 → 𝕎 k :=
  (WittVector.exists_trace_mul_eq_ite hN).choose

/-- The family trace-dual to `traceBasis hN`, the paper's `β`
([Abrashkin 2010, §1.2][Abrashkin2010]). -/
def traceDualBasis (hN : Nat.card k = p ^ N0) : Fin N0 → 𝕎 k :=
  (WittVector.exists_trace_mul_eq_ite hN).choose_spec.choose

/-- `traceDualBasis hN` is trace-dual to `traceBasis hN`. -/
theorem trace_traceBasis_mul_traceDualBasis (hN : Nat.card k = p ^ N0) (r s : Fin N0) :
    WittVector.trace hN (traceBasis hN r * traceDualBasis hN s) = if r = s then 1 else 0 :=
  (WittVector.exists_trace_mul_eq_ite hN).choose_spec.choose_spec r s

/-- `traceBasis hN` as a `ℤ_[p]`-basis of `𝕎 k`. -/
def traceBasisBasis (hN : Nat.card k = p ^ N0) : Module.Basis (Fin N0) ℤ_[p] (𝕎 k) :=
  WittVector.basisOfTraceMul hN (trace_traceBasis_mul_traceDualBasis hN)

/-- The vectors of `traceBasisBasis hN` are those of `traceBasis hN`. -/
@[simp]
theorem coe_traceBasisBasis (hN : Nat.card k = p ^ N0) : ⇑(traceBasisBasis hN) = traceBasis hN :=
  WittVector.coe_basisOfTraceMul hN _

omit hp [CharP k p] in
/-- A field with `p ^ N0` elements has `N0 ≠ 0`. -/
theorem neZero_N0 (hN : Nat.card k = p ^ N0) : NeZero N0 := ⟨by
  rintro rfl
  have h := Finite.one_lt_card (α := k)
  rw [hN, pow_zero] at h
  exact lt_irrefl 1 h⟩

omit hp in
/-- The number of elements of `k` is a power of `p`. -/
theorem exists_natCard_eq_pow : ∃ N : ℕ, Nat.card k = p ^ N := by
  have := Fintype.ofFinite k
  obtain ⟨n, -, hn⟩ := FiniteField.card k p
  exact ⟨n, by rw [Nat.card_eq_fintype_card, hn]⟩

/-- A Witt vector of trace `1`, the paper's `α_0` ([Abrashkin 2010, §1.3][Abrashkin2010]). -/
def traceOne : 𝕎 k :=
  (WittVector.exists_trace_eq_one (exists_natCard_eq_pow (p := p) (k := k)).choose_spec).choose

/-- `traceOne` has trace `1`. -/
theorem trace_traceOne (hN : Nat.card k = p ^ N0) : WittVector.trace hN (traceOne : 𝕎 k) = 1 := by
  have h₀ := (exists_natCard_eq_pow (p := p) (k := k)).choose_spec
  obtain rfl : N0 = (exists_natCard_eq_pow (p := p) (k := k)).choose :=
    Nat.pow_right_injective hp.out.two_le (hN.symm.trans h₀)
  exact (WittVector.exists_trace_eq_one h₀).choose_spec

/-- Every Witt vector `x` over `k` is the sum of the
`algebraMap ℤ_[p] (𝕎 k) (WittVector.trace hN (x * traceDualBasis hN r)) * traceBasis hN r`. -/
theorem sum_trace_mul_traceDualBasis_smul (hN : Nat.card k = p ^ N0) (x : 𝕎 k) :
    ∑ r, algebraMap ℤ_[p] (𝕎 k) (WittVector.trace hN (x * traceDualBasis hN r)) *
      traceBasis hN r = x :=
  WittVector.sum_algebraMap_trace_mul_mul hN (trace_traceBasis_mul_traceDualBasis hN) x

/-- Every Witt vector `x` over `k` is the sum of the
`algebraMap ℤ_[p] (𝕎 k) (WittVector.trace hN (x * traceBasis hN r)) * traceDualBasis hN r`. -/
theorem sum_trace_mul_traceBasis_smul (hN : Nat.card k = p ^ N0) (x : 𝕎 k) :
    ∑ r, algebraMap ℤ_[p] (𝕎 k) (WittVector.trace hN (x * traceBasis hN r)) *
      traceDualBasis hN r = x :=
  WittVector.sum_algebraMap_trace_mul_mul hN
    (WittVector.trace_mul_eq_ite_symm hN (trace_traceBasis_mul_traceDualBasis hN)) x

/-- The `j`-th iterate of the Frobenius of `𝕎 k` depends only on `j` modulo `N0`. -/
theorem iterate_frobenius_eq_iterate_val (hN : Nat.card k = p ^ N0) (j : ℕ) :
    (WittVector.frobenius (p := p) (R := k))^[j] = WittVector.frobenius^[(j : ZMod N0).val] := by
  rw [ZMod.val_natCast, WittVector.iterate_frobenius_mod hN]

/-- The sum over `r` of `WittVector.frobenius^[j] (traceBasis hN r) * traceDualBasis hN r` is `1` if
`N0` divides `j`, and `0` otherwise. -/
theorem sum_iterate_frobenius_traceBasis_mul_traceDualBasis (hN : Nat.card k = p ^ N0) (j : ℕ) :
    ∑ r, WittVector.frobenius^[j] (traceBasis hN r) * traceDualBasis hN r =
      if (j : ZMod N0) = 0 then 1 else 0 :=
  WittVector.sum_iterate_frobenius_mul hN (trace_traceBasis_mul_traceDualBasis hN) j

/-- The sum over `r` of `traceBasis hN r * WittVector.frobenius^[j] (traceDualBasis hN r)` is `1` if
`N0` divides `j`, and `0` otherwise. -/
theorem sum_traceBasis_mul_iterate_frobenius_traceDualBasis (hN : Nat.card k = p ^ N0) (j : ℕ) :
    ∑ r, traceBasis hN r * WittVector.frobenius^[j] (traceDualBasis hN r) =
      if (j : ZMod N0) = 0 then 1 else 0 :=
  WittVector.sum_mul_iterate_frobenius hN (trace_traceBasis_mul_traceDualBasis hN) j

/-- Some `ℤ_[p]`-combination of the traces of the `traceDualBasis hN r` is `1`. -/
theorem exists_sum_mul_trace_traceDualBasis_eq_one (hN : Nat.card k = p ^ N0) :
    ∃ c : Fin N0 → ℤ_[p], ∑ r, c r * WittVector.trace hN (traceDualBasis hN r) = 1 := by
  refine ⟨fun r ↦ WittVector.trace hN (traceOne * traceBasis hN r), ?_⟩
  have h := congrArg (WittVector.trace hN) (sum_trace_mul_traceBasis_smul hN traceOne)
  simpa only [map_sum, WittVector.trace_algebraMap_mul, trace_traceOne] using h

/-- The coefficients of the `n`-th iterate of the coefficientwise Frobenius at `g` are the images
under the `n`-th iterate of the Frobenius of those of `g`. -/
theorem coeff_iterate_coeffFrobenius {ι R : Type*} [CommRing R] [CharP R p] (n : ℕ)
    (w : FreeMonoid ι) (g : WordSeries ι (𝕎 R)) :
    coeff w ((⇑(coeffFrobenius ι R))^[n] g) = WittVector.frobenius^[n] (coeff w g) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', coeff_coeffFrobenius, ih, iterate_succ_apply']

/-- The `N0`-th iterate of the coefficientwise Frobenius on word series over `𝕎 k` is the
identity. -/
theorem iterate_coeffFrobenius {ι : Type*} (hN : Nat.card k = p ^ N0) :
    (⇑(coeffFrobenius (p := p) ι k))^[N0] = id := by
  funext g
  ext w
  rw [coeff_iterate_coeffFrobenius, WittVector.iterate_frobenius_eq_id hN]
  rfl

end Trace

/-! ## Abstract descent -/

section Abstract

variable {k : Type*} [Field k] [Finite k] [CharP k p] {N0 : ℕ} (hN : Nat.card k = p ^ N0)
  {B : Type*} [Ring B] (c : WittVector p k →+* B) (σ : B →+* B)

/-- The `r`-th component of `b`: the sum over `n < N0` of `σ^[n] (c (traceDualBasis hN r) * b)`. For
`B` the extension of scalars to `𝕎 k` of an algebra over `ℤ_[p]` and `σ` the Frobenius, it is the
`r`-th coordinate of `b` in the basis `traceBasis hN` ([Abrashkin 2010, §1.2][Abrashkin2010]). -/
def traceComponent (r : Fin N0) (b : B) : B :=
  ∑ n ∈ Finset.range N0, (⇑σ)^[n] (c (traceDualBasis hN r) * b)

variable {c σ}

omit [Finite k] [CharP k p] in
/-- `σ^[n] (c x) = c (WittVector.frobenius^[n] x)` if this holds for `n = 1`. -/
private theorem iterate_apply_of_forall (hσc : ∀ x, σ (c x) = c (WittVector.frobenius x)) (n : ℕ)
    (x : 𝕎 k) : (⇑σ)^[n] (c x) = c (WittVector.frobenius^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ih, hσc, iterate_succ_apply']

/-- Every `b` is the sum of the `c (traceBasis hN r) * traceComponent hN c σ r b`. -/
theorem sum_mul_traceComponent (hσc : ∀ x, σ (c x) = c (WittVector.frobenius x)) (b : B) :
    ∑ r, c (traceBasis hN r) * traceComponent hN c σ r b = b := by
  have hN0 : 0 < N0 := Nat.pos_of_ne_zero (neZero_N0 hN).out
  have h : ∀ n r, c (traceBasis hN r) * (⇑σ)^[n] (c (traceDualBasis hN r) * b) =
      c (traceBasis hN r * WittVector.frobenius^[n] (traceDualBasis hN r)) * (⇑σ)^[n] b :=
    fun n r ↦ by rw [iterate_map_mul, iterate_apply_of_forall hσc, map_mul, mul_assoc]
  simp only [traceComponent, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [h, ← Finset.sum_mul, ← map_sum, sum_traceBasis_mul_iterate_frobenius_traceDualBasis]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 hN0) fun n hn hn0 ↦ by
    rw [ite_eq_right fun h ↦ hn0 (Nat.eq_zero_of_dvd_of_lt
      ((CharP.cast_eq_zero_iff (ZMod N0) N0 n).1 h) (Finset.mem_range.1 hn)), map_zero, zero_mul]]
  rw [Nat.cast_zero, ite_eq_left rfl, map_one, one_mul, iterate_zero_apply]

/-- The components are fixed by `σ` if `σ^[N0] = id`. -/
theorem apply_traceComponent (hσN : (⇑σ)^[N0] = id) (r : Fin N0) (b : B) :
    σ (traceComponent hN c σ r b) = traceComponent hN c σ r b := by
  set y := c (traceDualBasis hN r) * b
  have e₁ := Finset.sum_range_succ (fun n ↦ (⇑σ)^[n] y) N0
  have e₂ := Finset.sum_range_succ' (fun n ↦ (⇑σ)^[n] y) N0
  simp only [congrFun hσN y, id_eq] at e₁
  simp only [iterate_succ_apply', iterate_zero_apply] at e₂
  rw [traceComponent, map_sum]
  exact add_right_cancel (e₂.symm.trans e₁)

/-- An additive subgroup `N` of `B` stable under multiplication by `c x` on the left and under `σ`
contains `b` if and only if it contains all the components of `b`. -/
theorem mem_iff_forall_traceComponent_mem (hσc : ∀ x, σ (c x) = c (WittVector.frobenius x))
    (N : AddSubgroup B) (hNc : ∀ x, ∀ b ∈ N, c x * b ∈ N) (hNσ : ∀ b ∈ N, σ b ∈ N) {b : B} :
    b ∈ N ↔ ∀ r, traceComponent hN c σ r b ∈ N := by
  have hit : ∀ n, ∀ b ∈ N, (⇑σ)^[n] b ∈ N := fun n ↦ by
    induction n with
    | zero => exact fun b hb ↦ hb
    | succ n ih => exact fun b hb ↦ by rw [iterate_succ_apply']; exact hNσ _ (ih b hb)
  refine ⟨fun hb r ↦ sum_mem fun n _ ↦ hit n _ (hNc _ _ hb), fun h ↦ ?_⟩
  rw [← sum_mul_traceComponent hN hσc b]
  exact sum_mem fun r _ ↦ hNc _ _ (h r)

/-- An element `b` of an additive subgroup `N` of `B` stable under multiplication by `c x` on the
left and under `σ` is the sum of the `c (traceBasis hN r) * t r` for some elements `t r` of `N`
fixed by `σ`: `N` is generated over `c` by its elements fixed by `σ`
([Abrashkin 2010, §4.2][Abrashkin2010]). -/
theorem exists_eq_sum_of_mem (hσc : ∀ x, σ (c x) = c (WittVector.frobenius x))
    (hσN : (⇑σ)^[N0] = id) (N : AddSubgroup B) (hNc : ∀ x, ∀ b ∈ N, c x * b ∈ N)
    (hNσ : ∀ b ∈ N, σ b ∈ N) {b : B} (hb : b ∈ N) :
    ∃ t : Fin N0 → B, (∀ r, t r ∈ N ∧ σ (t r) = t r) ∧ b = ∑ r, c (traceBasis hN r) * t r :=
  ⟨fun r ↦ traceComponent hN c σ r b, fun r ↦
    ⟨(mem_iff_forall_traceComponent_mem hN hσc N hNc hNσ).1 hb r, apply_traceComponent hN hσN r b⟩,
    (sum_mul_traceComponent hN hσc b).symm⟩

end Abstract

/-! ## Components of word series over `𝕎 k` -/

section Component

/-- Constant series commute with every series. -/
private theorem C_mul_comm {ι R : Type*} [CommRing R] (x : R) (f : WordSeries ι R) :
    C x * f = f * C x :=
  ext fun w ↦ by rw [coeff_C_mul, coeff_mul_C, mul_comm]

/-- The scalar multiple `x • f` is the product `C x * f`. -/
private theorem smul_eq_C_mul {ι R : Type*} [CommRing R] (x : R) (f : WordSeries ι R) :
    x • f = C x * f :=
  ext fun w ↦ by rw [coeff_smul, coeff_C_mul, smul_eq_mul]

/-- A product of two terms `C a * u` and `C b * v` is `C (a * b) * (u * v)`. -/
private theorem C_mul_mul_C_mul {ι R : Type*} [CommRing R] (a b : R) (u v : WordSeries ι R) :
    C a * u * (C b * v) = C (a * b) * (u * v) := by
  rw [mul_assoc, ← mul_assoc u, ← C_mul_comm b u, mul_assoc, ← mul_assoc, ← map_mul]

variable {k : Type*} [Field k] [Finite k] [CharP k p] {N0 : ℕ} (hN : Nat.card k = p ^ N0)
  {ι κ : Type*}

/-- The `r`-th component of a word series `g` over `𝕎 k`: the word series over `ℤ_[p]` whose
coefficient at `w` is the trace of `coeff w g * traceDualBasis hN r`, the `r`-th coordinate of
`coeff w g` in the basis `traceBasis hN`. -/
def component (r : Fin N0) : WordSeries ι (𝕎 k) →ₗ[ℤ_[p]] WordSeries ι ℤ_[p] where
  toFun g := mk fun w ↦ WittVector.trace hN (coeff w g * traceDualBasis hN r)
  map_add' g h := ext fun w ↦ by simp only [coeff_mk, coeff_add, add_mul, map_add]
  map_smul' a g := ext fun w ↦ by
    simp only [coeff_mk, coeff_smul, smul_mul_assoc, map_smul, RingHom.id_apply]

/-- The coefficient of `component hN r g` at `w` is the trace of
`coeff w g * traceDualBasis hN r`. -/
@[simp]
theorem coeff_component (r : Fin N0) (w : FreeMonoid ι) (g : WordSeries ι (𝕎 k)) :
    coeff w (component hN r g) = WittVector.trace hN (coeff w g * traceDualBasis hN r) :=
  coeff_mk _ _

/-- The components of `C x * extendCoeff ι (𝕎 k) g` are multiples of `g`. -/
@[simp]
theorem component_C_mul_extendCoeff (r : Fin N0) (x : 𝕎 k) (g : WordSeries ι ℤ_[p]) :
    component hN r (C x * extendCoeff ι (𝕎 k) g) =
      WittVector.trace hN (x * traceDualBasis hN r) • g :=
  ext fun w ↦ by
    rw [coeff_component, coeff_C_mul, coeff_extendCoeff, coeff_smul, smul_eq_mul, mul_comm x,
      mul_assoc, WittVector.trace_algebraMap_mul, mul_comm]

/-- The components of `extendCoeff ι (𝕎 k) g` are multiples of `g`. -/
@[simp]
theorem component_extendCoeff (r : Fin N0) (g : WordSeries ι ℤ_[p]) :
    component hN r (extendCoeff ι (𝕎 k) g) = WittVector.trace hN (traceDualBasis hN r) • g := by
  simpa only [map_one, one_mul] using component_C_mul_extendCoeff hN r 1 g

/-- The extension of coefficients of a component of `g` is the abstract component of `g` for the
constant series and the coefficientwise Frobenius. -/
theorem extendCoeff_component (r : Fin N0) (g : WordSeries ι (𝕎 k)) :
    extendCoeff ι (𝕎 k) (component hN r g) =
      traceComponent hN (C : 𝕎 k →+* WordSeries ι (𝕎 k)) (coeffFrobenius ι k) r g :=
  ext fun w ↦ by
    rw [coeff_extendCoeff, coeff_component, WittVector.algebraMap_trace, traceComponent, coeff_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [coeff_iterate_coeffFrobenius, coeff_C_mul, mul_comm]

/-- Every word series `g` over `𝕎 k` is the sum of the
`C (traceBasis hN r) * extendCoeff ι (𝕎 k) (component hN r g)`. -/
theorem sum_C_mul_extendCoeff_component (g : WordSeries ι (𝕎 k)) :
    ∑ r, C (traceBasis hN r) * extendCoeff ι (𝕎 k) (component hN r g) = g :=
  ext fun w ↦ by
    rw [coeff_sum]
    simp only [coeff_C_mul, coeff_extendCoeff, coeff_component]
    exact (Finset.sum_congr rfl fun r _ ↦ mul_comm _ _).trans
      (sum_trace_mul_traceDualBasis_smul hN _)

/-- The decomposition is unique: the components of the sum of the
`C (traceBasis hN r) * extendCoeff ι (𝕎 k) (h r)` are the `h s`. -/
theorem component_sum_C_mul_extendCoeff (h : Fin N0 → WordSeries ι ℤ_[p]) (s : Fin N0) :
    component hN s (∑ r, C (traceBasis hN r) * extendCoeff ι (𝕎 k) (h r)) = h s := by
  simp only [map_sum, component_C_mul_extendCoeff, trace_traceBasis_mul_traceDualBasis, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The product of two word series over `𝕎 k` in terms of their components. -/
private theorem mul_eq_sum_sum (g h : WordSeries ι (𝕎 k)) :
    g * h = ∑ r, ∑ s, C (traceBasis hN r * traceBasis hN s) *
      extendCoeff ι (𝕎 k) (component hN r g * component hN s h) := by
  conv_lhs => rw [← sum_C_mul_extendCoeff_component hN g, ← sum_C_mul_extendCoeff_component hN h]
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
    rw [C_mul_mul_C_mul, map_mul (extendCoeff ι (𝕎 k))]

/-- The structure constant
`WittVector.trace hN (traceBasis hN r * traceBasis hN s * traceDualBasis hN t)`: the `t`-th
coordinate of `traceBasis hN r * traceBasis hN s`. -/
def structConst (r s t : Fin N0) : ℤ_[p] :=
  WittVector.trace hN (traceBasis hN r * traceBasis hN s * traceDualBasis hN t)

/-- The components of a product. -/
theorem component_mul (t : Fin N0) (g h : WordSeries ι (𝕎 k)) :
    component hN t (g * h) =
      ∑ r, ∑ s, structConst hN r s t • (component hN r g * component hN s h) := by
  rw [mul_eq_sum_sum hN g h]
  simp only [map_sum, component_C_mul_extendCoeff, structConst]

/-- The coefficientwise Frobenius in terms of the components. -/
private theorem coeffFrobenius_eq_sum (g : WordSeries ι (𝕎 k)) :
    coeffFrobenius ι k g = ∑ r, C (WittVector.frobenius (traceBasis hN r)) *
      extendCoeff ι (𝕎 k) (component hN r g) := by
  conv_lhs => rw [← sum_C_mul_extendCoeff_component hN g]
  simp only [map_sum, map_mul, coeffFrobenius_C, coeffFrobenius_extendCoeff]

/-- The components of the image of `g` under the coefficientwise Frobenius. -/
theorem component_coeffFrobenius (t : Fin N0) (g : WordSeries ι (𝕎 k)) :
    component hN t (coeffFrobenius ι k g) = ∑ s,
      WittVector.trace hN (WittVector.frobenius (traceBasis hN s) * traceDualBasis hN t) •
        component hN s g := by
  rw [coeffFrobenius_eq_sum hN g]
  simp only [map_sum, component_C_mul_extendCoeff]

/-- The components keep the filtration. -/
theorem component_mem_filtration {r : Fin N0} {n : ℕ} {g : WordSeries ι (𝕎 k)}
    (hg : g ∈ filtration n) : component hN r g ∈ filtration n := by
  rw [mem_filtration] at hg ⊢
  intro w hw
  rw [coeff_component, hg w hw, zero_mul, map_zero]

/-- The trace of a Witt vector whose first `M` coordinates vanish is divisible by `p ^ M`. -/
private theorem trace_mul_mem_span {M : ℕ} {x : 𝕎 k} (hx : x ∈ WittVector.wittKer p k M)
    (y : 𝕎 k) : WittVector.trace hN (x * y) ∈ Ideal.span {(p : ℤ_[p]) ^ M} := by
  have hit (j : ℕ) : ∀ z ∈ WittVector.wittKer p k M, WittVector.frobenius^[j] z ∈
      WittVector.wittKer p k M := by
    induction j with
    | zero => exact fun z hz ↦ hz
    | succ j ih =>
      intro z hz
      rw [iterate_succ_apply']
      exact WittVector.frobenius_mem_wittKer (ih z hz)
  rw [← WittVector.algebraMap_mem_wittKer_iff (R := k), WittVector.algebraMap_trace]
  exact sum_mem fun j _ ↦ hit j _ (Ideal.mul_mem_right y _ hx)

/-- The components take the level ideal modulo `WittVector.wittKer p k M` to the level ideal modulo
`p ^ M`. -/
theorem component_mem_levelIdeal {r : Fin N0} {S : Set ι} {M n : ℕ} {g : WordSeries ι (𝕎 k)}
    (hg : g ∈ levelIdeal S (WittVector.wittKer p k M) n) :
    component hN r g ∈ levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ M}) n :=
  mem_levelIdeal.2 fun w hw hS ↦ by
    rw [coeff_component]
    exact trace_mul_mem_span hN (mem_levelIdeal.1 hg w hw hS) _

end Component

/-! ## Descent of ideals -/

section Descent

variable {k : Type*} [Field k] [Finite k] [CharP k p] {N0 : ℕ} (hN : Nat.card k = p ^ N0)
  {ι : Type*}

/-- An additive subgroup `N` of the word series over `𝕎 k` stable under multiplication by the
constants on the left and under the coefficientwise Frobenius contains `g` if and only if it
contains the extensions of coefficients of the components of `g`
([Abrashkin 2010, §4.2][Abrashkin2010]). -/
theorem mem_iff_forall_extendCoeff_component_mem (N : AddSubgroup (WordSeries ι (𝕎 k)))
    (hNC : ∀ x, ∀ g ∈ N, C x * g ∈ N) (hNσ : ∀ g ∈ N, coeffFrobenius ι k g ∈ N)
    {g : WordSeries ι (𝕎 k)} :
    g ∈ N ↔ ∀ r, extendCoeff ι (𝕎 k) (component hN r g) ∈ N := by
  simp only [extendCoeff_component]
  exact mem_iff_forall_traceComponent_mem hN (fun x ↦ coeffFrobenius_C x) N hNC hNσ

/-- The extension of scalars to `𝕎 k` of an ideal `𝔞` of the word series over `ℤ_[p]`: the series
whose components all lie in `𝔞`. It is the ideal generated by the image of `𝔞`, the paper's `𝔞` ⊗
W(k) ([Abrashkin 2010, §4.2][Abrashkin2010]). -/
def extendIdeal (𝔞 : Ideal (WordSeries ι ℤ_[p])) : Ideal (WordSeries ι (𝕎 k)) where
  carrier := {g | ∀ r, component hN r g ∈ 𝔞}
  zero_mem' r := by rw [map_zero]; exact 𝔞.zero_mem
  add_mem' hg hh r := by rw [map_add]; exact 𝔞.add_mem (hg r) (hh r)
  smul_mem' a g hg t := by
    rw [smul_eq_mul, component_mul]
    exact sum_mem fun r _ ↦ sum_mem fun s _ ↦ by
      rw [smul_eq_C_mul]
      exact 𝔞.mul_mem_left _ (𝔞.mul_mem_left _ (hg s))

variable {hN} in
/-- A series lies in `extendIdeal hN 𝔞` if and only if its components lie in `𝔞`. -/
theorem mem_extendIdeal {𝔞 : Ideal (WordSeries ι ℤ_[p])} {g : WordSeries ι (𝕎 k)} :
    g ∈ extendIdeal hN 𝔞 ↔ ∀ r, component hN r g ∈ 𝔞 :=
  Iff.rfl

/-- The extension of scalars of a two-sided ideal is two-sided. -/
instance instIsTwoSidedExtendIdeal (𝔞 : Ideal (WordSeries ι ℤ_[p])) [𝔞.IsTwoSided] :
    (extendIdeal hN 𝔞).IsTwoSided where
  mul_mem_of_left b ha t := by
    rw [component_mul]
    exact sum_mem fun r _ ↦ sum_mem fun s _ ↦ by
      rw [smul_eq_C_mul]
      exact 𝔞.mul_mem_left _ (Ideal.mul_mem_right _ 𝔞 (ha r))

/-- The extension of scalars is monotone. -/
theorem extendIdeal_mono {𝔞 𝔟 : Ideal (WordSeries ι ℤ_[p])} (h : 𝔞 ≤ 𝔟) :
    extendIdeal hN 𝔞 ≤ extendIdeal hN 𝔟 :=
  fun _ hg r ↦ h (hg r)

/-- The extension of scalars of `𝔞` meets the series over `ℤ_[p]` in `𝔞`. -/
theorem comap_extendCoeff_extendIdeal (𝔞 : Ideal (WordSeries ι ℤ_[p])) :
    (extendIdeal hN 𝔞).comap (extendCoeff ι (𝕎 k)) = 𝔞 := by
  ext g
  rw [Ideal.mem_comap, mem_extendIdeal]
  simp only [component_extendCoeff, smul_eq_C_mul]
  refine ⟨fun h ↦ ?_, fun h r ↦ 𝔞.mul_mem_left _ h⟩
  obtain ⟨c, hc⟩ := exists_sum_mul_trace_traceDualBasis_eq_one hN
  have hg : g = ∑ r, C (c r) * (C (WittVector.trace hN (traceDualBasis hN r)) * g) := by
    simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, hc, map_one, one_mul]
  rw [hg]
  exact sum_mem fun r _ ↦ 𝔞.mul_mem_left _ (h r)

/-- The extension of scalars of an ideal is stable under the coefficientwise Frobenius. -/
theorem coeffFrobenius_mem_extendIdeal {𝔞 : Ideal (WordSeries ι ℤ_[p])} {g : WordSeries ι (𝕎 k)}
    (hg : g ∈ extendIdeal hN 𝔞) : coeffFrobenius ι k g ∈ extendIdeal hN 𝔞 := fun t ↦ by
  rw [component_coeffFrobenius]
  exact sum_mem fun s _ ↦ by
    rw [smul_eq_C_mul]
    exact 𝔞.mul_mem_left _ (hg s)

/-- The extension of scalars of an ideal is stable under multiplication by the constants. -/
theorem C_mul_mem_extendIdeal {𝔞 : Ideal (WordSeries ι ℤ_[p])} (x : 𝕎 k)
    {g : WordSeries ι (𝕎 k)} (hg : g ∈ extendIdeal hN 𝔞) : C x * g ∈ extendIdeal hN 𝔞 :=
  (extendIdeal hN 𝔞).mul_mem_left _ hg

/-- Every ideal `𝔑` of the word series over `𝕎 k` stable under the coefficientwise Frobenius is the
extension of scalars of its intersection with the series over `ℤ_[p]`, the paper's (𝔑 ∩ A) ⊗ W(k)
([Abrashkin 2010, §4.2][Abrashkin2010]). -/
theorem extendIdeal_comap_extendCoeff (𝔑 : Ideal (WordSeries ι (𝕎 k)))
    (hσ : ∀ g ∈ 𝔑, coeffFrobenius ι k g ∈ 𝔑) :
    extendIdeal hN (𝔑.comap (extendCoeff ι (𝕎 k))) = 𝔑 := by
  ext g
  rw [mem_extendIdeal]
  exact (mem_iff_forall_extendCoeff_component_mem hN 𝔑.toAddSubgroup
    (fun _ _ hg ↦ 𝔑.mul_mem_left _ hg) hσ).symm

/-- The extension of scalars of the level ideal modulo `p ^ M` is the level ideal modulo
`WittVector.wittKer p k M`. -/
theorem extendIdeal_levelIdeal (S : Set ι) (M n : ℕ) :
    extendIdeal hN (levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ M}) n) =
      levelIdeal S (WittVector.wittKer p k M) n := by
  ext g
  rw [mem_extendIdeal]
  refine ⟨fun h ↦ ?_, fun h r ↦ component_mem_levelIdeal hN h⟩
  rw [← sum_C_mul_extendCoeff_component hN g]
  exact sum_mem fun r _ ↦ Ideal.mul_mem_left _ _ (extendCoeff_mem_levelIdeal_iff.2 (h r))

/-- The extension of scalars commutes with infima. -/
theorem extendIdeal_iInf {ι' : Sort*} (𝔞 : ι' → Ideal (WordSeries ι ℤ_[p])) :
    extendIdeal hN (⨅ i, 𝔞 i) = ⨅ i, extendIdeal hN (𝔞 i) := by
  ext g
  simp only [mem_extendIdeal, Submodule.mem_iInf]
  exact forall_comm

end Descent

/-! ## Extension of scalars of algebra maps -/

section BaseChange

variable {k : Type*} [Field k] [Finite k] [CharP k p] {N0 : ℕ} (hN : Nat.card k = p ^ N0)
  {ι κ : Type*} (φ : WordSeries ι ℤ_[p] →ₐ[ℤ_[p]] WordSeries κ ℤ_[p])

/-- The additive map underlying `baseChange hN φ`. -/
def baseChangeAddHom : WordSeries ι (𝕎 k) →+ WordSeries κ (𝕎 k) where
  toFun g := ∑ r, C (traceBasis hN r) * extendCoeff κ (𝕎 k) (φ (component hN r g))
  map_zero' := by simp only [map_zero, mul_zero, Finset.sum_const_zero]
  map_add' g h := by simp only [map_add, mul_add, Finset.sum_add_distrib]

private theorem baseChangeAddHom_apply (g : WordSeries ι (𝕎 k)) :
    baseChangeAddHom hN φ g =
      ∑ r, C (traceBasis hN r) * extendCoeff κ (𝕎 k) (φ (component hN r g)) :=
  rfl

private theorem baseChangeAddHom_C_mul_extendCoeff (x : 𝕎 k) (g : WordSeries ι ℤ_[p]) :
    baseChangeAddHom hN φ (C x * extendCoeff ι (𝕎 k) g) = C x * extendCoeff κ (𝕎 k) (φ g) := by
  have h : ∀ r, C (traceBasis hN r) *
      extendCoeff κ (𝕎 k) (φ (component hN r (C x * extendCoeff ι (𝕎 k) g))) =
      C (algebraMap ℤ_[p] (𝕎 k) (WittVector.trace hN (x * traceDualBasis hN r)) *
        traceBasis hN r) * extendCoeff κ (𝕎 k) (φ g) := fun r ↦ by
    rw [component_C_mul_extendCoeff, map_smul, smul_eq_C_mul, map_mul, extendCoeff_C,
      ← mul_assoc, ← map_mul, mul_comm (traceBasis hN r)]
  rw [baseChangeAddHom_apply, Finset.sum_congr rfl fun r _ ↦ h r, ← Finset.sum_mul, ← map_sum,
    sum_trace_mul_traceDualBasis_smul]

/-- The extension of scalars to `𝕎 k` of a `ℤ_[p]`-algebra map `φ` between word series over `ℤ_[p]`:
the ring homomorphism taking `C x * extendCoeff ι (𝕎 k) g` to `C x * extendCoeff κ (𝕎 k) (φ g)`
(`baseChange_C_mul_extendCoeff`), the paper's extension of `φ` "W(k)-linearly"
([Abrashkin 2010, §4.2][Abrashkin2010]). -/
def baseChange : WordSeries ι (𝕎 k) →+* WordSeries κ (𝕎 k) :=
  { baseChangeAddHom hN φ with
    map_one' := by
      have h := baseChangeAddHom_C_mul_extendCoeff hN φ 1 1
      simp only [map_one, one_mul] at h
      exact h
    map_mul' := fun g h ↦ by
      change baseChangeAddHom hN φ (g * h) = baseChangeAddHom hN φ g * baseChangeAddHom hN φ h
      rw [mul_eq_sum_sum hN g h, map_sum, baseChangeAddHom_apply hN φ g,
        baseChangeAddHom_apply hN φ h, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [baseChangeAddHom_C_mul_extendCoeff, map_mul φ, map_mul (extendCoeff κ (𝕎 k)),
        C_mul_mul_C_mul] }

/-- `baseChange hN φ g` is the sum of the
`C (traceBasis hN r) * extendCoeff κ (𝕎 k) (φ (component hN r g))`. -/
theorem baseChange_apply (g : WordSeries ι (𝕎 k)) :
    baseChange hN φ g = ∑ r, C (traceBasis hN r) * extendCoeff κ (𝕎 k) (φ (component hN r g)) :=
  rfl

/-- `baseChange hN φ` takes `C x * extendCoeff ι (𝕎 k) g` to `C x * extendCoeff κ (𝕎 k) (φ g)`. -/
theorem baseChange_C_mul_extendCoeff (x : 𝕎 k) (g : WordSeries ι ℤ_[p]) :
    baseChange hN φ (C x * extendCoeff ι (𝕎 k) g) = C x * extendCoeff κ (𝕎 k) (φ g) :=
  baseChangeAddHom_C_mul_extendCoeff hN φ x g

/-- The components of `baseChange hN φ g` are the images under `φ` of those of `g`. -/
@[simp]
theorem component_baseChange (r : Fin N0) (g : WordSeries ι (𝕎 k)) :
    component hN r (baseChange hN φ g) = φ (component hN r g) := by
  rw [baseChange_apply]
  exact component_sum_C_mul_extendCoeff hN (fun r ↦ φ (component hN r g)) r

/-- `baseChange hN φ` extends `φ`. -/
@[simp]
theorem baseChange_extendCoeff (g : WordSeries ι ℤ_[p]) :
    baseChange hN φ (extendCoeff ι (𝕎 k) g) = extendCoeff κ (𝕎 k) (φ g) := by
  simpa only [map_one, one_mul] using baseChange_C_mul_extendCoeff hN φ 1 g

/-- `baseChange hN φ` fixes the constants. -/
@[simp]
theorem baseChange_C (x : 𝕎 k) : baseChange hN φ (C x) = C x := by
  simpa only [map_one, mul_one] using baseChange_C_mul_extendCoeff hN φ x 1

/-- `baseChange hN φ` is the only ring homomorphism taking `C x * extendCoeff ι (𝕎 k) g` to
`C x * extendCoeff κ (𝕎 k) (φ g)`. -/
theorem baseChange_unique (F : WordSeries ι (𝕎 k) →+* WordSeries κ (𝕎 k))
    (hF : ∀ x g, F (C x * extendCoeff ι (𝕎 k) g) = C x * extendCoeff κ (𝕎 k) (φ g)) :
    F = baseChange hN φ :=
  RingHom.ext fun g ↦ by
    conv_lhs => rw [← sum_C_mul_extendCoeff_component hN g]
    rw [map_sum, baseChange_apply]
    exact Finset.sum_congr rfl fun r _ ↦ hF _ _

/-- The extension of scalars of a composite is the composite of the extensions of scalars. -/
theorem baseChange_comp {μ : Type*} (ψ : WordSeries κ ℤ_[p] →ₐ[ℤ_[p]] WordSeries μ ℤ_[p]) :
    baseChange hN (ψ.comp φ) = (baseChange hN ψ).comp (baseChange hN φ) :=
  RingHom.ext fun g ↦ by
    rw [RingHom.comp_apply, baseChange_apply hN φ, map_sum, baseChange_apply]
    exact Finset.sum_congr rfl fun r _ ↦ (baseChange_C_mul_extendCoeff hN ψ _ _).symm

/-- The extension of scalars of the identity is the identity. -/
@[simp]
theorem baseChange_id :
    baseChange hN (AlgHom.id ℤ_[p] (WordSeries ι ℤ_[p])) = RingHom.id (WordSeries ι (𝕎 k)) :=
  RingHom.ext fun g ↦ sum_C_mul_extendCoeff_component hN g

/-- The extension of scalars commutes with the coefficientwise Frobenius. -/
theorem baseChange_coeffFrobenius (g : WordSeries ι (𝕎 k)) :
    baseChange hN φ (coeffFrobenius ι k g) = coeffFrobenius κ k (baseChange hN φ g) := by
  rw [coeffFrobenius_eq_sum hN g, map_sum, baseChange_apply, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [baseChange_C_mul_extendCoeff, map_mul, coeffFrobenius_C, coeffFrobenius_extendCoeff]

/-- The extension of scalars of a map keeping `filtration n` keeps `filtration n`. -/
theorem baseChange_mem_filtration {n : ℕ}
    (hφ : ∀ g ∈ filtration (ι := ι) (R := ℤ_[p]) n, φ g ∈ filtration n)
    {g : WordSeries ι (𝕎 k)} (hg : g ∈ filtration n) : baseChange hN φ g ∈ filtration n := by
  rw [baseChange_apply]
  exact sum_mem fun r _ ↦ Ideal.mul_mem_left _ _
    (map_mem_filtration _ (hφ _ (component_mem_filtration hN hg)))

/-- The extension of scalars of a map taking `𝔞` into `𝔟` takes `extendIdeal hN 𝔞` into
`extendIdeal hN 𝔟`. -/
theorem baseChange_mem_extendIdeal {𝔞 : Ideal (WordSeries ι ℤ_[p])}
    {𝔟 : Ideal (WordSeries κ ℤ_[p])} (h : ∀ a ∈ 𝔞, φ a ∈ 𝔟) {g : WordSeries ι (𝕎 k)}
    (hg : g ∈ extendIdeal hN 𝔞) : baseChange hN φ g ∈ extendIdeal hN 𝔟 :=
  mem_extendIdeal.2 fun r ↦ by
    rw [component_baseChange]
    exact h _ (hg r)

end BaseChange

end LocalFieldReconstruction
