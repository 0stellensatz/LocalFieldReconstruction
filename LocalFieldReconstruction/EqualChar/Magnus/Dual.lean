module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.ArtinSchreier.Letters
public import LocalFieldReconstruction.EqualChar.Magnus.DGenerators

/-!
# The Artin–Schreier basis indexed by the letters of Abrashkin's algebra, and its dual

Let `K` be a nonarchimedean local field of characteristic `p`, `π` a uniformizer of `𝒪[K]`, `b` a
basis of the residue field `𝓀[K]` over `ZMod p` indexed by `Fin N0`, and `a₀ : 𝓀[K]` an element of
trace `1`. The classes of the letter elements `asLetterElt hπ b a₀ x` form a basis
`asBasis hπ b ha₀` of the quotient `ArtinSchreierQuotient K p` of `K` by the image of the
Artin–Schreier map, indexed by the letters `MagnusLetter p N0` of Abrashkin's algebra. Evaluation on
this basis is an isomorphism `magnusDual hπ b ha₀ R` from the linear maps
`ArtinSchreierQuotient K p →ₗ[ZMod p] R` to the families `MagnusLetter p N0 → R`: the
identification, modulo `p`, of the dual of the quotient with the one-letter coefficients of the word
series in these letters, which Witt–Artin–Schreier theory gives
([Abrashkin 2010, §1.4][Abrashkin2010]).

This file holds the linear algebra of that identification, and no Galois group appears in it. For a
finite field `k` with `hN : Nat.card k = p ^ N0`, the coordinates `dCoord hN u b' m` of a family
`u : MagnusLetter p N0 → k` of one-letter coefficients are its coordinates in the generators
`D hN b' m`, and the evaluation identity `sum_dCoord_magnusDual_mul_pow` computes with them the
value of a linear map on `ArtinSchreierQuotient K p` at the class of the product of the Teichmüller
lift of `x : 𝓀[K]` and of `(π : K)⁻¹ ^ (b' : ℕ)`. These classes are the values of the linear map
`artinSchreierQuotientMonomial π b'`, and `frobeniusCoeff_comp_monomial` reads the evaluation
identity as the expansion in the powers of the Frobenius of the composite of a linear map with it.

## Main definitions

* `LocalFieldReconstruction.linearModP`, `LocalFieldReconstruction.residueLinearCoeff`: the
  one-letter coefficients modulo `p` of a word series over `ℤ_[p]`, and the residues of those of a
  word series over `𝕎 k`.
* `LocalFieldReconstruction.dCoord hN u b' m`: the coordinates modulo `p` in the generators
  `D hN b' m`.
* `LocalFieldReconstruction.asBasis hπ b ha₀`, `LocalFieldReconstruction.magnusDual hπ b ha₀ R`: the
  basis of `ArtinSchreierQuotient K p` formed by the classes of the letter elements, and evaluation
  on it.
* `LocalFieldReconstruction.artinSchreierQuotientCoord hπ a`: the coordinate of index `a` of the
  Artin–Schreier normal form, as a linear map on `ArtinSchreierQuotient K p`.
* `LocalFieldReconstruction.artinSchreierQuotientMonomial π b'`: the classes of the monomials of
  exponent `b'`, as a linear map from `𝓀[K]` to `ArtinSchreierQuotient K p`.

## Main statements

* `LocalFieldReconstruction.castHom_toZMod_trace`,
  `LocalFieldReconstruction.sum_castHom_toZMod_trace_smul`: the trace modulo `p` as a power sum, and
  the expansion of an element of `k` in the residues of `traceBasis hN`.
* `LocalFieldReconstruction.exists_eq_p_smul_add_of_linearModP_eq_zero`: a series without constant
  term whose one-letter coefficients vanish modulo `p` is the sum of a multiple of `p` and of a
  series in `WordSeries.filtration 2`.
* `LocalFieldReconstruction.coeff_zero_dCoeff_of_mk`,
  `LocalFieldReconstruction.residueLinearCoeff_baseChange_D`: the coordinates `dCoord` are the
  residues of the coefficients `dCoeff`, and the one-letter coefficients of the image of `D hN a 0`
  under an extension of scalars.
* `LocalFieldReconstruction.artinSchreierQuotientCoord_eq_sum`,
  `LocalFieldReconstruction.mk_teichmuller_mul_eq_sum`: the coordinate of index `a` in the basis
  `asBasis hπ b ha₀`, and the classes of the monomials in that basis.
* `LocalFieldReconstruction.residueLinearCoeff_D`,
  `LocalFieldReconstruction.sum_dCoord_magnusDual_mul_pow`: the generators `D hN a n` as linear maps
  on `ArtinSchreierQuotient K p`, and the evaluation identity.
* `LocalFieldReconstruction.frobeniusCoeff_comp_monomial`: the coordinates `dCoord` of a linear map
  on `ArtinSchreierQuotient K p` are the coefficients `frobeniusCoeff` of its composite with
  `artinSchreierQuotientMonomial π b'`.

## Notation

* `𝕎 R`: the Witt vectors `WittVector p R`, as a local notation.

## Implementation notes

* `b` is any basis of `𝓀[K]` over `ZMod p`, and the statements that meet the generators `D hN a n`
  take the hypothesis `hb : ∀ r, b r = (traceBasis hN r).coeff 0`. The `ZMod p`-algebra structure of
  `𝓀[K]` is a variable `[Algebra (ZMod p) 𝓀[K]]`, as in
  `LocalFieldReconstruction.EqualChar.ArtinSchreier.Letters`.
* The trace of `k` over its prime field is written as the power sum
  `∑ n ∈ Finset.range N0, y ^ p ^ n` and not with `Algebra.trace`, so that it needs no
  `ZMod p`-algebra structure on `k`. The prime field goes to `k` by `ZMod.castHom (dvd_refl p) k`.
* The index `m` of `dCoord hN u b' m` lies in `ZMod N0`, as that of `D hN a m` does, and enters
  through `m.val`.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

namespace LocalFieldReconstruction

open ValuativeRel
open TauCeti (WordSeries)
open TauCeti.WordSeries

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕎" => WittVector p

/-! ## The trace modulo `p` and the expansion in the residues of the trace basis -/

section Trace

variable {k : Type*} [Field k] [Finite k] [CharP k p] {N0 : ℕ} (hN : Nat.card k = p ^ N0)

/-- For `N0 ≠ 0`, a sum over `m : ZMod N0` of a function of `m.val` is the sum over
`Finset.range N0`. -/
private theorem sum_zmod_val [NeZero N0] {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ m : ZMod N0, f m.val = ∑ n ∈ Finset.range N0, f n :=
  Finset.sum_nbij' ZMod.val (fun j ↦ (j : ZMod N0))
    (fun n _ ↦ Finset.mem_range.2 (ZMod.val_lt n)) (fun _ _ ↦ Finset.mem_univ _)
    (fun n _ ↦ ZMod.natCast_zmod_val n) (fun _ hj ↦ ZMod.val_cast_of_lt (Finset.mem_range.1 hj))
    fun _ _ ↦ rfl

/-- For a finite field `k` with `hN : Nat.card k = p ^ N0`, the reduction modulo `p` of the trace of
a Witt vector `y` is, in `k`, the sum of the `y.coeff 0 ^ p ^ n` for `n < N0`: the trace of
`y.coeff 0` from `k` to its prime field, as a power sum. -/
theorem castHom_toZMod_trace (y : 𝕎 k) :
    ZMod.castHom (dvd_refl p) k (PadicInt.toZMod (WittVector.trace hN y)) =
      ∑ n ∈ Finset.range N0, y.coeff 0 ^ p ^ n := by
  have h := congrArg WittVector.constantCoeff (WittVector.algebraMap_trace hN y)
  rw [map_sum] at h
  simpa only [WittVector.constantCoeff_apply, WittVector.coeff_zero_algebraMap,
    WittVector.iterate_frobenius_coeff] using h

/-- For `x` in a finite field `k` with `hN : Nat.card k = p ^ N0`, the reduction modulo `p` of the
trace of `WittVector.teichmuller p x * traceDualBasis hN r` is the sum of the
`(x * (traceDualBasis hN r).coeff 0) ^ p ^ n` for `n < N0`. -/
theorem castHom_toZMod_trace_teichmuller_mul (x : k) (r : Fin N0) :
    ZMod.castHom (dvd_refl p) k (PadicInt.toZMod
        (WittVector.trace hN (WittVector.teichmuller p x * traceDualBasis hN r))) =
      ∑ n ∈ Finset.range N0, (x * (traceDualBasis hN r).coeff 0) ^ p ^ n := by
  rw [castHom_toZMod_trace, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]

/-- Every element `x` of a finite field `k` with `hN : Nat.card k = p ^ N0` is the combination of
the residues `(traceBasis hN r).coeff 0` whose coefficients are the reductions modulo `p` of the
traces of the `WittVector.teichmuller p x * traceDualBasis hN r`
([Abrashkin 2010, §1.2][Abrashkin2010]). -/
theorem sum_castHom_toZMod_trace_smul (x : k) :
    ∑ r, ZMod.castHom (dvd_refl p) k (PadicInt.toZMod
        (WittVector.trace hN (WittVector.teichmuller p x * traceDualBasis hN r))) *
      (traceBasis hN r).coeff 0 = x := by
  have h := congrArg WittVector.constantCoeff
    (sum_trace_mul_traceDualBasis_smul hN (WittVector.teichmuller p x))
  rw [map_sum] at h
  simpa only [map_mul, WittVector.constantCoeff_apply, WittVector.coeff_zero_algebraMap,
    WittVector.teichmuller_coeff_zero] using h

end Trace

/-! ## The one-letter coefficients modulo `p` -/

section LinearCoeff

variable {ι : Type*}

/-- The one-letter coefficients modulo `p` of a word series over `ℤ_[p]`: the additive map sending
`u` to the family of the `PadicInt.toZMod (linearCoeff u x)`, for the letters `x`. -/
def linearModP : WordSeries ι ℤ_[p] →+ (ι → ZMod p) where
  toFun u x := PadicInt.toZMod (linearCoeff u x)
  map_zero' := funext fun x ↦ by
    rw [linearCoeff_eq_coeff, coeff_zero, map_zero, Pi.zero_apply]
  map_add' u v := funext fun x ↦ by
    rw [linearCoeff_eq_coeff, coeff_add, map_add, Pi.add_apply, linearCoeff_eq_coeff,
      linearCoeff_eq_coeff]

/-- `linearModP u x` is the reduction modulo `p` of the coefficient of `u` at the letter `x`. -/
@[simp]
theorem linearModP_apply (u : WordSeries ι ℤ_[p]) (x : ι) :
    linearModP u x = PadicInt.toZMod (linearCoeff u x) :=
  rfl

/-- The one-letter coefficients modulo `p` of the letter `X x` are `1` at `x` and `0` elsewhere. -/
@[simp]
theorem linearModP_X [DecidableEq ι] (x : ι) :
    linearModP (X x : WordSeries ι ℤ_[p]) = Pi.single x 1 := by
  funext y
  rw [linearModP_apply, linearCoeff_eq_coeff, coeff_X, Pi.single_apply]
  by_cases h : y = x
  · rw [ite_eq_left h, ite_eq_left (congrArg FreeMonoid.of h), map_one]
  · rw [ite_eq_right h, ite_eq_right fun h' ↦ h (FreeMonoid.of_injective h'), map_zero]

/-- The one-letter coefficients modulo `p` of `1` vanish. -/
@[simp]
theorem linearModP_one : linearModP (1 : WordSeries ι ℤ_[p]) = 0 := by
  funext x
  rw [linearModP_apply, linearCoeff_eq_coeff, coeff_one, ite_eq_right (FreeMonoid.of_ne_one x),
    map_zero, Pi.zero_apply]

/-- The one-letter coefficients modulo `p` of `c • u` are `PadicInt.toZMod c` times those of `u`. -/
theorem linearModP_smul (c : ℤ_[p]) (u : WordSeries ι ℤ_[p]) :
    linearModP (c • u) = PadicInt.toZMod c • linearModP u := by
  funext x
  simp only [Pi.smul_apply, linearModP_apply, linearCoeff_eq_coeff, coeff_smul, smul_eq_mul,
    map_mul]

/-- The one-letter coefficients modulo `p` of a multiple of `p` vanish. -/
theorem linearModP_p_smul (u : WordSeries ι ℤ_[p]) : linearModP ((p : ℤ_[p]) • u) = 0 := by
  rw [linearModP_smul, map_natCast, ZMod.natCast_self, zero_smul]

/-- The one-letter coefficients modulo `p` of a word series in `WordSeries.filtration 2` vanish. -/
theorem linearModP_eq_zero_of_mem_filtration_two {w : WordSeries ι ℤ_[p]}
    (hw : w ∈ WordSeries.filtration 2) : linearModP w = 0 := by
  funext x
  rw [linearModP_apply, linearCoeff_eq_coeff, (WordSeries.mem_filtration _ _).1 hw (FreeMonoid.of x)
    (by rw [FreeMonoid.toList_of, List.length_singleton]; exact one_lt_two), map_zero,
    Pi.zero_apply]

/-- A word series `u` over `ℤ_[p]` without constant term (`hu : u ∈ WordSeries.filtration 1`) whose
one-letter coefficients vanish modulo `p` (`h : linearModP u = 0`) is the sum of `(p : ℤ_[p]) • v`,
for some `v` without constant term, and of some `w` in `WordSeries.filtration 2`. -/
theorem exists_eq_p_smul_add_of_linearModP_eq_zero {u : WordSeries ι ℤ_[p]}
    (hu : u ∈ WordSeries.filtration 1) (h : linearModP u = 0) :
    ∃ v ∈ WordSeries.filtration (ι := ι) (R := ℤ_[p]) 1,
      ∃ w ∈ WordSeries.filtration (ι := ι) (R := ℤ_[p]) 2, u = (p : ℤ_[p]) • v + w := by
  have hc : ∀ w : FreeMonoid ι, w.toList.length = 1 → ∃ c : ℤ_[p], c * p = coeff w u := by
    intro w hw
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 hw
    obtain rfl : w = FreeMonoid.of x := FreeMonoid.ext hx
    have h0 : coeff (FreeMonoid.of x) u ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
      rw [RingHom.mem_ker, ← linearCoeff_eq_coeff, ← linearModP_apply, h, Pi.zero_apply]
    rwa [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton'] at h0
  have hv : ∀ w : FreeMonoid ι,
      coeff w (mk fun w ↦ if hw : w.toList.length = 1 then (hc w hw).choose else 0) =
        if hw : w.toList.length = 1 then (hc w hw).choose else 0 :=
    fun w ↦ coeff_mk _ w
  refine ⟨mk fun w ↦ if hw : w.toList.length = 1 then (hc w hw).choose else 0,
    (WordSeries.mem_filtration _ _).2 fun w hw ↦ ?_, u - (p : ℤ_[p]) • _,
    (WordSeries.mem_filtration _ _).2 fun w hw ↦ ?_, (add_sub_cancel _ _).symm⟩
  · rw [hv, dite_eq_right (by omega)]
  · rw [coeff_sub, coeff_smul, smul_eq_mul, hv]
    by_cases h1 : w.toList.length = 1
    · rw [dite_eq_left h1, mul_comm, (hc w h1).choose_spec, sub_self]
    · rw [dite_eq_right h1, mul_zero, sub_zero]
      exact (WordSeries.mem_filtration _ _).1 hu w (by omega)

variable {k : Type*} [CommRing k]

/-- The residues of the one-letter coefficients of a word series over `𝕎 k`: the additive map
sending `g` to the family of the `(coeff (FreeMonoid.of x) g).coeff 0`, for the letters `x`. -/
def residueLinearCoeff : WordSeries ι (𝕎 k) →+ (ι → k) where
  toFun g x := (coeff (FreeMonoid.of x) g).coeff 0
  map_zero' := funext fun x ↦ by rw [coeff_zero, WittVector.zero_coeff, Pi.zero_apply]
  map_add' g h := funext fun x ↦ by rw [coeff_add, WittVector.add_coeff_zero, Pi.add_apply]

/-- `residueLinearCoeff g x` is the residue of the coefficient of `g` at the letter `x`. -/
@[simp]
theorem residueLinearCoeff_apply (g : WordSeries ι (𝕎 k)) (x : ι) :
    residueLinearCoeff g x = (coeff (FreeMonoid.of x) g).coeff 0 :=
  rfl

/-- The residues of the one-letter coefficients of `X x` are `1` at `x` and `0` elsewhere. -/
@[simp]
theorem residueLinearCoeff_X [DecidableEq ι] (x : ι) :
    residueLinearCoeff (X x : WordSeries ι (𝕎 k)) = Pi.single x 1 := by
  funext y
  rw [residueLinearCoeff_apply, coeff_X, Pi.single_apply]
  by_cases h : y = x
  · rw [ite_eq_left h, ite_eq_left (congrArg FreeMonoid.of h), WittVector.one_coeff_zero]
  · rw [ite_eq_right h, ite_eq_right fun h' ↦ h (FreeMonoid.of_injective h'), WittVector.zero_coeff]

/-- The residues of the one-letter coefficients of `C c * g` are `c.coeff 0` times those of `g`. -/
theorem residueLinearCoeff_C_mul (c : 𝕎 k) (g : WordSeries ι (𝕎 k)) :
    residueLinearCoeff (C c * g) = c.coeff 0 • residueLinearCoeff g := by
  funext x
  rw [residueLinearCoeff_apply, coeff_C_mul, WittVector.mul_coeff_zero, Pi.smul_apply,
    smul_eq_mul, residueLinearCoeff_apply]

/-- For a commutative ring `k` of characteristic `p`, the residues of the one-letter coefficients of
the image over `𝕎 k` of a word series `g` over `ℤ_[p]` are the images in `k` of the one-letter
coefficients of `g` modulo `p`. -/
theorem residueLinearCoeff_extendCoeff [CharP k p] (g : WordSeries ι ℤ_[p]) :
    residueLinearCoeff (extendCoeff ι (𝕎 k) g) =
      ZMod.castHom (dvd_refl p) k ∘ linearModP g := by
  funext x
  rw [residueLinearCoeff_apply, coeff_extendCoeff, WittVector.coeff_zero_algebraMap,
    Function.comp_apply, linearModP_apply, linearCoeff_eq_coeff]

end LinearCoeff

/-! ## Coordinates modulo `p` in the generators `D hN a n` -/

section DCoord

variable {k : Type*} [Field k] [Finite k] [CharP k p] {N0 : ℕ} (hN : Nat.card k = p ^ N0)

/-- For a finite field `k` with `hN : Nat.card k = p ^ N0`, the residue of the coefficient of
`D hN a n` at the letter `MagnusLetter.mk b' r` is `(traceBasis hN r).coeff 0 ^ p ^ n.val` if
`a = b'`, and `0` otherwise. -/
theorem residueLinearCoeff_D_mk (a b' : PrimeToPNat p) (n : ZMod N0) (r : Fin N0) :
    residueLinearCoeff (D hN a n) (MagnusLetter.mk b' r) =
      if a = b' then (traceBasis hN r).coeff 0 ^ p ^ n.val else 0 := by
  rw [D_eq_sum, map_sum, Finset.sum_apply, Finset.sum_eq_single r]
  · rw [residueLinearCoeff_C_mul, residueLinearCoeff_X, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, WittVector.iterate_frobenius_coeff]
    by_cases h : a = b'
    · rw [ite_eq_left h, ite_eq_left (by rw [h]), mul_one]
    · rw [ite_eq_right h, ite_eq_right fun h' ↦ h (MagnusLetter.mk_inj.1 h').1.symm, mul_zero]
  · intro s _ hs
    rw [residueLinearCoeff_C_mul, residueLinearCoeff_X, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, ite_eq_right fun h' ↦ hs (MagnusLetter.mk_inj.1 h').2.symm, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ r) h

/-- For a finite field `k` with `hN : Nat.card k = p ^ N0`, the coefficient of `D hN a n` at the
letter `MagnusLetter.zero` has residue `0`. -/
theorem residueLinearCoeff_D_zero (a : PrimeToPNat p) (n : ZMod N0) :
    residueLinearCoeff (D hN a n) MagnusLetter.zero = 0 := by
  rw [D_eq_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [residueLinearCoeff_C_mul, residueLinearCoeff_X, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, ite_eq_right (MagnusLetter.mk_ne_zero a s).symm, mul_zero]

/-- The coordinate at the generator `D hN b' m` of a family `u : MagnusLetter p N0 → k` of
one-letter coefficients, for a finite field `k` with `hN : Nat.card k = p ^ N0`: the sum over `r` of
the `(traceDualBasis hN r).coeff 0 ^ p ^ m.val * u (MagnusLetter.mk b' r)`
([Abrashkin 2010, §1.2][Abrashkin2010]). -/
def dCoord (u : MagnusLetter p N0 → k) (b' : PrimeToPNat p) (m : ZMod N0) : k :=
  ∑ r, (traceDualBasis hN r).coeff 0 ^ p ^ m.val * u (MagnusLetter.mk b' r)

/-- The coordinates `dCoord hN u b' m` are additive in `u`. -/
theorem dCoord_add (u v : MagnusLetter p N0 → k) (b' : PrimeToPNat p) (m : ZMod N0) :
    dCoord hN (u + v) b' m = dCoord hN u b' m + dCoord hN v b' m := by
  simp only [dCoord, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The coordinates `dCoord hN (c • u) b' m` of the multiple of `u` by `c : k` are `c` times the
coordinates `dCoord hN u b' m`. -/
theorem dCoord_smul (c : k) (u : MagnusLetter p N0 → k) (b' : PrimeToPNat p) (m : ZMod N0) :
    dCoord hN (c • u) b' m = c * dCoord hN u b' m := by
  rw [dCoord, dCoord, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- For a finite field `k` with `hN : Nat.card k = p ^ N0`, the residue of the coefficient at the
letter `DLetter.mk b' m` of a word series `g` over `𝕎 k` is the coordinate
`dCoord hN (residueLinearCoeff g) b' m` of the residues of its one-letter coefficients. -/
theorem coeff_zero_dCoeff_of_mk (g : WordSeries (MagnusLetter p N0) (𝕎 k)) (b' : PrimeToPNat p)
    (m : ZMod N0) :
    (dCoeff hN (FreeMonoid.of (DLetter.mk b' m)) g).coeff 0 =
      dCoord hN (residueLinearCoeff g) b' m := by
  rw [dCoeff_of_mk, ← WittVector.constantCoeff_apply, map_sum, dCoord]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_mul, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
    WittVector.iterate_frobenius_coeff, residueLinearCoeff_apply]

/-- For a finite field `k` with `hN : Nat.card k = p ^ N0`, the residue of the coefficient at the
letter `DLetter.zero` of a word series `g` over `𝕎 k` is that of its coefficient at
`MagnusLetter.zero`. -/
theorem coeff_zero_dCoeff_of_zero (g : WordSeries (MagnusLetter p N0) (𝕎 k)) :
    (dCoeff hN (FreeMonoid.of DLetter.zero) g).coeff 0 =
      residueLinearCoeff g MagnusLetter.zero := by
  rw [dCoeff_of_zero, residueLinearCoeff_apply]

/-- For a finite field `k` with `hN : Nat.card k = p ^ N0` and a `ℤ_[p]`-algebra map `φ` of
Abrashkin's algebra, the residues of the one-letter coefficients of the image of `D hN a 0` under
`baseChange hN φ` are the sum over `r` of `(traceBasis hN r).coeff 0` times the one-letter
coefficients modulo `p` of `φ (X (MagnusLetter.mk a r))` ([Abrashkin 2010, §2.3][Abrashkin2010]). -/
theorem residueLinearCoeff_baseChange_D
    (φ : WordSeries (MagnusLetter p N0) ℤ_[p] →ₐ[ℤ_[p]] WordSeries (MagnusLetter p N0) ℤ_[p])
    (a : PrimeToPNat p) :
    residueLinearCoeff (baseChange hN φ (D hN a 0)) =
      ∑ r, (traceBasis hN r).coeff 0 •
        (ZMod.castHom (dvd_refl p) k ∘ linearModP (φ (X (MagnusLetter.mk a r)))) := by
  rw [D_eq_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [ZMod.val_zero, Function.iterate_zero, id_eq, ← extendCoeff_X (p := p) (R := 𝕎 k),
    baseChange_C_mul_extendCoeff, residueLinearCoeff_C_mul, residueLinearCoeff_extendCoeff]

end DCoord

/-! ## The basis of the Artin–Schreier quotient and its dual -/

section LocalField

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharP K p] {π : 𝒪[K]} (hπ : Irreducible π) {N0 : ℕ}
  [Algebra (ZMod p) 𝓀[K]] (b : Module.Basis (Fin N0) (ZMod p) 𝓀[K]) {a₀ : 𝓀[K]}
  (ha₀ : Algebra.trace (ZMod p) 𝓀[K] a₀ = 1)

/-- The basis of `ArtinSchreierQuotient K p` over `ZMod p` formed by the classes of the letter
elements `asLetterElt hπ b a₀ x`, for a uniformizer `π` (`hπ : Irreducible π`), a basis `b` of
`𝓀[K]` over `ZMod p` and an element `a₀` of trace `1` (`ha₀ : Algebra.trace (ZMod p) 𝓀[K] a₀ = 1`)
([Abrashkin 2010, §1.4][Abrashkin2010]). -/
def asBasis : Module.Basis (MagnusLetter p N0) (ZMod p) (ArtinSchreierQuotient K p) :=
  Module.Basis.mk (v := fun x ↦ ArtinSchreierQuotient.mk p (asLetterElt hπ b a₀ x))
    (linearIndependent_iff'.2 fun S c hc x hx ↦ by
      simp only [ArtinSchreierQuotient.smul_mk] at hc
      rw [← map_sum, ArtinSchreierQuotient.mk_eq_zero_iff, mem_artinSchreierRange] at hc
      exact eq_zero_of_sum_asLetterElt_mem_range hπ b ha₀ S c hc x hx) (by
      intro q _
      refine ArtinSchreierQuotient.induction_on p q fun y ↦ ?_
      obtain ⟨w, S, c, rfl⟩ := exists_eq_pow_sub_add_sum_asLetterElt hπ b ha₀ y
      rw [map_add, ArtinSchreierQuotient.mk_pow_sub_self, zero_add, map_sum]
      refine Submodule.sum_mem _ fun x _ ↦ ?_
      rw [← ArtinSchreierQuotient.smul_mk]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩))

/-- The vector of index `x` of `asBasis hπ b ha₀` is the class of `asLetterElt hπ b a₀ x`. -/
theorem asBasis_apply (x : MagnusLetter p N0) :
    asBasis hπ b ha₀ x = ArtinSchreierQuotient.mk p (asLetterElt hπ b a₀ x) :=
  Module.Basis.mk_apply _ _ x

/-- Evaluation on the classes of the letter elements: the isomorphism from the linear maps
`ArtinSchreierQuotient K p →ₗ[ZMod p] R`, for a commutative `ZMod p`-algebra `R`, to the families
`MagnusLetter p N0 → R`, sending `χ` to its values at the vectors of `asBasis hπ b ha₀`
([Abrashkin 2010, §1.4][Abrashkin2010]). -/
def magnusDual (R : Type*) [CommRing R] [Algebra (ZMod p) R] :
    (ArtinSchreierQuotient K p →ₗ[ZMod p] R) ≃ₗ[R] (MagnusLetter p N0 → R) :=
  ((asBasis hπ b ha₀).constr R).symm

section Dual

variable (R : Type*) [CommRing R] [Algebra (ZMod p) R]

/-- `magnusDual hπ b ha₀ R χ x` is the value of `χ` at the class of the letter element of `x`. -/
@[simp]
theorem magnusDual_apply (χ : ArtinSchreierQuotient K p →ₗ[ZMod p] R) (x : MagnusLetter p N0) :
    magnusDual hπ b ha₀ R χ x = χ (ArtinSchreierQuotient.mk p (asLetterElt hπ b a₀ x)) := by
  rw [magnusDual, Module.Basis.constr_symm_apply, asBasis_apply]

/-- The linear map with the values `u x` at the classes of the letter elements sends `q` to the
combination of the `u x` with the coordinates of `q` in `asBasis hπ b ha₀` as coefficients. -/
theorem magnusDual_symm_apply (u : MagnusLetter p N0 → R) (q : ArtinSchreierQuotient K p) :
    (magnusDual hπ b ha₀ R).symm u q = ((asBasis hπ b ha₀).repr q).sum fun x c ↦ c • u x := by
  rw [magnusDual, LinearEquiv.symm_symm, Module.Basis.constr_apply]

end Dual

/-- The linear form with the value `1` at the class of the letter element of `x` and `0` at those of
the other letters is the coordinate of index `x` in `asBasis hπ b ha₀`. -/
theorem magnusDual_symm_single (x : MagnusLetter p N0) :
    (magnusDual hπ b ha₀ (ZMod p)).symm (Pi.single x 1) = (asBasis hπ b ha₀).coord x := by
  refine (asBasis hπ b ha₀).ext fun y ↦ ?_
  rw [magnusDual, LinearEquiv.symm_symm, Module.Basis.constr_basis, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply]
  exact if_congr eq_comm rfl rfl

/-! ## The coordinates of the Artin–Schreier normal form -/

/-- The coordinate of index `a` of the Artin–Schreier normal form, as a linear map on
`ArtinSchreierQuotient K p`: the class of `y` goes to `artinSchreierCoord p a` of the Laurent series
of `y` in the uniformizer `π` (`hπ : Irreducible π`) ([Abrashkin 2010, §1.4][Abrashkin2010]). -/
def artinSchreierQuotientCoord (a : PrimeToPNat p) : ArtinSchreierQuotient K p →ₗ[ZMod p] 𝓀[K] :=
  (ArtinSchreierQuotient.lift p
    ((artinSchreierCoord p a).comp (laurentSeriesEquiv p hπ).symm.toRingHom.toAddMonoidHom)
    fun y ↦ by
      change artinSchreierCoord p a ((laurentSeriesEquiv p hπ).symm (y ^ p - y)) = 0
      rw [map_sub, map_pow, artinSchreierCoord_pow_sub_self]).toZModLinearMap p

/-- The coordinate of index `a` of the class of `y` is that of the Laurent series of `y`. -/
@[simp]
theorem artinSchreierQuotientCoord_mk (a : PrimeToPNat p) (y : K) :
    artinSchreierQuotientCoord hπ a (ArtinSchreierQuotient.mk p y) =
      artinSchreierCoord p a ((laurentSeriesEquiv p hπ).symm y) :=
  rfl

/-- The coordinate of index `a` of the class of the letter element of `MagnusLetter.mk a' r` is
`b r` if `a = a'`, and `0` otherwise. -/
theorem artinSchreierQuotientCoord_asBasis_mk (a a' : PrimeToPNat p) (r : Fin N0) :
    artinSchreierQuotientCoord hπ a (asBasis hπ b ha₀ (MagnusLetter.mk a' r)) =
      if a = a' then b r else 0 := by
  rw [asBasis_apply, artinSchreierQuotientCoord_mk, laurentSeriesEquiv_symm_asLetterElt_mk,
    artinSchreierCoord_single]

/-- The coordinates of the class of the letter element of `MagnusLetter.zero` vanish. -/
theorem artinSchreierQuotientCoord_asBasis_zero (a : PrimeToPNat p) :
    artinSchreierQuotientCoord hπ a (asBasis hπ b ha₀ MagnusLetter.zero) = 0 := by
  rw [asBasis_apply, artinSchreierQuotientCoord_mk, laurentSeriesEquiv_symm_asLetterElt_zero,
    ← HahnSeries.ofPowerSeries_C, artinSchreierCoord_ofPowerSeries]

/-- The coordinate of index `a` of `q` is the sum over `r` of `b r` times the coordinate of `q` at
the letter `MagnusLetter.mk a r` in `asBasis hπ b ha₀`. -/
theorem artinSchreierQuotientCoord_eq_sum (a : PrimeToPNat p) (q : ArtinSchreierQuotient K p) :
    artinSchreierQuotientCoord hπ a q =
      ∑ r, algebraMap (ZMod p) 𝓀[K] ((asBasis hπ b ha₀).repr q (MagnusLetter.mk a r)) * b r := by
  have h : artinSchreierQuotientCoord hπ a = ∑ r, (LinearMap.id.smulRight (b r)) ∘ₗ
      (asBasis hπ b ha₀).coord (MagnusLetter.mk a r) := by
    refine (asBasis hπ b ha₀).ext fun x ↦ ?_
    rcases x with ⟨a', s⟩ | ⟨⟨⟩⟩
    · simp [artinSchreierQuotientCoord_asBasis_mk, Finsupp.single_apply, ite_and, eq_comm]
    · simp [artinSchreierQuotientCoord_asBasis_zero]
  rw [h, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [LinearMap.comp_apply, LinearMap.smulRight_apply, LinearMap.id_apply,
      Module.Basis.coord_apply, Algebra.smul_def]

/-- The class of the product of the Teichmüller lift of `x : 𝓀[K]` and of `(π : K)⁻¹ ^ (b' : ℕ)` is
the combination of the classes of the letter elements of the `MagnusLetter.mk b' r` with the
coordinates of `x` in the basis `b` as coefficients. -/
theorem mk_teichmuller_mul_eq_sum (x : 𝓀[K]) (b' : PrimeToPNat p) :
    ArtinSchreierQuotient.mk p ((teichmullerRingHom K p x : K) * (π : K)⁻¹ ^ (b' : ℕ)) =
      ∑ r, b.repr x r • asBasis hπ b ha₀ (MagnusLetter.mk b' r) := by
  let T : 𝓀[K] →+* K := (Subring.subtype 𝒪[K]).comp (teichmullerRingHom K p)
  have hT : ∀ c : ZMod p, T (algebraMap (ZMod p) 𝓀[K] c) = (ZMod.cast c : K) :=
    DFunLike.congr_fun (RingHom.ext_zmod (T.comp (algebraMap (ZMod p) 𝓀[K]))
      (ZMod.castHom (dvd_refl p) K))
  simp only [asBasis_apply, ArtinSchreierQuotient.smul_mk, asLetterElt_mk]
  rw [← map_sum]
  refine congrArg _ ?_
  change T x * _ = ∑ r, _ * (T (b r) * _)
  conv_lhs => rw [← b.sum_repr x]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Algebra.smul_def, map_mul, hT, mul_assoc]

/-- For a uniformizer `π` (`hπ : Irreducible π`), the coordinate of index `a` of the class of the
product of the Teichmüller lift of `x : 𝓀[K]` and of `(π : K)⁻¹ ^ (b' : ℕ)` is `x` if `a = b'`, and
`0` otherwise ([Abrashkin 2010, §1.4][Abrashkin2010]). -/
theorem artinSchreierQuotientCoord_mk_teichmuller_mul (a b' : PrimeToPNat p) (x : 𝓀[K]) :
    artinSchreierQuotientCoord hπ a (ArtinSchreierQuotient.mk p
      ((teichmullerRingHom K p x : K) * (π : K)⁻¹ ^ (b' : ℕ))) = if a = b' then x else 0 := by
  rw [artinSchreierQuotientCoord_mk, ← asLetterElt_mk hπ (fun _ : Fin 1 ↦ x) 0 b' 0,
    laurentSeriesEquiv_symm_asLetterElt_mk, artinSchreierCoord_single]

/-! ## The generators `D hN a n` as linear maps on the Artin–Schreier quotient -/

/-- The generator `D hN a n` corresponds, under `magnusDual hπ b ha₀ 𝓀[K]`, to the linear map
sending a class to the `p ^ n.val`-th power of its coordinate of index `a`. Here
`hN : Nat.card 𝓀[K] = p ^ N0`, and `b` is the family of the residues of `traceBasis hN`,
`hb : ∀ r, b r = (traceBasis hN r).coeff 0` ([Abrashkin 2010, §1.4][Abrashkin2010]). -/
theorem residueLinearCoeff_D (hN : Nat.card 𝓀[K] = p ^ N0)
    (hb : ∀ r, b r = (traceBasis hN r).coeff 0) (a : PrimeToPNat p) (n : ZMod N0) :
    residueLinearCoeff (D hN a n) = magnusDual hπ b ha₀ 𝓀[K]
      ((iterateFrobenius 𝓀[K] p n.val).toAddMonoidHom.toZModLinearMap p ∘ₗ
        artinSchreierQuotientCoord hπ a) := by
  funext x
  rw [magnusDual_apply, LinearMap.comp_apply, ← asBasis_apply hπ b ha₀]
  rcases x with ⟨a', r⟩ | ⟨⟩
  · rw [residueLinearCoeff_D_mk, artinSchreierQuotientCoord_asBasis_mk]
    by_cases h : a = a'
    · rw [ite_eq_left h, ite_eq_left h, hb]
      rfl
    · rw [ite_eq_right h, ite_eq_right h, map_zero]
  · rw [residueLinearCoeff_D_zero, artinSchreierQuotientCoord_asBasis_zero, map_zero]

/-- The coordinates of `x : 𝓀[K]` in the basis `b` are the reductions modulo `p` of the traces of
the `WittVector.teichmuller p x * traceDualBasis hN r`, when `hN : Nat.card 𝓀[K] = p ^ N0` and
`hb : ∀ r, b r = (traceBasis hN r).coeff 0`. -/
theorem repr_eq_toZMod_trace (hN : Nat.card 𝓀[K] = p ^ N0)
    (hb : ∀ r, b r = (traceBasis hN r).coeff 0) (x : 𝓀[K]) (r : Fin N0) :
    b.repr x r = PadicInt.toZMod
      (WittVector.trace hN (WittVector.teichmuller p x * traceDualBasis hN r)) := by
  have h := congrFun (b.repr_sum_self fun r ↦ PadicInt.toZMod
    (WittVector.trace hN (WittVector.teichmuller p x * traceDualBasis hN r))) r
  have hx : ∑ r, PadicInt.toZMod (WittVector.trace hN
      (WittVector.teichmuller p x * traceDualBasis hN r)) • b r = x :=
    (Finset.sum_congr rfl fun r _ ↦ by
      rw [Algebra.smul_def, hb, RingHom.ext_zmod (algebraMap (ZMod p) 𝓀[K])
        (ZMod.castHom (dvd_refl p) 𝓀[K])]).trans (sum_castHom_toZMod_trace_smul hN x)
  rwa [hx] at h

/-- The evaluation identity: for a linear map `χ` from `ArtinSchreierQuotient K p` to `𝓀[K]`, the
sum over `m : ZMod N0` of the `dCoord hN (magnusDual hπ b ha₀ 𝓀[K] χ) b' m * x ^ p ^ m.val` is the
value of `χ` at the class of the product of the Teichmüller lift of `x` and of
`(π : K)⁻¹ ^ (b' : ℕ)`. Here `N0 ≠ 0`, `hN : Nat.card 𝓀[K] = p ^ N0`, and `b` is the family of the
residues of `traceBasis hN`, `hb : ∀ r, b r = (traceBasis hN r).coeff 0`
([Abrashkin 2010, §1.4][Abrashkin2010]). -/
theorem sum_dCoord_magnusDual_mul_pow [NeZero N0] (hN : Nat.card 𝓀[K] = p ^ N0)
    (hb : ∀ r, b r = (traceBasis hN r).coeff 0) (χ : ArtinSchreierQuotient K p →ₗ[ZMod p] 𝓀[K])
    (b' : PrimeToPNat p) (x : 𝓀[K]) :
    ∑ m : ZMod N0, dCoord hN (magnusDual hπ b ha₀ 𝓀[K] χ) b' m * x ^ p ^ m.val =
      χ (ArtinSchreierQuotient.mk p ((teichmullerRingHom K p x : K) * (π : K)⁻¹ ^ (b' : ℕ))) := by
  rw [mk_teichmuller_mul_eq_sum hπ b ha₀, map_sum]
  simp only [dCoord, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [LinearMap.map_smul, Algebra.smul_def, repr_eq_toZMod_trace b hN hb,
    RingHom.ext_zmod (algebraMap (ZMod p) 𝓀[K]) (ZMod.castHom (dvd_refl p) 𝓀[K]),
    castHom_toZMod_trace_teichmuller_mul, ← sum_zmod_val, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [magnusDual_apply, asBasis_apply, mul_pow]
  ring

/-! ## The expansion in the powers of the Frobenius on the monomials -/

variable (π) in
/-- The classes of the monomials of exponent `b'`, as a linear map from `𝓀[K]` to
`ArtinSchreierQuotient K p`: `x` goes to the class of the product of the Teichmüller lift of `x` and
of `(π : K)⁻¹ ^ (b' : ℕ)`. -/
def artinSchreierQuotientMonomial (b' : PrimeToPNat p) :
    𝓀[K] →ₗ[ZMod p] ArtinSchreierQuotient K p :=
  ((ArtinSchreierQuotient.mk p).comp ((AddMonoidHom.mulRight ((π : K)⁻¹ ^ (b' : ℕ))).comp
    ((Subring.subtype 𝒪[K]).comp (teichmullerRingHom K p)).toAddMonoidHom)).toZModLinearMap p

variable (π) in
/-- `artinSchreierQuotientMonomial π b' x` is the class of the product of the Teichmüller lift of
`x` and of `(π : K)⁻¹ ^ (b' : ℕ)`. -/
@[simp]
theorem artinSchreierQuotientMonomial_apply (b' : PrimeToPNat p) (x : 𝓀[K]) :
    artinSchreierQuotientMonomial π b' x =
      ArtinSchreierQuotient.mk p ((teichmullerRingHom K p x : K) * (π : K)⁻¹ ^ (b' : ℕ)) :=
  rfl

/-- For a linear map `χ` from `ArtinSchreierQuotient K p` to `𝓀[K]`, the coefficient of index `n` of
the expansion of `χ ∘ₗ artinSchreierQuotientMonomial π b'` in the powers of the Frobenius is the
coordinate `dCoord hN (magnusDual hπ b ha₀ 𝓀[K] χ) b' n`. Here `hN : Nat.card 𝓀[K] = p ^ N0`, and
`b` is the family of the residues of `traceBasis hN`, `hb : ∀ r, b r = (traceBasis hN r).coeff 0`
([Abrashkin 2010, §2.3][Abrashkin2010]). -/
theorem frobeniusCoeff_comp_monomial (hN : Nat.card 𝓀[K] = p ^ N0)
    (hb : ∀ r, b r = (traceBasis hN r).coeff 0) (χ : ArtinSchreierQuotient K p →ₗ[ZMod p] 𝓀[K])
    (b' : PrimeToPNat p) (n : Fin N0) :
    frobeniusCoeff p N0 hN (χ ∘ₗ artinSchreierQuotientMonomial π b') n =
      dCoord hN (magnusDual hπ b ha₀ 𝓀[K] χ) b' ((n : ℕ) : ZMod N0) := by
  have := neZero_N0 hN
  refine (congrFun (frobeniusCoeff_unique_self p N0 hN
    (fun n ↦ dCoord hN (magnusDual hπ b ha₀ 𝓀[K] χ) b' ((n : ℕ) : ZMod N0)) fun x ↦ ?_) n).symm
  rw [LinearMap.comp_apply, artinSchreierQuotientMonomial_apply,
    ← sum_dCoord_magnusDual_mul_pow hπ b ha₀ hN hb χ b' x, Fin.sum_univ_eq_sum_range
      (fun j ↦ dCoord hN (magnusDual hπ b ha₀ 𝓀[K] χ) b' (j : ZMod N0) * x ^ p ^ j),
    ← sum_zmod_val]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [ZMod.natCast_zmod_val]

end LocalField

end LocalFieldReconstruction
