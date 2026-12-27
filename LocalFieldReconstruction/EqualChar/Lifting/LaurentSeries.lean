module

public import Mathlib
public import LocalFieldReconstruction.WittVector.LaurentSeries
public import LocalFieldReconstruction.EqualChar.Lifting.WittArtinSchreier

/-!
# The Laurent series over the Witt vectors in the liftings

Let `k` be a perfect field and `Ω` a field, both of characteristic `p`, and `φ : k⸨X⸩ →+* Ω` a ring
homomorphism, typically the embedding of a local field of characteristic `p` with residue field `k`
and uniformizer `φ (HahnSeries.single 1 1)`. The ring homomorphism
`laurentSeriesLift p φ : (𝕎 k)⸨X⸩ →+* 𝕎 Ω` takes its values in the lifting
`lifting p φ.fieldRange (φ (HahnSeries.single 1 1)) M` of the image of `φ` modulo `p ^ M`, for every
`M`, and so in the absolute lifting: the Laurent series over the Witt vectors of `k` in the
Teichmüller representative of the uniformizer lie in the liftings
([Abrashkin 2010, §1.1, p.4][Abrashkin2010]).

Modulo `wittKer p Ω M` it is a ring homomorphism `laurentSeriesLiftQuot p φ M` into
`liftingQuot p φ.fieldRange (φ (HahnSeries.single 1 1)) M`, the lifting modulo `p ^ M` as a ring. It
commutes with the Frobenius, which acts on `(𝕎 k)⸨X⸩` as `laurentFrobenius p k`, and with the
passage to a lower level, to a larger subfield and along ring homomorphisms of the ambient fields.
It factors through the Laurent series over the Witt vectors of length `M` of `k`, injectively: an
element of `(𝕎 k)⸨X⸩` is sent into `wittKer p Ω M` exactly when all its coefficients lie in
`wittKer p k M`. On the constants it makes the lifting modulo `p ^ M` an algebra over the Witt
vectors of length `M` of `k`, compatibly with the Frobenius.

The file closes with two facts used in the comparison of liftings of
[Abrashkin 2010, §4][Abrashkin2010]: the tails of the solutions of the Artin–Schreier type equations
of `LocalFieldReconstruction.PowerSeries.exists_sub_expandMap_eq` pushed through
`laurentSeriesLift p φ`, and the congruence modulo `wittKer p Ω (M + 1)` between the `p ^ M`-th
powers of `laurentSeriesLift p φ f` and of the Teichmüller representative of its zeroth coordinate.

## Main definitions

* `LocalFieldReconstruction.laurentSeriesLiftQuot p φ M`: the ring homomorphism
  `(𝕎 k)⸨X⸩ →+* liftingQuot p φ.fieldRange (φ (HahnSeries.single 1 1)) M` induced by
  `laurentSeriesLift p φ`.
* `LocalFieldReconstruction.truncatedConstLift p φ M`: its restriction to the constants, through the
  Witt vectors `TruncatedWittVector p M k` of length `M`.
* `LocalFieldReconstruction.laurentSeriesLiftTrunc p φ M`: the ring homomorphism
  `(TruncatedWittVector p M k)⸨X⸩ →+* liftingQuot p φ.fieldRange (φ (HahnSeries.single 1 1)) M`
  through which `laurentSeriesLiftQuot p φ M` factors.

## Main statements

* `LocalFieldReconstruction.laurentSeriesLift_mem_lifting`,
  `LocalFieldReconstruction.laurentSeriesLift_mem_absLifting`: the image of `laurentSeriesLift p φ`
  lies in every lifting of the image of `φ`, and in its absolute lifting.
* `LocalFieldReconstruction.liftingQuotFrobenius_laurentSeriesLiftQuot`,
  `LocalFieldReconstruction.liftingQuotLevel_laurentSeriesLiftQuot`,
  `LocalFieldReconstruction.liftingQuotInclusion_laurentSeriesLiftQuot`,
  `LocalFieldReconstruction.liftingQuotRingHom_laurentSeriesLiftQuot`,
  `LocalFieldReconstruction.liftingQuotRingHom_id_laurentSeriesLiftQuot`: the compatibility of
  `laurentSeriesLiftQuot p φ M` with the maps between the rings `liftingQuot`.
* `LocalFieldReconstruction.truncatedConstLift_truncate_frobenius`: `truncatedConstLift p φ M`
  commutes with the Frobenius.
* `LocalFieldReconstruction.laurentSeriesLift_mem_wittKer_iff`,
  `LocalFieldReconstruction.laurentSeriesLiftTrunc_injective`: the kernel modulo `wittKer p Ω M`.
* `LocalFieldReconstruction.laurentSeriesLift_eq_sum_add_iterate_of_sub_expandMap_eq`,
  `LocalFieldReconstruction.teichmuller_pow_sub_laurentSeriesLift_pow_mem_wittKer`: the facts used
  in [Abrashkin 2010, §4][Abrashkin2010].

## Notation

* `𝕎 R`: the Witt vectors `WittVector p R`, as a local notation.

## Implementation notes

* The perfectness of `k` is necessary for `LocalFieldReconstruction.laurentSeriesLift_mem_lifting`.
  For `a : k` that is not a `p`-th power, the zeroth coordinate of
  `laurentSeriesLift p φ (HahnSeries.C (WittVector.teichmuller p a))` is `φ (HahnSeries.C a)`, while
  modulo `wittKer p Ω 2` every element of the lifting of `φ.fieldRange` modulo `p ^ 2` is a sum of
  products of powers of the Teichmüller representative of `φ (HahnSeries.single 1 1)` with Witt
  vectors whose coordinates are `p`-th powers of elements of `φ.fieldRange`, and so has its zeroth
  coordinate in the image under `φ` of the Laurent series over the `p`-th powers of `k`, which does
  not contain `φ (HahnSeries.C a)`.
* The proof of `LocalFieldReconstruction.laurentSeriesLift_mem_lifting` uses no closure argument and
  no topology. It splits a Laurent series by its exponents modulo `p ^ (M - 1)`, by Tau Ceti's
  `LaurentSeries.sum_single_mul_expand_contract`, into a finite sum of monomials `X ^ r` times
  series in `X ^ p ^ (M - 1)`. Those series are, by the perfectness of `k`, the images under the
  `M - 1`-st iterate of `laurentFrobenius p k` of Laurent series, which `laurentSeriesLift p φ`
  sends to Witt vectors with coordinates in `powLevel p φ.fieldRange (M - 1)`.
* `laurentSeriesLift p φ` does not depend on `M`. The statement at level `M` is
  `laurentSeriesLift p φ` modulo `wittKer p Ω M`, that is `laurentSeriesLiftQuot p φ M`, and for
  `M' ≤ M` the map at level `M'` is the one at level `M` followed by `liftingQuotLevel`, by
  definition. The prime `p` is an explicit argument of `laurentSeriesLiftQuot`, as of
  `laurentSeriesLift`: it cannot be read off `φ`.
* There is no Frobenius on `TruncatedWittVector p M k` in Mathlib, so the compatibility of
  `truncatedConstLift p φ M` with the Frobenius is stated on the image of `WittVector.truncate M`.
* The image of `laurentSeriesLift p φ` is a proper subring of the absolute lifting: the sum over `n`
  of `p ^ n` times the `n`-th power of the inverse of the Teichmüller representative of
  `φ (HahnSeries.single 1 1)` converges coordinatewise, lies in the absolute lifting, and is not the
  image of a Laurent series. At each finite level `laurentSeriesLiftTrunc p φ M` is injective, and
  it is onto the lifting modulo `p ^ M` ([Abrashkin 2010, §1.1, p.4][Abrashkin2010]); that
  surjectivity, which no consumer uses, is not proved here.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

open Function
open scoped PowerSeries LaurentSeries
open _root_.WittVector (teichmuller)
open LocalFieldReconstruction.WittVector

namespace LocalFieldReconstruction

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕎" => _root_.WittVector p

/-! ## Preliminaries -/

section Preliminaries

variable {k : Type*} [CommRing k]

/-- `laurentFrobenius p k` sends the constant `HahnSeries.C w` to the constant
`HahnSeries.C (WittVector.frobenius w)`. -/
theorem laurentFrobenius_C (w : 𝕎 k) :
    laurentFrobenius p k (HahnSeries.C w) = HahnSeries.C (WittVector.frobenius w) := by
  rw [HahnSeries.C_apply, HahnSeries.C_apply, laurentFrobenius_single, mul_zero]

/-- Two ring homomorphisms `φ φ' : k⸨X⸩ →+* Ω` that agree on the constants give the same
`laurentSeriesLift` on the constants. -/
theorem laurentSeriesLift_C_eq_of_comp_C_eq {Ω : Type*} [CommRing Ω] {φ φ' : k⸨X⸩ →+* Ω}
    (h : φ.comp HahnSeries.C = φ'.comp HahnSeries.C) (w : 𝕎 k) :
    laurentSeriesLift p φ (HahnSeries.C w) = laurentSeriesLift p φ' (HahnSeries.C w) := by
  rw [laurentSeriesLift_C, laurentSeriesLift_C, h]

/-- A Laurent series all of whose coefficients are divisible by `a` is `HahnSeries.C a` times a
Laurent series. -/
private theorem exists_eq_C_mul_of_forall_dvd {R : Type*} [CommRing R] {a : R} {f : R⸨X⸩}
    (h : ∀ i, a ∣ f.coeff i) : ∃ g : R⸨X⸩, f = HahnSeries.C a * g := by
  classical
  let d : ZeroHom R R := ⟨fun x ↦ if hx : a ∣ x ∧ x ≠ 0 then hx.1.choose else 0, by simp⟩
  refine ⟨f.map d, HahnSeries.ext (funext fun i ↦ ?_)⟩
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  change f.coeff i = a * (if hx : a ∣ f.coeff i ∧ f.coeff i ≠ 0 then hx.1.choose else 0)
  split_ifs with hx
  · exact hx.1.choose_spec
  · rw [mul_zero]
    by_contra hne
    exact hx ⟨h i, hne⟩

/-- Truncating the coefficients of Laurent series over the Witt vectors is onto. -/
theorem mapRingHom_truncate_surjective (M : ℕ) :
    Surjective (HahnSeries.mapRingHom (Γ := ℤ) (WittVector.truncate (p := p) (R := k) M)) :=
  fun x ↦ RingHom.mem_rangeS.1 (HahnSeries.mem_map_rangeS.2 fun g ↦
    RingHom.mem_rangeS.2 (WittVector.truncate_surjective p M k (x.coeff g)))

end Preliminaries

/-! ## The image in the liftings -/

section Lifting

variable {k : Type*} [Field k] [CharP k p] [PerfectRing k p] {Ω : Type*} [Field Ω] [CharP Ω p]
  (φ : k⸨X⸩ →+* Ω)

/-- Over a perfect ring, the substitution of `X ^ p ^ m` for `X` is the `m`-th iterate of
`laurentFrobenius p k`, after the `m`-th power of the inverse of the Frobenius on the
coefficients. -/
private theorem expand_eq_iterate_laurentFrobenius (m : ℕ) (g : (𝕎 k)⸨X⸩) :
    LaurentSeries.expand (𝕎 k) (p.toPNat hp.out.pos ^ m) g =
      (laurentFrobenius p k)^[m]
        (HahnSeries.mapRingHom (((_root_.WittVector.frobeniusEquiv p k).symm : 𝕎 k →+* 𝕎 k) ^ m)
          g) := by
  have hψ : RightInverse ((_root_.WittVector.frobeniusEquiv p k).symm : 𝕎 k →+* 𝕎 k)
      WittVector.frobenius :=
    (_root_.WittVector.frobeniusEquiv p k).apply_symm_apply
  rw [iterate_laurentFrobenius]
  refine congr_arg _ (HahnSeries.ext (funext fun i ↦ ?_))
  rw [HahnSeries.coeff_mapRingHom, HahnSeries.coeff_mapRingHom, RingHom.coe_pow, RingHom.coe_pow]
  exact (hψ.iterate m (g.coeff i)).symm

/-- For a perfect field `k`, `laurentSeriesLift p φ f` lies in the lifting of the image of `φ`
modulo `p ^ M` with respect to `φ (HahnSeries.single 1 1)`, for every `M`: the Laurent series over
the Witt vectors of `k` in the Teichmüller representative of the uniformizer lie in the lifting
([Abrashkin 2010, §1.1, p.4][Abrashkin2010]). -/
theorem laurentSeriesLift_mem_lifting (f : (𝕎 k)⸨X⸩) (M : ℕ) :
    laurentSeriesLift p φ f ∈ lifting p φ.fieldRange (φ (HahnSeries.single 1 1)) M := by
  obtain _ | m := M
  · rw [lifting_zero]
    exact Subring.mem_top _
  -- step 1: split by exponents modulo `p ^ m`
  rw [← LaurentSeries.sum_single_mul_expand_contract (p.toPNat hp.out.pos ^ m) f, map_sum]
  refine sum_mem fun r _ ↦ ?_
  rw [map_mul]
  refine mul_mem ?_ ?_
  -- step 2: the monomials go to powers of the Teichmüller representative of the uniformizer
  · have hmon (n : ℕ) : laurentSeriesLift p φ (HahnSeries.single (n : ℤ) 1) ∈
        lifting p φ.fieldRange (φ (HahnSeries.single 1 1)) (m + 1) := by
      rw [show HahnSeries.single (n : ℤ) (1 : 𝕎 k) = HahnSeries.single 1 1 ^ n by
        rw [HahnSeries.single_pow, one_pow, nsmul_one], map_pow, laurentSeriesLift_single_one]
      exact pow_mem teichmuller_mem_lifting n
    exact hmon r
  -- step 3: undo the Frobenius on the coefficients
  · rw [expand_eq_iterate_laurentFrobenius, ← iterate_frobenius_laurentSeriesLift]
    -- step 4: the coordinates are `p ^ m`-th powers of elements of `φ.fieldRange`
    refine wittSubring_le_lifting (mem_wittSubring_iff.2 fun i ↦ ?_)
    rw [_root_.WittVector.iterate_frobenius_coeff]
    exact pow_mem_powLevel
      (mem_wittSubring_iff.1 (laurentSeriesLift_mem_wittSubring_fieldRange (p := p) φ _) i) m

/-- For a perfect field `k`, `laurentSeriesLift p φ f` lies in the absolute lifting of the image of
`φ` with respect to `φ (HahnSeries.single 1 1)` ([Abrashkin 2010, §1.1, p.4][Abrashkin2010]). -/
theorem laurentSeriesLift_mem_absLifting (f : (𝕎 k)⸨X⸩) :
    laurentSeriesLift p φ f ∈ absLifting p φ.fieldRange (φ (HahnSeries.single 1 1)) :=
  mem_absLifting_iff.2 fun M ↦ laurentSeriesLift_mem_lifting φ f (M + 1)

/-! ## The lifting modulo `p ^ M` as a ring -/

variable (p) in
/-- The ring homomorphism `(𝕎 k)⸨X⸩ →+* liftingQuot p φ.fieldRange (φ (HahnSeries.single 1 1)) M`
induced by `laurentSeriesLift p φ`: the Laurent series over the Witt vectors of `k` in the
Teichmüller representative of the uniformizer, in the lifting modulo `p ^ M`
([Abrashkin 2010, §1.1, p.4][Abrashkin2010]). -/
def laurentSeriesLiftQuot (M : ℕ) :
    (𝕎 k)⸨X⸩ →+* liftingQuot p φ.fieldRange (φ (HahnSeries.single 1 1)) M :=
  (liftingQuotMk p φ.fieldRange (φ (HahnSeries.single 1 1)) M).comp
    ((laurentSeriesLift p φ).codRestrict _ fun f ↦ laurentSeriesLift_mem_lifting φ f M)

/-- `laurentSeriesLiftQuot p φ M` sends `f` to the class of `laurentSeriesLift p φ f`. -/
theorem laurentSeriesLiftQuot_apply (M : ℕ) (f : (𝕎 k)⸨X⸩) :
    laurentSeriesLiftQuot p φ M f =
      liftingQuotMk p φ.fieldRange (φ (HahnSeries.single 1 1)) M
        ⟨laurentSeriesLift p φ f, laurentSeriesLift_mem_lifting φ f M⟩ :=
  rfl

/-- `laurentSeriesLiftQuot p φ M` commutes with the Frobenius, acting on `(𝕎 k)⸨X⸩` as
`laurentFrobenius p k` ([Abrashkin 2010, §1.1, p.4][Abrashkin2010]). -/
theorem liftingQuotFrobenius_laurentSeriesLiftQuot (M : ℕ) (f : (𝕎 k)⸨X⸩) :
    liftingQuotFrobenius p φ.fieldRange (φ (HahnSeries.single 1 1)) M
        (laurentSeriesLiftQuot p φ M f) =
      laurentSeriesLiftQuot p φ M (laurentFrobenius p k f) := by
  rw [laurentSeriesLiftQuot_apply, laurentSeriesLiftQuot_apply, liftingQuotFrobenius_mk]
  exact congr_arg _ (Subtype.ext (frobenius_laurentSeriesLift φ f))

/-- The iterates of the Frobenius commute with `laurentSeriesLiftQuot p φ M`, acting on `(𝕎 k)⸨X⸩`
as the iterates of `laurentFrobenius p k`. -/
theorem iterate_liftingQuotFrobenius_laurentSeriesLiftQuot (M u : ℕ) (f : (𝕎 k)⸨X⸩) :
    (liftingQuotFrobenius p φ.fieldRange (φ (HahnSeries.single 1 1)) M)^[u]
        (laurentSeriesLiftQuot p φ M f) =
      laurentSeriesLiftQuot p φ M ((laurentFrobenius p k)^[u] f) := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [iterate_succ_apply', ih, liftingQuotFrobenius_laurentSeriesLiftQuot,
      ← iterate_succ_apply' (f := ⇑(laurentFrobenius p k))]

/-- For `M' ≤ M`, `laurentSeriesLiftQuot p φ M` followed by the truncation to level `M'` is
`laurentSeriesLiftQuot p φ M'`. -/
theorem liftingQuotLevel_laurentSeriesLiftQuot {M M' : ℕ} (h : M' ≤ M) (f : (𝕎 k)⸨X⸩) :
    liftingQuotLevel h (laurentSeriesLiftQuot p φ M f) = laurentSeriesLiftQuot p φ M' f :=
  rfl

/-- For a subfield `L` containing the image of `φ`, `laurentSeriesLiftQuot p φ M` followed by the
inclusion into the lifting of `L` sends `f` to the class of `laurentSeriesLift p φ f`. -/
theorem liftingQuotInclusion_laurentSeriesLiftQuot {L : Subfield Ω} (h : φ.fieldRange ≤ L)
    (M : ℕ) (f : (𝕎 k)⸨X⸩) :
    liftingQuotInclusion h (laurentSeriesLiftQuot p φ M f) =
      liftingQuotMk p L (φ (HahnSeries.single 1 1)) M
        ⟨laurentSeriesLift p φ f, lifting_mono h (laurentSeriesLift_mem_lifting φ f M)⟩ :=
  rfl

/-- For a ring homomorphism `τ : Ω →+* Ω'` sending the image of `φ` into `L'` and
`φ (HahnSeries.single 1 1)` to `t'`, `laurentSeriesLiftQuot p φ M` followed by
`liftingQuotRingHom τ` sends `f` to the class of `laurentSeriesLift p (τ.comp φ) f`. -/
theorem liftingQuotRingHom_laurentSeriesLiftQuot {Ω' : Type*} [Field Ω'] [CharP Ω' p]
    {L' : Subfield Ω'} {t' : Ω'} (τ : Ω →+* Ω') (hτL : φ.fieldRange.map τ ≤ L')
    (ht : τ (φ (HahnSeries.single 1 1)) = t') (M : ℕ) (f : (𝕎 k)⸨X⸩) :
    liftingQuotRingHom τ hτL ht (laurentSeriesLiftQuot p φ M f) =
      liftingQuotMk p L' t' M ⟨laurentSeriesLift p (τ.comp φ) f,
        map_mem_lifting_of_map_le hτL ht (laurentSeriesLift_mem_lifting φ f M)⟩ :=
  rfl

/-- For a subfield `L` containing the image of `φ` and `t` equal to `φ (HahnSeries.single 1 1)`,
`laurentSeriesLiftQuot p φ M` followed by `liftingQuotRingHom (RingHom.id Ω)` sends `f` to the class
of `laurentSeriesLift p φ f` in the lifting of `L` with respect to `t`. -/
theorem liftingQuotRingHom_id_laurentSeriesLiftQuot {L : Subfield Ω} {t : Ω}
    (hL : φ.fieldRange.map (RingHom.id Ω) ≤ L) (ht : RingHom.id Ω (φ (HahnSeries.single 1 1)) = t)
    (M : ℕ) (f : (𝕎 k)⸨X⸩) :
    liftingQuotRingHom (RingHom.id Ω) hL ht (laurentSeriesLiftQuot p φ M f) =
      liftingQuotMk p L t M ⟨laurentSeriesLift p φ f,
        map_mem_lifting_of_map_le hL ht (laurentSeriesLift_mem_lifting φ f M)⟩ :=
  rfl

/-! ## The constants -/

/-- The constants lying in `wittKer p k M` go to `0` in the lifting modulo `p ^ M`. -/
theorem ker_truncate_le (M : ℕ) :
    RingHom.ker (WittVector.truncate (p := p) (R := k) M) ≤
      RingHom.ker ((laurentSeriesLiftQuot p φ M).comp HahnSeries.C) := fun w hw ↦ by
  rw [RingHom.mem_ker, RingHom.comp_apply, laurentSeriesLiftQuot_apply, liftingQuotMk_eq_zero_iff]
  change laurentSeriesLift p φ (HahnSeries.C w) ∈ wittKer p Ω M
  rw [laurentSeriesLift_C]
  exact map_mem_wittKer _ (mem_wittKer_iff.2 ((WittVector.mem_ker_truncate M w).1 hw))

variable (p) in
/-- The ring homomorphism from the Witt vectors of length `M` of `k` into
`liftingQuot p φ.fieldRange (φ (HahnSeries.single 1 1)) M` induced by `laurentSeriesLift p φ` on the
constants, which makes the lifting modulo `p ^ M` an algebra over them
([Abrashkin 2010, §1.1, p.4][Abrashkin2010]). -/
def truncatedConstLift (M : ℕ) :
    TruncatedWittVector p M k →+* liftingQuot p φ.fieldRange (φ (HahnSeries.single 1 1)) M :=
  (WittVector.truncate M).liftOfSurjective (WittVector.truncate_surjective p M k)
    ⟨(laurentSeriesLiftQuot p φ M).comp HahnSeries.C, ker_truncate_le φ M⟩

/-- `truncatedConstLift p φ M` sends the truncation of `w` to the image of the constant
`HahnSeries.C w` under `laurentSeriesLiftQuot p φ M`. -/
theorem truncatedConstLift_truncate (M : ℕ) (w : 𝕎 k) :
    truncatedConstLift p φ M (WittVector.truncate M w) =
      laurentSeriesLiftQuot p φ M (HahnSeries.C w) :=
  RingHom.liftOfSurjective_comp_apply _ _ _ w

/-- `truncatedConstLift p φ M` commutes with the Frobenius. -/
theorem truncatedConstLift_truncate_frobenius (M : ℕ) (w : 𝕎 k) :
    truncatedConstLift p φ M (WittVector.truncate M (WittVector.frobenius w)) =
      liftingQuotFrobenius p φ.fieldRange (φ (HahnSeries.single 1 1)) M
        (truncatedConstLift p φ M (WittVector.truncate M w)) := by
  rw [truncatedConstLift_truncate, truncatedConstLift_truncate,
    liftingQuotFrobenius_laurentSeriesLiftQuot, laurentFrobenius_C]

/-! ## The kernel -/

/-- For a perfect field `k`, `laurentSeriesLift p φ f` lies in `wittKer p Ω M` if and only if all
the coefficients of `f` lie in `wittKer p k M`. -/
theorem laurentSeriesLift_mem_wittKer_iff {f : (𝕎 k)⸨X⸩} {M : ℕ} :
    laurentSeriesLift p φ f ∈ wittKer p Ω M ↔ ∀ i, f.coeff i ∈ wittKer p k M := by
  have hdvd {f : (𝕎 k)⸨X⸩} {M : ℕ} (h : ∀ i, f.coeff i ∈ wittKer p k M) :
      ∃ g, f = HahnSeries.C ((p : 𝕎 k) ^ M) * g :=
    exists_eq_C_mul_of_forall_dvd fun i ↦ Ideal.mem_span_singleton.1
      ((_root_.WittVector.mem_span_p_pow_iff_le_coeff_eq_zero _ M).2 (mem_wittKer_iff.1 (h i)))
  have hmul (M : ℕ) (g : (𝕎 k)⸨X⸩) : laurentSeriesLift p φ (HahnSeries.C ((p : 𝕎 k) ^ M) * g) =
      (p : 𝕎 Ω) ^ M * laurentSeriesLift p φ g := by
    rw [map_mul, laurentSeriesLift_C, map_pow, map_natCast]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction M generalizing f with
    | zero => simp [wittKer_zero]
    | succ M ih =>
      obtain ⟨g, rfl⟩ := hdvd (ih (wittKer_succ_le M h))
      rw [hmul, add_comm, p_pow_mul_mem_wittKer_add_iff, mem_wittKer_one_iff,
        coeff_zero_laurentSeriesLift, map_eq_zero_iff φ φ.injective] at h
      intro i
      rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, add_comm,
        p_pow_mul_mem_wittKer_add_iff, mem_wittKer_one_iff]
      simpa using congr_arg (fun x ↦ x.coeff i) h
  · obtain ⟨g, rfl⟩ := hdvd h
    rw [hmul]
    exact Ideal.mul_mem_right _ _ (p_pow_mem_wittKer M)

/-- The Laurent series whose coefficients have vanishing truncations go to `0` in the lifting modulo
`p ^ M`. -/
theorem ker_mapRingHom_truncate_le (M : ℕ) :
    RingHom.ker (HahnSeries.mapRingHom (Γ := ℤ) (WittVector.truncate (p := p) (R := k) M)) ≤
      RingHom.ker (laurentSeriesLiftQuot p φ M) := fun f hf ↦ by
  rw [RingHom.mem_ker, laurentSeriesLiftQuot_apply, liftingQuotMk_eq_zero_iff]
  refine (laurentSeriesLift_mem_wittKer_iff φ).2 fun i ↦
    mem_wittKer_iff.2 ((WittVector.mem_ker_truncate M _).1 (RingHom.mem_ker.2 ?_))
  rw [← HahnSeries.coeff_mapRingHom, RingHom.mem_ker.1 hf, HahnSeries.coeff_zero]

variable (p) in
/-- The ring homomorphism from the Laurent series over the Witt vectors of length `M` of `k` into
`liftingQuot p φ.fieldRange (φ (HahnSeries.single 1 1)) M` induced by `laurentSeriesLift p φ`. It is
injective, and its image is the ring that [Abrashkin 2010, §1.1, p.4][Abrashkin2010] writes as the
Laurent series in the uniformizer over the Witt vectors of length `M` of `k`. -/
def laurentSeriesLiftTrunc (M : ℕ) :
    (TruncatedWittVector p M k)⸨X⸩ →+* liftingQuot p φ.fieldRange (φ (HahnSeries.single 1 1)) M :=
  (HahnSeries.mapRingHom (WittVector.truncate M)).liftOfSurjective
    (mapRingHom_truncate_surjective M) ⟨laurentSeriesLiftQuot p φ M, ker_mapRingHom_truncate_le φ M⟩

/-- `laurentSeriesLiftTrunc p φ M` sends `f` with its coefficients truncated to
`laurentSeriesLiftQuot p φ M f`. -/
theorem laurentSeriesLiftTrunc_mapRingHom_truncate (M : ℕ) (f : (𝕎 k)⸨X⸩) :
    laurentSeriesLiftTrunc p φ M (HahnSeries.mapRingHom (WittVector.truncate M) f) =
      laurentSeriesLiftQuot p φ M f :=
  RingHom.liftOfSurjective_comp_apply _ _ _ f

/-- `laurentSeriesLiftTrunc p φ M` is injective. -/
theorem laurentSeriesLiftTrunc_injective (M : ℕ) : Injective (laurentSeriesLiftTrunc p φ M) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨f, rfl⟩ := mapRingHom_truncate_surjective (p := p) (k := k) M x
  rw [laurentSeriesLiftTrunc_mapRingHom_truncate, laurentSeriesLiftQuot_apply,
    liftingQuotMk_eq_zero_iff] at hx
  have h := (laurentSeriesLift_mem_wittKer_iff φ).1 hx
  refine HahnSeries.ext (funext fun i ↦ ?_)
  rw [HahnSeries.coeff_mapRingHom, HahnSeries.coeff_zero]
  exact RingHom.mem_ker.1 ((WittVector.mem_ker_truncate M _).2 (mem_wittKer_iff.1 (h i)))

end Lifting

/-! ## Artin–Schreier type equations and congruences of powers -/

section ArtinSchreier

variable {k : Type*} [CommRing k] {Ω : Type*} [CommRing Ω] (φ : k⸨X⸩ →+* Ω)

/-- Let `π` be a permutation of a type `ι`. If the families `w` and `g` of power series satisfy
`w j - PowerSeries.expandMap p WittVector.frobenius (w (π.symm j)) = g j` for all `j`, then the
image of `w j` under `laurentSeriesLift p φ` is the sum over `u < N` of the `u`-th iterate of the
Frobenius at the image of `g (π.symm^[u] j)`, plus the `N`-th iterate of the Frobenius at the image
of `w (π.symm^[N] j)`, for every `N` ([Abrashkin 2010, §4.5][Abrashkin2010]). -/
theorem laurentSeriesLift_eq_sum_add_iterate_of_sub_expandMap_eq [CharP k p] {ι : Type*}
    (π : ι ≃ ι) {w g : ι → (𝕎 k)⟦X⟧}
    (h : ∀ j, w j - PowerSeries.expandMap p WittVector.frobenius (w (π.symm j)) = g j) (N : ℕ)
    (j : ι) :
    laurentSeriesLift p φ (HahnSeries.ofPowerSeries ℤ (𝕎 k) (w j)) =
      ∑ u ∈ Finset.range N, WittVector.frobenius^[u]
          (laurentSeriesLift p φ (HahnSeries.ofPowerSeries ℤ (𝕎 k) (g (π.symm^[u] j)))) +
        WittVector.frobenius^[N]
          (laurentSeriesLift p φ (HahnSeries.ofPowerSeries ℤ (𝕎 k) (w (π.symm^[N] j)))) := by
  conv_lhs => rw [PowerSeries.eq_sum_add_iterate_of_sub_expandMap_eq p WittVector.frobenius π h N j]
  simp only [map_add, map_sum, iterate_frobenius_laurentSeriesLift,
    iterate_laurentFrobenius_ofPowerSeries]

/-- Over a ring `Ω` of characteristic `p`, the `p ^ M`-th power of `laurentSeriesLift p φ f` is
congruent modulo `wittKer p Ω (M + 1)` to that of the Teichmüller representative of the image under
`φ` of `f` with its coefficients reduced to their zeroth coordinates
([Abrashkin 2010, Lem. 4.4, pp.28–29][Abrashkin2010]). -/
theorem teichmuller_pow_sub_laurentSeriesLift_pow_mem_wittKer [CharP Ω p] (f : (𝕎 k)⸨X⸩)
    (M : ℕ) :
    teichmuller p (φ (HahnSeries.mapRingHom WittVector.constantCoeff f)) ^ p ^ M -
      laurentSeriesLift p φ f ^ p ^ M ∈ wittKer p Ω (M + 1) := by
  rw [← coeff_zero_laurentSeriesLift]
  exact WittVector.teichmuller_coeff_zero_pow_sub_pow_mem_wittKer _ M

end ArtinSchreier

end LocalFieldReconstruction
