module

public import Mathlib
public import LocalFieldReconstruction.WittVector.CharP
public import LocalFieldReconstruction.WordSeries.Letters
public import LocalFieldReconstruction.WittVector.PadicInt
public import LocalFieldReconstruction.EqualChar.ArtinSchreier.Index

/-!
# Abrashkin's algebra A: extension of coefficients, the Frobenius, and the level ideals

Let `p` be a prime and `N0` a natural number. For a local field of characteristic `p` whose residue
field has `p ^ N0` elements, Abrashkin's algebra A is the profinite `ℤ_[p]`-algebra of
noncommutative power series in pro-free generators, one for each `a` in Z(p) and `r : Fin N0` and
one more ([Abrashkin 2010, §1.2][Abrashkin2010]). This file defines it as `magnusAlgebra p N0`, the
word series `TauCeti.WordSeries (MagnusLetter p N0) ℤ_[p]` in the letters
`LocalFieldReconstruction.MagnusLetter.mk a r`, the paper's $D_a^{(r)}$, and
`LocalFieldReconstruction.MagnusLetter.zero`, its $D_0$.

The extension of coefficients `extendCoeff ι R`, the coefficientwise map by `algebraMap ℤ_[p] R`,
maps A to the word series over a `ℤ_[p]`-algebra `R`, the extension of scalars of A to `R`. Over the
Witt vectors `𝕎 R` of a ring `R` of characteristic `p` it is injective, and the coefficientwise
Frobenius `coeffFrobenius ι R` is the paper's σ. It fixes the image of A, and over a field `Ω` of
characteristic `p`, perfect or not, the series it fixes are exactly that image: A is the subalgebra
fixed by σ of its extension of scalars to the Witt vectors of the residue field. The level ideals
`magnusLevelIdeal C M n` of A, of the series whose coefficients at the words of length less than `n`
in the letters of level at most `C` are divisible by `p ^ M`, are two-sided, open and of finite
index; they form a basis of the neighbourhoods of `0` and meet in `0`, and the closure of an ideal
is the intersection of its sums with them.

## Main definitions

* `LocalFieldReconstruction.magnusAlgebra p N0`: Abrashkin's algebra A.
* `LocalFieldReconstruction.extendCoeff ι R`: the extension of coefficients from `ℤ_[p]` to `R`.
* `LocalFieldReconstruction.coeffFrobenius ι R`: the coefficientwise Frobenius on word series over
  `𝕎 R`, and `LocalFieldReconstruction.coeffFrobeniusEquiv ι R`, the same as an isomorphism when `R`
  is perfect.
* `LocalFieldReconstruction.levelLetters C`: the letters of level at most `C`.
* `LocalFieldReconstruction.magnusLevelIdeal C M n`: the level ideals of A.

## Main statements

* `LocalFieldReconstruction.extendCoeff_injective`,
  `LocalFieldReconstruction.comap_extendCoeff_levelIdeal`: the extension of coefficients to the Witt
  vectors is injective, and the preimage of a level ideal modulo `WittVector.wittKer p R M` is the
  level ideal modulo `p ^ M`.
* `LocalFieldReconstruction.coeffFrobenius_extendCoeff`,
  `LocalFieldReconstruction.coeffFrobenius_eq_self_iff`,
  `LocalFieldReconstruction.existsUnique_extendCoeff_eq_of_coeffFrobenius_eq_self`: over a field of
  characteristic `p`, the series fixed by the Frobenius are those with coefficients in `ℤ_[p]`.
* `LocalFieldReconstruction.map_wittMap_extendCoeff`,
  `LocalFieldReconstruction.map_wittMap_coeffFrobenius`: the extension of coefficients and the
  Frobenius commute with the maps of Witt vectors induced by ring homomorphisms.
* `LocalFieldReconstruction.finite_levelLetters`,
  `LocalFieldReconstruction.exists_subset_levelLetters`: the levels are finite and exhaust the
  letters.
* `LocalFieldReconstruction.isOpen_magnusLevelIdeal`,
  `LocalFieldReconstruction.finite_quotient_magnusLevelIdeal`,
  `LocalFieldReconstruction.hasBasis_nhds_zero_magnusLevelIdeal`,
  `LocalFieldReconstruction.iInf_magnusLevelIdeal`,
  `LocalFieldReconstruction.closure_eq_iInter_sup_magnusLevelIdeal`: the level ideals are open and
  of finite index, form a basis of the neighbourhoods of `0`, meet in `0`, and compute closures.

## Notation

* `𝕎 R`: the Witt vectors `WittVector p R`, as a local notation.

## Implementation notes

* A is pro-free by definition. The paper defines it as the inverse limit over `C` and `M` of the
  algebras of noncommutative power series in finitely many letters modulo `p ^ M`. A word involves
  finitely many letters, so an element of that limit is an arbitrary function on words, and the word
  series are taken as the definition. Its extension of scalars to `R` is likewise the algebra of
  word series over `R`.
* The paper's powers of the augmentation ideal are read as the ideals
  `TauCeti.WordSeries.filtration n`: with infinitely many letters, the algebraic powers are strictly
  smaller.
* `N0` is an explicit natural number, not the dimension of a residue field, so that the algebras of
  two local fields whose residue fields have the same number of elements are the same type.
* `magnusAlgebra p N0` is an `abbrev`, so that its ring and `ℤ_[p]`-algebra structures, and under
  `open scoped TauCeti.WordSeries.WithPiTopology` its compact Hausdorff topology, are those of word
  series. The topological statements here hold for that scoped topology.
* The `ℤ_[p]`-algebra structure on `𝕎 R` is
  `LocalFieldReconstruction.WittVector.instAlgebraPadicInt`, the only one in the project. In
  `extendCoeff ι R` the prime `p` is implicit and is found from the argument; where
  `extendCoeff ι (𝕎 R)` is not applied, it is written `extendCoeff (p := p) ι (𝕎 R)`, and a letter
  given to it is written `(X x : WordSeries ι ℤ_[p])`. In `coeffFrobenius ι R` the prime is found
  from the instance `CharP R p`.
* The letter `MagnusLetter.zero` belongs to `levelLetters C` for every `C`. The paper's finite
  levels list only the generators of first index at most `C`, which correspond to the letters
  `MagnusLetter.mk a r` with `(a : ℕ) ≤ C`, but the elements of the extensions of scalars of A whose
  images in the finite levels are used, such as the element e of
  [Abrashkin 2010, §1.3][Abrashkin2010], involve `MagnusLetter.zero`.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

namespace LocalFieldReconstruction

open Topology
open TauCeti (WordSeries)
open TauCeti.WordSeries

variable {p : ℕ}

/-! ## The letters of a level -/

section Letters

variable {N0 : ℕ}

/-- The letters of level at most `C`: the letters `MagnusLetter.mk a r` with `(a : ℕ) ≤ C`, and the
letter `MagnusLetter.zero`. -/
def levelLetters (C : ℕ) : Set (MagnusLetter p N0) :=
  {x | Sum.elim (fun ar ↦ (ar.1 : ℕ) ≤ C) (fun _ ↦ True) x}

/-- `MagnusLetter.mk a r` is a letter of level at most `C` if and only if `(a : ℕ) ≤ C`. -/
@[simp]
theorem mk_mem_levelLetters {C : ℕ} {a : PrimeToPNat p} {r : Fin N0} :
    MagnusLetter.mk a r ∈ levelLetters C ↔ (a : ℕ) ≤ C :=
  Iff.rfl

/-- `MagnusLetter.zero` is a letter of every level. -/
@[simp]
theorem zero_mem_levelLetters (C : ℕ) : (MagnusLetter.zero : MagnusLetter p N0) ∈ levelLetters C :=
  trivial

/-- The letters of level at most `C` grow with `C`. -/
theorem levelLetters_mono : Monotone (levelLetters (p := p) (N0 := N0)) := by
  rintro C C' h (⟨a, r⟩ | u) hx
  · exact le_trans hx h
  · trivial

/-- There are finitely many letters of level at most `C`. -/
theorem finite_levelLetters (C : ℕ) : (levelLetters (p := p) (N0 := N0) C).Finite := by
  refine ((((PrimeToPNat.finite_setOf_le p C).prod (Set.finite_univ (α := Fin N0))).image
    Sum.inl).union (Set.finite_range (Sum.inr : Unit → MagnusLetter p N0))).subset ?_
  rintro (⟨a, r⟩ | u) hx
  · exact Or.inl ⟨(a, r), ⟨hx, trivial⟩, rfl⟩
  · exact Or.inr ⟨u, rfl⟩

/-- Finitely many letters are all of level at most some `C`. -/
theorem exists_subset_levelLetters {S : Set (MagnusLetter p N0)} (hS : S.Finite) :
    ∃ C, S ⊆ levelLetters C := by
  obtain ⟨C, hC⟩ :=
    (hS.image (Sum.elim (fun ar : PrimeToPNat p × Fin N0 ↦ (ar.1 : ℕ)) fun _ ↦ 0)).bddAbove
  refine ⟨C, ?_⟩
  rintro (⟨a, r⟩ | u) hx
  · exact hC ⟨_, hx, rfl⟩
  · trivial

/-- Every letter is of some level. -/
theorem iUnion_levelLetters : ⋃ C, levelLetters (p := p) (N0 := N0) C = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2
    ((exists_subset_levelLetters (Set.finite_singleton x)).imp fun _ h ↦ h rfl)

end Letters

variable [hp : Fact p.Prime]

local notation "𝕎" => WittVector p

/-! ## The algebra and its extensions of coefficients -/

variable (p) in
/-- Abrashkin's algebra A for a residue field with `p ^ N0` elements: the profinite `ℤ_[p]`-algebra
of noncommutative power series in the pro-free generators `MagnusLetter.mk a r`, for `a` in Z(p) and
`r : Fin N0`, and `MagnusLetter.zero` ([Abrashkin 2010, §1.2][Abrashkin2010]). -/
abbrev magnusAlgebra (N0 : ℕ) : Type :=
  WordSeries (MagnusLetter p N0) ℤ_[p]

section ExtendCoeff

variable (ι R : Type*) [CommRing R] [Algebra ℤ_[p] R]

/-- The extension of coefficients from `ℤ_[p]` to a `ℤ_[p]`-algebra `R`, the coefficientwise map by
`algebraMap ℤ_[p] R`. On Abrashkin's algebra A it is the map from A to its extension of scalars to
`R`, an inclusion when `R` is the Witt vectors over a ring of characteristic `p`
([Abrashkin 2010, §1.2][Abrashkin2010]). -/
def extendCoeff : WordSeries ι ℤ_[p] →+* WordSeries ι R :=
  map (algebraMap ℤ_[p] R)

/-- `extendCoeff ι R` is the coefficientwise map by `algebraMap ℤ_[p] R`. -/
theorem extendCoeff_eq_map : extendCoeff (p := p) ι R = map (algebraMap ℤ_[p] R) :=
  rfl

variable {ι R}

/-- The coefficients of `extendCoeff ι R g` are the images in `R` of those of `g`. -/
@[simp]
theorem coeff_extendCoeff (w : FreeMonoid ι) (g : WordSeries ι ℤ_[p]) :
    coeff w (extendCoeff ι R g) = algebraMap ℤ_[p] R (coeff w g) :=
  coeff_map _ w g

/-- The extension of coefficients sends the constant series `C c` to `C (algebraMap ℤ_[p] R c)`. -/
@[simp]
theorem extendCoeff_C (c : ℤ_[p]) : extendCoeff ι R (C c) = C (algebraMap ℤ_[p] R c) :=
  map_C _ c

/-- The extension of coefficients sends each letter to itself. -/
@[simp]
theorem extendCoeff_X (x : ι) : extendCoeff ι R (X x : WordSeries ι ℤ_[p]) = X x :=
  map_X _ x

end ExtendCoeff

section WittVector

variable {ι R S : Type*} [CommRing R] [CharP R p] [CommRing S] [CharP S p]

/-- The extension of coefficients from `ℤ_[p]` to `𝕎 R` is injective. -/
theorem extendCoeff_injective : Function.Injective (extendCoeff (p := p) ι (𝕎 R)) :=
  TauCeti.WordSeries.map_injective _ WittVector.algebraMap_injective

/-- The preimage under the extension of coefficients to `𝕎 R` of the level ideal modulo
`WittVector.wittKer p R M` is the level ideal modulo `p ^ M`. -/
theorem comap_extendCoeff_levelIdeal (S : Set ι) (M n : ℕ) :
    (levelIdeal S (WittVector.wittKer p R M) n).comap (extendCoeff ι (𝕎 R)) =
      levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ M}) n := by
  rw [extendCoeff_eq_map, comap_map_levelIdeal, WittVector.comap_algebraMap_wittKer]

/-- The extension of coefficients of `g` to `𝕎 R` lies in the level ideal modulo
`WittVector.wittKer p R M` if and only if `g` lies in the level ideal modulo `p ^ M`. -/
theorem extendCoeff_mem_levelIdeal_iff {S : Set ι} {M n : ℕ} {g : WordSeries ι ℤ_[p]} :
    extendCoeff ι (𝕎 R) g ∈ levelIdeal S (WittVector.wittKer p R M) n ↔
      g ∈ levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ M}) n := by
  rw [← Ideal.mem_comap, comap_extendCoeff_levelIdeal]

/-- A ring homomorphism `τ : R →+* S` commutes with the extension of coefficients: applying
`WittVector.map τ` to the coefficients of the extension of `g` to `𝕎 R` gives its extension to
`𝕎 S`. -/
@[simp]
theorem map_wittMap_extendCoeff (τ : R →+* S) (g : WordSeries ι ℤ_[p]) :
    map (WittVector.map τ) (extendCoeff ι (𝕎 R) g) = extendCoeff ι (𝕎 S) g :=
  ext fun w ↦ by rw [coeff_map, coeff_extendCoeff, coeff_extendCoeff, WittVector.map_algebraMap]

/-! ## The Frobenius -/

/-- The coefficientwise Frobenius σ on word series over `𝕎 R`. It fixes the letters, as does the
paper's σ on the extensions of scalars of Abrashkin's algebra A, whose letters are elements of A; on
the generators $D_{an}$ of the extension of scalars to the Witt vectors of the residue field it
raises the second index by one ([Abrashkin 2010, §1.2][Abrashkin2010]). -/
def coeffFrobenius (ι R : Type*) [CommRing R] [CharP R p] :
    WordSeries ι (𝕎 R) →+* WordSeries ι (𝕎 R) :=
  map WittVector.frobenius

variable (ι R) in
/-- `coeffFrobenius ι R` is the coefficientwise map by `WittVector.frobenius`. -/
theorem coeffFrobenius_eq_map : coeffFrobenius ι R = map WittVector.frobenius :=
  rfl

/-- The coefficients of `coeffFrobenius ι R g` are the images under the Frobenius of those of
`g`. -/
@[simp]
theorem coeff_coeffFrobenius (w : FreeMonoid ι) (g : WordSeries ι (𝕎 R)) :
    coeff w (coeffFrobenius ι R g) = WittVector.frobenius (coeff w g) :=
  coeff_map _ w g

/-- The coefficientwise Frobenius sends the constant series `C x` to
`C (WittVector.frobenius x)`. -/
@[simp]
theorem coeffFrobenius_C (x : 𝕎 R) : coeffFrobenius ι R (C x) = C (WittVector.frobenius x) :=
  map_C _ x

/-- The coefficientwise Frobenius fixes each letter. -/
@[simp]
theorem coeffFrobenius_X (x : ι) : coeffFrobenius ι R (X x) = X x :=
  map_X _ x

variable (ι R) in
/-- The coefficientwise Frobenius on word series over `𝕎 R`, for `R` perfect, as a ring
isomorphism. -/
def coeffFrobeniusEquiv [PerfectRing R p] : WordSeries ι (𝕎 R) ≃+* WordSeries ι (𝕎 R) :=
  mapEquiv (WittVector.frobeniusEquiv p R)

/-- `coeffFrobeniusEquiv ι R` is the coefficientwise Frobenius. -/
@[simp]
theorem coe_coeffFrobeniusEquiv [PerfectRing R p] :
    ⇑(coeffFrobeniusEquiv ι R) = coeffFrobenius ι R :=
  funext fun g ↦ ext fun w ↦ by rw [coeff_coeffFrobenius]; exact coeff_mapEquiv _ w g

/-- The coefficientwise Frobenius fixes the series with coefficients in `ℤ_[p]`. -/
@[simp]
theorem coeffFrobenius_extendCoeff (g : WordSeries ι ℤ_[p]) :
    coeffFrobenius ι R (extendCoeff ι (𝕎 R) g) = extendCoeff ι (𝕎 R) g :=
  ext fun w ↦ by rw [coeff_coeffFrobenius, coeff_extendCoeff, WittVector.frobenius_algebraMap]

/-- A ring homomorphism `τ : R →+* S` commutes with the coefficientwise Frobenius, through
`WittVector.map τ` on the coefficients. -/
theorem map_wittMap_coeffFrobenius (τ : R →+* S) (g : WordSeries ι (𝕎 R)) :
    map (WittVector.map τ) (coeffFrobenius ι R g) =
      coeffFrobenius ι S (map (WittVector.map τ) g) :=
  ext fun w ↦ by
    rw [coeff_map, coeff_coeffFrobenius, coeff_coeffFrobenius, coeff_map,
      WittVector.map_frobenius_comm]

end WittVector

section Field

variable {ι Ω : Type*} [Field Ω] [CharP Ω p]

/-- Over a field `Ω` of characteristic `p`, perfect or not, the coefficientwise Frobenius fixes a
word series over `𝕎 Ω` if and only if it has coefficients in `ℤ_[p]`. For a finite field `k` this
says that A is the subalgebra fixed by σ of its extension of scalars to `𝕎 k`
([Abrashkin 2010, §1.2][Abrashkin2010]). -/
theorem coeffFrobenius_eq_self_iff {g : WordSeries ι (𝕎 Ω)} :
    coeffFrobenius ι Ω g = g ↔ g ∈ (extendCoeff (p := p) ι (𝕎 Ω)).range :=
  map_eq_self_iff fun _ ↦ WittVector.frobenius_eq_self_iff_mem_range_algebraMap

/-- Over a field `Ω` of characteristic `p`, a word series over `𝕎 Ω` fixed by the coefficientwise
Frobenius is the extension of coefficients of a word series over `ℤ_[p]`. -/
theorem exists_extendCoeff_eq_of_coeffFrobenius_eq_self {g : WordSeries ι (𝕎 Ω)}
    (hg : coeffFrobenius ι Ω g = g) : ∃ a : WordSeries ι ℤ_[p], extendCoeff ι (𝕎 Ω) a = g :=
  RingHom.mem_range.1 (coeffFrobenius_eq_self_iff.1 hg)

/-- Over a field `Ω` of characteristic `p`, a word series over `𝕎 Ω` fixed by the coefficientwise
Frobenius is the extension of coefficients of a unique word series over `ℤ_[p]`. -/
theorem existsUnique_extendCoeff_eq_of_coeffFrobenius_eq_self {g : WordSeries ι (𝕎 Ω)}
    (hg : coeffFrobenius ι Ω g = g) : ∃! a : WordSeries ι ℤ_[p], extendCoeff ι (𝕎 Ω) a = g :=
  let ⟨a, ha⟩ := exists_extendCoeff_eq_of_coeffFrobenius_eq_self hg
  ⟨a, ha, fun _ hb ↦ extendCoeff_injective (hb.trans ha.symm)⟩

end Field

/-! ## The level ideals -/

section Level

variable {N0 : ℕ}

/-- The level ideal `magnusLevelIdeal C M n` of Abrashkin's algebra A, of the series whose
coefficients at the words of length less than `n` in the letters of level at most `C` are divisible
by `p ^ M`. It is the kernel of the projection of A onto the power series in the letters of level at
most `C` with coefficients modulo `p ^ M`, modulo the `n`-th power of their augmentation ideal
([Abrashkin 2010, §1.2][Abrashkin2010]). -/
def magnusLevelIdeal (C M n : ℕ) : Ideal (magnusAlgebra p N0) :=
  levelIdeal (levelLetters C) (Ideal.span {(p : ℤ_[p]) ^ M}) n

/-- `magnusLevelIdeal C M n` is the level ideal of the letters of level at most `C`, modulo `p ^ M`,
of level `n`. -/
theorem magnusLevelIdeal_eq (C M n : ℕ) :
    (magnusLevelIdeal C M n : Ideal (magnusAlgebra p N0)) =
      levelIdeal (levelLetters C) (Ideal.span {(p : ℤ_[p]) ^ M}) n :=
  rfl

/-- A series lies in `magnusLevelIdeal C M n` if and only if its coefficients at the words of length
less than `n` in the letters of level at most `C` lie in the ideal generated by `p ^ M`. -/
theorem mem_magnusLevelIdeal {C M n : ℕ} {f : magnusAlgebra p N0} :
    f ∈ magnusLevelIdeal C M n ↔ ∀ w : FreeMonoid (MagnusLetter p N0), w.toList.length < n →
      (∀ x ∈ w.toList, x ∈ levelLetters C) → coeff w f ∈ Ideal.span {(p : ℤ_[p]) ^ M} :=
  Iff.rfl

/-- The level ideals of Abrashkin's algebra are two-sided. -/
instance instIsTwoSidedMagnusLevelIdeal (C M n : ℕ) :
    (magnusLevelIdeal (p := p) (N0 := N0) C M n).IsTwoSided :=
  inferInstanceAs (levelIdeal _ _ _).IsTwoSided

/-- The level ideals shrink as the level of the letters, the power of `p` and the length of the
words grow. -/
theorem magnusLevelIdeal_le_magnusLevelIdeal {C C' M M' n n' : ℕ} (hC : C ≤ C') (hM : M ≤ M')
    (hn : n ≤ n') :
    (magnusLevelIdeal C' M' n' : Ideal (magnusAlgebra p N0)) ≤ magnusLevelIdeal C M n :=
  levelIdeal_le_levelIdeal (levelLetters_mono hC)
    (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ hM)) hn

/-- The quotient of Abrashkin's algebra by a level ideal is finite. -/
instance finite_quotient_magnusLevelIdeal (C M n : ℕ) :
    Finite (magnusAlgebra p N0 ⧸ magnusLevelIdeal C M n) :=
  padicInt_finite_quotient_levelIdeal p (finite_levelLetters C) M n

open scoped TauCeti.WordSeries.WithPiTopology

/-- The level ideals of Abrashkin's algebra are open. -/
theorem isOpen_magnusLevelIdeal (C M n : ℕ) :
    IsOpen ((magnusLevelIdeal C M n : Ideal (magnusAlgebra p N0)) : Set (magnusAlgebra p N0)) :=
  WithPiTopology.isOpen_levelIdeal (finite_levelLetters C)
    (AddSubgroup.isOpen_of_mem_nhds (Ideal.span {(p : ℤ_[p]) ^ M}).toAddSubgroup
      ((WithPiTopology.padicInt_hasBasis_nhds_zero p).mem_of_mem trivial)) n

/-- The level ideals of Abrashkin's algebra form a basis of the neighbourhoods of `0`. -/
theorem hasBasis_nhds_zero_magnusLevelIdeal :
    (𝓝 (0 : magnusAlgebra p N0)).HasBasis (fun _ : ℕ × ℕ × ℕ ↦ True)
      fun t ↦ ((magnusLevelIdeal t.1 t.2.1 t.2.2 : Ideal (magnusAlgebra p N0)) :
        Set (magnusAlgebra p N0)) :=
  (WithPiTopology.padicInt_hasBasis_nhds_zero_levelIdeal p).to_hasBasis
    (fun ⟨_, M, n⟩ hS ↦
      let ⟨C, hC⟩ := exists_subset_levelLetters hS
      ⟨(C, M, n), trivial, SetLike.coe_subset_coe.2 (levelIdeal_le_levelIdeal hC le_rfl le_rfl)⟩)
    fun ⟨C, M, n⟩ _ ↦ ⟨(levelLetters C, M, n), finite_levelLetters C, subset_rfl⟩

/-- The level ideals of Abrashkin's algebra meet in `0`. -/
theorem iInf_magnusLevelIdeal :
    ⨅ (C) (M) (n), magnusLevelIdeal C M n = (⊥ : Ideal (magnusAlgebra p N0)) := by
  refine eq_bot_iff.2 fun f hf ↦ (Submodule.mem_bot _).2 (by_contra fun h ↦ ?_)
  obtain ⟨t, -, ht⟩ :=
    hasBasis_nhds_zero_magnusLevelIdeal.mem_iff.1 (compl_singleton_mem_nhds (Ne.symm h))
  simp only [Submodule.mem_iInf] at hf
  exact ht (hf t.1 t.2.1 t.2.2) rfl

/-- The closure of an ideal `𝔞` of Abrashkin's algebra is the intersection of the ideals
`𝔞 ⊔ magnusLevelIdeal C M n`: a closed ideal is the inverse limit of its images in the finite
quotients ([Abrashkin 2010, §4.1][Abrashkin2010]). -/
theorem closure_eq_iInter_sup_magnusLevelIdeal (𝔞 : Ideal (magnusAlgebra p N0)) :
    closure (𝔞 : Set (magnusAlgebra p N0)) = ⋂ (C) (M) (n),
      ((𝔞 ⊔ magnusLevelIdeal C M n : Ideal (magnusAlgebra p N0)) : Set (magnusAlgebra p N0)) := by
  ext f
  simp only [Set.mem_iInter, SetLike.mem_coe]
  rw [mem_closure_iff_nhds_zero]
  constructor
  · intro h C M n
    obtain ⟨y, hy, hyf⟩ :=
      h _ (hasBasis_nhds_zero_magnusLevelIdeal.mem_of_mem (i := (C, M, n)) trivial)
    rw [Submodule.mem_sup]
    refine ⟨y, hy, f - y, ?_, add_sub_cancel y f⟩
    rw [← neg_sub]
    exact neg_mem hyf
  · intro h U hU
    obtain ⟨t, -, hsub⟩ := hasBasis_nhds_zero_magnusLevelIdeal.mem_iff.1 hU
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (h t.1 t.2.1 t.2.2)
    refine ⟨y, hy, hsub ?_⟩
    rw [sub_add_cancel_left]
    exact neg_mem hz

end Level

end LocalFieldReconstruction
