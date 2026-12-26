module

public import Mathlib
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
public import LocalFieldReconstruction.EqualChar.ArtinSchreier.FiniteField
public import LocalFieldReconstruction.EqualChar.ArtinSchreier.Pairing
public import LocalFieldReconstruction.LocalField.CohenStructure
public import LocalFieldReconstruction.EqualChar.Reduction.Rigidity

/-!
# The Artin–Schreier letters of a local field of characteristic `p`

Let `K` be a nonarchimedean local field of characteristic `p`, `π` a uniformizer of `𝒪[K]`, `b` a
basis of the residue field `𝓀[K]` over `ZMod p` indexed by `Fin N0`, and `a₀ : 𝓀[K]` an element of
trace `1`. The letters `MagnusLetter p N0`, which index the generators of Abrashkin's algebra
([Abrashkin 2010, §1.2][Abrashkin2010]), index elements `asLetterElt hπ b a₀ x` of `K`: the letter
`MagnusLetter.mk a r` gives the product of the Teichmüller lift of `b r` and of
`(π : K)⁻¹ ^ (a : ℕ)`, and the letter `MagnusLetter.zero` gives the Teichmüller lift of `a₀`
([Abrashkin 2010, §1.3][Abrashkin2010]). Through the Laurent series presentation
`laurentSeriesEquiv p hπ` of `K` they are the monomials `single (-(a : ℤ)) (b r)` and the constant
`C a₀`.

Their classes form a basis of the quotient `ArtinSchreierQuotient K p` of `K` by the image of the
Artin–Schreier map: a linear combination with coefficients in `ZMod p` of the letter elements is of
the form `w ^ p - w` only if all its coefficients vanish, and every element of `K` is the sum of
some `w ^ p - w` and of such a linear combination. This is the normal form of Laurent series modulo
the image of the Artin–Schreier map (`artinSchreierQuotientLaurentEquiv`), read in `K`.

The same two facts are then stated for roots: if `y x` solves
`y x ^ p - y x = algebraMap K _ (asLetterElt hπ b a₀ x)` in `AlgebraicClosure K` for every letter
`x`, a linear combination of the `y x` with coefficients in `ZMod p` is fixed by the absolute Galois
group `Field.absoluteGaloisGroup K` only if its coefficients vanish, and every continuous character
of `Field.absoluteGaloisGroup K` with values in `ZMod p` is trivial on the elements that fix the
`y x` for the letters `x` of some finite set. The Galois group acts on `AlgebraicClosure K` by the
instance `instMulSemiringActionAbsoluteGaloisGroup` of this file.

## Main definitions

* `LocalFieldReconstruction.instMulSemiringActionAbsoluteGaloisGroup`: the action of
  `Field.absoluteGaloisGroup F` on `AlgebraicClosure F`, for any field `F`.
* `LocalFieldReconstruction.asLetterElt hπ b a₀`: the Artin–Schreier letter elements of `K`.

## Main statements

* `LocalFieldReconstruction.absoluteGaloisGroup_smul_def`,
  `LocalFieldReconstruction.stabilizer_eq_galoisStabilizer`: `τ` acts as the automorphism
  `galoisAut τ`, and the stabilizer of `y` is `galoisStabilizer y`.
* `LocalFieldReconstruction.asLetterElt_mk`, `LocalFieldReconstruction.asLetterElt_zero`: the values
  of the letter elements, through the Teichmüller lift.
* `LocalFieldReconstruction.laurentSeriesEquiv_symm_asLetterElt_mk`,
  `LocalFieldReconstruction.laurentSeriesEquiv_symm_asLetterElt_zero`: their Laurent series.
* `LocalFieldReconstruction.eq_zero_of_sum_asLetterElt_mem_range`: the letter elements are
  independent modulo the image of the Artin–Schreier map.
* `LocalFieldReconstruction.exists_eq_pow_sub_add_sum_asLetterElt`: they span `K` modulo that image.
* `LocalFieldReconstruction.asLetter_independent`, `LocalFieldReconstruction.asLetter_generating`:
  the same two facts, for solutions in `AlgebraicClosure K` of the Artin–Schreier equations of the
  letter elements and for the action of `Field.absoluteGaloisGroup K`.

## Implementation notes

* `Field.absoluteGaloisGroup F` is a definition, so instance search does not see that its elements
  are automorphisms of `AlgebraicClosure F` and act on it. The instance of this file unfolds the
  definition exactly as Tau Ceti's module
  `TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Basic` does, so that the two
  instances are definitionally equal and a file importing both meets no diamond. No other file of
  the project declares this instance.
* `asLetterElt hπ b a₀` is defined as the image under `laurentSeriesEquiv p hπ` of the monomials
  `single (-(a : ℤ)) (b r)` and of `C a₀`, which is where the uniformizer enters; `asLetterElt_mk`
  and `asLetterElt_zero` give the values through `teichmullerRingHom K p`. The definition takes a
  plain family `b : Fin N0 → 𝓀[K]`, so that it needs no `ZMod p`-structure on `𝓀[K]`; the statements
  on independence and spanning take a basis `b : Module.Basis (Fin N0) (ZMod p) 𝓀[K]` and the
  `ZMod p`-algebra structure of `𝓀[K]` as a variable `[Algebra (ZMod p) 𝓀[K]]`, as in
  `LocalFieldReconstruction.EqualChar.ArtinSchreier.FiniteField`, and use `asLetterElt hπ ⇑b a₀`.
* The coefficients in `ZMod p` act on `K` and on `AlgebraicClosure K` through `ZMod.cast`, which
  Mathlib does not declare a coercion.
* Independence and spanning are read off a basis of `ArtinSchreierQuotient K p`, built from the
  basis of `(PrimeToPNat p →₀ 𝓀[K]) × ZMod p` given by `b` and carried over by
  `artinSchreierQuotientLaurentEquiv p` and `laurentSeriesEquiv p hπ`. It is private: the basis of
  `ArtinSchreierQuotient K p` formed by the classes of the letter elements belongs to the file on
  the Magnus dual.
* The statement on characters uses that every continuous character with values in `ZMod p` is an
  Artin–Schreier character (`exists_artinSchreierCharacter_eq`, by the additive Hilbert 90), so it
  passes through no maximal pro-`p` quotient.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

open HahnSeries LaurentSeries ValuativeRel
open scoped LaurentSeries PowerSeries

namespace LocalFieldReconstruction

/-! ## The action of the absolute Galois group on the algebraic closure -/

section Action

variable (F : Type*) [Field F]

/-- The absolute Galois group `Field.absoluteGaloisGroup F` acts on `AlgebraicClosure F`, each
element acting as the automorphism `galoisAut σ` that it is. -/
noncomputable abbrev instMulSemiringActionAbsoluteGaloisGroup :
    MulSemiringAction (Field.absoluteGaloisGroup F) (AlgebraicClosure F) := by
  unfold Field.absoluteGaloisGroup
  exact AlgEquiv.applyMulSemiringAction

attribute [instance] instMulSemiringActionAbsoluteGaloisGroup

variable {F}

/-- An element `τ` of `Field.absoluteGaloisGroup F` acts on `AlgebraicClosure F` as the automorphism
`galoisAut τ`. -/
theorem absoluteGaloisGroup_smul_def (τ : Field.absoluteGaloisGroup F) (y : AlgebraicClosure F) :
    τ • y = galoisAut τ y :=
  rfl

/-- The stabilizer of `y` in `Field.absoluteGaloisGroup F` is `galoisStabilizer y`. -/
theorem stabilizer_eq_galoisStabilizer (y : AlgebraicClosure F) :
    MulAction.stabilizer (Field.absoluteGaloisGroup F) y = galoisStabilizer y :=
  Subgroup.ext fun σ ↦ by
    rw [MulAction.mem_stabilizer_iff, absoluteGaloisGroup_smul_def, mem_galoisStabilizer]

end Action

/-! ## Linear combinations of Artin–Schreier roots -/

section Roots

variable {F : Type*} [Field F] (p : ℕ) [hp : Fact p.Prime] [CharP F p]

/-- A ring homomorphism fixes the image of `ZMod p`. -/
private theorem map_zmodCast {R S G : Type*} [Ring R] [Ring S] [FunLike G R S]
    [RingHomClass G R S] (φ : G) (c : ZMod p) : φ (ZMod.cast c) = ZMod.cast c := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [ZMod.cast_eq_val, ZMod.cast_eq_val, map_natCast]

/-- A linear combination with coefficients in `ZMod p` of solutions `y x` of
`y x ^ p - y x = algebraMap F _ (e x)` solves the Artin–Schreier equation of the same linear
combination of the `e x`: the map `fun z ↦ z ^ p - z` is additive and fixes the prime field. -/
private theorem sum_pow_sub_sum {ι : Type*} {e : ι → F} {y : ι → AlgebraicClosure F}
    (hy : ∀ x, y x ^ p - y x = algebraMap F _ (e x)) (S : Finset ι) (c : ι → ZMod p) :
    (∑ x ∈ S, (ZMod.cast (c x) : AlgebraicClosure F) * y x) ^ p -
        ∑ x ∈ S, (ZMod.cast (c x) : AlgebraicClosure F) * y x =
      algebraMap F _ (∑ x ∈ S, (ZMod.cast (c x) : F) * e x) := by
  rw [← artinSchreierMap_apply (AlgebraicClosure F) p, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [artinSchreierMap_apply, mul_pow, ← ZMod.cast_pow', ZMod.pow_card, map_mul, map_zmodCast,
    ← hy x]
  ring

end Roots

/-! ## The letter elements -/

section Letters

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {p : ℕ} [Fact p.Prime] [CharP K p] {π : 𝒪[K]}
  (hπ : Irreducible π) {N0 : ℕ}

/-- `laurentSeriesEquiv p hπ` sends the constant `C c` to the Teichmüller lift of `c`. -/
private theorem laurentSeriesEquiv_C (c : 𝓀[K]) :
    laurentSeriesEquiv p hπ (C c) = (teichmullerRingHom K p c : K) := by
  rw [← ofPowerSeries_C, laurentSeriesEquiv_coe, powerSeriesEquiv_C]
  rfl

/-- `laurentSeriesEquiv p hπ` sends the monomial `single (-(a : ℤ)) c` to the product of the
Teichmüller lift of `c` and of `(π : K)⁻¹ ^ a`. -/
private theorem laurentSeriesEquiv_single_neg (a : ℕ) (c : 𝓀[K]) :
    laurentSeriesEquiv p hπ (single (-(a : ℤ)) c) =
      (teichmullerRingHom K p c : K) * (π : K)⁻¹ ^ a := by
  have hπ0 : (π : K) ≠ 0 := fun h ↦ hπ.ne_zero (Subtype.ext h)
  have hX : laurentSeriesEquiv p hπ (single 1 1) = (π : K) := by
    rw [← ofPowerSeries_X, laurentSeriesEquiv_coe, powerSeriesEquiv_X]
  have h : single (-(a : ℤ)) c * single 1 1 ^ a = C c := by
    rw [single_pow, single_mul_single, one_pow, mul_one, nsmul_one, neg_add_cancel, C_apply]
  rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero a hπ0), ← hX, ← map_pow, ← map_mul, h,
    laurentSeriesEquiv_C]

/-- The **Artin–Schreier letter elements** of `K`, for a family `b : Fin N0 → 𝓀[K]` and an element
`a₀ : 𝓀[K]`: the letter `MagnusLetter.mk a r` goes to the product of the Teichmüller lift of `b r`
and of `(π : K)⁻¹ ^ (a : ℕ)` (`asLetterElt_mk`), and the letter `MagnusLetter.zero` goes to the
Teichmüller lift of `a₀` (`asLetterElt_zero`) ([Abrashkin 2010, §1.3][Abrashkin2010]). They are the
images under `laurentSeriesEquiv p hπ` of `single (-(a : ℤ)) (b r)` and of `C a₀`. -/
def asLetterElt (b : Fin N0 → 𝓀[K]) (a₀ : 𝓀[K]) : MagnusLetter p N0 → K
  | MagnusLetter.mk a r => laurentSeriesEquiv p hπ (single (-(a : ℤ)) (b r))
  | MagnusLetter.zero => laurentSeriesEquiv p hπ (C a₀)

variable (b : Fin N0 → 𝓀[K]) (a₀ : 𝓀[K])

/-- The letter element of `MagnusLetter.mk a r` is the product of the Teichmüller lift of `b r` and
of `(π : K)⁻¹ ^ (a : ℕ)`. -/
theorem asLetterElt_mk (a : PrimeToPNat p) (r : Fin N0) :
    asLetterElt hπ b a₀ (MagnusLetter.mk a r) =
      (teichmullerRingHom K p (b r) : K) * (π : K)⁻¹ ^ (a : ℕ) :=
  laurentSeriesEquiv_single_neg hπ a (b r)

/-- The letter element of `MagnusLetter.zero` is the Teichmüller lift of `a₀`. -/
theorem asLetterElt_zero :
    asLetterElt hπ b a₀ (MagnusLetter.zero : MagnusLetter p N0) =
      (teichmullerRingHom K p a₀ : K) :=
  laurentSeriesEquiv_C hπ a₀

/-- The Laurent series of the letter element of `MagnusLetter.mk a r` is the monomial
`single (-(a : ℤ)) (b r)`. -/
theorem laurentSeriesEquiv_symm_asLetterElt_mk (a : PrimeToPNat p) (r : Fin N0) :
    (laurentSeriesEquiv p hπ).symm (asLetterElt hπ b a₀ (MagnusLetter.mk a r)) =
      single (-(a : ℤ)) (b r) :=
  (laurentSeriesEquiv p hπ).symm_apply_apply _

/-- The Laurent series of the letter element of `MagnusLetter.zero` is the constant `C a₀`. -/
theorem laurentSeriesEquiv_symm_asLetterElt_zero :
    (laurentSeriesEquiv p hπ).symm (asLetterElt hπ b a₀ (MagnusLetter.zero : MagnusLetter p N0)) =
      C a₀ :=
  (laurentSeriesEquiv p hπ).symm_apply_apply _

end Letters

/-! ## Independence and spanning modulo the image of the Artin–Schreier map -/

section Basis

variable {k : Type*} [Field k] {p : ℕ} [Algebra (ZMod p) k] {N0 : ℕ}

/-- The basis of `(PrimeToPNat p →₀ k) × ZMod p` over `ZMod p` indexed by the letters: the letter
`MagnusLetter.mk a r` goes to `(Finsupp.single a (b r), 0)`, and `MagnusLetter.zero` to `(0, 1)`. -/
def letterBasis (b : Module.Basis (Fin N0) (ZMod p) k) :
    Module.Basis (MagnusLetter p N0) (ZMod p) ((PrimeToPNat p →₀ k) × ZMod p) :=
  ((Finsupp.basis fun _ : PrimeToPNat p ↦ b).reindex (Equiv.sigmaEquivProd _ _)).prod
    (Module.Basis.singleton Unit (ZMod p))

private theorem letterBasis_mk (b : Module.Basis (Fin N0) (ZMod p) k) (a : PrimeToPNat p)
    (r : Fin N0) : letterBasis b (MagnusLetter.mk a r) = (Finsupp.single a (b r), 0) := by
  simp [letterBasis]

private theorem letterBasis_zero (b : Module.Basis (Fin N0) (ZMod p) k) :
    letterBasis b (MagnusLetter.zero : MagnusLetter p N0) = (0, 1) := by
  simp [letterBasis]

end Basis

section LocalField

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {p : ℕ} [Fact p.Prime] [CharP K p] {π : 𝒪[K]}
  (hπ : Irreducible π) {N0 : ℕ} [Algebra (ZMod p) 𝓀[K]]

/-- The basis of `ArtinSchreierQuotient K p` over `ZMod p` formed by the classes of the letter
elements (`fieldLetterBasis_apply`). -/
def fieldLetterBasis (b : Module.Basis (Fin N0) (ZMod p) 𝓀[K]) :
    Module.Basis (MagnusLetter p N0) (ZMod p) (ArtinSchreierQuotient K p) :=
  ((letterBasis b).map (artinSchreierQuotientLaurentEquiv p).symm).map
    (ArtinSchreierQuotient.mapEquiv p (laurentSeriesEquiv p hπ))

private theorem fieldLetterBasis_apply (b : Module.Basis (Fin N0) (ZMod p) 𝓀[K]) {a₀ : 𝓀[K]}
    (ha₀ : Algebra.trace (ZMod p) 𝓀[K] a₀ = 1) (x : MagnusLetter p N0) :
    fieldLetterBasis hπ b x = ArtinSchreierQuotient.mk p (asLetterElt hπ b a₀ x) := by
  rcases x with ⟨a, r⟩ | ⟨⟩
  · rw [fieldLetterBasis, Module.Basis.map_apply, Module.Basis.map_apply, letterBasis_mk,
      artinSchreierQuotientLaurentEquiv_symm_single, ArtinSchreierQuotient.mapEquiv_mk]
    rfl
  · rw [fieldLetterBasis, Module.Basis.map_apply, Module.Basis.map_apply, letterBasis_zero,
      artinSchreierQuotientLaurentEquiv_symm_inr p ha₀, one_smul,
      ArtinSchreierQuotient.mapEquiv_mk]
    rfl

/-- The letter elements are independent modulo the image of the Artin–Schreier map: a linear
combination of them with coefficients `c x` in `ZMod p` is of the form `w ^ p - w` only if the
coefficients vanish. -/
theorem eq_zero_of_sum_asLetterElt_mem_range (b : Module.Basis (Fin N0) (ZMod p) 𝓀[K])
    {a₀ : 𝓀[K]} (ha₀ : Algebra.trace (ZMod p) 𝓀[K] a₀ = 1) (S : Finset (MagnusLetter p N0))
    (c : MagnusLetter p N0 → ZMod p)
    (h : ∃ w : K, w ^ p - w = ∑ x ∈ S, (ZMod.cast (c x) : K) * asLetterElt hπ b a₀ x) :
    ∀ x ∈ S, c x = 0 := by
  refine linearIndependent_iff'.1 (fieldLetterBasis hπ b).linearIndependent S c ?_
  obtain ⟨w, hw⟩ := h
  have h0 := ArtinSchreierQuotient.mk_pow_sub_self p w
  rw [hw, map_sum] at h0
  simpa only [← ArtinSchreierQuotient.smul_mk, ← fieldLetterBasis_apply hπ b ha₀] using h0

/-- The letter elements span `K` modulo the image of the Artin–Schreier map: every `y : K` is the
sum of some `w ^ p - w` and of a linear combination of letter elements with coefficients in
`ZMod p`. -/
theorem exists_eq_pow_sub_add_sum_asLetterElt (b : Module.Basis (Fin N0) (ZMod p) 𝓀[K])
    {a₀ : 𝓀[K]} (ha₀ : Algebra.trace (ZMod p) 𝓀[K] a₀ = 1) (y : K) :
    ∃ (w : K) (S : Finset (MagnusLetter p N0)) (c : MagnusLetter p N0 → ZMod p),
      y = w ^ p - w + ∑ x ∈ S, (ZMod.cast (c x) : K) * asLetterElt hπ b a₀ x := by
  have hq := (fieldLetterBasis hπ b).linearCombination_repr (ArtinSchreierQuotient.mk p y)
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hq
  simp only [fieldLetterBasis_apply hπ b ha₀, ArtinSchreierQuotient.smul_mk] at hq
  rw [← map_sum (ArtinSchreierQuotient.mk p)] at hq
  obtain ⟨w, hw⟩ := mem_artinSchreierRange.1 ((ArtinSchreierQuotient.mk_eq_mk_iff p).1 hq.symm)
  exact ⟨w, _, _, sub_eq_iff_eq_add.1 hw.symm⟩

/-- Solutions `y x` in `AlgebraicClosure K` of the Artin–Schreier equations of the letter elements
are independent modulo the elements fixed by the absolute Galois group: a linear combination of them
with coefficients `c x` in `ZMod p` that every element of `Field.absoluteGaloisGroup K` fixes has
vanishing coefficients. -/
theorem asLetter_independent (b : Module.Basis (Fin N0) (ZMod p) 𝓀[K]) {a₀ : 𝓀[K]}
    (ha₀ : Algebra.trace (ZMod p) 𝓀[K] a₀ = 1) {y : MagnusLetter p N0 → AlgebraicClosure K}
    (hy : ∀ x, y x ^ p - y x = algebraMap K (AlgebraicClosure K) (asLetterElt hπ b a₀ x))
    (S : Finset (MagnusLetter p N0)) (c : MagnusLetter p N0 → ZMod p)
    (h : ∀ τ : Field.absoluteGaloisGroup K,
      τ • ∑ x ∈ S, (ZMod.cast (c x) : AlgebraicClosure K) * y x =
        ∑ x ∈ S, (ZMod.cast (c x) : AlgebraicClosure K) * y x) :
    ∀ x ∈ S, c x = 0 :=
  eq_zero_of_sum_asLetterElt_mem_range hπ b ha₀ S c <| mem_artinSchreierRange.1 <|
    mem_artinSchreierRange_of_forall_galoisAut_eq p (sum_pow_sub_sum p hy S c) fun σ ↦
      (absoluteGaloisGroup_smul_def σ _).symm.trans (h σ)

/-- Solutions `y x` in `AlgebraicClosure K` of the Artin–Schreier equations of the letter elements
generate the extensions cut out by the continuous characters of `Field.absoluteGaloisGroup K` with
values in `ZMod p`: such a character is trivial on the elements that fix `y x` for the letters `x`
of some finite set. -/
theorem asLetter_generating (b : Module.Basis (Fin N0) (ZMod p) 𝓀[K]) {a₀ : 𝓀[K]}
    (ha₀ : Algebra.trace (ZMod p) 𝓀[K] a₀ = 1) {y : MagnusLetter p N0 → AlgebraicClosure K}
    (hy : ∀ x, y x ^ p - y x = algebraMap K (AlgebraicClosure K) (asLetterElt hπ b a₀ x))
    (χ : Field.absoluteGaloisGroup K →* Multiplicative (ZMod p)) (hχ : Continuous χ) :
    ∃ S : Finset (MagnusLetter p N0), ∀ τ : Field.absoluteGaloisGroup K,
      (∀ x ∈ S, τ • y x = y x) → χ τ = 1 := by
  obtain ⟨a, ha⟩ := exists_artinSchreierCharacter_eq p
    { toMonoidHom := χ, continuous_toFun := hχ }
  obtain ⟨w, S, c, rfl⟩ := exists_eq_pow_sub_add_sum_asLetterElt hπ b ha₀ a
  refine ⟨S, fun τ hτ ↦ ?_⟩
  rw [← show artinSchreierCharacter p _ τ = χ τ from ha τ, artinSchreierCharacter_add,
    artinSchreierCharacter_pow_sub_self, one_mul,
    artinSchreierCharacter_eq_one_iff p (sum_pow_sub_sum p hy S c) τ, map_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [map_mul, map_zmodCast, ← absoluteGaloisGroup_smul_def, hτ x hx]

end LocalField

end LocalFieldReconstruction
