module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.Magnus.Dual
public import LocalFieldReconstruction.EqualChar.ArtinSchreier.Duality
public import LocalFieldReconstruction.EqualChar.Magnus.LocalField
public import LocalFieldReconstruction.EqualChar.ArtinSchreier.Filtration

/-!
# The Magnus embedding modulo `p` and the Artin–Schreier dual

Let `K` be a nonarchimedean local field of characteristic `p` whose residue field has `p ^ N0`
elements, with Magnus data `d : MagnusData K p N0`. The Magnus embedding `proPMagnusEmbedding d`
sends the maximal pro-`p` quotient `ProPQuotient K p` of the absolute Galois group into the units of
the word series over `ℤ_[p]` in the letters `MagnusLetter p N0`, and Artin–Schreier theory sends it
onto the dual of `ArtinSchreierQuotient K p`, by `artinSchreierProPChar p`. This file compares the
two modulo `p` and the square of the augmentation ideal: the one-letter coefficients modulo `p` of
the image of `γ`, the family
`linearModP (proPMagnusEmbedding d γ : WordSeries (MagnusLetter p N0) ℤ_[p])`, are the opposites of
the values of the linear form `(artinSchreierProPChar p γ).toAdd` at the classes of the letter
elements of `d`. This is the identification of the abelianization of the Galois group modulo `p`
with the augmentation ideal modulo `p` and its square that the paper takes from Witt–Artin–Schreier
theory ([Abrashkin 2010, §1.4][Abrashkin2010]).

The comparison is natural. For a second field `K'` of the same kind with Magnus data `d'`, the
automorphism `ramificationAlgEquiv d d' g` of the word series induced by an isomorphism
`g : ProPQuotient K p ≃ₜ* ProPQuotient K' p` acts on the one-letter coefficients modulo `p` as the
dual of the transpose of `g`, the linear map `LocalFieldReconstruction.artinSchreierTranspose` from
`ArtinSchreierQuotient K' p` to `ArtinSchreierQuotient K p`, read through the evaluations
`LocalFieldReconstruction.magnusDual` of the two fields. When `g` comes from a field isomorphism
`f : K ≃+* K'`, the transpose is the map induced by `f.symm`
([Abrashkin 2010, §2.2][Abrashkin2010]).

When the two fields are the same and `d.α` is the trace basis, this gives the coordinates modulo
`p`, in the generators `D d.hN b' m`, of the image of `D d.hN a 0` under the automorphism induced by
`g` and extended to the Witt vectors of the residue field: they are the coefficients of the
expansion in the powers of the Frobenius of the map sending `x : 𝓀[K]` to the coordinate of index
`a` of the transpose of the class of the monomial of exponent `b'` and coefficient `x`. These are
the coefficients that the paper attaches to an automorphism of the abelianization of the inertia
subgroup modulo `p` ([Abrashkin 2010, §2.3][Abrashkin2010]), here for the automorphism of the word
series induced by an automorphism of the Galois group ([Abrashkin 2010, §5][Abrashkin2010]). If the
automorphism of the Galois group preserves the upper ramification filtration, the image of
`D d.hN a 0` has moreover no coordinate modulo `p` at the letter `DLetter.zero`.

## Main statements

* `LocalFieldReconstruction.linearModP_galoisMagnusEmbedding`,
  `LocalFieldReconstruction.linearModP_proPMagnusEmbedding`: the one-letter coefficients modulo `p`
  of the image of a Galois element are the opposites of the values of its Artin–Schreier linear form
  at the classes of the letter elements.
* `LocalFieldReconstruction.surjective_linearModP_proPMagnusEmbedding`: every family of one-letter
  coefficients modulo `p` is that of the image of an element of `ProPQuotient K p`.
* `LocalFieldReconstruction.linearModP_map_eq_of_forall`: a linear map of word series preserving
  `WordSeries.filtration 2` is determined, on the one-letter coefficients modulo `p` of the series
  without constant term, by its values at the values minus `1` of a homomorphism into the units
  whose one-letter coefficients modulo `p` take all values.
* `LocalFieldReconstruction.linearModP_ramificationAlgEquiv`,
  `LocalFieldReconstruction.linearModP_ramificationAlgEquiv_X`,
  `LocalFieldReconstruction.linearModP_ramificationAlgEquiv_of_conjugate`: the action of
  `ramificationAlgEquiv d d' g` on the one-letter coefficients modulo `p`, its matrix on the
  letters, and the case of a field isomorphism.
* `LocalFieldReconstruction.coeff_zero_dCoeff_baseChange_ramificationAlgEquiv`,
  `LocalFieldReconstruction.sum_coeff_zero_dCoeff_baseChange_ramificationAlgEquiv_mul_pow`,
  `LocalFieldReconstruction.frobeniusCoeff_eq_coeff_zero_dCoeff_baseChange_ramificationAlgEquiv`,
  `LocalFieldReconstruction.coeff_zero_dCoeff_baseChange_ramificationAlgEquiv_of_conjugate`: the
  coordinates modulo `p` of the image of `D d.hN a 0` in the generators `D d.hN b' m`.
* `LocalFieldReconstruction.coeff_zero_dCoeff_of_zero_baseChange_ramificationAlgEquiv`: the
  coordinate modulo `p` of that image at the letter `DLetter.zero` vanishes, for an automorphism
  preserving the upper ramification filtration.

## Implementation notes

* The paper asserts these statements without proof: it identifies the abelianization modulo `p` with
  the augmentation ideal modulo `p` and its square by "the isomorphism of Witt–Artin–Schreier
  theory", and uses the same notation for an automorphism of the word series and for the map it
  induces on that quotient. The file proves them.
* The embedding of this project is the paper's composed with the inversion
  (`LocalFieldReconstruction.galoisMagnusEmbedding`), which is where the sign in
  `LocalFieldReconstruction.linearModP_proPMagnusEmbedding` comes from. The sign cancels in the
  statements about `ramificationAlgEquiv d d' g`.
* The basis of `𝓀[K]` over `ZMod p` is `WittVector.basisResidue d.α`, the element of trace `1` is
  `d.α₀.coeff 0`, and the `ZMod p`-algebra structure of `𝓀[K]` is a variable
  `[Algebra (ZMod p) 𝓀[K]]`, as in `LocalFieldReconstruction.EqualChar.Magnus.Dual`.
* The statements about the generators `D d.hN a n` take the hypothesis
  `hα : ⇑d.α = traceBasis d.hN`, since these generators are built from the trace basis. It holds
  when `d.α` is `traceBasisBasis d.hN`, by `LocalFieldReconstruction.coe_traceBasisBasis`.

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

variable {p : ℕ} [Fact p.Prime]

/-! ## The one-letter coefficients of a homomorphism into the word series -/

section Generic

variable {Γ ι κ : Type*} [Group Γ] (ρ : Γ →* (WordSeries ι ℤ_[p])ˣ)
  (hρ : ∀ γ, WordSeries.constantCoeff (ρ γ : WordSeries ι ℤ_[p]) = 1)

/-- For a homomorphism `ρ` into the units of the word series over `ℤ_[p]` whose values have constant
coefficient `1` (`hρ`), `magnusLinearModP ρ hρ γ` is the family of the one-letter coefficients
modulo `p` of `ρ γ`. -/
theorem toAdd_magnusLinearModP (γ : Γ) :
    (magnusLinearModP ρ hρ γ).toAdd = linearModP (ρ γ : WordSeries ι ℤ_[p]) :=
  rfl

include hρ in
/-- A linear map `F` of word series over `ℤ_[p]` that preserves `WordSeries.filtration 2` (`hF`) is
determined on the one-letter coefficients modulo `p` by its values at the values of `ρ` minus `1`.
Here `ρ` is a homomorphism into the units of the word series whose values have constant coefficient
`1` (`hρ`) and whose one-letter coefficients modulo `p` take all values (`hsurj`), and `L` is an
additive map such that the one-letter coefficients modulo `p` of the image under `F` of each value
of `ρ` minus `1` are the image under `L` of those of that value (`hL`). Then the one-letter
coefficients modulo `p` of the image under `F` of a series without constant term, an element of
`WordSeries.filtration 1`, are the image under `L` of those of the series. -/
theorem linearModP_map_eq_of_forall
    (hsurj : Function.Surjective fun γ ↦ linearModP (ρ γ : WordSeries ι ℤ_[p]))
    (F : WordSeries ι ℤ_[p] →ₗ[ℤ_[p]] WordSeries κ ℤ_[p])
    (hF : ∀ w ∈ WordSeries.filtration (ι := ι) (R := ℤ_[p]) 2,
      F w ∈ WordSeries.filtration (ι := κ) (R := ℤ_[p]) 2)
    (L : (ι → ZMod p) →+ (κ → ZMod p))
    (hL : ∀ γ, linearModP (F ((ρ γ : WordSeries ι ℤ_[p]) - 1)) =
      L (linearModP (ρ γ : WordSeries ι ℤ_[p]))) :
    ∀ u ∈ WordSeries.filtration (ι := ι) (R := ℤ_[p]) 1, linearModP (F u) = L (linearModP u) := by
  intro u hu
  obtain ⟨γ, hγ⟩ := hsurj (linearModP u)
  have hγ' : linearModP (ρ γ : WordSeries ι ℤ_[p]) = linearModP u := hγ
  have hd : u - ((ρ γ : WordSeries ι ℤ_[p]) - 1) ∈
      WordSeries.filtration (ι := ι) (R := ℤ_[p]) 1 :=
    sub_mem hu (by rw [filtration_one, RingHom.mem_ker, map_sub, hρ, map_one, sub_self])
  have h0 : linearModP (u - ((ρ γ : WordSeries ι ℤ_[p]) - 1)) = 0 := by
    rw [map_sub, map_sub, linearModP_one, sub_zero, hγ', sub_self]
  obtain ⟨v, -, w, hw, hvw⟩ := exists_eq_p_smul_add_of_linearModP_eq_zero hd h0
  have h1 : linearModP (F u) = linearModP (F ((ρ γ : WordSeries ι ℤ_[p]) - 1)) := by
    rw [← sub_eq_zero, ← map_sub, ← map_sub, hvw, map_add, map_smul, map_add, linearModP_p_smul,
      linearModP_eq_zero_of_mem_filtration_two (hF w hw), add_zero]
  rw [h1, hL, hγ']

end Generic

/-! ## The one-letter coefficients modulo `p` of the image of a Galois element -/

section Embedding

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharP K p] {N0 : ℕ} [Algebra (ZMod p) 𝓀[K]]
  (d : MagnusData K p N0)

/-- The one-letter coefficients modulo `p` of `galoisMagnusEmbedding d τ` are the opposites of the
values of the linear form `(artinSchreierChar p τ).toAdd` at the classes of the letter elements of
`d`: the coefficient at a letter is minus the value at `τ` of the Artin–Schreier character of the
letter element of that letter. The paper asserts this identification without proof
([Abrashkin 2010, §1.4][Abrashkin2010]). -/
theorem linearModP_galoisMagnusEmbedding (τ : Field.absoluteGaloisGroup K) :
    linearModP (galoisMagnusEmbedding d τ : WordSeries (MagnusLetter p N0) ℤ_[p]) =
      -magnusDual d.hπ (WittVector.basisResidue d.α)
        (WittVector.trace_coeff_zero_eq_one d.hN d.hα₀) (ZMod p) (artinSchreierChar p τ).toAdd := by
  funext x
  have hz : (isMagnusSolution_magnusSolutionK d).root x ^ p -
      (isMagnusSolution_magnusSolutionK d).root x = algebraMap K (AlgebraicClosure K)
        (asLetterElt d.hπ (WittVector.basisResidue d.α) (d.α₀.coeff 0) x) := by
    rw [IsMagnusSolution.root_pow_sub_root, coeff_zero_magnusLetterElt,
      funext (WittVector.basisResidue_apply d.α)]
  have h := castHom_toZMod_linearCoeff_magnusEmbedding (map_magnusLetterElt d)
    (isMagnusSolution_magnusSolutionK d) τ x
  rw [absoluteGaloisGroup_smul_def, galoisAut_apply_eq_add p hz, add_sub_cancel_left, map_inv,
    toAdd_inv] at h
  refine (ZMod.castHom (dvd_refl p) (AlgebraicClosure K)).injective ?_
  rw [Pi.neg_apply, magnusDual_apply, artinSchreierChar_apply_mk, linearModP_apply,
    ZMod.castHom_apply]
  exact h

/-- The one-letter coefficients modulo `p` of `proPMagnusEmbedding d γ` are the opposites of the
values of the linear form `(artinSchreierProPChar p γ).toAdd` at the classes of the letter elements
of `d`. In particular they do not depend on the solution of the Frobenius equation that defines the
embedding. The paper asserts this identification without proof
([Abrashkin 2010, §1.4][Abrashkin2010]). -/
theorem linearModP_proPMagnusEmbedding (γ : ProPQuotient K p) :
    linearModP (proPMagnusEmbedding d γ : WordSeries (MagnusLetter p N0) ℤ_[p]) =
      -magnusDual d.hπ (WittVector.basisResidue d.α)
        (WittVector.trace_coeff_zero_eq_one d.hN d.hα₀) (ZMod p)
        (artinSchreierProPChar p γ).toAdd := by
  induction γ using QuotientGroup.induction_on with
  | H τ =>
    rw [proPMagnusEmbedding_mk, artinSchreierProPChar_mk]
    exact linearModP_galoisMagnusEmbedding d τ

/-- Every family of one-letter coefficients modulo `p` is that of `proPMagnusEmbedding d γ` for some
`γ`: the linear forms `(artinSchreierProPChar p γ).toAdd` are all the linear forms on
`ArtinSchreierQuotient K p` ([Abrashkin 2010, §1.4][Abrashkin2010]). -/
theorem surjective_linearModP_proPMagnusEmbedding :
    Function.Surjective fun γ : ProPQuotient K p ↦
      linearModP (proPMagnusEmbedding d γ : WordSeries (MagnusLetter p N0) ℤ_[p]) := by
  intro u
  obtain ⟨γ, hγ⟩ := artinSchreierProPChar_surjective p (Multiplicative.ofAdd
    ((magnusDual d.hπ (WittVector.basisResidue d.α)
      (WittVector.trace_coeff_zero_eq_one d.hN d.hα₀) (ZMod p)).symm (-u)))
  refine ⟨γ, (linearModP_proPMagnusEmbedding d γ).trans ?_⟩
  rw [hγ, toAdd_ofAdd, LinearEquiv.apply_symm_apply, neg_neg]

end Embedding

/-! ## The automorphism induced by an isomorphism of Galois groups -/

section TwoFields

variable {K K' : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field K'] [ValuativeRel K'] [TopologicalSpace K']
  [IsNonarchimedeanLocalField K'] [CharP K p] [CharP K' p] {N0 : ℕ} [Algebra (ZMod p) 𝓀[K]]
  [Algebra (ZMod p) 𝓀[K']] (d : MagnusData K p N0) (d' : MagnusData K' p N0)

/-- On the one-letter coefficients modulo `p` of a series `u` without constant term
(`hu : u ∈ WordSeries.filtration 1`), the automorphism `ramificationAlgEquiv d d' g` induced by an
isomorphism `g : ProPQuotient K p ≃ₜ* ProPQuotient K' p` acts as the dual of the transpose of `g`,
the linear map `LocalFieldReconstruction.artinSchreierTranspose`, read through the evaluations
`LocalFieldReconstruction.magnusDual` on the classes of the letter elements of `d` and of `d'`. The
paper asserts this without proof ([Abrashkin 2010, §2.2][Abrashkin2010]). -/
theorem linearModP_ramificationAlgEquiv (g : ProPQuotient K p ≃ₜ* ProPQuotient K' p)
    {u : WordSeries (MagnusLetter p N0) ℤ_[p]} (hu : u ∈ WordSeries.filtration 1) :
    linearModP (ramificationAlgEquiv d d' g u) =
      magnusDual d'.hπ (WittVector.basisResidue d'.α)
        (WittVector.trace_coeff_zero_eq_one d'.hN d'.hα₀) (ZMod p)
        ((artinSchreierTranspose p g.toContinuousMonoidHom).dualMap
          ((magnusDual d.hπ (WittVector.basisResidue d.α)
            (WittVector.trace_coeff_zero_eq_one d.hN d.hα₀) (ZMod p)).symm (linearModP u))) := by
  refine linearModP_map_eq_of_forall (proPMagnusEmbedding d)
    (isMagnusEmbedding_proPMagnusEmbedding d).constantCoeff_eq_one
    (surjective_linearModP_proPMagnusEmbedding d) (ramificationAlgEquiv d d' g).toLinearMap
    (fun w hw ↦ (map_filtration_ramificationAlgEquiv d d' g 2).le (Ideal.mem_map_of_mem _ hw))
    ((magnusDual d'.hπ (WittVector.basisResidue d'.α)
        (WittVector.trace_coeff_zero_eq_one d'.hN d'.hα₀) (ZMod p)).toLinearMap ∘ₗ
      (artinSchreierTranspose p g.toContinuousMonoidHom).dualMap ∘ₗ
      (magnusDual d.hπ (WittVector.basisResidue d.α)
        (WittVector.trace_coeff_zero_eq_one d.hN d.hα₀) (ZMod p)).symm.toLinearMap).toAddMonoidHom
    (fun γ ↦ ?_) u hu
  simp only [AlgEquiv.toLinearMap_apply, LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]
  rw [map_sub, map_one, ramificationAlgEquiv_apply_proPMagnusEmbedding, map_sub, linearModP_one,
    sub_zero, linearModP_proPMagnusEmbedding, linearModP_proPMagnusEmbedding, map_neg,
    LinearEquiv.symm_apply_apply, map_neg, map_neg]
  exact congrArg _ (congrArg _ (toAdd_artinSchreierProPChar_eq_dualMap p
    g.toContinuousMonoidHom γ))

/-- The matrix of `ramificationAlgEquiv d d' g` on the letters, modulo `p` and the square of the
augmentation ideal: the coefficient modulo `p` at the letter `y` of the image of `X x` is the
coordinate at `x`, in the basis of the classes of the letter elements of `d`, of the transpose of
the class of the letter element of `y` for `d'` ([Abrashkin 2010, §2.2][Abrashkin2010]). -/
theorem linearModP_ramificationAlgEquiv_X (g : ProPQuotient K p ≃ₜ* ProPQuotient K' p)
    (x y : MagnusLetter p N0) :
    linearModP (ramificationAlgEquiv d d' g (X x)) y =
      (asBasis d.hπ (WittVector.basisResidue d.α)
        (WittVector.trace_coeff_zero_eq_one d.hN d.hα₀)).repr
        (artinSchreierTranspose p g.toContinuousMonoidHom
          (asBasis d'.hπ (WittVector.basisResidue d'.α)
            (WittVector.trace_coeff_zero_eq_one d'.hN d'.hα₀) y)) x := by
  rw [linearModP_ramificationAlgEquiv d d' g
      (by rw [filtration_one, RingHom.mem_ker, constantCoeff_X]),
    linearModP_X, magnusDual_symm_single, magnusDual_apply, LinearMap.dualMap_apply,
    Module.Basis.coord_apply, asBasis_apply]

/-- For an isomorphism `g : ProPQuotient K p ≃ₜ* ProPQuotient K' p` induced by the conjugation by an
isomorphism `θ` of the algebraic closures extending a field isomorphism `f : K ≃+* K'` (`hθ`, `hg`),
the automorphism `ramificationAlgEquiv d d' g` acts on the one-letter coefficients modulo `p` of a
series `u` without constant term (`hu : u ∈ WordSeries.filtration 1`) as the dual of the map of
Artin–Schreier quotients induced by `f.symm`, read through the evaluations
`LocalFieldReconstruction.magnusDual` of `d` and `d'`. The hypothesis `hg` has the form of the
conclusion of the pro-`p` theorem stated in `EqualChar/Reduction.lean`
([Abrashkin 2010, §2.2][Abrashkin2010]). -/
theorem linearModP_ramificationAlgEquiv_of_conjugate {f : K ≃+* K'}
    {θ : AlgebraicClosure K ≃+* AlgebraicClosure K'}
    (hθ : ∀ a : K, θ (algebraMap K _ a) = algebraMap K' _ (f a))
    (g : ProPQuotient K p ≃ₜ* ProPQuotient K' p)
    (hg : ∀ σ, g (QuotientGroup.mk σ) = QuotientGroup.mk (conjugate hθ σ))
    {u : WordSeries (MagnusLetter p N0) ℤ_[p]} (hu : u ∈ WordSeries.filtration 1) :
    linearModP (ramificationAlgEquiv d d' g u) =
      magnusDual d'.hπ (WittVector.basisResidue d'.α)
        (WittVector.trace_coeff_zero_eq_one d'.hN d'.hα₀) (ZMod p)
        ((ArtinSchreierQuotient.map p f.symm.toRingHom).dualMap
          ((magnusDual d.hπ (WittVector.basisResidue d.α)
            (WittVector.trace_coeff_zero_eq_one d.hN d.hα₀) (ZMod p)).symm (linearModP u))) := by
  rw [linearModP_ramificationAlgEquiv d d' g hu,
    artinSchreierTranspose_of_mk_conjugate p hθ g.toContinuousMonoidHom hg]

end TwoFields

/-! ## The coordinates of the induced automorphism in the generators `D d.hN a n` -/

section Array

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharP K p] {N0 : ℕ} [Algebra (ZMod p) 𝓀[K]]
  (d : MagnusData K p N0)

/-- Let `d` be Magnus data whose basis is the trace basis (`hα : ⇑d.α = traceBasis d.hN`), `f` an
algebra endomorphism of Abrashkin's algebra and `T` a linear endomorphism of
`ArtinSchreierQuotient K p` such that the coefficient modulo `p` at the letter `y` of the image
under `f` of `X x` is the coordinate at `x` of the image under `T` of the class of the letter
element of `y` (`hf`). Then the residues of the one-letter coefficients of the image of
`D d.hN a 0` under `f`, extended to the Witt vectors of `𝓀[K]`, are the values at the classes of the
letter elements of the coordinate of index `a` composed with `T`
([Abrashkin 2010, §2.3][Abrashkin2010], [Abrashkin 2010, §5][Abrashkin2010]). -/
theorem residueLinearCoeff_baseChange_D_of_linearModP_X (hα : ⇑d.α = traceBasis d.hN)
    (f : magnusAlgebra p N0 →ₐ[ℤ_[p]] magnusAlgebra p N0)
    (T : ArtinSchreierQuotient K p →ₗ[ZMod p] ArtinSchreierQuotient K p)
    (hf : ∀ x y, linearModP (f (X x)) y =
      (asBasis d.hπ (WittVector.basisResidue d.α)
        (WittVector.trace_coeff_zero_eq_one d.hN d.hα₀)).repr
        (T (asBasis d.hπ (WittVector.basisResidue d.α)
          (WittVector.trace_coeff_zero_eq_one d.hN d.hα₀) y)) x)
    (a : PrimeToPNat p) :
    residueLinearCoeff (baseChange d.hN f (D d.hN a 0)) =
      magnusDual d.hπ (WittVector.basisResidue d.α)
        (WittVector.trace_coeff_zero_eq_one d.hN d.hα₀) 𝓀[K]
        (artinSchreierQuotientCoord d.hπ a ∘ₗ T) := by
  funext y
  rw [residueLinearCoeff_baseChange_D, Finset.sum_apply, magnusDual_apply, LinearMap.comp_apply,
    ← asBasis_apply d.hπ (WittVector.basisResidue d.α)
      (WittVector.trace_coeff_zero_eq_one d.hN d.hα₀),
    artinSchreierQuotientCoord_eq_sum d.hπ (WittVector.basisResidue d.α)
      (WittVector.trace_coeff_zero_eq_one d.hN d.hα₀)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Pi.smul_apply, Function.comp_apply, smul_eq_mul, hf, WittVector.basisResidue_apply, hα,
    mul_comm, RingHom.ext_zmod (algebraMap (ZMod p) 𝓀[K]) (ZMod.castHom (dvd_refl p) 𝓀[K])]

/-- Under the hypotheses of
`LocalFieldReconstruction.residueLinearCoeff_baseChange_D_of_linearModP_X`, the residue of the
coefficient at the letter `DLetter.mk b' m` of the image of `D d.hN a 0` under `f`, extended to the
Witt vectors of `𝓀[K]`, is the coordinate, in the sense of `LocalFieldReconstruction.dCoord`, at
the generator `D d.hN b' m` of the family of the values at the classes of the letter elements of the
coordinate of index `a` composed with `T` ([Abrashkin 2010, §2.3][Abrashkin2010],
[Abrashkin 2010, §5][Abrashkin2010]). -/
theorem coeff_zero_dCoeff_baseChange_of_linearModP_X (hα : ⇑d.α = traceBasis d.hN)
    (f : magnusAlgebra p N0 →ₐ[ℤ_[p]] magnusAlgebra p N0)
    (T : ArtinSchreierQuotient K p →ₗ[ZMod p] ArtinSchreierQuotient K p)
    (hf : ∀ x y, linearModP (f (X x)) y =
      (asBasis d.hπ (WittVector.basisResidue d.α)
        (WittVector.trace_coeff_zero_eq_one d.hN d.hα₀)).repr
        (T (asBasis d.hπ (WittVector.basisResidue d.α)
          (WittVector.trace_coeff_zero_eq_one d.hN d.hα₀) y)) x)
    (a b' : PrimeToPNat p) (m : ZMod N0) :
    (dCoeff d.hN (FreeMonoid.of (DLetter.mk b' m)) (baseChange d.hN f (D d.hN a 0))).coeff 0 =
      dCoord d.hN (magnusDual d.hπ (WittVector.basisResidue d.α)
        (WittVector.trace_coeff_zero_eq_one d.hN d.hα₀) 𝓀[K]
        (artinSchreierQuotientCoord d.hπ a ∘ₗ T)) b' m := by
  rw [coeff_zero_dCoeff_of_mk, residueLinearCoeff_baseChange_D_of_linearModP_X d hα f T hf]

/-- Under the hypotheses of
`LocalFieldReconstruction.residueLinearCoeff_baseChange_D_of_linearModP_X`, the coefficient of index
`n` of the expansion in the powers of the Frobenius of the map sending `x : 𝓀[K]` to the coordinate
of index `a` of the image under `T` of the class of the monomial of exponent `b'` and coefficient
`x` is the residue of the coefficient at the letter `DLetter.mk b' ((n : ℕ) : ZMod N0)` of the image
of `D d.hN a 0` under `f`, extended to the Witt vectors of `𝓀[K]`
([Abrashkin 2010, §2.3][Abrashkin2010], [Abrashkin 2010, §5][Abrashkin2010]). -/
theorem frobeniusCoeff_eq_coeff_zero_dCoeff_baseChange_of_linearModP_X
    (hα : ⇑d.α = traceBasis d.hN) (f : magnusAlgebra p N0 →ₐ[ℤ_[p]] magnusAlgebra p N0)
    (T : ArtinSchreierQuotient K p →ₗ[ZMod p] ArtinSchreierQuotient K p)
    (hf : ∀ x y, linearModP (f (X x)) y =
      (asBasis d.hπ (WittVector.basisResidue d.α)
        (WittVector.trace_coeff_zero_eq_one d.hN d.hα₀)).repr
        (T (asBasis d.hπ (WittVector.basisResidue d.α)
          (WittVector.trace_coeff_zero_eq_one d.hN d.hα₀) y)) x)
    (a b' : PrimeToPNat p) (n : Fin N0) :
    frobeniusCoeff p N0 d.hN (artinSchreierQuotientCoord d.hπ a ∘ₗ T ∘ₗ
        artinSchreierQuotientMonomial d.π b') n =
      (dCoeff d.hN (FreeMonoid.of (DLetter.mk b' ((n : ℕ) : ZMod N0)))
        (baseChange d.hN f (D d.hN a 0))).coeff 0 := by
  rw [coeff_zero_dCoeff_baseChange_of_linearModP_X d hα f T hf,
    ← frobeniusCoeff_comp_monomial d.hπ _ _ d.hN
      (fun r ↦ by rw [WittVector.basisResidue_apply, hα]),
    LinearMap.comp_assoc]

/-- For an automorphism `g` of `ProPQuotient K p` and Magnus data `d` whose basis is the trace basis
(`hα : ⇑d.α = traceBasis d.hN`), the residues of the one-letter coefficients of the image of
`D d.hN a 0` under the automorphism induced by `g`, extended to the Witt vectors of `𝓀[K]`, are the
values at the classes of the letter elements of the coordinate of index `a` composed with the
transpose of `g` ([Abrashkin 2010, §2.3][Abrashkin2010], [Abrashkin 2010, §5][Abrashkin2010]). -/
theorem residueLinearCoeff_baseChange_ramificationAlgEquiv_D (hα : ⇑d.α = traceBasis d.hN)
    (g : ProPQuotient K p ≃ₜ* ProPQuotient K p) (a : PrimeToPNat p) :
    residueLinearCoeff (baseChange d.hN (ramificationAlgEquiv d d g).toAlgHom (D d.hN a 0)) =
      magnusDual d.hπ (WittVector.basisResidue d.α)
        (WittVector.trace_coeff_zero_eq_one d.hN d.hα₀) 𝓀[K]
        (artinSchreierQuotientCoord d.hπ a ∘ₗ
          artinSchreierTranspose p g.toContinuousMonoidHom) :=
  residueLinearCoeff_baseChange_D_of_linearModP_X d hα _ _
    (linearModP_ramificationAlgEquiv_X d d g) a

/-- The coordinates modulo `p` of the automorphism induced by an automorphism `g` of
`ProPQuotient K p`: for Magnus data `d` whose basis is the trace basis
(`hα : ⇑d.α = traceBasis d.hN`), the residue of the coefficient at the letter `DLetter.mk b' m` of
the image of `D d.hN a 0` under the automorphism induced by `g`, extended to the Witt vectors of
`𝓀[K]`, is the coordinate, in the sense of `LocalFieldReconstruction.dCoord`, at the generator
`D d.hN b' m` of the family of the values at the classes of the letter elements of the coordinate of
index `a` composed with the transpose of `g`. The paper asserts without proof that these coordinates
are those of the map induced on the abelianization modulo `p`
([Abrashkin 2010, §2.3][Abrashkin2010], [Abrashkin 2010, §5][Abrashkin2010]). -/
theorem coeff_zero_dCoeff_baseChange_ramificationAlgEquiv (hα : ⇑d.α = traceBasis d.hN)
    (g : ProPQuotient K p ≃ₜ* ProPQuotient K p) (a b' : PrimeToPNat p) (m : ZMod N0) :
    (dCoeff d.hN (FreeMonoid.of (DLetter.mk b' m))
        (baseChange d.hN (ramificationAlgEquiv d d g).toAlgHom (D d.hN a 0))).coeff 0 =
      dCoord d.hN (magnusDual d.hπ (WittVector.basisResidue d.α)
        (WittVector.trace_coeff_zero_eq_one d.hN d.hα₀) 𝓀[K]
        (artinSchreierQuotientCoord d.hπ a ∘ₗ
          artinSchreierTranspose p g.toContinuousMonoidHom)) b' m :=
  coeff_zero_dCoeff_baseChange_of_linearModP_X d hα _ _
    (linearModP_ramificationAlgEquiv_X d d g) a b' m

/-- For `N0 ≠ 0`, an automorphism `g` of `ProPQuotient K p` and Magnus data `d` whose basis is the
trace basis (`hα : ⇑d.α = traceBasis d.hN`), the sum over `m : ZMod N0` of `x ^ p ^ m.val` times the
residue of the coefficient at the letter `DLetter.mk b' m` of the image of `D d.hN a 0` under the
automorphism induced by `g`, extended to the Witt vectors of `𝓀[K]`, is the coordinate of index `a`
of the transpose by `g` of the class of the product of the Teichmüller lift of `x : 𝓀[K]` and of
`(d.π : K)⁻¹ ^ (b' : ℕ)`. This is the expansion in the generators by which the paper defines the
coefficients of an automorphism of the abelianization of the inertia subgroup modulo `p`, evaluated
at that class ([Abrashkin 2010, §2.3][Abrashkin2010], [Abrashkin 2010, §5][Abrashkin2010]). -/
theorem sum_coeff_zero_dCoeff_baseChange_ramificationAlgEquiv_mul_pow [NeZero N0]
    (hα : ⇑d.α = traceBasis d.hN) (g : ProPQuotient K p ≃ₜ* ProPQuotient K p)
    (a b' : PrimeToPNat p) (x : 𝓀[K]) :
    ∑ m : ZMod N0, (dCoeff d.hN (FreeMonoid.of (DLetter.mk b' m))
        (baseChange d.hN (ramificationAlgEquiv d d g).toAlgHom (D d.hN a 0))).coeff 0 *
          x ^ p ^ m.val =
      artinSchreierQuotientCoord d.hπ a
        (artinSchreierTranspose p g.toContinuousMonoidHom
          (ArtinSchreierQuotient.mk p
            ((teichmullerRingHom K p x : K) * (d.π : K)⁻¹ ^ (b' : ℕ)))) := by
  simp only [coeff_zero_dCoeff_baseChange_ramificationAlgEquiv d hα]
  exact sum_dCoord_magnusDual_mul_pow d.hπ _ _ d.hN
    (fun r ↦ by rw [WittVector.basisResidue_apply, hα]) _ b' x

/-- For an automorphism `g` of `ProPQuotient K p` and Magnus data `d` whose basis is the trace basis
(`hα : ⇑d.α = traceBasis d.hN`), the coefficient of index `n` of the expansion in the powers of the
Frobenius of the map sending `x : 𝓀[K]` to the coordinate of index `a` of the transpose by `g` of
the class of the monomial of exponent `b'` and coefficient `x` is the residue of the coefficient at
the letter `DLetter.mk b' ((n : ℕ) : ZMod N0)` of the image of `D d.hN a 0` under the automorphism
induced by `g`, extended to the Witt vectors of `𝓀[K]` ([Abrashkin 2010, §2.3][Abrashkin2010],
[Abrashkin 2010, §5][Abrashkin2010]). -/
theorem frobeniusCoeff_eq_coeff_zero_dCoeff_baseChange_ramificationAlgEquiv
    (hα : ⇑d.α = traceBasis d.hN) (g : ProPQuotient K p ≃ₜ* ProPQuotient K p)
    (a b' : PrimeToPNat p) (n : Fin N0) :
    frobeniusCoeff p N0 d.hN (artinSchreierQuotientCoord d.hπ a ∘ₗ
        artinSchreierTranspose p g.toContinuousMonoidHom ∘ₗ
        artinSchreierQuotientMonomial d.π b') n =
      (dCoeff d.hN (FreeMonoid.of (DLetter.mk b' ((n : ℕ) : ZMod N0)))
        (baseChange d.hN (ramificationAlgEquiv d d g).toAlgHom (D d.hN a 0))).coeff 0 := by
  rw [coeff_zero_dCoeff_baseChange_ramificationAlgEquiv d hα,
    ← frobeniusCoeff_comp_monomial d.hπ _ _ d.hN
      (fun r ↦ by rw [WittVector.basisResidue_apply, hα]),
    LinearMap.comp_assoc]

/-- For an automorphism `g` of `ProPQuotient K p` induced by the conjugation by an automorphism `θ`
of the algebraic closure extending a field automorphism `f : K ≃+* K` (`hθ`, `hg`), and Magnus data
`d` whose basis is the trace basis (`hα : ⇑d.α = traceBasis d.hN`), the coordinates modulo `p` of
the image of `D d.hN a 0` under the automorphism induced by `g`, extended to the Witt vectors of
`𝓀[K]`, are those of the coordinate of index `a` composed with the map of Artin–Schreier quotients
induced by `f.symm`: the residue of the coefficient at the letter `DLetter.mk b' m` is the
coordinate at the generator `D d.hN b' m` of the family of the values of that composite at the
classes of the letter elements. The hypothesis `hg` has the form of the conclusion of the theorem on
the maximal pro-`p` quotients stated in `EqualChar/Reduction.lean`
([Abrashkin 2010, §§2.2, 2.3][Abrashkin2010], [Abrashkin 2010, §5][Abrashkin2010]). -/
theorem coeff_zero_dCoeff_baseChange_ramificationAlgEquiv_of_conjugate
    (hα : ⇑d.α = traceBasis d.hN) {f : K ≃+* K} {θ : AlgebraicClosure K ≃+* AlgebraicClosure K}
    (hθ : ∀ a : K, θ (algebraMap K _ a) = algebraMap K _ (f a))
    (g : ProPQuotient K p ≃ₜ* ProPQuotient K p)
    (hg : ∀ σ, g (QuotientGroup.mk σ) = QuotientGroup.mk (conjugate hθ σ))
    (a b' : PrimeToPNat p) (m : ZMod N0) :
    (dCoeff d.hN (FreeMonoid.of (DLetter.mk b' m))
        (baseChange d.hN (ramificationAlgEquiv d d g).toAlgHom (D d.hN a 0))).coeff 0 =
      dCoord d.hN (magnusDual d.hπ (WittVector.basisResidue d.α)
        (WittVector.trace_coeff_zero_eq_one d.hN d.hα₀) 𝓀[K]
        (artinSchreierQuotientCoord d.hπ a ∘ₗ ArtinSchreierQuotient.map p f.symm.toRingHom))
        b' m := by
  rw [coeff_zero_dCoeff_baseChange_ramificationAlgEquiv d hα,
    artinSchreierTranspose_of_mk_conjugate p hθ g.toContinuousMonoidHom hg]

/-- For an automorphism `g` of `ProPQuotient K p` that maps the upper ramification filtration onto
itself in positive indices (`hg`), and Magnus data `d` whose basis is the trace basis
(`hα : ⇑d.α = traceBasis d.hN`), the coefficient at the letter `DLetter.zero` of the image of
`D d.hN a 0` under the automorphism induced by `g`, extended to the Witt vectors of `𝓀[K]`, has
residue `0`. The transpose of `g` preserves the classes of the elements whose Artin–Schreier
characters are trivial on the image of the upper ramification group of index `1`, which are the
classes of the integers of `K`, and the coordinate of index `a` vanishes on them. The paper uses
without proof that such an automorphism induces an automorphism of the abelianization of the inertia
subgroup modulo `p` ([Abrashkin 2010, §§2.2, 2.3][Abrashkin2010],
[Abrashkin 2010, §5][Abrashkin2010]). -/
theorem coeff_zero_dCoeff_of_zero_baseChange_ramificationAlgEquiv (hα : ⇑d.α = traceBasis d.hN)
    (g : ProPQuotient K p ≃ₜ* ProPQuotient K p)
    (hg : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (proPFiltration K p v).map (g : ProPQuotient K p →* ProPQuotient K p) =
        proPFiltration K p v)
    (a : PrimeToPNat p) :
    (dCoeff d.hN (FreeMonoid.of (DLetter.zero : DLetter p N0))
      (baseChange d.hN (ramificationAlgEquiv d d g).toAlgHom (D d.hN a 0))).coeff 0 = 0 := by
  let v : TauCeti.LocalFieldsRamification.RamificationIndexDomain := ⟨1, by norm_num⟩
  have hv0 : poleBound v = 0 := poleBound_eq_zero_of_le_one le_rfl
  have ht : (teichmullerRingHom K p (d.α₀.coeff 0) : K) ∈
      artinSchreierRange K p ⊔ poleLE d.π (poleBound v) := by
    rw [hv0, poleLE_zero]
    exact AddSubgroup.mem_sup_right (teichmullerRingHom K p (d.α₀.coeff 0)).property
  obtain ⟨y, hy⟩ := ArtinSchreierQuotient.mk_surjective p
    (artinSchreierTranspose p g.toContinuousMonoidHom
      (ArtinSchreierQuotient.mk p (teichmullerRingHom K p (d.α₀.coeff 0) : K)))
  have hy' : y ∈ artinSchreierRange K p ⊔ poleLE d.π (poleBound v) := by
    refine (forall_mem_proPFiltration_iff p d.hπ (v := v) zero_le_one y).1 fun τ hτ ↦ ?_
    have hgτ : g τ ∈ proPFiltration K p v := by
      rw [← hg v one_pos]
      exact Subgroup.mem_map_of_mem _ hτ
    refine Multiplicative.toAdd.injective ?_
    rw [← artinSchreierProPChar_apply_mk, hy, artinSchreierProPChar_transpose,
      artinSchreierProPChar_apply_mk]
    exact congrArg Multiplicative.toAdd
      ((forall_mem_proPFiltration_iff p d.hπ (v := v) zero_le_one _).2 ht _ hgτ)
  rw [hv0] at hy'
  rw [coeff_zero_dCoeff_of_zero, residueLinearCoeff_baseChange_ramificationAlgEquiv_D d hα,
    magnusDual_apply, LinearMap.comp_apply, asLetterElt_zero, ← hy, artinSchreierQuotientCoord_mk]
  exact (mem_sup_poleLE_iff p d.hπ 0).1 hy' a a.coe_pos

end Array

end LocalFieldReconstruction
