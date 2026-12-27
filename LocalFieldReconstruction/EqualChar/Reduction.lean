module

public import Mathlib
public import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
public import LocalFieldReconstruction.EqualChar.Reduction.Compatibility
public import LocalFieldReconstruction.EqualChar.Reduction.Gluing
public import LocalFieldReconstruction.LocalField.ResidueCard
public import LocalFieldReconstruction.AbsoluteGaloisGroup.Restriction
public import LocalFieldReconstruction.EqualChar.Reduction.Rigidity

/-!
# The theorem for absolute Galois groups from the one for maximal pro-`p` quotients

Let `K₀`, `K₁` be nonarchimedean local fields, `K₀` of characteristic `p ≠ 0`, and
`α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁` an isomorphism mapping the upper
ramification groups of positive index of `K₀` onto those of `K₁`. Abrashkin's theorem for the
maximal pro-`p` quotients "implies easily" that `α` is conjugation by an isomorphism of algebraic
closures extending a field isomorphism `K₀ ≃+* K₁` ([Abrashkin 2010, p.2][Abrashkin2010]), a
deduction the source does not write out. This file writes it out, with the theorem for maximal
pro-`p` quotients in positive characteristic as a hypothesis,
`LocalFieldReconstruction.ProPTheorem`.

Let `N` be a finite Galois subextension of `AlgebraicClosure K₀` over `K₀`, and
`correspondingField α N` the subextension of `AlgebraicClosure K₁` over `K₁` corresponding to it.
With the local-field structures Tau Ceti puts on finite intermediate fields
(`TauCeti.finiteIntermediateFieldValuativeRel`), the isomorphism `proPRestrictEquiv α N p` of
maximal pro-`p` quotients that `α` induces respects the upper ramification filtrations
(`LocalFieldReconstruction.map_proPRestrictEquiv_proPFiltration`), so the theorem for maximal
pro-`p` quotients gives `f : N ≃+* correspondingField α N` and an isomorphism `θ` of their algebraic
closures extending it, such that `restrictEquiv α N σ` and the conjugate of `σ` by `θ` have the same
image in the maximal pro-`p` quotient. Read in `AlgebraicClosure K₀` and `AlgebraicClosure K₁`
through `algebraicClosureEquiv`, `θ` becomes an isomorphism `Θ` mapping `N` onto
`correspondingField α N`, and the two automorphisms differ by an element of the kernel of the
maximal pro-`p` quotient of `correspondingField α N`, which fixes the roots of the Artin–Schreier
polynomials over it (`LocalFieldReconstruction.galoisAut_apply_of_mem_proPKernel`): `Θ` is
Artin–Schreier compatible with `α` (`LocalFieldReconstruction.IsASCompatible`). For `N = ⊥` the
field isomorphism `f` shows that `K₁` has characteristic `p` as well. The gluing theorem
(`LocalFieldReconstruction.exists_ringEquiv_eq_conjugate_of_forall_isGalois_exists_isASCompatible`)
then applies to the finite Galois subextensions containing a root `ρ` of `X ^ 2 + X + 1` when
`p = 2`: `Θ ρ` is a root of the same polynomial in `correspondingField α N`, whose residue field
therefore has more than two elements
(`LocalFieldReconstruction.two_lt_natCard_residueField_of_sq_add_add_one`), as Artin–Schreier
rigidity asks (`LocalFieldReconstruction.eq_refl_of_forall_exists_mem_add_pow_sub`).

## Main definitions

* `LocalFieldReconstruction.ProPTheorem`: the theorem for maximal pro-`p` quotients for local fields
  of positive characteristic, as a proposition.

## Main statements

* `LocalFieldReconstruction.exists_ringEquiv_mk_restrictEquiv_eq_of_proPTheorem`: the theorem for
  maximal pro-`p` quotients, applied to `N` and `correspondingField α N`.
* `LocalFieldReconstruction.charP_of_proPTheorem`: `K₁` has the characteristic of `K₀`.
* `LocalFieldReconstruction.exists_isASCompatible_of_proPTheorem`: for each finite Galois `N`, an
  isomorphism of algebraic closures mapping `N` onto `correspondingField α N` and Artin–Schreier
  compatible with `α`.
* `LocalFieldReconstruction.exists_mem_separableClosure_sq_add_add_one`,
  `LocalFieldReconstruction.eq_refl_of_proPTheorem`: a separable root `ρ` of `X ^ 2 + X + 1` in
  characteristic `2`, and Artin–Schreier rigidity on `correspondingField α N` for `N` containing it.
* `LocalFieldReconstruction.exists_ringEquiv_eq_conjugate_of_proPTheorem`: the theorem for absolute
  Galois groups of local fields of positive characteristic, from the one for maximal pro-`p`
  quotients.

## Implementation notes

* `LocalFieldReconstruction.ProPTheorem` is the statement of the theorem for maximal pro-`p`
  quotients for `K₀` of positive characteristic in `LocalFieldReconstruction/Main.lean`, quantified
  over the two fields, in `Type` as there, so that `LocalFieldReconstruction/Main.lean` can import
  this file and deduce its theorem for absolute Galois groups from its theorem for maximal pro-`p`
  quotients. An intermediate field of `AlgebraicClosure K₀` with `K₀ : Type` is again in `Type`, so
  the hypothesis applies to it.
* The local-field structures on `N` and on `correspondingField α N` are Tau Ceti's, installed inside
  the proofs; `LocalFieldReconstruction.exists_ringEquiv_mk_restrictEquiv_eq_of_proPTheorem` takes
  any compatible ones as instance arguments, as
  `LocalFieldReconstruction.AbsoluteGaloisGroup.Restriction` does.
* That `K₁` has characteristic `p` is not assumed, as `LocalFieldReconstruction/Main.lean` does not
  assume it; it is read off the field isomorphism that the theorem for maximal pro-`p` quotients
  gives for `N = ⊥`, before the Artin–Schreier compatibility, which is stated in characteristic `p`
  on both sides, is proved.
* For `p ≠ 2`, the element `ρ` defining the family is `0`, and every finite Galois subextension
  contains it.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

namespace LocalFieldReconstruction

/-! ## The theorem for maximal pro-`p` quotients as a hypothesis -/

/-- The theorem for maximal pro-`p` quotients, for local fields `K₀` of positive characteristic, as
a proposition: every isomorphism `g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p` respecting the upper
ramification filtrations, for `K₀` of residue characteristic `p`, is induced by an isomorphism `θ`
of algebraic closures extending a field isomorphism `f : K₀ ≃+* K₁`
([Abrashkin 2010, Thm. A, §6][Abrashkin2010]). It is word for word the statement in
`LocalFieldReconstruction/Main.lean`, quantified over `K₀` and `K₁`. -/
def ProPTheorem : Prop :=
  ∀ (K₀ K₁ : Type) [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
    [IsNonarchimedeanLocalField K₁] (p : ℕ), ringChar K₀ ≠ 0 →
    ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K₀))) = p →
    ∀ g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p,
      (∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
        (proPFiltration K₀ p v).map (g : ProPQuotient K₀ p →* ProPQuotient K₁ p) =
          proPFiltration K₁ p v) →
      ∃ f : K₀ ≃+* K₁, ∃ θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
        ∃ hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a),
          ∀ σ, g (QuotientGroup.mk σ) = QuotientGroup.mk (conjugate hθ σ)

/-! ## A root of `X ^ 2 + X + 1` in characteristic `2` -/

/-- In characteristic `2`, `X ^ 2 + X + 1` has a root in the separable closure: it is the
Artin–Schreier polynomial `X ^ 2 - X - 1`, which has a root in `AlgebraicClosure K`, separable over
`K` (`LocalFieldReconstruction.mem_separableClosure_of_pow_sub_self`). -/
theorem exists_mem_separableClosure_sq_add_add_one (K : Type*) [Field K] [CharP K 2] :
    ∃ ρ ∈ separableClosure K (AlgebraicClosure K), ρ ^ 2 + ρ + 1 = 0 := by
  obtain ⟨ρ, hρ⟩ := exists_pow_sub_eq 2 (1 : AlgebraicClosure K)
  have : CharP (AlgebraicClosure K) 2 :=
    charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective 2
  have h2 : (2 : AlgebraicClosure K) = 0 := CharP.cast_eq_zero (AlgebraicClosure K) 2
  refine ⟨ρ, mem_separableClosure_of_pow_sub_self 2 (hρ.trans (map_one _).symm), ?_⟩
  linear_combination hρ + (ρ + 1) * h2

/-! ## The theorem for maximal pro-`p` quotients for the finite Galois subextensions -/

section Transport

variable {K₀ K₁ : Type} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
  [IsNonarchimedeanLocalField K₀] [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
  [IsNonarchimedeanLocalField K₁]
  (α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁)

/-- The theorem for maximal pro-`p` quotients, applied to a finite Galois subextension `N` and to
`correspondingField α N`, with compatible local-field structures, and to the isomorphism
`proPRestrictEquiv α N p` of their maximal pro-`p` quotients induced by `α`: it gives a field
isomorphism `f : N ≃+* correspondingField α N`, extended to the algebraic closures by `θ`, such that
`restrictEquiv α N σ` and the conjugate of `σ` by `θ` have the same image in the maximal pro-`p`
quotient. Its hypotheses are that `N` has positive characteristic and residue characteristic `p`,
which it inherits from `K₀`, and that `proPRestrictEquiv α N p` respects the filtrations
(`LocalFieldReconstruction.map_proPRestrictEquiv_proPFiltration`). -/
theorem exists_ringEquiv_mk_restrictEquiv_eq_of_proPTheorem (hP : ProPTheorem)
    (hα : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (TauCeti.localAbsoluteUpperRamificationGroup K₀ v).map
          (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) =
        TauCeti.localAbsoluteUpperRamificationGroup K₁ v)
    (p : ℕ) [Fact p.Prime] [CharP K₀ p] (N : IntermediateField K₀ (AlgebraicClosure K₀))
    [FiniteDimensional K₀ N] [IsGalois K₀ N] [ValuativeRel N] [TopologicalSpace N]
    [IsNonarchimedeanLocalField N] [ValuativeExtension K₀ N]
    [ValuativeRel (correspondingField α N)] [TopologicalSpace (correspondingField α N)]
    [IsNonarchimedeanLocalField (correspondingField α N)]
    [ValuativeExtension K₁ (correspondingField α N)] :
    ∃ f : N ≃+* correspondingField α N,
      ∃ θ : AlgebraicClosure N ≃+* AlgebraicClosure (correspondingField α N),
        ∃ hθ : ∀ a : N, θ (algebraMap N _ a) = algebraMap (correspondingField α N) _ (f a),
          ∀ σ, (QuotientGroup.mk (restrictEquiv α N σ) : ProPQuotient (correspondingField α N) p) =
            QuotientGroup.mk (conjugate hθ σ) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : CharP N p := charP_of_injective_algebraMap (algebraMap K₀ N).injective p
  obtain ⟨f, θ, hθ, h⟩ := hP N (correspondingField α N) p (by rw [ringChar.eq N p]; exact hp)
    (ringChar_residueField_of_charP N p hp) (proPRestrictEquiv α N p)
    (map_proPRestrictEquiv_proPFiltration α N hα p)
  exact ⟨f, θ, hθ, fun σ ↦ (proPRestrictEquiv_mk α N p σ).symm.trans (h σ)⟩

/-- `K₁` has the characteristic `p` of `K₀`: the theorem for maximal pro-`p` quotients, for `N = ⊥`,
gives a field isomorphism from `⊥`, of characteristic `p`, onto `correspondingField α ⊥`, which has
the characteristic of `K₁`. -/
theorem charP_of_proPTheorem (hP : ProPTheorem)
    (hα : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (TauCeti.localAbsoluteUpperRamificationGroup K₀ v).map
          (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) =
        TauCeti.localAbsoluteUpperRamificationGroup K₁ v)
    (p : ℕ) [Fact p.Prime] [CharP K₀ p] : CharP K₁ p := by
  set N : IntermediateField K₀ (AlgebraicClosure K₀) := ⊥
  let := TauCeti.finiteIntermediateFieldValuativeRel K₀ (AlgebraicClosure K₀) N
  let := TauCeti.finiteIntermediateFieldTopology K₀ (AlgebraicClosure K₀) N
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField K₀ (AlgebraicClosure K₀) N
  have := TauCeti.finiteIntermediateField_valuativeExtension K₀ (AlgebraicClosure K₀) N
  let := TauCeti.finiteIntermediateFieldValuativeRel K₁ (AlgebraicClosure K₁)
    (correspondingField α N)
  let := TauCeti.finiteIntermediateFieldTopology K₁ (AlgebraicClosure K₁) (correspondingField α N)
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField K₁ (AlgebraicClosure K₁)
    (correspondingField α N)
  have := TauCeti.finiteIntermediateField_valuativeExtension K₁ (AlgebraicClosure K₁)
    (correspondingField α N)
  obtain ⟨f, -, -, -⟩ := exists_ringEquiv_mk_restrictEquiv_eq_of_proPTheorem α hP hα p N
  have : CharP N p := charP_of_injective_algebraMap (algebraMap K₀ N).injective p
  have : CharP (correspondingField α N) p := charP_of_injective_ringHom (f := (f : N →+* _))
    f.injective p
  exact ringChar.of_eq ((ringChar_intermediateField (correspondingField α N)).symm.trans
    (ringChar.eq _ p))

/-- For a finite Galois subextension `N`, the theorem for maximal pro-`p` quotients gives an
isomorphism `Θ` of algebraic closures mapping `N` onto `correspondingField α N` and Artin–Schreier
compatible with `α` from `N` to `correspondingField α N`. It is the isomorphism `θ` of
`LocalFieldReconstruction.exists_ringEquiv_mk_restrictEquiv_eq_of_proPTheorem`, read through
`algebraicClosureEquiv N` and `algebraicClosureEquiv (correspondingField α N)`, which restricts to
the field isomorphism `f` on `N`. An element `σ` fixing `N` is the image under
`absoluteGaloisGroupIncl N` of an element of the absolute Galois group of `N`, and, read through the
same identifications, `α σ` and the conjugate of `σ` by `Θ` are its image under `restrictEquiv α N`
and its conjugate by `θ`. These have the same image in the maximal pro-`p` quotient of
`correspondingField α N`, so differ by an element of its kernel, which fixes the roots of the
Artin–Schreier polynomials over `correspondingField α N`. -/
theorem exists_isASCompatible_of_proPTheorem (hP : ProPTheorem)
    (hα : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (TauCeti.localAbsoluteUpperRamificationGroup K₀ v).map
          (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) =
        TauCeti.localAbsoluteUpperRamificationGroup K₁ v)
    (p : ℕ) [Fact p.Prime] [CharP K₀ p] [CharP K₁ p]
    (N : IntermediateField K₀ (AlgebraicClosure K₀)) [FiniteDimensional K₀ N] [IsGalois K₀ N] :
    ∃ Θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
      (∀ x, x ∈ N ↔ Θ x ∈ correspondingField α N) ∧
        IsASCompatible p α N (correspondingField α N) Θ := by
  -- step 1: the theorem for maximal pro-`p` quotients for `N` and `correspondingField α N`
  let := TauCeti.finiteIntermediateFieldValuativeRel K₀ (AlgebraicClosure K₀) N
  let := TauCeti.finiteIntermediateFieldTopology K₀ (AlgebraicClosure K₀) N
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField K₀ (AlgebraicClosure K₀) N
  have := TauCeti.finiteIntermediateField_valuativeExtension K₀ (AlgebraicClosure K₀) N
  let := TauCeti.finiteIntermediateFieldValuativeRel K₁ (AlgebraicClosure K₁)
    (correspondingField α N)
  let := TauCeti.finiteIntermediateFieldTopology K₁ (AlgebraicClosure K₁) (correspondingField α N)
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField K₁ (AlgebraicClosure K₁)
    (correspondingField α N)
  have := TauCeti.finiteIntermediateField_valuativeExtension K₁ (AlgebraicClosure K₁)
    (correspondingField α N)
  obtain ⟨f, θ, hθ, h⟩ := exists_ringEquiv_mk_restrictEquiv_eq_of_proPTheorem α hP hα p N
  have : CharP (correspondingField α N) p :=
    charP_of_injective_algebraMap (algebraMap K₁ (correspondingField α N)).injective p
  -- step 2: `θ` read in `AlgebraicClosure K₀` and `AlgebraicClosure K₁` restricts to `f` on `N`
  set j := algebraicClosureEquiv N
  set j' := algebraicClosureEquiv (correspondingField α N)
  let Θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁ :=
    (j.symm.toRingEquiv.trans θ).trans j'.toRingEquiv
  have hΘ (a : N) : Θ (a : AlgebraicClosure K₀) = (f a : AlgebraicClosure K₁) := by
    change j' (θ (j.symm (algebraMap N _ a))) = algebraMap (correspondingField α N) _ (f a)
    rw [AlgEquiv.commutes, hθ, AlgEquiv.commutes]
  refine ⟨Θ, fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩, ?_⟩
  · exact (congrArg (· ∈ correspondingField α N) (hΘ ⟨x, hx⟩)).mpr (f ⟨x, hx⟩).property
  · have h' : Θ (f.symm ⟨Θ x, hx⟩ : AlgebraicClosure K₀) = Θ x := by
      rw [hΘ, RingEquiv.apply_symm_apply]
    exact (congrArg (· ∈ N) (Θ.injective h')).mp (f.symm _).property
  -- step 3: Artin–Schreier compatibility, from the equality in the maximal pro-`p` quotient
  intro σ hσ z hz
  obtain ⟨σ', rfl⟩ := (range_absoluteGaloisGroupIncl N).ge hσ
  have hz' : j'.symm z ^ p - j'.symm z =
      algebraMap (correspondingField α N) (AlgebraicClosure (correspondingField α N))
        ⟨z ^ p - z, hz⟩ := by
    rw [← map_pow, ← map_sub]
    exact j'.symm.commutes ⟨z ^ p - z, hz⟩
  have hfix := galoisAut_apply_of_mem_proPKernel p hz' (QuotientGroup.eq.mp (h σ'))
  have hτ : galoisAut (conjugate hθ σ') (j'.symm z) =
      galoisAut (restrictEquiv α N σ') (j'.symm z) :=
    calc galoisAut (conjugate hθ σ') (j'.symm z)
        = galoisAut (restrictEquiv α N σ' * ((restrictEquiv α N σ')⁻¹ * conjugate hθ σ'))
            (j'.symm z) := by rw [mul_inv_cancel_left]
      _ = galoisAut (restrictEquiv α N σ')
            (galoisAut ((restrictEquiv α N σ')⁻¹ * conjugate hθ σ') (j'.symm z)) := rfl
      _ = galoisAut (restrictEquiv α N σ') (j'.symm z) := by rw [hfix]
  have hα' : galoisAut (α (absoluteGaloisGroupIncl N σ')) z =
      j' (galoisAut (restrictEquiv α N σ') (j'.symm z)) :=
    (congrArg (fun τ ↦ galoisAut τ z) (absoluteGaloisGroupIncl_restrictEquiv α N σ')).symm.trans
      (galoisAut_absoluteGaloisGroupIncl_apply (correspondingField α N) _ z)
  refine Eq.trans ?_ hα'.symm
  change j' (θ (j.symm (j (galoisAut σ' (j.symm (j (θ.symm (j'.symm z)))))))) = _
  rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply, ← hτ, galoisAut_conjugate_apply]

/-! ## Artin–Schreier rigidity on the corresponding fields -/

/-- Artin–Schreier rigidity with a finite error set on `correspondingField α N`, for `N` finite
Galois containing an element `ρ` that is a root of `X ^ 2 + X + 1` if `p = 2`. With Tau Ceti's
local-field structure, `correspondingField α N` is a local field of characteristic `p`, and when
`p = 2` its residue field has more than two elements, as it contains the root `Θ ρ` of
`X ^ 2 + X + 1`, for the isomorphism `Θ` of
`LocalFieldReconstruction.exists_isASCompatible_of_proPTheorem`, which maps `N` onto
`correspondingField α N`; so `LocalFieldReconstruction.eq_refl_of_forall_exists_mem_add_pow_sub`
applies. -/
theorem eq_refl_of_proPTheorem (hP : ProPTheorem)
    (hα : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (TauCeti.localAbsoluteUpperRamificationGroup K₀ v).map
          (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) =
        TauCeti.localAbsoluteUpperRamificationGroup K₁ v)
    (p : ℕ) [Fact p.Prime] [CharP K₀ p] [CharP K₁ p]
    (N : IntermediateField K₀ (AlgebraicClosure K₀)) [FiniteDimensional K₀ N] [IsGalois K₀ N]
    {ρ : AlgebraicClosure K₀} (hρN : ρ ∈ N) (hρ : p = 2 → ρ ^ 2 + ρ + 1 = 0)
    (ε : correspondingField α N ≃+* correspondingField α N) {S : Set (correspondingField α N)}
    (hS : S.Finite) (hε : ∀ x, ∃ s ∈ S, ∃ y, ε x - x = s + (y ^ p - y)) :
    ε = RingEquiv.refl _ := by
  let := TauCeti.finiteIntermediateFieldValuativeRel K₁ (AlgebraicClosure K₁)
    (correspondingField α N)
  let := TauCeti.finiteIntermediateFieldTopology K₁ (AlgebraicClosure K₁) (correspondingField α N)
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField K₁ (AlgebraicClosure K₁)
    (correspondingField α N)
  have : CharP (correspondingField α N) p :=
    charP_of_injective_algebraMap (algebraMap K₁ (correspondingField α N)).injective p
  refine eq_refl_of_forall_exists_mem_add_pow_sub p ?_ ε hS hε
  rcases eq_or_ne p 2 with rfl | hp
  · obtain ⟨Θ, hΘ, -⟩ := exists_isASCompatible_of_proPTheorem α hP hα 2 N
    let r : correspondingField α N := ⟨Θ ρ, (hΘ ρ).mp hρN⟩
    have hr : r ^ 2 + r + 1 = 0 := by
      apply Subtype.ext
      change Θ ρ ^ 2 + Θ ρ + 1 = 0
      rw [← map_pow, ← map_one Θ, ← map_add, ← map_add, hρ rfl, map_zero]
    exact Or.inr (two_lt_natCard_residueField_of_sq_add_add_one hr)
  · exact Or.inl hp

end Transport

/-! ## The theorem for absolute Galois groups -/

/-- Every isomorphism `α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁` respecting
the upper ramification groups of positive index, from a local field `K₀` of positive characteristic
to a local field `K₁`, is conjugation by an isomorphism `θ` of algebraic closures extending a field
isomorphism `f : K₀ ≃+* K₁`, given the theorem for maximal pro-`p` quotients
([Abrashkin 2010, p.2][Abrashkin2010]). With `p = ringChar K₀`, `K₁` has characteristic `p`
(`LocalFieldReconstruction.charP_of_proPTheorem`), and the gluing theorem
`LocalFieldReconstruction.exists_ringEquiv_eq_conjugate_of_forall_isGalois_exists_isASCompatible`
applies to the finite Galois subextensions containing `ρ`, a separable root of `X ^ 2 + X + 1` if
`p = 2` and `0` otherwise, with Artin–Schreier rigidity from
`LocalFieldReconstruction.eq_refl_of_proPTheorem` and the compatible isomorphisms from
`LocalFieldReconstruction.exists_isASCompatible_of_proPTheorem`. -/
theorem exists_ringEquiv_eq_conjugate_of_proPTheorem (hP : ProPTheorem) (K₀ K₁ : Type)
    [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
    [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]
    (h₀ : ringChar K₀ ≠ 0) (α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁)
    (hα : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (TauCeti.localAbsoluteUpperRamificationGroup K₀ v).map
          (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) =
        TauCeti.localAbsoluteUpperRamificationGroup K₁ v) :
    ∃ f : K₀ ≃+* K₁, ∃ θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
      ∃ hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a),
        ∀ σ, α σ = conjugate hθ σ := by
  -- step 1: the characteristic `p` of `K₀` and of `K₁`
  obtain ⟨p, hp⟩ : ∃ p, ringChar K₀ = p := ⟨_, rfl⟩
  have : CharP K₀ p := ringChar.of_eq hp
  have : Fact p.Prime := ⟨CharP.char_prime_of_ne_zero K₀ (hp ▸ h₀)⟩
  have : CharP K₁ p := charP_of_proPTheorem α hP hα p
  -- step 2: the element `ρ` defining the family
  obtain ⟨ρ, hρ, hρ2⟩ : ∃ ρ ∈ separableClosure K₀ (AlgebraicClosure K₀),
      p = 2 → ρ ^ 2 + ρ + 1 = 0 := by
    rcases eq_or_ne p 2 with rfl | hp2
    · obtain ⟨ρ, hρ, hρ2⟩ := exists_mem_separableClosure_sq_add_add_one K₀
      exact ⟨ρ, hρ, fun _ ↦ hρ2⟩
    · exact ⟨0, zero_mem _, fun h ↦ absurd h hp2⟩
  -- step 3: the gluing
  exact exists_ringEquiv_eq_conjugate_of_forall_isGalois_exists_isASCompatible p α hρ
    (fun N _ _ hρN _ _ hS hε ↦ eq_refl_of_proPTheorem α hP hα p N hρN hρ2 _ hS hε)
    (fun N _ _ _ ↦ exists_isASCompatible_of_proPTheorem α hP hα p N)

end LocalFieldReconstruction
