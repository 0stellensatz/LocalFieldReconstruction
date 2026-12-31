module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.Solvable.ClassTwoRestriction
public import LocalFieldReconstruction.EqualChar.Solvable.Compactness
public import LocalFieldReconstruction.EqualChar.Solvable.Normalizing
public import LocalFieldReconstruction.EqualChar.Solvable.Reduction

/-!
# The strong `m`-step solvable theorem in equal characteristic

Let `K₀` be a local field of characteristic `p > 0`, `K₁` a local field, and
`α : SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3)` an isomorphism that maps the
ramification filtrations onto each other. This file proves that the isomorphism of the quotients of
level `m + 1` that `α` induces is induced by an isomorphism of fields: the equal-characteristic
counterpart of the strong bi-anabelian theorem of Hyeon, with a loss of two levels. The result
appears in no publication; the proof here is original, an adaptation of the method of
[Abrashkin 2010, §§3, 5, 6][Abrashkin2010] to the class-two quotients of the finite levels.

The proof reduces to an automorphism `α` of `SolvableQuotient E (m + 3)` for one local field `E`
(`LocalFieldReconstruction.exists_ringEquiv_eq_conjugate_of_isFiltered_of_automorphism`). For a
finite Galois extension `N` of `E` fixed by `closedDerived E (m + 1)`, `α` induces filtered
isomorphisms of the class-two quotients of the levels of the unramified towers of `N` and of its
corresponding field `N'`, compatible with the inclusions of the levels and with the actions of the
Galois group. Their compatible system is of Galois type, through the realization of the class-two
automorphisms on Abrashkin's algebra and the paper's results on one field, and its normalizing
family gives, at the level `0`, an isomorphism `N ≃+* N'` that is equivariant with respect to `α`.
These isomorphisms glue by compactness.

## Main statements

* `LocalFieldReconstruction.exists_ringEquiv_solvableCorrespondingField_equivariant`: the
  equivariant isomorphism of a finite Galois extension onto its corresponding field.
* `LocalFieldReconstruction.exists_ringEquiv_eq_conjugate_of_isFiltered_of_charP`: the theorem for
  an automorphism of `SolvableQuotient E (m + 3)`.
* `LocalFieldReconstruction.strongSolvableTheorem`: the theorem.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

open ValuativeRel IsLocalRing TauCeti.LocalFieldsRamification

namespace LocalFieldReconstruction

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  (p : ℕ) [hp : Fact p.Prime] [CharP E p] {m : ℕ}

omit [CharP E p] in
/-- The restrictions of an element `χ` of the absolute Galois group of `E` to the levels of the
unramified tower of a finite Galois extension `K` of `E` commute with the inclusions of the levels.
-/
theorem isTowerFamily_restrictNormal (K : IntermediateField E (AlgebraicClosure E))
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeExtension E K]
    [FiniteDimensional E K] [IsGalois E K] (χ : Field.absoluteGaloisGroup E) :
    IsTowerFamily p K K fun s ↦
      ((galoisAut χ).restrictNormal (unramifiedTower K p s)).toRingEquiv := fun s y ↦ by
  have h1 := AlgEquiv.restrictNormal_commutes (galoisAut χ) (unramifiedTower K p s) y
  have h2 := AlgEquiv.restrictNormal_commutes (galoisAut χ) (unramifiedTower K p (s + 1))
    ((IntermediateField.inclusion (unramifiedTower_mono K p (Nat.le_succ s))).toRingHom y)
  simp only [IntermediateField.algebraMap_apply] at h1 h2
  have e : (((IntermediateField.inclusion (unramifiedTower_mono K p (Nat.le_succ s))).toRingHom y :
      unramifiedTower K p (s + 1)) : AlgebraicClosure E) = y := rfl
  rw [e] at h2
  exact Subtype.ext (h1.trans h2.symm)

include p in
/-- Let `α` be an automorphism of `SolvableQuotient E (m + 3)` that maps the filtration onto itself
(`hα`), and `N` a finite Galois extension of `E` fixed by `closedDerived E (m + 1)` (`hN`). There is
a ring isomorphism `μ` of `N` onto `solvableCorrespondingField α N` that is equivariant with respect
to `α`: whenever `α` maps the class of `σ` to that of `τ`, `μ` turns the action of `σ` into that of
`τ`. It is, at the level `0`, the inverse of the normalizing family of the compatible system of the
isomorphisms `classTwoTowerEquiv` of the class-two quotients of the levels of the two unramified
towers; their naturality with respect to the Galois group makes this family equivariant. The
normalizing family adapts the field isomorphism of [Abrashkin 2010, §6][Abrashkin2010]. -/
theorem exists_ringEquiv_solvableCorrespondingField_equivariant
    {α : SolvableQuotient E (m + 3) ≃ₜ* SolvableQuotient E (m + 3)}
    (hα : ∀ v : RamificationIndexDomain, 0 ≤ (v : ℝ) →
      (solvableFiltration E (m + 3) v).map
          (α : SolvableQuotient E (m + 3) →* SolvableQuotient E (m + 3)) =
        solvableFiltration E (m + 3) v)
    (N : IntermediateField E (AlgebraicClosure E)) [FiniteDimensional E N] [IsGalois E N]
    (hN : closedDerived E (m + 1) ≤ N.fixingSubgroup) :
    ∃ μ : N ≃+* solvableCorrespondingField α N,
      ∀ σ τ : Field.absoluteGaloisGroup E, α (QuotientGroup.mk σ) = QuotientGroup.mk τ →
        ∀ x y : N, (y : AlgebraicClosure E) = galoisAut σ x →
          ((μ y : solvableCorrespondingField α N) : AlgebraicClosure E) = galoisAut τ (μ x) := by
  let := TauCeti.finiteIntermediateFieldValuativeRel E (AlgebraicClosure E) N
  let := TauCeti.finiteIntermediateFieldTopology E (AlgebraicClosure E) N
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E (AlgebraicClosure E) N
  have := TauCeti.finiteIntermediateField_valuativeExtension E (AlgebraicClosure E) N
  let := TauCeti.finiteIntermediateFieldValuativeRel E (AlgebraicClosure E)
    (solvableCorrespondingField α N)
  let := TauCeti.finiteIntermediateFieldTopology E (AlgebraicClosure E)
    (solvableCorrespondingField α N)
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E (AlgebraicClosure E)
    (solvableCorrespondingField α N)
  have := TauCeti.finiteIntermediateField_valuativeExtension E (AlgebraicClosure E)
    (solvableCorrespondingField α N)
  obtain ⟨N0, hN0, hNc⟩ := exists_natCard_residueField_eq_pow N p
  have : NeZero N0 := ⟨hN0.ne'⟩
  have hk : 1 ≤ m + 1 := by omega
  have hkn : m + 1 + 2 ≤ m + 3 := by omega
  have hNc' : Nat.card 𝓀[solvableCorrespondingField α N] = p ^ N0 := by
    rw [natCard_residueField_eq_of_solvable ((closedDerived_anti E (by omega)).trans hN)
      (closedDerived_le_fixingSubgroup_solvableCorrespondingField_self α N)
      (map_map_fixingSubgroup_eq α N) hα, hNc]
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[N]
  obtain ⟨π', hπ'⟩ :=
    IsDiscreteValuationRing.exists_irreducible 𝒪[solvableCorrespondingField α N]
  obtain ⟨ν, hν, hnorm⟩ := exists_isNormalized_classTwoTowerSystem_comp hNc hπ hNc' hπ'
    (fun s ↦ classTwoTowerEquiv p hα N hk hkn hN s)
    (fun s ↦ map_classTwoTowerEquiv_classTwoFiltration p hα N hk hkn hN s)
    (classTwoTowerTranspose_comp_map_inclusion p hα N hk hkn hN)
  -- the restrictions of the elements of the Galois group to the levels
  have hr (L : IntermediateField E (AlgebraicClosure E)) [Normal E L]
      (χ : Field.absoluteGaloisGroup E) (y : L) :
      (((galoisAut χ).restrictNormal L y : L) : AlgebraicClosure E) = galoisAut χ y :=
    AlgEquiv.restrictNormal_commutes (galoisAut χ) L y
  have hrs (L : IntermediateField E (AlgebraicClosure E)) [Normal E L]
      (χ : Field.absoluteGaloisGroup E) (y : L) :
      ((((galoisAut χ).restrictNormal L).toRingEquiv.symm y : L) : AlgebraicClosure E) =
        galoisAut χ⁻¹ y := by
    have h : (galoisAut χ).restrictNormal L
        (((galoisAut χ).restrictNormal L).toRingEquiv.symm y) = y :=
      ((galoisAut χ).restrictNormal L).toRingEquiv.apply_symm_apply y
    rw [← (galoisAut χ).symm_apply_apply
      ((((galoisAut χ).restrictNormal L).toRingEquiv.symm y : L) : AlgebraicClosure E),
      ← hr L χ, h]
    rfl
  have hfam := isTowerFamily_restrictNormal p N
  have hfam' := isTowerFamily_restrictNormal p (solvableCorrespondingField α N)
  -- the normalizing family is equivariant
  have heq (σ τ : Field.absoluteGaloisGroup E) (hστ : α (QuotientGroup.mk σ) = QuotientGroup.mk τ)
      (s : ℕ) (y : unramifiedTower (solvableCorrespondingField α N) p s) :
      ν s ((galoisAut τ).restrictNormal _ y) = (galoisAut σ).restrictNormal _ (ν s y) := by
    have hστ' : α (QuotientGroup.mk σ⁻¹) = QuotientGroup.mk τ⁻¹ := by
      rw [QuotientGroup.mk_inv, map_inv, hστ, QuotientGroup.mk_inv]
    exact apply_eq_of_isNormalized_classTwoTowerSystem_comp hNc hπ hNc' hπ' _ _ _ hν hnorm
      (hfam σ) (hfam' τ) (fun s ↦ classTwoTranspose_comp_map_eq_map_comp p hkn _ _ _ _ _ _
        hστ' (hrs _ σ) (hrs _ τ)) s y
  -- the isomorphism of level `0`
  let i := (IntermediateField.equivOfEq (unramifiedTower_zero N p)).toRingEquiv
  let i' := (IntermediateField.equivOfEq
    (unramifiedTower_zero (solvableCorrespondingField α N) p)).toRingEquiv
  refine ⟨(i.symm.trans (ν 0).symm).trans i', fun σ τ hστ x y hxy ↦ ?_⟩
  have hy : i.symm y = (galoisAut σ).restrictNormal _ (i.symm x) :=
    Subtype.ext ((hxy.trans (hr _ σ (i.symm x)).symm))
  have h := heq σ τ hστ 0 ((ν 0).symm (i.symm x))
  rw [RingEquiv.apply_symm_apply, ← hy, ← RingEquiv.eq_symm_apply] at h
  have h' := congrArg (fun z : unramifiedTower (solvableCorrespondingField α N) p 0 ↦
    (z : AlgebraicClosure E)) h
  rw [hr] at h'
  exact h'.symm

include p in
/-- The strong `m`-step solvable theorem for an automorphism: for a local field `E` of
characteristic `p` and an automorphism `α'` of `SolvableQuotient E (m + 3)` that maps the
filtration onto itself, the automorphism of `SolvableQuotient E (m + 1)` that `α'` induces is
induced by an automorphism of `AlgebraicClosure E` that extends an automorphism of `E`. The
equivariant isomorphisms of
`LocalFieldReconstruction.exists_ringEquiv_solvableCorrespondingField_equivariant` glue
(`LocalFieldReconstruction.exists_ringEquiv_eq_conjugate_of_forall_exists_equivariant`). -/
theorem exists_ringEquiv_eq_conjugate_of_isFiltered_of_charP
    (α' : SolvableQuotient E (m + 3) ≃ₜ* SolvableQuotient E (m + 3))
    (hα' : ∀ v : RamificationIndexDomain, 0 ≤ (v : ℝ) →
      (solvableFiltration E (m + 3) v).map
          (α' : SolvableQuotient E (m + 3) →* SolvableQuotient E (m + 3)) =
        solvableFiltration E (m + 3) v) :
    ∃ f : E ≃+* E, ∃ θ : AlgebraicClosure E ≃+* AlgebraicClosure E,
      ∃ hθ : ∀ a : E, θ (algebraMap E _ a) = algebraMap E _ (f a),
        ∀ σ τ : Field.absoluteGaloisGroup E, α' (QuotientGroup.mk σ) = QuotientGroup.mk τ →
          (QuotientGroup.mk (conjugate hθ σ) : SolvableQuotient E (m + 1)) =
            QuotientGroup.mk τ :=
  exists_ringEquiv_eq_conjugate_of_forall_exists_equivariant (by omega) α'
    fun N _ _ hN ↦ exists_ringEquiv_solvableCorrespondingField_equivariant p hα' N hN

/-- The strong `m`-step solvable theorem in equal characteristic: the isomorphism
`SolvableQuotient K₀ (m + 1) ≃ₜ* SolvableQuotient K₁ (m + 1)` induced by a filtered isomorphism
`α : SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3)`, from a local field `K₀` of
positive characteristic, is induced by an isomorphism of algebraic closures extending a field
isomorphism `K₀ ≃+* K₁`. It reduces to the case of an automorphism,
`LocalFieldReconstruction.exists_ringEquiv_eq_conjugate_of_isFiltered_of_charP`. The result
appears in no publication. -/
theorem strongSolvableTheorem (m : ℕ) (K₀ K₁ : Type)
    [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
    [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]
    (h₀ : ringChar K₀ ≠ 0)
    (α : SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3))
    (hα : ∀ v : RamificationIndexDomain, 0 ≤ (v : ℝ) →
      (solvableFiltration K₀ (m + 3) v).map
          (α : SolvableQuotient K₀ (m + 3) →* SolvableQuotient K₁ (m + 3)) =
        solvableFiltration K₁ (m + 3) v) :
    ∃ f : K₀ ≃+* K₁, ∃ θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
      ∃ hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a),
        ∀ (σ : Field.absoluteGaloisGroup K₀) (τ : Field.absoluteGaloisGroup K₁),
          α (QuotientGroup.mk σ) = QuotientGroup.mk τ →
            (QuotientGroup.mk (conjugate hθ σ) : SolvableQuotient K₁ (m + 1)) =
              QuotientGroup.mk τ :=
  exists_ringEquiv_eq_conjugate_of_isFiltered_of_automorphism m
    (fun _ _ _ _ _ p _ _ α' hα' ↦ exists_ringEquiv_eq_conjugate_of_isFiltered_of_charP p α' hα')
    K₀ K₁ h₀ α hα

end LocalFieldReconstruction
