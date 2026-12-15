import Mathlib
import TauCeti.NumberTheory.LocalField.Herbrand.AbsoluteFiltration

namespace ELFReconstruction

noncomputable abbrev closedDerived (K : Type*) [Field K] (m : ℕ) :
    Subgroup (Field.absoluteGaloisGroup K) :=
  (Subgroup.derivedSeries (Field.absoluteGaloisGroup K) m).topologicalClosure

instance closedDerived_normal (K : Type*) [Field K] (m : ℕ) : (closedDerived K m).Normal :=
  haveI := Subgroup.derivedSeries_normal (Field.absoluteGaloisGroup K) m
  Subgroup.is_normal_topologicalClosure _

abbrev SolvableQuotient (K : Type*) [Field K] (m : ℕ) : Type _ :=
  Field.absoluteGaloisGroup K ⧸ closedDerived K m

noncomputable def filtration (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (m : ℕ)
    (v : TauCeti.LocalFieldsRamification.RamificationIndexDomain) :
    Subgroup (SolvableQuotient K m) :=
  (TauCeti.localAbsoluteUpperRamificationGroup K v).map (QuotientGroup.mk' (closedDerived K m))

def IsFiltered {K₀ K₁ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
    [IsNonarchimedeanLocalField K₁] {m : ℕ}
    (α : SolvableQuotient K₀ m ≃ₜ* SolvableQuotient K₁ m) : Prop :=
  ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 ≤ (v : ℝ) →
    (filtration K₀ m v).map (α : SolvableQuotient K₀ m →* SolvableQuotient K₁ m) =
      filtration K₁ m v

def galoisAut {K : Type*} [Field K] (σ : Field.absoluteGaloisGroup K) :
    AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K :=
  σ

noncomputable def conjugate {K₀ K₁ : Type*} [Field K₀] [Field K₁] (f : K₀ ≃+* K₁)
    (θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁)
    (hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a))
    (σ : Field.absoluteGaloisGroup K₀) : Field.absoluteGaloisGroup K₁ :=
  AlgEquiv.ofRingEquiv (f := (θ.symm.trans (galoisAut σ).toRingEquiv).trans θ) fun b => by
    have h := hθ (f.symm b)
    rw [RingEquiv.apply_symm_apply] at h
    simp only [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv]
    rw [← h, RingEquiv.symm_apply_apply, AlgEquiv.commutes]

def IsGeometric {K₀ K₁ : Type*} [Field K₀] [TopologicalSpace K₀] [Field K₁]
    [TopologicalSpace K₁] {m : ℕ} (α : SolvableQuotient K₀ m ≃ₜ* SolvableQuotient K₁ m) :
    Prop :=
  ∃ f : K₀ ≃+* K₁, Continuous f ∧ ∃ θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
    ∃ hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a),
      ∀ σ : Field.absoluteGaloisGroup K₀,
        α (QuotientGroup.mk σ) = QuotientGroup.mk (conjugate f θ hθ σ)

def EtaSurjective (K₀ K₁ : Type*) [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
    [IsNonarchimedeanLocalField K₁] (m : ℕ) : Prop :=
  ∀ α : SolvableQuotient K₀ m ≃ₜ* SolvableQuotient K₁ m, IsFiltered α → IsGeometric α

def EtaInjective (K₀ K₁ : Type*) [Field K₀] [TopologicalSpace K₀] [Field K₁]
    [TopologicalSpace K₁] (m : ℕ) : Prop :=
  ∀ f f' : K₀ ≃+* K₁, Continuous f → Continuous f' →
    ∀ (θ θ' : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁)
      (hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a))
      (hθ' : ∀ a : K₀, θ' (algebraMap K₀ _ a) = algebraMap K₁ _ (f' a)),
      (∀ σ : Field.absoluteGaloisGroup K₀,
        (QuotientGroup.mk (conjugate f θ hθ σ) : SolvableQuotient K₁ m) =
          QuotientGroup.mk (conjugate f' θ' hθ' σ)) →
        f = f'

noncomputable abbrev solvableField (K : Type*) [Field K] (m : ℕ) :
    IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.fixedField (closedDerived K m) ⊓ separableClosure K (AlgebraicClosure K)

def Realizes {K₀ K₁ : Type*} [Field K₀] [Field K₁] {n r : ℕ}
    (α : SolvableQuotient K₀ n ≃ₜ* SolvableQuotient K₁ n)
    (θ : solvableField K₀ r ≃+* solvableField K₁ r) : Prop :=
  (∃ f : K₀ ≃+* K₁, ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a)) ∧
    ∀ (σ : Field.absoluteGaloisGroup K₀) (τ : Field.absoluteGaloisGroup K₁),
      α (QuotientGroup.mk σ) = QuotientGroup.mk τ →
        ∀ x y : solvableField K₀ r,
          galoisAut σ x = y → galoisAut τ (θ x) = θ y

end ELFReconstruction

namespace ELFReconstruction.MetabelianLossOfTwoLevels

open ELFReconstruction

theorem not_forall_etaSurjective_and_etaInjective_two :
    ¬ ∀ (K₀ K₁ : Type) [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
      [IsNonarchimedeanLocalField K₀] [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
      [IsNonarchimedeanLocalField K₁], ringChar K₀ ≠ 0 → ringChar K₁ ≠ 0 →
        EtaSurjective K₀ K₁ 2 ∧ EtaInjective K₀ K₁ 2 :=
  sorry

theorem exists_realizes_of_isFiltered (m : ℕ) (K₀ K₁ : Type) [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] [Field K₁] [ValuativeRel K₁]
    [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁] (h₀ : ringChar K₀ ≠ 0)
    (h₁ : ringChar K₁ ≠ 0)
    (α : SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3)) (hα : IsFiltered α) :
    ∃ θ : solvableField K₀ (m + 1) ≃+* solvableField K₁ (m + 1), Realizes α θ :=
  sorry

theorem eq_of_realizes_of_realizes (m : ℕ) (hm : 1 ≤ m) (K₀ K₁ : Type) [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] [Field K₁] [ValuativeRel K₁]
    [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁] (h₀ : ringChar K₀ ≠ 0)
    (h₁ : ringChar K₁ ≠ 0)
    (α : SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3)) (hα : IsFiltered α)
    {θ θ' : solvableField K₀ (m + 1) ≃+* solvableField K₁ (m + 1)} (hθ : Realizes α θ)
    (hθ' : Realizes α θ') :
    θ = θ' :=
  sorry

theorem apply_algebraMap_eq_of_realizes_of_realizes (K₀ K₁ : Type) [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] [Field K₁] [ValuativeRel K₁]
    [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁] (h₀ : ringChar K₀ ≠ 0)
    (h₁ : ringChar K₁ ≠ 0)
    (α : SolvableQuotient K₀ 3 ≃ₜ* SolvableQuotient K₁ 3) (hα : IsFiltered α)
    {θ θ' : solvableField K₀ 1 ≃+* solvableField K₁ 1} (hθ : Realizes α θ)
    (hθ' : Realizes α θ') (a : K₀) :
    θ (algebraMap K₀ _ a) = θ' (algebraMap K₀ _ a) :=
  sorry

end ELFReconstruction.MetabelianLossOfTwoLevels
