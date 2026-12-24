module

public import Mathlib
public import TauCeti.NumberTheory.LocalField.Herbrand.AbsoluteFiltration

@[expose] public section

namespace LocalFieldReconstruction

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

def IsInner {K : Type*} [Field K] {m : ℕ}
    (α : SolvableQuotient K m ≃ₜ* SolvableQuotient K m) : Prop :=
  ∃ g : SolvableQuotient K m, ∀ x, α x = g * x * g⁻¹

def InducesIdentityAt {K : Type*} [Field K] {n : ℕ}
    (α : SolvableQuotient K n ≃ₜ* SolvableQuotient K n) (r : ℕ) : Prop :=
  ∀ σ τ : Field.absoluteGaloisGroup K, α (QuotientGroup.mk σ) = QuotientGroup.mk τ →
    (QuotientGroup.mk σ : SolvableQuotient K r) = QuotientGroup.mk τ

def galoisAut {K : Type*} [Field K] (σ : Field.absoluteGaloisGroup K) :
    AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K :=
  σ

noncomputable def conjugate {K₀ K₁ : Type*} [Field K₀] [Field K₁] {f : K₀ ≃+* K₁}
    {θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁}
    (hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a))
    (σ : Field.absoluteGaloisGroup K₀) : Field.absoluteGaloisGroup K₁ :=
  AlgEquiv.ofCommutes (e := (θ.symm.trans (galoisAut σ).toRingEquiv).trans θ) fun b => by
    have h := hθ (f.symm b)
    rw [RingEquiv.apply_symm_apply] at h
    simp only [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv]
    rw [← h, RingEquiv.symm_apply_apply, AlgEquiv.commutes]

def IsGeometric {K₀ K₁ : Type*} [Field K₀] [Field K₁] {m : ℕ}
    (α : SolvableQuotient K₀ m ≃ₜ* SolvableQuotient K₁ m) : Prop :=
  ∃ f : K₀ ≃+* K₁, ∃ θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
    ∃ hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a),
      ∀ σ : Field.absoluteGaloisGroup K₀,
        α (QuotientGroup.mk σ) = QuotientGroup.mk (conjugate hθ σ)

def EtaSurjective (K₀ K₁ : Type*) [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
    [IsNonarchimedeanLocalField K₁] (m : ℕ) : Prop :=
  ∀ α : SolvableQuotient K₀ m ≃ₜ* SolvableQuotient K₁ m, IsFiltered α → IsGeometric α

def EtaInjective (K₀ K₁ : Type*) [Field K₀] [Field K₁] (m : ℕ) : Prop :=
  ∀ f f' : K₀ ≃+* K₁,
    ∀ (θ θ' : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁)
      (hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a))
      (hθ' : ∀ a : K₀, θ' (algebraMap K₀ _ a) = algebraMap K₁ _ (f' a)),
      (∀ σ : Field.absoluteGaloisGroup K₀,
        (QuotientGroup.mk (conjugate hθ σ) : SolvableQuotient K₁ m) =
          QuotientGroup.mk (conjugate hθ' σ)) →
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

noncomputable def proPKernel (K : Type*) [Field K] (p : ℕ) :
    Subgroup (Field.absoluteGaloisGroup K) :=
  ⨅ (N : OpenNormalSubgroup (Field.absoluteGaloisGroup K))
    (_ : IsPGroup p (Field.absoluteGaloisGroup K ⧸ N.toSubgroup)), N.toSubgroup

instance proPKernel_normal (K : Type*) [Field K] (p : ℕ) : (proPKernel K p).Normal :=
  Subgroup.normal_iInf_normal fun N => Subgroup.normal_iInf_normal fun _ => N.isNormal'

abbrev ProPQuotient (K : Type*) [Field K] (p : ℕ) : Type _ :=
  Field.absoluteGaloisGroup K ⧸ proPKernel K p

noncomputable def proPFiltration (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (p : ℕ)
    (v : TauCeti.LocalFieldsRamification.RamificationIndexDomain) :
    Subgroup (ProPQuotient K p) :=
  (TauCeti.localAbsoluteUpperRamificationGroup K v).map (QuotientGroup.mk' (proPKernel K p))

end LocalFieldReconstruction

namespace LocalFieldReconstruction.Galois

open LocalFieldReconstruction

variable (K₀ K₁ : Type)
    [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
    [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]

theorem exists_ringEquiv_eq_conjugate_of_ringChar_eq_zero (h₀ : ringChar K₀ = 0)
    (α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁)
    (hα : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (TauCeti.localAbsoluteUpperRamificationGroup K₀ v).map
          (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) =
        TauCeti.localAbsoluteUpperRamificationGroup K₁ v) :
    ∃ f : K₀ ≃+* K₁, ∃ θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
      ∃ hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a),
        ∀ σ, α σ = conjugate hθ σ :=
  sorry

theorem eq_of_conjugate_eq
    {f f' : K₀ ≃+* K₁} {θ θ' : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁}
    (hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a))
    (hθ' : ∀ a : K₀, θ' (algebraMap K₀ _ a) = algebraMap K₁ _ (f' a))
    (h : ∀ σ, conjugate hθ σ = conjugate hθ' σ) :
    f = f' :=
  sorry

end LocalFieldReconstruction.Galois

namespace LocalFieldReconstruction.Galois

open LocalFieldReconstruction

variable (K₀ K₁ : Type)
    [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
    [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]

theorem exists_ringEquiv_eq_conjugate_of_ringChar_ne_zero (h₀ : ringChar K₀ ≠ 0)
    (α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁)
    (hα : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (TauCeti.localAbsoluteUpperRamificationGroup K₀ v).map
          (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) =
        TauCeti.localAbsoluteUpperRamificationGroup K₁ v) :
    ∃ f : K₀ ≃+* K₁, ∃ θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
      ∃ hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a),
        ∀ σ, α σ = conjugate hθ σ :=
  sorry

theorem exists_ringEquiv_eq_conjugate
    (α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁)
    (hα : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (TauCeti.localAbsoluteUpperRamificationGroup K₀ v).map
          (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) =
        TauCeti.localAbsoluteUpperRamificationGroup K₁ v) :
    ∃ f : K₀ ≃+* K₁, ∃ θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
      ∃ hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a),
        ∀ σ, α σ = conjugate hθ σ :=
  sorry

end LocalFieldReconstruction.Galois

namespace LocalFieldReconstruction.Galois

open LocalFieldReconstruction

variable (K₀ K₁ : Type)
    [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
    [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]

theorem nonempty_ringEquiv
    (α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁)
    (hα : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (TauCeti.localAbsoluteUpperRamificationGroup K₀ v).map
          (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) =
        TauCeti.localAbsoluteUpperRamificationGroup K₁ v) :
    Nonempty (K₀ ≃+* K₁) :=
  sorry

end LocalFieldReconstruction.Galois

namespace LocalFieldReconstruction.Galois

open LocalFieldReconstruction

theorem exists_continuousMulEquiv_not_nonempty_ringEquiv :
    ∃ (K₀ K₁ : Type) (_ : Field K₀) (_ : ValuativeRel K₀) (_ : TopologicalSpace K₀)
      (_ : IsNonarchimedeanLocalField K₀) (_ : Field K₁) (_ : ValuativeRel K₁)
      (_ : TopologicalSpace K₁) (_ : IsNonarchimedeanLocalField K₁),
      ringChar K₀ = 0 ∧ ringChar K₁ = 0 ∧
        Nonempty (Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁) ∧
        ¬ Nonempty (K₀ ≃+* K₁) :=
  sorry

end LocalFieldReconstruction.Galois

namespace LocalFieldReconstruction.GaloisProP

open LocalFieldReconstruction

variable (K₀ K₁ : Type)
    [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
    [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]

theorem exists_ringEquiv_eq_conjugate_of_ringChar_eq_zero (p : ℕ) (hK : ringChar K₀ = 0)
    (h₀ : ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K₀))) = p)
    (g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p)
    (hg : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (proPFiltration K₀ p v).map (g : ProPQuotient K₀ p →* ProPQuotient K₁ p) =
        proPFiltration K₁ p v) :
    ∃ f : K₀ ≃+* K₁, ∃ θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
      ∃ hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a),
        ∀ σ, g (QuotientGroup.mk σ) = QuotientGroup.mk (conjugate hθ σ) :=
  sorry

theorem exists_ringEquiv_eq_conjugate_of_ringChar_ne_zero (p : ℕ) (hK : ringChar K₀ ≠ 0)
    (h₀ : ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K₀))) = p)
    (g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p)
    (hg : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (proPFiltration K₀ p v).map (g : ProPQuotient K₀ p →* ProPQuotient K₁ p) =
        proPFiltration K₁ p v) :
    ∃ f : K₀ ≃+* K₁, ∃ θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
      ∃ hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a),
        ∀ σ, g (QuotientGroup.mk σ) = QuotientGroup.mk (conjugate hθ σ) :=
  sorry

theorem exists_ringEquiv_eq_conjugate (p : ℕ)
    (h₀ : ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K₀))) = p)
    (g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p)
    (hg : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (proPFiltration K₀ p v).map (g : ProPQuotient K₀ p →* ProPQuotient K₁ p) =
        proPFiltration K₁ p v) :
    ∃ f : K₀ ≃+* K₁, ∃ θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
      ∃ hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a),
        ∀ σ, g (QuotientGroup.mk σ) = QuotientGroup.mk (conjugate hθ σ) :=
  sorry

theorem nonempty_ringEquiv (p : ℕ)
    (h₀ : ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K₀))) = p)
    (g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p)
    (hg : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (proPFiltration K₀ p v).map (g : ProPQuotient K₀ p →* ProPQuotient K₁ p) =
        proPFiltration K₁ p v) :
    Nonempty (K₀ ≃+* K₁) :=
  sorry

end LocalFieldReconstruction.GaloisProP

namespace LocalFieldReconstruction.WeakMStepSolvable

open LocalFieldReconstruction

variable (K₀ K₁ : Type)
    [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
    [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]

theorem nonempty_ringEquiv_of_ringChar_ne_zero (h₀ : ringChar K₀ ≠ 0)
    (α : SolvableQuotient K₀ 1 ≃ₜ* SolvableQuotient K₁ 1) :
    Nonempty (K₀ ≃+* K₁) :=
  sorry

theorem exists_isFiltered_not_nonempty_ringEquiv :
    ∃ (K₀ K₁ : Type) (_ : Field K₀) (_ : ValuativeRel K₀) (_ : TopologicalSpace K₀)
      (_ : IsNonarchimedeanLocalField K₀) (_ : Field K₁) (_ : ValuativeRel K₁)
      (_ : TopologicalSpace K₁) (_ : IsNonarchimedeanLocalField K₁),
      ringChar K₀ = 0 ∧ ringChar K₁ = 0 ∧
        (∃ α : SolvableQuotient K₀ 1 ≃ₜ* SolvableQuotient K₁ 1, IsFiltered α) ∧
        ¬ Nonempty (K₀ ≃+* K₁) :=
  sorry

theorem nonempty_ringEquiv_of_isFiltered_of_ringChar_eq_zero (h₀ : ringChar K₀ = 0)
    (α : SolvableQuotient K₀ 2 ≃ₜ* SolvableQuotient K₁ 2) (hα : IsFiltered α) :
    Nonempty (K₀ ≃+* K₁) :=
  sorry

theorem nonempty_ringEquiv_of_isFiltered
    (α : SolvableQuotient K₀ 2 ≃ₜ* SolvableQuotient K₁ 2) (hα : IsFiltered α) :
    Nonempty (K₀ ≃+* K₁) :=
  sorry

end LocalFieldReconstruction.WeakMStepSolvable

namespace LocalFieldReconstruction.StrongMStepSolvable

open LocalFieldReconstruction

variable (K₀ K₁ : Type)
    [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
    [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]

theorem exists_realizes_of_isFiltered_of_ringChar_eq_zero (m : ℕ) (h₀ : ringChar K₀ = 0)
    (α : SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3))
    (hα : IsFiltered α) :
    ∃ θ : solvableField K₀ (m + 1) ≃+* solvableField K₁ (m + 1), Realizes α θ :=
  sorry

theorem eq_of_realizes_of_realizes_of_ringChar_eq_zero (m : ℕ) (hm : 1 ≤ m) (h₀ : ringChar K₀ = 0)
    (α : SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3))
    (hα : IsFiltered α) {θ θ' : solvableField K₀ (m + 1) ≃+* solvableField K₁ (m + 1)}
    (hθ : Realizes α θ) (hθ' : Realizes α θ') :
    θ = θ' :=
  sorry

theorem apply_algebraMap_eq_of_realizes_of_realizes_of_ringChar_eq_zero (h₀ : ringChar K₀ = 0)
    (α : SolvableQuotient K₀ 3 ≃ₜ* SolvableQuotient K₁ 3) (hα : IsFiltered α)
    {θ θ' : solvableField K₀ 1 ≃+* solvableField K₁ 1} (hθ : Realizes α θ) (hθ' : Realizes α θ')
    (a : K₀) :
    θ (algebraMap K₀ _ a) = θ' (algebraMap K₀ _ a) :=
  sorry

end LocalFieldReconstruction.StrongMStepSolvable

namespace LocalFieldReconstruction.StrongMStepSolvable

open LocalFieldReconstruction

variable (K₀ K₁ : Type)
    [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
    [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]

theorem exists_realizes_of_isFiltered_of_ringChar_ne_zero (m : ℕ) (h₀ : ringChar K₀ ≠ 0)
    (α : SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3))
    (hα : IsFiltered α) :
    ∃ θ : solvableField K₀ (m + 1) ≃+* solvableField K₁ (m + 1), Realizes α θ :=
  sorry

theorem eq_of_realizes_of_realizes_of_ringChar_ne_zero (m : ℕ) (hm : 1 ≤ m) (h₀ : ringChar K₀ ≠ 0)
    (α : SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3))
    (hα : IsFiltered α) {θ θ' : solvableField K₀ (m + 1) ≃+* solvableField K₁ (m + 1)}
    (hθ : Realizes α θ) (hθ' : Realizes α θ') :
    θ = θ' :=
  sorry

theorem apply_algebraMap_eq_of_realizes_of_realizes_of_ringChar_ne_zero (h₀ : ringChar K₀ ≠ 0)
    (α : SolvableQuotient K₀ 3 ≃ₜ* SolvableQuotient K₁ 3) (hα : IsFiltered α)
    {θ θ' : solvableField K₀ 1 ≃+* solvableField K₁ 1} (hθ : Realizes α θ) (hθ' : Realizes α θ')
    (a : K₀) :
    θ (algebraMap K₀ _ a) = θ' (algebraMap K₀ _ a) :=
  sorry

theorem exists_realizes_of_isFiltered (m : ℕ)
    (α : SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3)) (hα : IsFiltered α) :
    ∃ θ : solvableField K₀ (m + 1) ≃+* solvableField K₁ (m + 1), Realizes α θ :=
  sorry

theorem eq_of_realizes_of_realizes (m : ℕ) (hm : 1 ≤ m)
    (α : SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3)) (hα : IsFiltered α)
    {θ θ' : solvableField K₀ (m + 1) ≃+* solvableField K₁ (m + 1)} (hθ : Realizes α θ)
    (hθ' : Realizes α θ') :
    θ = θ' :=
  sorry

theorem apply_algebraMap_eq_of_realizes_of_realizes
    (α : SolvableQuotient K₀ 3 ≃ₜ* SolvableQuotient K₁ 3) (hα : IsFiltered α)
    {θ θ' : solvableField K₀ 1 ≃+* solvableField K₁ 1} (hθ : Realizes α θ) (hθ' : Realizes α θ')
    (a : K₀) :
    θ (algebraMap K₀ _ a) = θ' (algebraMap K₀ _ a) :=
  sorry

end LocalFieldReconstruction.StrongMStepSolvable

namespace LocalFieldReconstruction.EtaSurjectivity

open LocalFieldReconstruction

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem not_etaSurjective_two : ¬ EtaSurjective K K 2 :=
  sorry

theorem not_etaSurjective_three
    (h₂ : ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K))) ≠ 2) :
    ¬ EtaSurjective K K 3 :=
  sorry

theorem etaSurjective_of_four_le_of_ringChar_eq_zero (m : ℕ) (hm : 4 ≤ m) (h₀ : ringChar K = 0)
    (h₂ : ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K))) ≠ 2) :
    EtaSurjective K K m :=
  sorry

theorem etaSurjective_of_four_le_of_ringChar_ne_zero (m : ℕ) (hm : 4 ≤ m) (h₀ : ringChar K ≠ 0)
    (h₂ : ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K))) ≠ 2) :
    EtaSurjective K K m :=
  sorry

theorem etaSurjective_of_four_le (m : ℕ) (hm : 4 ≤ m)
    (h₂ : ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K))) ≠ 2) :
    EtaSurjective K K m :=
  sorry

end LocalFieldReconstruction.EtaSurjectivity

namespace LocalFieldReconstruction.FilteredWitnessEqualChar

open LocalFieldReconstruction

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem exists_isFiltered_not_isInner_inducesIdentityAt_one (h₀ : ringChar K ≠ 0)
    (h₂ : ringChar K ≠ 2) :
    ∃ α : SolvableQuotient K 3 ≃ₜ* SolvableQuotient K 3,
      IsFiltered α ∧ ¬ IsInner α ∧ InducesIdentityAt α 1 :=
  sorry

theorem exists_isFiltered_not_isInner_inducesIdentityAt_two (h₀ : ringChar K ≠ 0)
    (h₂ : ringChar K ≠ 2) :
    ∃ α : SolvableQuotient K 3 ≃ₜ* SolvableQuotient K 3,
      IsFiltered α ∧ ¬ IsInner α ∧ InducesIdentityAt α 2 :=
  sorry

end LocalFieldReconstruction.FilteredWitnessEqualChar

namespace LocalFieldReconstruction.FilteredWitnessMixedChar

open LocalFieldReconstruction

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem exists_isFiltered_not_isInner_inducesIdentityAt_one (h₀ : ringChar K = 0)
    (h₂ : ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K))) ≠ 2) :
    ∃ α : SolvableQuotient K 3 ≃ₜ* SolvableQuotient K 3,
      IsFiltered α ∧ ¬ IsInner α ∧ InducesIdentityAt α 1 :=
  sorry

theorem exists_isFiltered_not_isInner_inducesIdentityAt_two (h₀ : ringChar K = 0)
    (h₂ : ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K))) ≠ 2) :
    ∃ α : SolvableQuotient K 3 ≃ₜ* SolvableQuotient K 3,
      IsFiltered α ∧ ¬ IsInner α ∧ InducesIdentityAt α 2 :=
  sorry

end LocalFieldReconstruction.FilteredWitnessMixedChar
