module

public import Mathlib
public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.RingTheory.Perfect.Action
public import TauCeti.RingTheory.Perfectoid.PreTilt.Action
public import LocalFieldReconstruction.MixedChar.NormField.Ring

/-!
# Galois stability of the norm ring

The Galois group `PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p`, identified with the absolute
Galois group of `K` by `LocalFieldReconstruction.padicGaloisEquiv K p`, acts on `𝓞_ℂ_[p]` by
isometries and hence on the tilt `PreTilt 𝓞_ℂ_[p] p` (Tau Ceti's
`TauCeti.PadicComplexInt.instMulSemiringAction` and `PreTilt.instMulSemiringAction`). An
element `τ` preserves the ideal `D.ideal` of elements of norm at most `D.ρ`, so it acts on
`𝓞_ℂ_[p] ⧸ D.ideal` (`LocalFieldReconstruction.MixedChar.NormFieldData.quotientGalois`), and the
projections `D.pr n` commute with these actions. Since `U` and the subgroups `D.H n` are normal,
`τ` maps each field `D.field U n` to itself, hence each subring of reduced integers, and the norm
ring `D.normRing U` is stable.

## Main statements

* `LocalFieldReconstruction.MixedChar.NormFieldData.pr_smul`:
  `D.pr n (τ • x) = D.quotientGalois τ (D.pr n x)`.
* `LocalFieldReconstruction.MixedChar.NormFieldData.smul_mem_normRing_iff`,
  `LocalFieldReconstruction.MixedChar.NormFieldData.smul_normRing`: for `U` normal, the norm ring
  is stable under the Galois group.
-/

@[expose] public section

open ValuativeRel TauCeti IntermediateField Pointwise

namespace LocalFieldReconstruction.MixedChar

/-- The fixed field of a normal subgroup of the absolute Galois group is stable under it. -/
theorem galoisAut_mem_fixedField {K : Type*} [Field K]
    {N : Subgroup (Field.absoluteGaloisGroup K)} [hN : N.Normal] (σ : Field.absoluteGaloisGroup K)
    {y : AlgebraicClosure K} (hy : y ∈ fixedField N) : galoisAut σ y ∈ fixedField N := by
  have hy' := (mem_fixedField_iff N y).1 hy
  refine (mem_fixedField_iff N _).2 fun f hf ↦ ?_
  have h := congrArg (galoisAut σ) (hy' ((galoisAut σ)⁻¹ * f * galoisAut σ) (hN.conj_mem' f hf σ))
  change (galoisAut σ) ((galoisAut σ).symm (f (galoisAut σ y))) = _ at h
  rwa [AlgEquiv.apply_symm_apply] at h

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {p : ℕ} [Fact p.Prime] [FinitePadicExtension K p]

/-- `LocalFieldReconstruction.padicComplexEmbedding K p` intertwines the absolute Galois group of
`K` with its image under `LocalFieldReconstruction.padicGaloisEquiv K p`. -/
theorem padicComplexEmbedding_galoisAut (τ : PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p)
    (y : AlgebraicClosure K) :
    padicComplexEmbedding K p (galoisAut ((padicGaloisEquiv K p).symm τ) y) =
      τ • padicComplexEmbedding K p y := by
  rw [padicComplexEmbedding_apply, padicComplexEmbedding_apply, padicGaloisEquiv_symm_apply,
    AlgEquiv.apply_symm_apply, UniformSpace.Completion.algEquiv_smul_coe]

private theorem coe_smul_padicComplexInt' (τ : PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p)
    (a : 𝓞_ℂ_[p]) : ((τ • a : 𝓞_ℂ_[p]) : ℂ_[p]) = τ • (a : ℂ_[p]) := by
  rw [PadicComplexInt.smul_eq_galoisEquiv, PadicComplexInt.galoisEquiv_apply_coe]

namespace NormFieldData

variable (D : NormFieldData K p)

/-- The Galois group preserves `D.ideal`, as it acts by isometries. -/
theorem smul_mem_ideal (τ : PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p) {a : 𝓞_ℂ_[p]}
    (ha : a ∈ D.ideal) : τ • a ∈ D.ideal := by
  rw [mem_ideal, coe_smul_padicComplexInt', IsIsometricSMul.norm_smul]
  exact ha

/-- The action of `τ` on `𝓞_ℂ_[p] ⧸ D.ideal`. -/
noncomputable def quotientGalois (τ : PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p) :
    𝓞_ℂ_[p] ⧸ D.ideal →+* 𝓞_ℂ_[p] ⧸ D.ideal :=
  Ideal.quotientMap D.ideal (MulSemiringAction.toRingHom _ 𝓞_ℂ_[p] τ) fun _ ha ↦
    D.smul_mem_ideal τ ha

theorem quotientGalois_mk (τ : PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p) (a : 𝓞_ℂ_[p]) :
    D.quotientGalois τ (Ideal.Quotient.mk D.ideal a) = Ideal.Quotient.mk D.ideal (τ • a) :=
  Ideal.quotientMap_mk

/-- The projections commute with the Galois action. -/
theorem pr_smul (τ : PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p) (n : ℕ)
    (x : PreTilt 𝓞_ℂ_[p] p) : D.pr n (τ • x) = D.quotientGalois τ (D.pr n x) := by
  rw [pr_apply, pr_apply, MulSemiringAction.iterate_frobeniusEquiv_symm_smul, PreTilt.untilt_smul,
    quotientGalois_mk]

/-- `τ` preserves the reduced integers of an intermediate field stable under the corresponding
element of the absolute Galois group. -/
theorem quotientGalois_mem_residueImage (τ : PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p)
    {M : IntermediateField K (AlgebraicClosure K)}
    (hM : ∀ y ∈ M, galoisAut ((padicGaloisEquiv K p).symm τ) y ∈ M)
    {w : 𝓞_ℂ_[p] ⧸ D.ideal} (hw : w ∈ D.residueImage M) :
    D.quotientGalois τ w ∈ D.residueImage M := by
  obtain ⟨a, ha, rfl⟩ := D.mem_residueImage.1 hw
  obtain ⟨y, hy, hya⟩ := mem_integerImage.1 ha
  refine D.mem_residueImage.2
    ⟨τ • a, mem_integerImage.2 ⟨_, hM y hy, ?_⟩, (D.quotientGalois_mk τ a).symm⟩
  rw [padicComplexEmbedding_galoisAut, hya, coe_smul_padicComplexInt']

/-- For `U` normal, the norm ring of `U` is stable under the Galois group: each field `D.field U n`
is, as `U ⊓ D.H n` is normal. -/
theorem smul_mem_normRing {U : Subgroup (Field.absoluteGaloisGroup K)} [U.Normal]
    (τ : PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p) {x : PreTilt 𝓞_ℂ_[p] p}
    (hx : x ∈ D.normRing U) : τ • x ∈ D.normRing U :=
  hx.mono fun n hn ↦ by
    rw [D.pr_smul]
    have hN : (U ⊓ D.H n).Normal := D.isUpperTower.normal_inf n
    exact D.quotientGalois_mem_residueImage τ
      (fun y hy ↦ galoisAut_mem_fixedField (hN := hN) _ hy) hn

/-- For `U` normal, `τ • x` lies in the norm ring of `U` exactly when `x` does. -/
theorem smul_mem_normRing_iff {U : Subgroup (Field.absoluteGaloisGroup K)} [U.Normal]
    (τ : PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p) {x : PreTilt 𝓞_ℂ_[p] p} :
    τ • x ∈ D.normRing U ↔ x ∈ D.normRing U :=
  ⟨fun h ↦ by simpa using D.smul_mem_normRing τ⁻¹ h, D.smul_mem_normRing τ⟩

/-- For `U` normal, the norm ring of `U` is stable under the Galois group. -/
theorem smul_normRing {U : Subgroup (Field.absoluteGaloisGroup K)} [U.Normal]
    (τ : PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p) : τ • D.normRing U = D.normRing U := by
  ext x
  rw [Subring.mem_pointwise_smul_iff_inv_smul_mem, smul_mem_normRing_iff]

/-- For `U` normal, the norm ring of `U` is stable under the absolute Galois group of `K`, acting
through `LocalFieldReconstruction.padicGaloisEquiv K p`. -/
theorem padicGaloisEquiv_smul_mem_normRing_iff {U : Subgroup (Field.absoluteGaloisGroup K)}
    [U.Normal] (σ : Field.absoluteGaloisGroup K) {x : PreTilt 𝓞_ℂ_[p] p} :
    padicGaloisEquiv K p σ • x ∈ D.normRing U ↔ x ∈ D.normRing U :=
  D.smul_mem_normRing_iff _

end NormFieldData

end LocalFieldReconstruction.MixedChar
