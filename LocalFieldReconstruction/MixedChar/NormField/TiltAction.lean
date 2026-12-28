module

public import Mathlib
public import LocalFieldReconstruction.MixedChar.NormField.Action
public import LocalFieldReconstruction.MixedChar.NormField.Field

/-!
# The Galois action on the tilt field

The Galois group `PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p` of the algebraic closure of `K`
acts on the tilt `PreTilt 𝓞_ℂ_[p] p` of `𝓞_ℂ_[p]`. The tilt field `tiltField p ℂ_[p]` is the
fraction field of that tilt, embedded by `LocalFieldReconstruction.MixedChar.toTilt p`, so the
action extends to the tilt field, by isometric ring automorphisms. For
`D : LocalFieldReconstruction.MixedChar.NormFieldData K p` and `U` normal, the action preserves the
field of norms `D.normField U`, and an element of `U` lying in every `D.H n` fixes it pointwise
([Wintenberger 1983, §3.1][Wintenberger1983]).

## Main definitions

* `LocalFieldReconstruction.MixedChar.tiltGalois`: the action of the Galois group on the tilt
  field, as a monoid homomorphism to its ring automorphisms.

## Main statements

* `LocalFieldReconstruction.MixedChar.tiltGalois_toTilt`: it extends the action on the tilt.
* `LocalFieldReconstruction.MixedChar.norm_tiltGalois`: it is isometric.
* `LocalFieldReconstruction.MixedChar.NormFieldData.tiltGalois_mem_normField_iff`: it preserves the
  field of norms of a normal subgroup.
* `LocalFieldReconstruction.MixedChar.NormFieldData.tiltGalois_eq_self`: an element of `U` lying in
  every `D.H n` fixes the field of norms of `U` pointwise.

## Implementation notes

The automorphism `LocalFieldReconstruction.MixedChar.tiltGaloisEquiv` is
`IsFractionRing.ringEquivOfRingEquiv` applied to the action on the tilt, for the algebra structure
`(toTilt p).toAlgebra`, which is installed locally and not as an instance.

## References

* [Wintenberger1983] J.-P. Wintenberger, *Le corps des normes de certaines extensions infinies de
  corps locaux; applications*, Ann. Sci. École Norm. Sup. (4) **16** (1983), 59–89.
-/

@[expose] public section

open TauCeti TauCeti.Perfectoid PreTilt

namespace LocalFieldReconstruction.MixedChar

section TiltField

variable {p : ℕ} [Fact p.Prime]

/-- Every element of the tilt field `tiltField p ℂ_[p]` is a quotient of elements of the image of
`LocalFieldReconstruction.MixedChar.toTilt p`: the element itself or its inverse has norm at
most `1`. -/
theorem exists_toTilt_div_eq (z : tiltField p ℂ_[p]) :
    ∃ x y : PreTilt 𝓞_ℂ_[p] p, toTilt p x / toTilt p y = z := by
  rcases le_or_gt ‖z‖ 1 with hz | hz
  · obtain ⟨x, hx⟩ := exists_toTilt_eq hz
    exact ⟨x, 1, by rw [map_one, div_one, hx]⟩
  · have hz' : ‖z⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ hz.le
    obtain ⟨y, hy⟩ := exists_toTilt_eq hz'
    exact ⟨1, y, by rw [map_one, hy, one_div, inv_inv]⟩

/-- Two ring homomorphisms out of the tilt field agreeing on the image of `toTilt p` are equal. -/
theorem ringHom_ext_toTilt {R : Type*} [DivisionRing R] {f g : tiltField p ℂ_[p] →+* R}
    (h : ∀ x, f (toTilt p x) = g (toTilt p x)) : f = g := by
  ext z
  obtain ⟨x, y, rfl⟩ := exists_toTilt_div_eq z
  rw [map_div₀, map_div₀, h, h]

/-- The tilt field is the fraction field of the tilt of `𝓞_ℂ_[p]`, embedded by `toTilt p`. -/
theorem isFractionRing_toTilt :
    letI := (toTilt p).toAlgebra
    IsFractionRing (PreTilt 𝓞_ℂ_[p] p) (tiltField p ℂ_[p]) := by
  let := (toTilt p).toAlgebra
  have : FaithfulSMul (PreTilt 𝓞_ℂ_[p] p) (tiltField p ℂ_[p]) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 toTilt_injective
  refine IsFractionRing.of_field _ _ fun z ↦ ?_
  obtain ⟨x, y, rfl⟩ := exists_toTilt_div_eq z
  exact ⟨x, y, rfl⟩

end TiltField

section Galois

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {p : ℕ} [Fact p.Prime] [FinitePadicExtension K p]

/-- The ring automorphism of the tilt field induced by `τ`: the extension to the fraction field
of the action of `τ` on the tilt of `𝓞_ℂ_[p]`. -/
noncomputable def tiltGaloisEquiv (τ : PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p) :
    tiltField p ℂ_[p] ≃+* tiltField p ℂ_[p] :=
  letI := (toTilt p).toAlgebra
  haveI := isFractionRing_toTilt (p := p)
  IsFractionRing.ringEquivOfRingEquiv (K := tiltField p ℂ_[p]) (L := tiltField p ℂ_[p])
    (MulSemiringAction.toRingEquiv _ (PreTilt 𝓞_ℂ_[p] p) τ)

theorem tiltGaloisEquiv_toTilt (τ : PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p)
    (x : PreTilt 𝓞_ℂ_[p] p) : tiltGaloisEquiv τ (toTilt p x) = toTilt p (τ • x) := by
  let := (toTilt p).toAlgebra
  have := isFractionRing_toTilt (p := p)
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := tiltField p ℂ_[p])
    (L := tiltField p ℂ_[p]) (MulSemiringAction.toRingEquiv _ (PreTilt 𝓞_ℂ_[p] p) τ) x

private theorem norm_toTilt_smul (τ : PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p)
    (x : PreTilt 𝓞_ℂ_[p] p) : ‖toTilt p (τ • x)‖ = ‖toTilt p x‖ := by
  rw [norm_toTilt, norm_toTilt, untilt_smul, PadicComplexInt.smul_eq_galoisEquiv,
    PadicComplexInt.galoisEquiv_apply_coe, IsIsometricSMul.norm_smul]

/-- The automorphism of the tilt field induced by `τ` preserves the norm. -/
theorem norm_tiltGaloisEquiv (τ : PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p)
    (z : tiltField p ℂ_[p]) : ‖tiltGaloisEquiv τ z‖ = ‖z‖ := by
  obtain ⟨x, y, rfl⟩ := exists_toTilt_div_eq z
  rw [map_div₀, tiltGaloisEquiv_toTilt, tiltGaloisEquiv_toTilt, norm_div, norm_div,
    norm_toTilt_smul, norm_toTilt_smul]

variable (K p) in
/-- The action of the Galois group `PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p` on the tilt
field `tiltField p ℂ_[p]`, extending its action on the tilt of `𝓞_ℂ_[p]` through
`LocalFieldReconstruction.MixedChar.toTilt p`. -/
noncomputable def tiltGalois :
    (PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p) →* (tiltField p ℂ_[p] ≃+* tiltField p ℂ_[p])
    where
  toFun := tiltGaloisEquiv
  map_one' := RingEquiv.toRingHom_injective <| ringHom_ext_toTilt fun x ↦ by
    simp [tiltGaloisEquiv_toTilt]
  map_mul' σ τ := RingEquiv.toRingHom_injective <| ringHom_ext_toTilt fun x ↦ by
    simp [tiltGaloisEquiv_toTilt, mul_smul]

theorem tiltGalois_apply (τ : PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p)
    (z : tiltField p ℂ_[p]) : tiltGalois K p τ z = tiltGaloisEquiv τ z :=
  rfl

/-- `tiltGalois K p τ (toTilt p x) = toTilt p (τ • x)`. -/
theorem tiltGalois_toTilt (τ : PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p)
    (x : PreTilt 𝓞_ℂ_[p] p) : tiltGalois K p τ (toTilt p x) = toTilt p (τ • x) :=
  tiltGaloisEquiv_toTilt τ x

/-- The Galois action on the tilt field is isometric. -/
theorem norm_tiltGalois (τ : PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p)
    (z : tiltField p ℂ_[p]) : ‖tiltGalois K p τ z‖ = ‖z‖ :=
  norm_tiltGaloisEquiv τ z

end Galois

namespace NormFieldData

open IntermediateField

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {p : ℕ} [Fact p.Prime] [FinitePadicExtension K p]
  (D : NormFieldData K p) {U : Subgroup (Field.absoluteGaloisGroup K)}

/-- For `U` normal, the field of norms of `U` is stable under the Galois action. -/
theorem tiltGalois_mem_normField [U.Normal] (τ : PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p)
    {z : tiltField p ℂ_[p]} (hz : z ∈ D.normField U) : tiltGalois K p τ z ∈ D.normField U := by
  obtain ⟨x, hx, v, hv, rfl⟩ := D.mem_normField_iff.1 hz
  rw [map_div₀, tiltGalois_toTilt, tiltGalois_toTilt]
  exact D.mem_normField_iff.2
    ⟨_, D.smul_mem_normRing τ hx, _, D.smul_mem_normRing τ hv, rfl⟩

/-- For `U` normal, `tiltGalois K p τ z` lies in the field of norms of `U` exactly when `z`
does. -/
theorem tiltGalois_mem_normField_iff [U.Normal]
    (τ : PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p) {z : tiltField p ℂ_[p]} :
    tiltGalois K p τ z ∈ D.normField U ↔ z ∈ D.normField U := by
  refine ⟨fun h ↦ ?_, D.tiltGalois_mem_normField τ⟩
  have h' := D.tiltGalois_mem_normField τ⁻¹ h
  rwa [← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, RingAut.one_apply] at h'

/-- An element of `U` lying in every `D.H n` acts trivially on the norm ring of `U`: it fixes each
field `D.field U n`, hence each projection of an element of the norm ring. -/
theorem smul_eq_self_of_mem_normRing {σ : Field.absoluteGaloisGroup K} (hσU : σ ∈ U)
    (hσH : ∀ n, σ ∈ D.H n) {x : PreTilt 𝓞_ℂ_[p] p} (hx : x ∈ D.normRing U) :
    padicGaloisEquiv K p σ • x = x := by
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 hx
  refine D.eq_of_forall_pr_eq (n₀ := n₀) fun n hn ↦ ?_
  obtain ⟨a, ha, hax⟩ := D.mem_residueImage.1 (hn₀ n hn)
  obtain ⟨y, hy, hya⟩ := mem_integerImage.1 ha
  rw [D.pr_smul, ← hax, quotientGalois_mk]
  congr 1
  refine Subtype.ext ?_
  rw [PadicComplexInt.smul_eq_galoisEquiv, PadicComplexInt.galoisEquiv_apply_coe, ← hya,
    ← padicComplexEmbedding_galoisAut, ContinuousMulEquiv.symm_apply_apply]
  exact congrArg _ ((mem_fixedField_iff _ y).1 hy σ ⟨hσU, hσH n⟩)

/-- An element of `U` lying in every `D.H n` fixes the field of norms of `U` pointwise. -/
theorem tiltGalois_eq_self {σ : Field.absoluteGaloisGroup K} (hσU : σ ∈ U)
    (hσH : ∀ n, σ ∈ D.H n) {z : tiltField p ℂ_[p]} (hz : z ∈ D.normField U) :
    tiltGalois K p (padicGaloisEquiv K p σ) z = z := by
  obtain ⟨x, hx, v, hv, rfl⟩ := D.mem_normField_iff.1 hz
  rw [map_div₀, tiltGalois_toTilt, tiltGalois_toTilt, D.smul_eq_self_of_mem_normRing hσU hσH hx,
    D.smul_eq_self_of_mem_normRing hσU hσH hv]

end NormFieldData

end LocalFieldReconstruction.MixedChar
