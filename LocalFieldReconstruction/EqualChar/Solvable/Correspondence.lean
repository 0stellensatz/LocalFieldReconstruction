module

public import Mathlib
public import TauCeti.FieldTheory.Normal.Embeddings
public import LocalFieldReconstruction.AbsoluteGaloisGroup.Subextension

/-!
# The field corresponding to a subextension under an automorphism of a solvable quotient

Let `α : SolvableQuotient E n ≃ₜ* SolvableQuotient E n` be an automorphism of the maximal `n`-step
solvable quotient of the absolute Galois group of a field `E`, and `N` an intermediate field of
`AlgebraicClosure E` over `E`. The subgroup `solvableCorrespondingSubgroup α N` of
`Field.absoluteGaloisGroup E` is the preimage of the image under `α` of the image of
`N.fixingSubgroup` in `SolvableQuotient E n`, and the field `solvableCorrespondingField α N`
corresponding to `N` under `α` is its fixed field inside the separable closure. By the Galois
correspondence for closed subgroups (`TauCeti.fixingSubgroup_fixedField`), the fixing subgroup of
`solvableCorrespondingField α N` is `solvableCorrespondingSubgroup α N`, so its image in
`SolvableQuotient E n` is the image under `α` of that of `N.fixingSubgroup`.

For `N` inside the fixed field of `closedDerived E n`, that is with
`closedDerived E n ≤ N.fixingSubgroup`, the correspondence is inverted by `α.symm` on separable `N`;
it carries finite Galois extensions to finite Galois extensions of the same degree, and keeps `N`
inside the fixed field of `closedDerived E k` for every `k ≤ n`, the image of `closedDerived E k` in
`SolvableQuotient E n` being the closure of its `k`th derived subgroup, which every automorphism
preserves.

## Main definitions

* `LocalFieldReconstruction.solvableCorrespondingSubgroup α N`: the closed subgroup of
  `Field.absoluteGaloisGroup E` corresponding to `N` under `α`.
* `LocalFieldReconstruction.solvableCorrespondingField α N`: the intermediate field of
  `AlgebraicClosure E` over `E` corresponding to `N` under `α`.

## Main statements

* `LocalFieldReconstruction.fixingSubgroup_solvableCorrespondingField`: the fixing subgroup of
  `solvableCorrespondingField α N` is `solvableCorrespondingSubgroup α N`.
* `LocalFieldReconstruction.map_map_fixingSubgroup_eq`: `α` maps the image of `N.fixingSubgroup`
  in `SolvableQuotient E n` onto that of the fixing subgroup of `solvableCorrespondingField α N`.
* `LocalFieldReconstruction.solvableCorrespondingField_symm_solvableCorrespondingField`: `α.symm`
  carries `solvableCorrespondingField α N` back to `N`.
* `LocalFieldReconstruction.finiteDimensional_solvableCorrespondingField`,
  `LocalFieldReconstruction.isGalois_solvableCorrespondingField`,
  `LocalFieldReconstruction.finrank_solvableCorrespondingField`: the correspondence preserves
  finite Galois extensions and their degrees.
* `LocalFieldReconstruction.closedDerived_le_fixingSubgroup_solvableCorrespondingField`: for
  `k ≤ n`, it preserves the subextensions of the fixed field of `closedDerived E k`.

## Implementation notes

* `solvableCorrespondingField α N` is taken inside the separable closure, as
  `LocalFieldReconstruction.correspondingField` is: a fixed field contains every purely inseparable
  element (`TauCeti.mem_perfectClosure_iff_fixed`), so without the intersection the field
  corresponding to a finite extension would be infinite over `E` when `E` is imperfect.
* `N.fixingSubgroup` is a subgroup of `AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E`, which
  `Field.absoluteGaloisGroup E` is by definition; it is cast to a subgroup of the latter before its
  image in `SolvableQuotient E n` is taken.
-/

@[expose] public section

open IntermediateField

namespace LocalFieldReconstruction

/-! ## The closed derived subgroups in a solvable quotient -/

section Derived

variable (E : Type*) [Field E]

/-- For `k ≤ n`, the image of `closedDerived E k` in `SolvableQuotient E n` is the closure of the
`k`th derived subgroup of `SolvableQuotient E n`: the image of the `k`th derived subgroup is the
`k`th derived subgroup, and the image of `closedDerived E k` is closed, its preimage being
`closedDerived E k` itself. -/
theorem map_mk_closedDerived {k n : ℕ} (hkn : k ≤ n) :
    (closedDerived E k).map (QuotientGroup.mk' (closedDerived E n)) =
      (Subgroup.derivedSeries (SolvableQuotient E n) k).topologicalClosure := by
  have hD : (Subgroup.derivedSeries (Field.absoluteGaloisGroup E) k).map
      (QuotientGroup.mk' (closedDerived E n)) = Subgroup.derivedSeries (SolvableQuotient E n) k :=
    Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective _) k
  refine le_antisymm ?_ ?_
  · rw [Subgroup.map_le_iff_le_comap]
    refine Subgroup.topologicalClosure_minimal _ ?_ ?_
    · rw [← Subgroup.map_le_iff_le_comap, hD]
      exact Subgroup.le_topologicalClosure _
    · exact (Subgroup.isClosed_topologicalClosure _).preimage QuotientGroup.continuous_mk
  · refine Subgroup.topologicalClosure_minimal _ ?_ ?_
    · rw [← hD]
      exact Subgroup.map_mono (Subgroup.le_topologicalClosure _)
    · rw [← (QuotientGroup.isQuotientMap_mk (closedDerived E n)).isClosed_preimage]
      have h : (QuotientGroup.mk : Field.absoluteGaloisGroup E → SolvableQuotient E n) ⁻¹'
          ((closedDerived E k).map (QuotientGroup.mk' (closedDerived E n)) :
            Set (SolvableQuotient E n)) = (closedDerived E k : Set _) := by
        have := Subgroup.comap_map_eq (QuotientGroup.mk' (closedDerived E n)) (closedDerived E k)
        rw [QuotientGroup.ker_mk', sup_eq_left.mpr (closedDerived_anti E hkn)] at this
        exact congrArg (fun H : Subgroup _ ↦ (H : Set (Field.absoluteGaloisGroup E))) this
      rw [h]
      exact Subgroup.isClosed_topologicalClosure _

/-- A continuous automorphism of `SolvableQuotient E n` maps the closure of its `k`th derived
subgroup into itself. -/
theorem apply_mem_topologicalClosure_derivedSeries {n k : ℕ}
    (α : SolvableQuotient E n ≃ₜ* SolvableQuotient E n) {x : SolvableQuotient E n}
    (hx : x ∈ (Subgroup.derivedSeries (SolvableQuotient E n) k).topologicalClosure) :
    α x ∈ (Subgroup.derivedSeries (SolvableQuotient E n) k).topologicalClosure := by
  have hmap : ∀ y ∈ (Subgroup.derivedSeries (SolvableQuotient E n) k : Set _),
      α y ∈ (Subgroup.derivedSeries (SolvableQuotient E n) k : Set _) := fun y hy ↦
    Subgroup.map_derivedSeries_le_derivedSeries (α : SolvableQuotient E n →* SolvableQuotient E n)
      k ⟨y, hy, rfl⟩
  exact map_mem_closure α.continuous hx hmap

end Derived

/-! ## Fixed fields inside the separable closure -/

section FixedField

variable {E : Type*} [Field E]

/-- For a normal subgroup `H` of `Field.absoluteGaloisGroup E`, the elements of the separable
closure fixed by `H` form a Galois extension of `E`: it is separable, lying in the separable
closure, and normal, since a conjugate of an element of `H` lies in `H`. -/
theorem isGalois_fixedField_inf_separableClosure (H : Subgroup (Field.absoluteGaloisGroup E))
    [hH : H.Normal] : IsGalois E ↥(fixedField H ⊓ separableClosure E (AlgebraicClosure E) :
      IntermediateField E (AlgebraicClosure E)) := by
  have : Algebra.IsSeparable E (fixedField H ⊓ separableClosure E (AlgebraicClosure E) :
      IntermediateField E (AlgebraicClosure E)) :=
    (le_separableClosure_iff E (AlgebraicClosure E) _).mp inf_le_right
  have : Normal E (fixedField H ⊓ separableClosure E (AlgebraicClosure E) :
      IntermediateField E (AlgebraicClosure E)) := by
    refine normal_iff_forall_map_le'.mpr fun σ y hy ↦ ?_
    obtain ⟨x, hx, rfl⟩ := (IntermediateField.mem_map _).mp hy
    obtain ⟨hx₁, hx₂⟩ := mem_inf.mp hx
    refine mem_inf.mpr ⟨(mem_fixedField_iff _ _).mpr fun τ hτ ↦ ?_,
      (map_mem_separableClosure_iff (σ : AlgebraicClosure E →ₐ[E] AlgebraicClosure E)).mpr hx₂⟩
    have h : σ.symm (τ (σ x)) = x := (mem_fixedField_iff _ _).mp hx₁ _ (hH.conj_mem' τ hτ σ)
    exact (σ.symm_apply_eq).mp h
  exact ⟨⟩

end FixedField

/-! ## The corresponding field -/

section Correspondence

variable {E : Type*} [Field E] {n : ℕ} (α : SolvableQuotient E n ≃ₜ* SolvableQuotient E n)

/-- The subgroup of `Field.absoluteGaloisGroup E` corresponding to `N` under `α`: the preimage of
the image under `α` of the image of `N.fixingSubgroup` in `SolvableQuotient E n`. -/
noncomputable def solvableCorrespondingSubgroup (N : IntermediateField E (AlgebraicClosure E)) :
    Subgroup (Field.absoluteGaloisGroup E) :=
  (((N.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup E)).map
    (QuotientGroup.mk' (closedDerived E n))).map
      (α : SolvableQuotient E n →* SolvableQuotient E n)).comap
    (QuotientGroup.mk' (closedDerived E n))

/-- The intermediate field of `AlgebraicClosure E` over `E` corresponding to `N` under `α`: the
elements of the separable closure fixed by `solvableCorrespondingSubgroup α N`. -/
noncomputable def solvableCorrespondingField (N : IntermediateField E (AlgebraicClosure E)) :
    IntermediateField E (AlgebraicClosure E) :=
  fixedField (solvableCorrespondingSubgroup α N) ⊓ separableClosure E (AlgebraicClosure E)

/-- `τ` lies in `solvableCorrespondingSubgroup α N` exactly when `α` maps the image of some `σ`
fixing `N` to the image of `τ`. -/
theorem mem_solvableCorrespondingSubgroup_iff (N : IntermediateField E (AlgebraicClosure E))
    (τ : Field.absoluteGaloisGroup E) :
    τ ∈ solvableCorrespondingSubgroup α N ↔
      ∃ σ : Field.absoluteGaloisGroup E, σ ∈ N.fixingSubgroup ∧
        α (QuotientGroup.mk σ) = QuotientGroup.mk τ := by
  refine ⟨?_, fun ⟨σ, hσ, h⟩ ↦ ⟨QuotientGroup.mk σ, ⟨σ, hσ, rfl⟩, h⟩⟩
  rintro ⟨_, ⟨σ, hσ, rfl⟩, h⟩
  exact ⟨σ, hσ, h⟩

/-- `solvableCorrespondingField α N` lies in the separable closure. -/
theorem solvableCorrespondingField_le_separableClosure
    (N : IntermediateField E (AlgebraicClosure E)) :
    solvableCorrespondingField α N ≤ separableClosure E (AlgebraicClosure E) :=
  inf_le_right

/-- `solvableCorrespondingSubgroup α N` is closed: it is the preimage of the image under `α` of the
image of the compact subgroup `N.fixingSubgroup`, which is compact in the Hausdorff group
`SolvableQuotient E n`. -/
theorem isClosed_solvableCorrespondingSubgroup (N : IntermediateField E (AlgebraicClosure E)) :
    IsClosed (solvableCorrespondingSubgroup α N : Set (Field.absoluteGaloisGroup E)) := by
  set S : Set (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) := SetLike.coe N.fixingSubgroup
  have hc : IsCompact S := (fixingSubgroup_isClosed_of_isAlgebraic N).isCompact
  have himg : IsCompact (α '' ((QuotientGroup.mk : Field.absoluteGaloisGroup E →
      SolvableQuotient E n) '' S)) :=
    (hc.image QuotientGroup.continuous_mk).image α.continuous
  exact himg.isClosed.preimage QuotientGroup.continuous_mk

/-- The fixing subgroup of `solvableCorrespondingField α N` is `solvableCorrespondingSubgroup α N`,
a closed subgroup, so the fixing subgroup of its fixed field. -/
theorem fixingSubgroup_solvableCorrespondingField (N : IntermediateField E (AlgebraicClosure E)) :
    (solvableCorrespondingField α N).fixingSubgroup = solvableCorrespondingSubgroup α N := by
  rw [solvableCorrespondingField, fixingSubgroup_inf_separableClosure]
  exact TauCeti.fixingSubgroup_fixedField (isClosed_solvableCorrespondingSubgroup α N)

/-- `closedDerived E n` fixes `solvableCorrespondingField α N`: its fixing subgroup is a preimage
under the quotient map by `closedDerived E n`. -/
theorem closedDerived_le_fixingSubgroup_solvableCorrespondingField_self
    (N : IntermediateField E (AlgebraicClosure E)) :
    closedDerived E n ≤ (solvableCorrespondingField α N).fixingSubgroup := by
  rw [fixingSubgroup_solvableCorrespondingField]
  exact (QuotientGroup.ker_mk' (closedDerived E n)).ge.trans (Subgroup.ker_le_comap _ _)

/-- `α` maps the image of `N.fixingSubgroup` in `SolvableQuotient E n` onto the image of the fixing
subgroup of `solvableCorrespondingField α N`. -/
theorem map_map_fixingSubgroup_eq (N : IntermediateField E (AlgebraicClosure E)) :
    ((N.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup E)).map
        (QuotientGroup.mk' (closedDerived E n))).map
        (α : SolvableQuotient E n →* SolvableQuotient E n) =
      ((solvableCorrespondingField α N).fixingSubgroup :
        Subgroup (Field.absoluteGaloisGroup E)).map (QuotientGroup.mk' (closedDerived E n)) := by
  rw [fixingSubgroup_solvableCorrespondingField, solvableCorrespondingSubgroup,
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _)]

/-- `α` maps the image of `σ` to the image of an element fixing `solvableCorrespondingField α N`
exactly when `σ` fixes `N`, given that `closedDerived E n` fixes `N`. -/
theorem mem_fixingSubgroup_solvableCorrespondingField_iff
    {N : IntermediateField E (AlgebraicClosure E)}
    (hN : closedDerived E n ≤ N.fixingSubgroup) {σ τ : Field.absoluteGaloisGroup E}
    (hστ : α (QuotientGroup.mk σ) = QuotientGroup.mk τ) :
    τ ∈ (solvableCorrespondingField α N).fixingSubgroup ↔ σ ∈ N.fixingSubgroup := by
  refine (SetLike.ext_iff.mp (fixingSubgroup_solvableCorrespondingField α N) τ).trans
    ((mem_solvableCorrespondingSubgroup_iff α N τ).trans ⟨fun ⟨ρ, hρ, h⟩ ↦ ?_,
      fun hσ ↦ ⟨σ, hσ, hστ⟩⟩)
  have h' : (QuotientGroup.mk ρ : SolvableQuotient E n) = QuotientGroup.mk σ :=
    α.injective (h.trans hστ.symm)
  have hmem : ρ⁻¹ * σ ∈ N.fixingSubgroup := hN (QuotientGroup.eq.mp h')
  exact (congrArg (· ∈ N.fixingSubgroup) (mul_inv_cancel_left ρ σ)).mp
    (N.fixingSubgroup.mul_mem hρ hmem)

/-- For `N` separable over `E` and fixed by `closedDerived E n`, the field corresponding under
`α.symm` to `solvableCorrespondingField α N` is `N`: the corresponding subgroup is the preimage of
the image of `N.fixingSubgroup`, which is `N.fixingSubgroup` as it contains the kernel. -/
theorem solvableCorrespondingField_symm_solvableCorrespondingField
    {N : IntermediateField E (AlgebraicClosure E)}
    (hN : closedDerived E n ≤ N.fixingSubgroup)
    (hsep : N ≤ separableClosure E (AlgebraicClosure E)) :
    solvableCorrespondingField α.symm (solvableCorrespondingField α N) = N := by
  have hid : (α.symm : SolvableQuotient E n →* SolvableQuotient E n).comp
      (α : SolvableQuotient E n →* SolvableQuotient E n) = MonoidHom.id _ :=
    MonoidHom.ext α.symm_apply_apply
  have h : solvableCorrespondingSubgroup α.symm (solvableCorrespondingField α N) =
      (N.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup E)) := by
    rw [solvableCorrespondingSubgroup, ← map_map_fixingSubgroup_eq α N, Subgroup.map_map, hid,
      Subgroup.map_id]
    refine (Subgroup.comap_map_eq _ _).trans ?_
    rw [QuotientGroup.ker_mk']
    exact sup_eq_left.mpr hN
  rw [solvableCorrespondingField, h]
  exact fixedField_fixingSubgroup_inf_separableClosure hsep

/-- `solvableCorrespondingField α` is monotone. -/
theorem solvableCorrespondingField_mono {N M : IntermediateField E (AlgebraicClosure E)}
    (h : N ≤ M) : solvableCorrespondingField α N ≤ solvableCorrespondingField α M :=
  inf_le_inf_right _ (fixedField_le (Subgroup.comap_mono (Subgroup.map_mono
    (Subgroup.map_mono (fixingSubgroup_le h)))))

/-- Every automorphism fixes `E`. -/
theorem mem_fixingSubgroup_bot (σ : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) :
    σ ∈ (⊥ : IntermediateField E (AlgebraicClosure E)).fixingSubgroup := by
  rw [fixingSubgroup_bot]
  exact Subgroup.mem_top σ

/-- The field corresponding to `E` is `E`. -/
theorem solvableCorrespondingField_bot : solvableCorrespondingField α ⊥ = ⊥ := by
  have h : solvableCorrespondingSubgroup α (⊥ : IntermediateField E (AlgebraicClosure E)) =
      ((⊥ : IntermediateField E (AlgebraicClosure E)).fixingSubgroup :
        Subgroup (Field.absoluteGaloisGroup E)) := by
    ext τ
    refine ⟨fun _ ↦ mem_fixingSubgroup_bot τ, fun _ ↦ ?_⟩
    obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (α.symm (QuotientGroup.mk τ))
    exact (mem_solvableCorrespondingSubgroup_iff α ⊥ τ).mpr
      ⟨σ, mem_fixingSubgroup_bot σ, by rw [hσ, α.apply_symm_apply]⟩
  rw [solvableCorrespondingField, h]
  exact fixedField_fixingSubgroup_inf_separableClosure bot_le

/-- For `N` finite over `E`, `solvableCorrespondingSubgroup α N` is open, as the preimage of the
image under `α` of the image of the open subgroup `N.fixingSubgroup`. -/
theorem isOpen_solvableCorrespondingSubgroup (N : IntermediateField E (AlgebraicClosure E))
    [FiniteDimensional E N] :
    IsOpen (solvableCorrespondingSubgroup α N : Set (Field.absoluteGaloisGroup E)) := by
  set S : Set (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) := SetLike.coe N.fixingSubgroup
  have h : IsOpen (α '' ((QuotientGroup.mk : Field.absoluteGaloisGroup E →
      SolvableQuotient E n) '' S)) :=
    α.toHomeomorph.isOpenMap _ (QuotientGroup.isOpenMap_coe _ (fixingSubgroup_isOpen N))
  exact h.preimage QuotientGroup.continuous_mk

/-- For `N` normal over `E`, `solvableCorrespondingSubgroup α N` is normal, as the preimage of the
image under the surjections `α` and the quotient map of the normal subgroup `N.fixingSubgroup`. -/
theorem solvableCorrespondingSubgroup_normal (N : IntermediateField E (AlgebraicClosure E))
    [Normal E N] : (solvableCorrespondingSubgroup α N).Normal := by
  have : Subgroup.Normal (G := Field.absoluteGaloisGroup E) N.fixingSubgroup :=
    N.restrictNormalHom_ker ▸ MonoidHom.normal_ker _
  exact ((this.map (QuotientGroup.mk' (closedDerived E n)) (QuotientGroup.mk'_surjective _)).map
    _ α.surjective).comap _

/-- For `N` finite over `E`, `solvableCorrespondingField α N` is finite over `E`: the open subgroup
`solvableCorrespondingSubgroup α N` contains the fixing subgroup of some finite `L`, and
`solvableCorrespondingField α N` lies in `L`. -/
instance finiteDimensional_solvableCorrespondingField
    (N : IntermediateField E (AlgebraicClosure E)) [FiniteDimensional E N] :
    FiniteDimensional E (solvableCorrespondingField α N) := by
  obtain ⟨L, hL, hLH⟩ := (krullTopology_mem_nhds_one_iff E (AlgebraicClosure E) _).mp
    ((isOpen_solvableCorrespondingSubgroup α N).mem_nhds (Subgroup.one_mem _))
  have hle : solvableCorrespondingField α N ≤ L := by
    intro x hx
    obtain ⟨hx₁, hx₂⟩ := mem_inf.mp hx
    have hfix : x ∈ fixedField (L ⊓ separableClosure E (AlgebraicClosure E)).fixingSubgroup := by
      rw [fixingSubgroup_inf_separableClosure]
      exact (mem_fixedField_iff _ _).mpr fun τ hτ ↦ (mem_fixedField_iff _ _).mp hx₁ τ (hLH hτ)
    have hmem := (fixedField_fixingSubgroup_inf_separableClosure
      (inf_le_right : L ⊓ separableClosure E (AlgebraicClosure E) ≤ _)).le
      (mem_inf.mpr ⟨hfix, hx₂⟩)
    exact (mem_inf.mp hmem).1
  exact FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion hle).injective

/-- For `N` normal over `E`, `solvableCorrespondingField α N` is Galois over `E`, as the part in
the separable closure of the fixed field of the normal subgroup `solvableCorrespondingSubgroup α N`
(`LocalFieldReconstruction.isGalois_fixedField_inf_separableClosure`). -/
instance isGalois_solvableCorrespondingField (N : IntermediateField E (AlgebraicClosure E))
    [Normal E N] : IsGalois E (solvableCorrespondingField α N) :=
  have := solvableCorrespondingSubgroup_normal α N
  isGalois_fixedField_inf_separableClosure (solvableCorrespondingSubgroup α N)

/-- For `N` separable over `E` and fixed by `closedDerived E n`, `solvableCorrespondingField α N`
has the degree of `N` over `E`: both degrees are indices of fixing subgroups, and the index of
`N.fixingSubgroup` is kept by the quotient map, whose kernel it contains, by `α`, and by the
preimage. -/
theorem finrank_solvableCorrespondingField {N : IntermediateField E (AlgebraicClosure E)}
    (hN : closedDerived E n ≤ N.fixingSubgroup) [Algebra.IsSeparable E N] :
    Module.finrank E (solvableCorrespondingField α N) = Module.finrank E N := by
  have : Algebra.IsSeparable E (solvableCorrespondingField α N) :=
    (le_separableClosure_iff E (AlgebraicClosure E) _).mp
      (solvableCorrespondingField_le_separableClosure α N)
  rw [finrank_eq_fixingSubgroup_index_of_normal, finrank_eq_fixingSubgroup_index_of_normal,
    fixingSubgroup_solvableCorrespondingField, solvableCorrespondingSubgroup]
  refine (Subgroup.index_comap_of_surjective _
    (QuotientGroup.mk'_surjective (closedDerived E n))).trans ?_
  have h₁ := Subgroup.index_map_equiv (G := SolvableQuotient E n)
    (Subgroup.map (G := Field.absoluteGaloisGroup E) (QuotientGroup.mk' (closedDerived E n))
      N.fixingSubgroup) (α : SolvableQuotient E n ≃* SolvableQuotient E n)
  have h₂ := Subgroup.index_map_eq (G := Field.absoluteGaloisGroup E) N.fixingSubgroup
    (QuotientGroup.mk'_surjective (closedDerived E n))
    ((QuotientGroup.ker_mk' (closedDerived E n)).le.trans hN)
  exact h₁.trans h₂

/-- For `k ≤ n` and `N` fixed by `closedDerived E k`, `solvableCorrespondingField α N` is fixed by
`closedDerived E k`: the image of `closedDerived E k` in `SolvableQuotient E n` is the closure of
the `k`th derived subgroup (`LocalFieldReconstruction.map_mk_closedDerived`), which `α`
preserves. -/
theorem closedDerived_le_fixingSubgroup_solvableCorrespondingField {k : ℕ} (hkn : k ≤ n)
    {N : IntermediateField E (AlgebraicClosure E)} (hN : closedDerived E k ≤ N.fixingSubgroup) :
    closedDerived E k ≤ (solvableCorrespondingField α N).fixingSubgroup := by
  intro τ hτ
  rw [fixingSubgroup_solvableCorrespondingField, mem_solvableCorrespondingSubgroup_iff]
  have hτ' : (QuotientGroup.mk τ : SolvableQuotient E n) ∈
      (Subgroup.derivedSeries (SolvableQuotient E n) k).topologicalClosure := by
    rw [← map_mk_closedDerived E hkn]
    exact ⟨τ, hτ, rfl⟩
  have h := apply_mem_topologicalClosure_derivedSeries E α.symm hτ'
  rw [← map_mk_closedDerived E hkn] at h
  obtain ⟨σ, hσ, hσeq⟩ := h
  exact ⟨σ, hN hσ, by
    rw [show (QuotientGroup.mk σ : SolvableQuotient E n) = α.symm (QuotientGroup.mk τ) from hσeq,
      α.apply_symm_apply]⟩

end Correspondence

end LocalFieldReconstruction
