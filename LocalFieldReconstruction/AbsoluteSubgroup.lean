module

public import Mathlib
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
public import TauCeti.NumberTheory.LocalField.Herbrand.AbsoluteFiltration
public import TauCeti.NumberTheory.LocalField.Herbrand.UpperQuotient

/-!
# The upper ramification groups of a finite Galois extension in the absolute Galois group

Let `L` / `K` be a finite Galois extension of nonarchimedean local fields, and let
`AlgebraicClosure L` be an algebra over `AlgebraicClosure K` compatibly with `K`. The homomorphism
`Field.absoluteGaloisGroup.mapOfAlgebra K L` of absolute Galois groups pulls the upper ramification
group `TauCeti.localAbsoluteUpperRamificationGroup K v` back to
`TauCeti.localAbsoluteUpperRamificationGroup L (inverseHerbrand K L v)`, the upper ramification
group of `L` of index the value at `v` of the inverse Herbrand function of `L` / `K`. At a finite
level this says that, for a tower of Galois extensions, the upper filtration of the Galois group of
the top step is the trace of that of the whole tower, reindexed by the inverse Herbrand function of
the bottom step (`TauCeti.LocalFieldsRamification.comap_restrictScalarsHom_upperRamificationGroup`),
which follows from the compatibility of the lower numbering with subgroups and the transitivity of
the Herbrand functions ([Serre 1979, Chap. IV, §1, Prop. 2][Serre1979],
[Serre 1979, Chap. IV, §3, Prop. 15][Serre1979]). This file passes it to the inverse limit. Tau
Ceti's `TauCeti.comap_absoluteGaloisGroup_mapOfAlgebra_localAbsoluteUpperRamificationGroup` is the
case of a bijective `algebraMap K L`; the analogue for the maximal pro-`p` quotients is used without
proof in the reconstruction of a local field from its Galois group
([Abrashkin 2010, §7.2][Abrashkin2010]).

The proof takes place in `AlgebraicClosure L`. As `AlgebraicClosure L` is algebraic over `K`, the
embedding of `AlgebraicClosure K` into it is an isomorphism over `K`, and conjugation by it turns
the image `Field.absoluteGaloisGroup.mapOfAlgebra K L g` of an automorphism `g` of
`AlgebraicClosure L` over `L` into `g` itself, viewed as an automorphism over `K`. The absolute
upper filtration of `K` can be computed in any algebraic closure of `K`, the upper ramification
groups of finite Galois extensions being invariant under isomorphisms, so that both filtrations
become intersections over intermediate fields of `AlgebraicClosure L`: over its finite Galois
intermediate fields over `K` for the one, over `L` for the other. In both intersections the fields
that are finite and Galois over `K` and contain `L` are cofinal—by the compositum with `L` for the
first, the normal closure over `K` for the second—and on each of them the two conditions agree by
the finite-level statement.

## Main statements

* `LocalFieldReconstruction.comap_autCongr_iInf_finiteGaloisUpperRamificationGroup` and
  `LocalFieldReconstruction.mem_localAbsoluteUpperRamificationGroup_iff_autCongr_mem`: the absolute
  upper filtration can be computed in any algebraic closure.
* `restrictNormal_restrictScalars_mem_finiteGaloisUpperRamificationGroup_iff`: the finite-level
  statement, for an intermediate field viewed over `K` and over `L`.
* `LocalFieldReconstruction.comap_restrictScalarsHom_iInf_finiteGaloisUpperRamificationGroup`: its
  inverse limit, inside one normal extension of `K` containing `L`.
* `LocalFieldReconstruction.injective_absoluteGaloisGroup_mapOfAlgebra`: for an algebraic extension,
  the map of absolute Galois groups is injective.
* `LocalFieldReconstruction.comap_mapOfAlgebra_localAbsoluteUpperRamificationGroup`: the preimage of
  the upper ramification group of `K` of index `v` is that of `L` of index `inverseHerbrand K L v`.
* `LocalFieldReconstruction.map_mapOfAlgebra_localAbsoluteUpperRamificationGroup`: the image form,
  with the Herbrand function `herbrand K L`.

## Implementation notes

The upper filtration of the automorphism group of an arbitrary algebraic closure `Ω` of `K` is not
given a name: it appears as the intersection, over `M : FiniteGaloisIntermediateField K Ω`, of the
preimages under restriction of `finiteGaloisUpperRamificationGroup K Ω M v`, which for
`AlgebraicClosure K` is the definition of `TauCeti.localAbsoluteUpperRamificationGroup K v`
(`TauCeti.localAbsoluteUpperRamificationGroup_def`).

An intermediate field of `Ω` / `K` containing `L` and the same field as an intermediate field of
`Ω` / `L` are distinct types, each with the local-field structure induced from its base
(`TauCeti.finiteIntermediateFieldValuativeRel`). They are compared through the identity map, an
isomorphism over `K`, along which upper ramification groups transport
(`TauCeti.LocalFieldsRamification.comap_autCongr_upperRamificationGroup`).

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
* [Serre1979] J.-P. Serre, *Local Fields*, translated by M. J. Greenberg, Graduate Texts in
  Mathematics **67**, Springer, New York (1979).
-/

@[expose] public section

open IntermediateField TauCeti TauCeti.LocalFieldsRamification

namespace LocalFieldReconstruction

/-! ## The absolute filtration in any algebraic closure -/

section Transport

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω Ω' : Type*} [Field Ω] [Algebra K Ω] [Field Ω'] [Algebra K Ω']

/-- If the restriction of `σ` to every finite Galois intermediate field of `Ω` / `K` lies in its
upper ramification group of index `v`, then so does the restriction of its conjugate
`AlgEquiv.autCongr e σ` to every finite Galois intermediate field of `Ω'` / `K`. -/
private theorem restrictNormal_autCongr_mem_finiteGaloisUpperRamificationGroup
    (e : Ω ≃ₐ[K] Ω') {v : RamificationIndexDomain} {σ : Ω ≃ₐ[K] Ω}
    (hσ : ∀ M : FiniteGaloisIntermediateField K Ω,
      AlgEquiv.restrictNormal σ M ∈ finiteGaloisUpperRamificationGroup K Ω M v)
    (M' : FiniteGaloisIntermediateField K Ω') :
    AlgEquiv.restrictNormal (AlgEquiv.autCongr e σ) M' ∈
      finiteGaloisUpperRamificationGroup K Ω' M' v := by
  -- the intermediate field `M` of `Ω` / `K` corresponding to `M'`
  let ψ := IntermediateField.equivMap M'.toIntermediateField (e.symm : Ω' →ₐ[K] Ω)
  let M : IntermediateField K Ω := M'.toIntermediateField.map (e.symm : Ω' →ₐ[K] Ω)
  have : FiniteDimensional K M := ψ.toLinearEquiv.finiteDimensional
  have : IsGalois K M := ψ.transfer_galois.1 inferInstance
  have hM := hσ ⟨M⟩
  let _ := finiteIntermediateFieldValuativeRel K Ω M
  let _ := finiteIntermediateFieldTopology K Ω M
  have := finiteIntermediateField_isNonarchimedeanLocalField K Ω M
  have := finiteIntermediateField_valuativeExtension K Ω M
  let _ := finiteIntermediateFieldValuativeRel K Ω' M'.toIntermediateField
  let _ := finiteIntermediateFieldTopology K Ω' M'.toIntermediateField
  have := finiteIntermediateField_isNonarchimedeanLocalField K Ω' M'.toIntermediateField
  have := finiteIntermediateField_valuativeExtension K Ω' M'.toIntermediateField
  rw [finiteGaloisUpperRamificationGroup_eq K Ω M v] at hM
  rw [finiteGaloisUpperRamificationGroup_def, ← comap_autCongr_upperRamificationGroup ψ v,
    Subgroup.mem_comap]
  convert hM using 1
  have hψ (w : M'.toIntermediateField) : (ψ w : Ω) = e.symm w := rfl
  refine AlgEquiv.ext fun y ↦ Subtype.ext ?_
  obtain ⟨z, rfl⟩ := ψ.surjective y
  simp only [MonoidHom.coe_ofClass, AlgEquiv.autCongr_apply, AlgEquiv.trans_apply,
    AlgEquiv.symm_apply_apply, hψ, AlgEquiv.restrictNormal_apply]

/-- The upper ramification filtration of the automorphism group of an extension of `K` is invariant
under isomorphisms: for a `K`-algebra isomorphism `e : Ω ≃ₐ[K] Ω'`, conjugation by `e` pulls the
intersection, over the finite Galois intermediate fields `M'` of `Ω'` / `K`, of the preimages of
`finiteGaloisUpperRamificationGroup K Ω' M' v` back to the same intersection for `Ω`. -/
theorem comap_autCongr_iInf_finiteGaloisUpperRamificationGroup (e : Ω ≃ₐ[K] Ω')
    (v : RamificationIndexDomain) :
    (⨅ M' : FiniteGaloisIntermediateField K Ω',
        (finiteGaloisUpperRamificationGroup K Ω' M' v).comap
          (AlgEquiv.restrictNormalHom M' : (Ω' ≃ₐ[K] Ω') →* (M' ≃ₐ[K] M'))).comap
        (AlgEquiv.autCongr e : (Ω ≃ₐ[K] Ω) →* (Ω' ≃ₐ[K] Ω')) =
      ⨅ M : FiniteGaloisIntermediateField K Ω,
        (finiteGaloisUpperRamificationGroup K Ω M v).comap
          (AlgEquiv.restrictNormalHom M : (Ω ≃ₐ[K] Ω) →* (M ≃ₐ[K] M)) := by
  ext σ
  simp only [Subgroup.mem_comap, Subgroup.mem_iInf, MonoidHom.coe_ofClass]
  refine ⟨fun h M ↦ ?_, fun h ↦ restrictNormal_autCongr_mem_finiteGaloisUpperRamificationGroup e h⟩
  have := restrictNormal_autCongr_mem_finiteGaloisUpperRamificationGroup e.symm h M
  rw [← AlgEquiv.autCongr_symm, MulEquiv.symm_apply_apply] at this
  exact this

/-- The absolute upper ramification filtration can be computed in any algebraic closure: for a
`K`-algebra isomorphism `i` from `AlgebraicClosure K` to a field `Ω`, an element `σ` of
`Field.absoluteGaloisGroup K` lies in `TauCeti.localAbsoluteUpperRamificationGroup K v` exactly when
the restriction of its conjugate `AlgEquiv.autCongr i σ` to every finite Galois intermediate field
`M` of `Ω` / `K` lies in `finiteGaloisUpperRamificationGroup K Ω M v`. -/
theorem mem_localAbsoluteUpperRamificationGroup_iff_autCongr_mem
    (i : AlgebraicClosure K ≃ₐ[K] Ω) {v : RamificationIndexDomain}
    {σ : Field.absoluteGaloisGroup K} :
    σ ∈ localAbsoluteUpperRamificationGroup K v ↔
      AlgEquiv.autCongr i σ ∈ ⨅ M : FiniteGaloisIntermediateField K Ω,
        (finiteGaloisUpperRamificationGroup K Ω M v).comap
          (AlgEquiv.restrictNormalHom M : (Ω ≃ₐ[K] Ω) →* (M ≃ₐ[K] M)) := by
  rw [localAbsoluteUpperRamificationGroup_def]
  exact (SetLike.ext_iff.1 (comap_autCongr_iInf_finiteGaloisUpperRamificationGroup i v) σ).symm

end Transport

/-! ## Comparison of the two filtrations at a finite Galois level -/

section FiniteLevel

variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]
  [IsGalois K L]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeRel L]
  [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension K L] [Module.Finite K L]
  [IsGalois K L] in
/-- An intermediate field `M` of `Ω` / `K` that is finite and Galois over `K` and contains the image
of `L` is an intermediate field of `Ω` / `L` that is finite and Galois over `L`. -/
private theorem exists_finiteGaloisIntermediateField_forall_mem_iff
    (M : FiniteGaloisIntermediateField K Ω)
    (hM : ∀ x : L, algebraMap L Ω x ∈ M.toIntermediateField) :
    ∃ N : FiniteGaloisIntermediateField L Ω,
      ∀ x, x ∈ N.toIntermediateField ↔ x ∈ M.toIntermediateField := by
  let N : IntermediateField L Ω := M.toIntermediateField.toSubfield.toIntermediateField hM
  let φ : N ≃ₐ[K] M :=
    { toFun := fun x ↦ ⟨x, x.property⟩
      invFun := fun x ↦ ⟨x, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have : Module.Finite K N := Module.Finite.equiv φ.symm.toLinearEquiv
  have : Module.Finite L N := Module.Finite.of_restrictScalars_finite K L N
  have : IsGalois K N := φ.transfer_galois.2 inferInstance
  have : IsGalois L N := IsGalois.tower_top_of_isGalois K L N
  exact ⟨⟨N⟩, fun _ ↦ Iff.rfl⟩

/-- Let `M` be a finite Galois intermediate field of `Ω` / `K` containing the image of `L`, and `N`
the same field viewed as an intermediate field of `Ω` / `L`. The restriction to `M` of an
automorphism `g` of `Ω` over `L` lies in the upper ramification group of `M` / `K` of index `v`
exactly when the restriction of `g` to `N` lies in the upper ramification group of `N` / `L` of
index `inverseHerbrand K L v`: the upper filtration of `Gal(N/L)` is the trace of that of
`Gal(M/K)`, reindexed by the inverse Herbrand function of `L` / `K`
(`TauCeti.LocalFieldsRamification.comap_restrictScalarsHom_upperRamificationGroup`, after
[Serre 1979, Chap. IV, §1, Prop. 2][Serre1979] and
[Serre 1979, Chap. IV, §3, Prop. 15][Serre1979]). -/
theorem restrictNormal_restrictScalars_mem_finiteGaloisUpperRamificationGroup_iff
    (M : FiniteGaloisIntermediateField K Ω) (N : FiniteGaloisIntermediateField L Ω)
    (hNM : ∀ x, x ∈ N.toIntermediateField ↔ x ∈ M.toIntermediateField)
    (v : RamificationIndexDomain) (g : Ω ≃ₐ[L] Ω) :
    AlgEquiv.restrictNormal (g.restrictScalars K) M ∈
        finiteGaloisUpperRamificationGroup K Ω M v ↔
      AlgEquiv.restrictNormal g N ∈
        finiteGaloisUpperRamificationGroup L Ω N (inverseHerbrand K L v) := by
  let φ : N ≃ₐ[K] M :=
    { toFun := fun x ↦ ⟨x, (hNM x).1 x.property⟩
      invFun := fun x ↦ ⟨x, (hNM x).2 x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have : Module.Finite K N := Module.Finite.trans L N
  have : IsGalois K N := φ.transfer_galois.2 inferInstance
  -- the local-field structure on `M` induced from `K`
  let _ := finiteIntermediateFieldValuativeRel K Ω M.toIntermediateField
  let _ := finiteIntermediateFieldTopology K Ω M.toIntermediateField
  have := finiteIntermediateField_isNonarchimedeanLocalField K Ω M.toIntermediateField
  have := finiteIntermediateField_valuativeExtension K Ω M.toIntermediateField
  -- the local-field structure on `N` induced from `L`, which also extends that of `K`
  let _ := finiteIntermediateFieldValuativeRel L Ω N.toIntermediateField
  let _ := finiteIntermediateFieldTopology L Ω N.toIntermediateField
  have := finiteIntermediateField_isNonarchimedeanLocalField L Ω N.toIntermediateField
  have := finiteIntermediateField_valuativeExtension L Ω N.toIntermediateField
  have : ValuativeExtension K N := ValuativeExtension.trans K L N
  rw [finiteGaloisUpperRamificationGroup_def, finiteGaloisUpperRamificationGroup_def,
    ← comap_restrictScalarsHom_upperRamificationGroup K L N v, Subgroup.mem_comap,
    ← comap_autCongr_upperRamificationGroup φ v, Subgroup.mem_comap]
  suffices AlgEquiv.autCongr φ ((AlgEquiv.restrictNormal g N).restrictScalars K) =
      AlgEquiv.restrictNormal (g.restrictScalars K) M by
    rw [MonoidHom.coe_ofClass, AlgEquiv.restrictScalarsHom_apply, this]
  refine AlgEquiv.ext fun y ↦ Subtype.ext ?_
  rw [AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    AlgEquiv.restrictNormal_apply]
  exact AlgEquiv.restrictNormal_apply N.toIntermediateField g ⟨y, (hNM y).2 y.property⟩

/-- The upper filtration of `Gal(Ω/L)` is the trace of that of `Gal(Ω/K)`: for a normal extension
`Ω` of `K` containing `L`, an automorphism `g` of `Ω` over `L` restricts, on every finite Galois
intermediate field of `Ω` / `K`, into its upper ramification group of index `v` exactly when it
restricts, on every finite Galois intermediate field of `Ω` / `L`, into its upper ramification group
of index `inverseHerbrand K L v`. This is the finite-level statement
`restrictNormal_restrictScalars_mem_finiteGaloisUpperRamificationGroup_iff` passed to the inverse
limit, using that the finite Galois extensions of `K` containing `L` are cofinal on both sides. -/
theorem comap_restrictScalarsHom_iInf_finiteGaloisUpperRamificationGroup [Normal K Ω]
    (v : RamificationIndexDomain) :
    (⨅ M : FiniteGaloisIntermediateField K Ω,
        (finiteGaloisUpperRamificationGroup K Ω M v).comap
          (AlgEquiv.restrictNormalHom M : (Ω ≃ₐ[K] Ω) →* (M ≃ₐ[K] M))).comap
        (AlgEquiv.restrictScalarsHom K : (Ω ≃ₐ[L] Ω) →* (Ω ≃ₐ[K] Ω)) =
      ⨅ N : FiniteGaloisIntermediateField L Ω,
        (finiteGaloisUpperRamificationGroup L Ω N (inverseHerbrand K L v)).comap
          (AlgEquiv.restrictNormalHom N : (Ω ≃ₐ[L] Ω) →* (N ≃ₐ[L] N)) := by
  ext g
  simp only [Subgroup.mem_comap, Subgroup.mem_iInf, AlgEquiv.restrictScalarsHom_apply]
  constructor
  · intro hg N
    -- `N` lies in its normal closure over `K`, which is finite and Galois over `K`
    have : Module.Finite K N := Module.Finite.trans L N
    have : Algebra.IsSeparable K N := Algebra.IsSeparable.trans K L N
    have : IsScalarTower K N Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let M : FiniteGaloisIntermediateField K Ω := ⟨normalClosure K N Ω⟩
    have hNM : ∀ x ∈ N.toIntermediateField, x ∈ M.toIntermediateField := fun x hx ↦
      (IsScalarTower.toAlgHom K N Ω).fieldRange_le_normalClosure ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨N', hN'⟩ := exists_finiteGaloisIntermediateField_forall_mem_iff K L M
      fun x ↦ hNM _ (N.algebraMap_mem x)
    have hNN' : N ≤ N' := (FiniteGaloisIntermediateField.le_iff N N').2 fun x hx ↦
      (hN' x).2 (hNM x hx)
    have := (restrictNormal_restrictScalars_mem_finiteGaloisUpperRamificationGroup_iff K L M N'
      hN' v g).1 (hg M)
    exact comap_restrictNormalHom_finiteGaloisUpperRamificationGroup_antitone L Ω
      (inverseHerbrand K L v) hNN' this
  · intro hg M
    -- `M` lies in its compositum with the image of `L`, which is finite and Galois over `K`
    let ι := IsScalarTower.toAlgHom K L Ω
    let e := AlgEquiv.ofInjectiveField ι
    have : FiniteDimensional K ι.fieldRange := e.toLinearEquiv.finiteDimensional
    have : IsGalois K ι.fieldRange := e.transfer_galois.1 inferInstance
    let M' : FiniteGaloisIntermediateField K Ω := M ⊔ ⟨ι.fieldRange⟩
    have hLM' : ∀ x : L, algebraMap L Ω x ∈ M'.toIntermediateField := fun x ↦
      (le_sup_right : ι.fieldRange ≤ M.toIntermediateField ⊔ ι.fieldRange) ⟨x, rfl⟩
    obtain ⟨N, hN⟩ := exists_finiteGaloisIntermediateField_forall_mem_iff K L M' hLM'
    have := (restrictNormal_restrictScalars_mem_finiteGaloisUpperRamificationGroup_iff K L M' N
      hN v g).2 (hg N)
    exact comap_restrictNormalHom_finiteGaloisUpperRamificationGroup_antitone K Ω v
      (le_sup_left : M ≤ M') this

end FiniteLevel

/-! ## The embedding of algebraic closures -/

section ClosureEquiv

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
  [Algebra (AlgebraicClosure K) (AlgebraicClosure L)]
  [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L)]

/-- For an algebraic extension `L` / `K`, the embedding of `AlgebraicClosure K` into
`AlgebraicClosure L` is an isomorphism `i` over `K`, and conjugation by `i` carries
`Field.absoluteGaloisGroup.mapOfAlgebra K L g` to `g` viewed as an automorphism over `K`. -/
theorem exists_autCongr_mapOfAlgebra_eq :
    ∃ i : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure L,
      ∀ g : Field.absoluteGaloisGroup L,
        AlgEquiv.autCongr i ((Field.absoluteGaloisGroup.mapOfAlgebra K L :
            Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) g) =
          AlgEquiv.restrictScalars K (g : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) := by
  have : Algebra.IsIntegral K (AlgebraicClosure L) := Algebra.IsIntegral.trans L
  have : Algebra.IsIntegral (AlgebraicClosure K) (AlgebraicClosure L) :=
    Algebra.IsIntegral.tower_top K
  let i : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure L :=
    AlgEquiv.ofBijective (IsScalarTower.toAlgHom K _ _)
      IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨i, fun g ↦ AlgEquiv.ext fun x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := i.surjective x
  calc _ = i (DFunLike.coe (F := Gal(AlgebraicClosure K/K))
        (Field.absoluteGaloisGroup.mapOfAlgebra K L g) (i.symm (i y))) := rfl
    _ = _ := by
      rw [i.symm_apply_apply]
      exact absoluteGaloisGroup_mapOfAlgebra_commutes K L g y

/-- For an algebraic extension `L` / `K`, the homomorphism
`Field.absoluteGaloisGroup.mapOfAlgebra K L` of absolute Galois groups is injective, since the
embedding of `AlgebraicClosure K` into `AlgebraicClosure L` is onto. -/
theorem injective_absoluteGaloisGroup_mapOfAlgebra :
    Function.Injective (Field.absoluteGaloisGroup.mapOfAlgebra K L) := by
  obtain ⟨i, hi⟩ := exists_autCongr_mapOfAlgebra_eq K L
  intro g₁ g₂ h
  apply AlgEquiv.restrictScalars_injective K
  rw [← hi, ← hi]
  exact congrArg (AlgEquiv.autCongr i) h

end ClosureEquiv

/-! ## The absolute subgroup theorem -/

section Absolute

variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]
  [IsGalois K L] [Algebra (AlgebraicClosure K) (AlgebraicClosure L)]
  [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L)]

/-- For a finite Galois extension `L` / `K` of nonarchimedean local fields, an element `g` of the
absolute Galois group of `L` lies in the upper ramification group
`TauCeti.localAbsoluteUpperRamificationGroup L (inverseHerbrand K L v)` exactly when its image
`Field.absoluteGaloisGroup.mapOfAlgebra K L g` in the absolute Galois group of `K` lies in
`TauCeti.localAbsoluteUpperRamificationGroup K v`. This is the statement that the upper filtration
of the Galois group of a tower over its top step is the trace of that of the whole tower, reindexed
by the inverse Herbrand function of the bottom step ([Serre 1979, Chap. IV, §1, Prop. 2][Serre1979],
[Serre 1979, Chap. IV, §3, Prop. 15][Serre1979]), passed to the inverse limit. -/
theorem comap_mapOfAlgebra_localAbsoluteUpperRamificationGroup
    (v : TauCeti.LocalFieldsRamification.RamificationIndexDomain) :
    (TauCeti.localAbsoluteUpperRamificationGroup K v).comap
        (Field.absoluteGaloisGroup.mapOfAlgebra K L :
          Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) =
      TauCeti.localAbsoluteUpperRamificationGroup L
        (TauCeti.LocalFieldsRamification.inverseHerbrand K L v) := by
  -- conjugation by an isomorphism `i` of algebraic closures turns
  -- `Field.absoluteGaloisGroup.mapOfAlgebra K L g` into `g`
  obtain ⟨i, hi⟩ := exists_autCongr_mapOfAlgebra_eq K L
  have : Algebra.IsIntegral K (AlgebraicClosure L) := Algebra.IsIntegral.trans L
  have : IsAlgClosure K (AlgebraicClosure L) := ⟨inferInstance, inferInstance⟩
  ext g
  -- the filtration of `K` is computed in `AlgebraicClosure L`, and compared there with that of `L`
  rw [Subgroup.mem_comap, mem_localAbsoluteUpperRamificationGroup_iff_autCongr_mem i, hi,
    localAbsoluteUpperRamificationGroup_def L]
  exact SetLike.ext_iff.1
    (comap_restrictScalarsHom_iInf_finiteGaloisUpperRamificationGroup K L
      (Ω := AlgebraicClosure L) v) g

/-- The image under `Field.absoluteGaloisGroup.mapOfAlgebra K L` of the upper ramification group
`TauCeti.localAbsoluteUpperRamificationGroup L u` is the intersection of the image of the absolute
Galois group of `L` with `TauCeti.localAbsoluteUpperRamificationGroup K (herbrand K L u)`, the upper
ramification group of `K` of index the value at `u` of the Herbrand function of `L` / `K`. -/
theorem map_mapOfAlgebra_localAbsoluteUpperRamificationGroup
    (u : TauCeti.LocalFieldsRamification.RamificationIndexDomain) :
    (TauCeti.localAbsoluteUpperRamificationGroup L u).map
        (Field.absoluteGaloisGroup.mapOfAlgebra K L :
          Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) =
      (Field.absoluteGaloisGroup.mapOfAlgebra K L :
          Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K).range ⊓
        TauCeti.localAbsoluteUpperRamificationGroup K
          (TauCeti.LocalFieldsRamification.herbrand K L u) := by
  rw [← Subgroup.map_comap_eq, comap_mapOfAlgebra_localAbsoluteUpperRamificationGroup,
    inverseHerbrand_herbrand]

end Absolute

end LocalFieldReconstruction
