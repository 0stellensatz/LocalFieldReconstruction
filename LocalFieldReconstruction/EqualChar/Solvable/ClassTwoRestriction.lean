module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.Solvable.ClassTwoQuotient
public import LocalFieldReconstruction.EqualChar.Solvable.Correspondence
public import LocalFieldReconstruction.EqualChar.ProP.TowerSystem

/-!
# Restricting an automorphism of a solvable quotient to class-two quotients

Let `α : SolvableQuotient E n ≃ₜ* SolvableQuotient E n` be an automorphism of the maximal `n`-step
solvable quotient of the absolute Galois group of a field `E`, and `M`, `P` intermediate fields of
`AlgebraicClosure E` fixed by `closedDerived E k`, for `k + 2 ≤ n`, such that `α` maps the image
`solvableFixingSubgroup n M` of the fixing subgroup of `M` in `SolvableQuotient E n` onto that of
`P`. The preimage of `closedDerived E n` in the absolute Galois group of `M` lies in its class-two
kernel: the `(k + 2)`nd derived subgroup of `Field.absoluteGaloisGroup E` lies in the commutator of
the commutator subgroup of the fixing subgroup of `M`, hence in the third lower central term of the
image of `Field.absoluteGaloisGroup M`. So the class-two quotient of the absolute Galois group of
`M` is that of `solvableFixingSubgroup n M`, and `α` induces an isomorphism
`classTwoEquiv p hkn hM hP hMP : ClassTwoQuotient M p ≃ₜ* ClassTwoQuotient P p`. Its transposes
commute with the maps of Artin–Schreier quotients induced by restrictions of elements of
`Field.absoluteGaloisGroup E` that `α` matches.

For a nonarchimedean local field `E`, `M` and `P` finite Galois over `E`, and `α` mapping
`solvableFiltration E n v` onto itself for every `v` with `0 ≤ (v : ℝ)`, `α` induces an isomorphism
of the Galois groups of `M` and of `P` over `E` that respects the upper ramification filtrations
([Serre 1979, Chap. IV, §3, Prop. 14][Serre1979]), so `M` and `P` have the same Herbrand function,
ramification index, degree and inertia degree over `E`, and `classTwoEquiv p hkn hM hP hMP` maps
`classTwoFiltration M p v` onto `classTwoFiltration P p v` at every positive index. The levels of
the unramified tower of `M` stay fixed by `closedDerived E k` for `1 ≤ k`, an unramified extension
of `E` being abelian, and the field corresponding to the level `s` of the tower of `M` is the level
`s` of the tower of `solvableCorrespondingField α M`, so `α` induces isomorphisms
`classTwoTowerEquiv p hα M hk hkn hM s` of the class-two quotients of the levels, which respect the
filtrations and whose transposes commute with the inclusions of the levels. This is the class-two
analogue of `LocalFieldReconstruction.EqualChar.ProP.Restriction` and of the first part of
`LocalFieldReconstruction.EqualChar.ProP.TowerSystem`, the step of
[Abrashkin 2010, §6][Abrashkin2010] from `α` to the fields `M` and their unramified towers.

## Main definitions

* `LocalFieldReconstruction.classTwoEquiv`: the isomorphism of class-two quotients induced by `α`.
* `LocalFieldReconstruction.solvableGaloisGroupEquiv`: the isomorphism of the Galois groups of `M`
  and `P` over `E` induced by `α`.
* `LocalFieldReconstruction.classTwoTowerEquiv`: the isomorphism of the class-two quotients of the
  levels of the unramified towers of `M` and of `solvableCorrespondingField α M`.

## Main statements

* `LocalFieldReconstruction.closedDerived_comap_le_classTwoKernel`: the preimage of
  `closedDerived E n` lies in the class-two kernel.
* `LocalFieldReconstruction.classTwoEquiv_mk`: `classTwoEquiv` is `α` read through the maps
  `absoluteGaloisGroupIncl`.
* `LocalFieldReconstruction.classTwoTranspose_comp_map_eq_map_comp`: naturality of the transposes.
* `LocalFieldReconstruction.herbrand_eq_of_solvable`,
  `LocalFieldReconstruction.ramificationIndex_eq_of_solvable`,
  `LocalFieldReconstruction.finrank_eq_of_solvable`,
  `LocalFieldReconstruction.inertiaDegree_eq_of_solvable`,
  `LocalFieldReconstruction.natCard_residueField_eq_of_solvable`: the invariants of `M` and `P`.
* `LocalFieldReconstruction.map_classTwoEquiv_classTwoFiltration`: `classTwoEquiv` respects the
  filtrations at the positive indices.
* `LocalFieldReconstruction.closedDerived_le_fixingSubgroup_unramifiedTower`,
  `LocalFieldReconstruction.solvableCorrespondingField_unramifiedTower`: the towers.
* `LocalFieldReconstruction.map_classTwoTowerEquiv_classTwoFiltration`,
  `LocalFieldReconstruction.classTwoTowerTranspose_comp_map_inclusion`: the isomorphisms of the
  levels respect the filtrations and commute with the inclusions of the levels.

## Implementation notes

* The isomorphism `classTwoEquiv` is assembled from `classTwoQuotientEquivOfSurjective` for the
  projections `solvableFixingSubgroupMk n M` and `solvableFixingSubgroupMk n P` of the absolute
  Galois groups onto `solvableFixingSubgroup n M` and `solvableFixingSubgroup n P`, which are open
  as continuous surjections of compact groups onto Hausdorff ones, and from the restriction of `α`.
* The hypothesis on `α` is that it respects the filtration at every index `v` with `0 ≤ (v : ℝ)`,
  as the filtered isomorphisms of the question do, so no residue characteristic is needed at the
  index `0`, unlike `LocalFieldReconstruction.EqualChar.ProP.Restriction`.
* Local-field structures on `M`, `P` and `solvableCorrespondingField α M` are instance arguments;
  on the levels of the towers, the statements use Tau Ceti's structures on finite intermediate
  fields, installed with `letI` inside the statements and the proofs, as
  `LocalFieldReconstruction.map_towerEquiv_proPFiltration` does.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
* [Serre1979] J.-P. Serre, *Local Fields*, translated by M. J. Greenberg, Graduate Texts in
  Mathematics **67**, Springer, New York (1979).
-/

@[expose] public section

noncomputable section

open IntermediateField
open scoped ValuativeRel

namespace LocalFieldReconstruction

/-! ## The class-two quotient of a subextension fixed by a closed derived subgroup -/

section Kernel

variable {E : Type*} [Field E]

/-- For `k + 2 ≤ n` and `M` fixed by `closedDerived E k`, the preimage of `closedDerived E n` in the
absolute Galois group of `M` lies in its class-two kernel: the `(k + 1)`st derived subgroup of
`Field.absoluteGaloisGroup E` lies in the commutator subgroup of the fixing subgroup of `M`, so the
`(k + 2)`nd lies in the image of the third lower central term of `Field.absoluteGaloisGroup M`, and
so in that of the class-two kernel, which is closed, being compact. -/
theorem closedDerived_comap_le_classTwoKernel (p : ℕ) {k n : ℕ} (hkn : k + 2 ≤ n)
    {M : IntermediateField E (AlgebraicClosure E)} (hM : closedDerived E k ≤ M.fixingSubgroup) :
    (closedDerived E n).comap (absoluteGaloisGroupIncl M).toMonoidHom ≤
      classTwoKernel p (Field.absoluteGaloisGroup M) := by
  set ι := (absoluteGaloisGroupIncl M).toMonoidHom
  set F : Subgroup (Field.absoluteGaloisGroup E) := M.fixingSubgroup
  have hF : ι.range = F := range_absoluteGaloisGroupIncl M
  have hmap (j : ℕ) : ((⊤ : Subgroup (Field.absoluteGaloisGroup M)).lowerCentralSeries j).map ι =
      F.lowerCentralSeries j := by
    rw [Subgroup.map_lowerCentralSeries, ← MonoidHom.range_eq_map, hF]
  have h1 : Subgroup.derivedSeries (Field.absoluteGaloisGroup E) (k + 1) ≤
      F.lowerCentralSeries 1 := by
    rw [Subgroup.derivedSeries_succ, Subgroup.lowerCentralSeries_succ,
      Subgroup.lowerCentralSeries_zero]
    have h : Subgroup.derivedSeries (Field.absoluteGaloisGroup E) k ≤ F :=
      (Subgroup.le_topologicalClosure _).trans hM
    exact Subgroup.commutator_mono h h
  have h2 : Subgroup.derivedSeries (Field.absoluteGaloisGroup E) (k + 2) ≤
      F.lowerCentralSeries 2 := by
    rw [Subgroup.derivedSeries_succ, Subgroup.lowerCentralSeries_succ]
    exact Subgroup.commutator_mono h1
      (h1.trans (Subgroup.lowerCentralSeries_antitone _ zero_le_one))
  set C := classTwoKernel p (Field.absoluteGaloisGroup M)
  have hC : IsClosed ((C.map ι : Subgroup (Field.absoluteGaloisGroup E)) :
      Set (Field.absoluteGaloisGroup E)) := by
    rw [Subgroup.coe_map]
    exact ((isClosed_classTwoKernel (p := p)).isCompact.image
      (absoluteGaloisGroupIncl M).continuous).isClosed
  have hle : closedDerived E n ≤ C.map ι :=
    (closedDerived_anti E hkn).trans (Subgroup.topologicalClosure_minimal _
      (h2.trans ((hmap 2).symm.trans_le
        (Subgroup.map_mono (lowerCentralSeries_two_le_classTwoKernel)))) hC)
  intro σ hσ
  exact (Subgroup.mem_map_iff_mem (absoluteGaloisGroupIncl_injective M)).mp (hle hσ)

end Kernel

/-! ## The isomorphism of class-two quotients -/

section Equiv

variable {E : Type*} [Field E] {n : ℕ}

variable (n) in
/-- The image in `SolvableQuotient E n` of the fixing subgroup of `M`. -/
abbrev solvableFixingSubgroup (M : IntermediateField E (AlgebraicClosure E)) :
    Subgroup (SolvableQuotient E n) :=
  (M.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup E)).map
    (QuotientGroup.mk' (closedDerived E n))

variable (n) in
/-- The absolute Galois group of `M` onto `solvableFixingSubgroup n M`: the inclusion
`absoluteGaloisGroupIncl M` followed by the quotient map. -/
def solvableFixingSubgroupMk (M : IntermediateField E (AlgebraicClosure E)) :
    Field.absoluteGaloisGroup M →ₜ* solvableFixingSubgroup n M where
  toMonoidHom := ((QuotientGroup.mk' (closedDerived E n)).comp
    (absoluteGaloisGroupIncl M).toMonoidHom).codRestrict _ fun σ ↦
      ⟨_, absoluteGaloisGroupIncl_mem_fixingSubgroup M σ, rfl⟩
  continuous_toFun :=
    (QuotientGroup.continuous_mk.comp (absoluteGaloisGroupIncl M).continuous).subtype_mk _

/-- `solvableFixingSubgroupMk n M σ` is the class of `absoluteGaloisGroupIncl M σ`. -/
@[simp]
theorem coe_solvableFixingSubgroupMk_apply (M : IntermediateField E (AlgebraicClosure E))
    (σ : Field.absoluteGaloisGroup M) :
    (solvableFixingSubgroupMk n M σ : SolvableQuotient E n) =
      QuotientGroup.mk (absoluteGaloisGroupIncl M σ) :=
  rfl

/-- `solvableFixingSubgroupMk n M` is onto, as the image of `absoluteGaloisGroupIncl M` is the
fixing subgroup of `M`. -/
theorem solvableFixingSubgroupMk_surjective (M : IntermediateField E (AlgebraicClosure E)) :
    Function.Surjective (solvableFixingSubgroupMk n M) := by
  rintro ⟨_, τ, hτ, rfl⟩
  obtain ⟨σ, hσ⟩ := (range_absoluteGaloisGroupIncl M).ge hτ
  exact ⟨σ, Subtype.ext (congrArg QuotientGroup.mk hσ)⟩

/-- `solvableFixingSubgroupMk n M` is open: a continuous surjective homomorphism from a compact
group onto a Hausdorff group is a quotient map, hence open. -/
theorem isOpenMap_solvableFixingSubgroupMk (M : IntermediateField E (AlgebraicClosure E)) :
    IsOpenMap (solvableFixingSubgroupMk n M) := by
  have hq : Topology.IsQuotientMap (solvableFixingSubgroupMk n M) :=
    ((solvableFixingSubgroupMk n M).continuous.isClosedMap).isQuotientMap
      (solvableFixingSubgroupMk n M).continuous (solvableFixingSubgroupMk_surjective M)
  exact (MonoidHom.isOpenQuotientMap_of_isQuotientMap hq).isOpenMap

/-- The kernel of `solvableFixingSubgroupMk n M` is the preimage of `closedDerived E n`. -/
theorem ker_solvableFixingSubgroupMk (M : IntermediateField E (AlgebraicClosure E)) :
    (solvableFixingSubgroupMk n M).toMonoidHom.ker =
      (closedDerived E n).comap (absoluteGaloisGroupIncl M).toMonoidHom := by
  ext σ
  rw [MonoidHom.mem_ker, Subgroup.mem_comap, ← QuotientGroup.eq_one_iff]
  exact Subtype.ext_iff

variable {α : SolvableQuotient E n ≃ₜ* SolvableQuotient E n}
  {M P : IntermediateField E (AlgebraicClosure E)}

/-- `α x` lies in `solvableFixingSubgroup n P` exactly when `x` lies in
`solvableFixingSubgroup n M`, for `α` mapping the one onto the other (`hMP`). -/
theorem apply_mem_solvableFixingSubgroup_iff
    (hMP : ((M.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup E)).map
        (QuotientGroup.mk' (closedDerived E n))).map
        (α : SolvableQuotient E n →* SolvableQuotient E n) =
      (P.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup E)).map
        (QuotientGroup.mk' (closedDerived E n)))
    (x : SolvableQuotient E n) :
    α x ∈ solvableFixingSubgroup n P ↔ x ∈ solvableFixingSubgroup n M := by
  rw [solvableFixingSubgroup, ← hMP]
  exact Subgroup.mem_map_iff_mem α.injective

/-- `α` restricted to `solvableFixingSubgroup n M`, onto `solvableFixingSubgroup n P`, its image by
`hMP`. -/
def solvableFixingSubgroupMapEquiv
    (hMP : ((M.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup E)).map
        (QuotientGroup.mk' (closedDerived E n))).map
        (α : SolvableQuotient E n →* SolvableQuotient E n) =
      (P.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup E)).map
        (QuotientGroup.mk' (closedDerived E n))) :
    solvableFixingSubgroup n M ≃ₜ* solvableFixingSubgroup n P where
  toFun x := ⟨α x.val, (apply_mem_solvableFixingSubgroup_iff hMP x.val).2 x.property⟩
  invFun y := ⟨α.symm y.val, (apply_mem_solvableFixingSubgroup_iff hMP (α.symm y.val)).1
    ((congrArg (· ∈ solvableFixingSubgroup n P) (α.apply_symm_apply y.val)).mpr y.property)⟩
  left_inv x := Subtype.ext (α.symm_apply_apply x.val)
  right_inv y := Subtype.ext (α.apply_symm_apply y.val)
  map_mul' x y := Subtype.ext (map_mul α x.val y.val)
  continuous_toFun := (α.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (α.symm.continuous.comp continuous_subtypeVal).subtype_mk _

/-- `solvableFixingSubgroupMapEquiv hMP` is `α`. -/
@[simp]
theorem coe_solvableFixingSubgroupMapEquiv_apply
    (hMP : ((M.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup E)).map
        (QuotientGroup.mk' (closedDerived E n))).map
        (α : SolvableQuotient E n →* SolvableQuotient E n) =
      (P.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup E)).map
        (QuotientGroup.mk' (closedDerived E n)))
    (x : solvableFixingSubgroup n M) :
    (solvableFixingSubgroupMapEquiv hMP x : SolvableQuotient E n) = α x :=
  rfl

variable (p : ℕ) {k : ℕ}

/-- The isomorphism of the class-two quotients of the absolute Galois groups of `M` and `P` induced
by `α`, for `k + 2 ≤ n`, `M` and `P` fixed by `closedDerived E k`, and `α` mapping the image of the
fixing subgroup of `M` in `SolvableQuotient E n` onto that of `P` (`hMP`). The class-two quotient
of the absolute Galois group of `M` is that of the image of the fixing subgroup of `M` in
`SolvableQuotient E n`, as the kernel of the projection lies in the class-two kernel
(`LocalFieldReconstruction.closedDerived_comap_le_classTwoKernel`), and `α` maps that image onto the
image for `P`. -/
def classTwoEquiv (hkn : k + 2 ≤ n) (hM : closedDerived E k ≤ M.fixingSubgroup)
    (hP : closedDerived E k ≤ P.fixingSubgroup)
    (hMP : ((M.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup E)).map
        (QuotientGroup.mk' (closedDerived E n))).map
        (α : SolvableQuotient E n →* SolvableQuotient E n) =
      (P.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup E)).map
        (QuotientGroup.mk' (closedDerived E n))) :
    ClassTwoQuotient M p ≃ₜ* ClassTwoQuotient P p :=
  (classTwoQuotientEquivOfSurjective (solvableFixingSubgroupMk n M)
    (solvableFixingSubgroupMk_surjective M) (isOpenMap_solvableFixingSubgroupMk M)
    ((ker_solvableFixingSubgroupMk M).trans_le
      (closedDerived_comap_le_classTwoKernel p hkn hM))).trans
  (((solvableFixingSubgroupMapEquiv hMP).quotientCongr _ _
      (map_classTwoKernel (p := p) (solvableFixingSubgroupMapEquiv hMP))).trans
    (classTwoQuotientEquivOfSurjective (solvableFixingSubgroupMk n P)
      (solvableFixingSubgroupMk_surjective P) (isOpenMap_solvableFixingSubgroupMk P)
      ((ker_solvableFixingSubgroupMk P).trans_le
        (closedDerived_comap_le_classTwoKernel p hkn hP))).symm)

/-- `classTwoEquiv p hkn hM hP hMP` maps the class of `σ` to the class of `σ'` when `α` maps the
image of `absoluteGaloisGroupIncl M σ` in `SolvableQuotient E n` to that of
`absoluteGaloisGroupIncl P σ'`. -/
theorem classTwoEquiv_mk (hkn : k + 2 ≤ n) (hM : closedDerived E k ≤ M.fixingSubgroup)
    (hP : closedDerived E k ≤ P.fixingSubgroup)
    (hMP : ((M.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup E)).map
        (QuotientGroup.mk' (closedDerived E n))).map
        (α : SolvableQuotient E n →* SolvableQuotient E n) =
      (P.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup E)).map
        (QuotientGroup.mk' (closedDerived E n)))
    {σ : Field.absoluteGaloisGroup M} {σ' : Field.absoluteGaloisGroup P}
    (h : α (QuotientGroup.mk (absoluteGaloisGroupIncl M σ)) =
      QuotientGroup.mk (absoluteGaloisGroupIncl P σ')) :
    classTwoEquiv p hkn hM hP hMP (QuotientGroup.mk σ) = QuotientGroup.mk σ' := by
  rw [classTwoEquiv, ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.trans_apply,
    classTwoQuotientEquivOfSurjective_mk, ContinuousMulEquiv.symm_apply_eq,
    classTwoQuotientEquivOfSurjective_mk]
  exact (ContinuousMulEquiv.quotientCongr_mk _ _ _ _ _).trans
    (congrArg QuotientGroup.mk (Subtype.ext h))

end Equiv

/-! ## Naturality of the transposes -/

section Naturality

variable {E : Type*} [Field E] (p : ℕ) [Fact p.Prime] [CharP E p] {n k : ℕ}
  {α : SolvableQuotient E n ≃ₜ* SolvableQuotient E n}

/-- For a field homomorphism `ρ : M →+* M'` that is the restriction of `τ`, every `σ` in the
absolute Galois group of `M'` has a conjugate by `τ` in that of `M`. -/
private theorem exists_absoluteGaloisGroupIncl_eq_conj
    {M M' : IntermediateField E (AlgebraicClosure E)} (τ : Field.absoluteGaloisGroup E)
    {ρ : M →+* M'} (hρ : ∀ x : M, (ρ x : AlgebraicClosure E) = galoisAut τ x)
    (σ : Field.absoluteGaloisGroup M') :
    ∃ σ' : Field.absoluteGaloisGroup M,
      absoluteGaloisGroupIncl M σ' = τ⁻¹ * absoluteGaloisGroupIncl M' σ * τ := by
  have hmem : τ⁻¹ * absoluteGaloisGroupIncl M' σ * τ ∈ M.fixingSubgroup := by
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun m hm ↦ ?_
    change galoisAut (τ⁻¹ * absoluteGaloisGroupIncl M' σ * τ) m = m
    have h1 : galoisAut τ m = (ρ ⟨m, hm⟩ : AlgebraicClosure E) := (hρ ⟨m, hm⟩).symm
    have h2 : galoisAut (absoluteGaloisGroupIncl M' σ) (ρ ⟨m, hm⟩ : AlgebraicClosure E) =
        (ρ ⟨m, hm⟩ : AlgebraicClosure E) :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp
        (absoluteGaloisGroupIncl_mem_fixingSubgroup M' σ) _ (ρ ⟨m, hm⟩).property
    calc galoisAut (τ⁻¹ * absoluteGaloisGroupIncl M' σ * τ) m
        = galoisAut τ⁻¹ (galoisAut (absoluteGaloisGroupIncl M' σ) (galoisAut τ m)) := rfl
      _ = galoisAut (τ⁻¹ * τ) m := by rw [h1, h2, ← h1]; rfl
      _ = m := by rw [inv_mul_cancel]; rfl
  obtain ⟨σ', hσ'⟩ := (range_absoluteGaloisGroupIncl M).ge hmem
  exact ⟨σ', hσ'⟩

/-- Every `σ` in the absolute Galois group of `M` has an element `σ'` of that of `P` with
`α` mapping the image of `absoluteGaloisGroupIncl M σ` to that of `absoluteGaloisGroupIncl P σ'`,
for `α` mapping the image of the fixing subgroup of `M` onto that of `P` (`hMP`). -/
theorem exists_apply_mk_absoluteGaloisGroupIncl_eq {M P : IntermediateField E (AlgebraicClosure E)}
    (hMP : ((M.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup E)).map
        (QuotientGroup.mk' (closedDerived E n))).map
        (α : SolvableQuotient E n →* SolvableQuotient E n) =
      (P.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup E)).map
        (QuotientGroup.mk' (closedDerived E n)))
    (σ : Field.absoluteGaloisGroup M) :
    ∃ σ' : Field.absoluteGaloisGroup P, α (QuotientGroup.mk (absoluteGaloisGroupIncl M σ)) =
      QuotientGroup.mk (absoluteGaloisGroupIncl P σ') := by
  obtain ⟨σ', hσ'⟩ := solvableFixingSubgroupMk_surjective P
    (solvableFixingSubgroupMapEquiv hMP (solvableFixingSubgroupMk n M σ))
  exact ⟨σ', (congrArg Subtype.val hσ').symm⟩

/-- Let `M`, `P`, `M'`, `P'` be fixed by `closedDerived E k`, for `k + 2 ≤ n`, with `α` mapping the
image of the fixing subgroup of `M` in `SolvableQuotient E n` onto that of `P` (`hMP`), and that of
`M'` onto that of `P'` (`hM'P'`). Let `ρ : M →+* M'` and `ρ' : P →+* P'` be restrictions of `τ` and
`τ'` (`hρ`, `hρ'`), where `α` sends the class of `τ` to that of `τ'` (`hτ`). Then the transposes of
the isomorphisms of class-two quotients induced by `α` commute with the maps induced by `ρ` and `ρ'`
on Artin–Schreier quotients: this is the transpose of the fact that `α` turns conjugation by the
class of `τ` into conjugation by that of `τ'`. -/
theorem classTwoTranspose_comp_map_eq_map_comp (hkn : k + 2 ≤ n)
    {M P M' P' : IntermediateField E (AlgebraicClosure E)}
    (hM : closedDerived E k ≤ M.fixingSubgroup) (hP : closedDerived E k ≤ P.fixingSubgroup)
    (hMP : ((M.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup E)).map
        (QuotientGroup.mk' (closedDerived E n))).map
        (α : SolvableQuotient E n →* SolvableQuotient E n) =
      (P.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup E)).map
        (QuotientGroup.mk' (closedDerived E n)))
    (hM' : closedDerived E k ≤ M'.fixingSubgroup) (hP' : closedDerived E k ≤ P'.fixingSubgroup)
    (hM'P' : ((M'.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup E)).map
        (QuotientGroup.mk' (closedDerived E n))).map
        (α : SolvableQuotient E n →* SolvableQuotient E n) =
      (P'.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup E)).map
        (QuotientGroup.mk' (closedDerived E n)))
    {τ τ' : Field.absoluteGaloisGroup E}
    (hτ : α (QuotientGroup.mk τ) = QuotientGroup.mk τ') {ρ : M →+* M'}
    (hρ : ∀ x : M, (ρ x : AlgebraicClosure E) = galoisAut τ x) {ρ' : P →+* P'}
    (hρ' : ∀ x : P, (ρ' x : AlgebraicClosure E) = galoisAut τ' x) :
    classTwoTranspose p (classTwoEquiv p hkn hM' hP' hM'P').toContinuousMonoidHom ∘ₗ
        ArtinSchreierQuotient.map p ρ' =
      ArtinSchreierQuotient.map p ρ ∘ₗ
        classTwoTranspose p (classTwoEquiv p hkn hM hP hMP).toContinuousMonoidHom :=
  LinearMap.ext fun q ↦ eq_of_forall_classTwoChar_eq p fun γ ↦ by
    induction γ using QuotientGroup.induction_on with
    | H σ =>
      -- step 1: the images of `σ` and of its conjugate by `τ` under the two isomorphisms
      obtain ⟨σ₁, hσ₁⟩ := exists_apply_mk_absoluteGaloisGroupIncl_eq hM'P' σ
      obtain ⟨σ', hσ'⟩ := exists_absoluteGaloisGroupIncl_eq_conj τ hρ σ
      obtain ⟨σ₁', hσ₁'⟩ := exists_absoluteGaloisGroupIncl_eq_conj τ' hρ' σ₁
      have he' : classTwoEquiv p hkn hM' hP' hM'P' (QuotientGroup.mk σ) = QuotientGroup.mk σ₁ :=
        classTwoEquiv_mk p hkn hM' hP' hM'P' hσ₁
      have he : classTwoEquiv p hkn hM hP hMP (QuotientGroup.mk σ') = QuotientGroup.mk σ₁' := by
        refine classTwoEquiv_mk p hkn hM hP hMP ?_
        rw [hσ', hσ₁', QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
          QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, map_mul, map_mul,
          map_inv, hτ, hσ₁]
      -- step 2: the map induced by `ρ` is the transpose of conjugation by `τ`
      have hconj (q : ArtinSchreierQuotient M p) :
          (classTwoChar p (QuotientGroup.mk σ)).toAdd (ArtinSchreierQuotient.map p ρ q) =
            (classTwoChar p (QuotientGroup.mk σ')).toAdd q := by
        obtain ⟨y, rfl⟩ := ArtinSchreierQuotient.mk_surjective p q
        rw [ArtinSchreierQuotient.map_mk, classTwoChar_mk, classTwoChar_mk,
          artinSchreierChar_apply_mk, artinSchreierChar_apply_mk,
          artinSchreierCharacter_map_eq τ hρ y hσ']
      obtain ⟨x, rfl⟩ := ArtinSchreierQuotient.mk_surjective p q
      rw [LinearMap.comp_apply, LinearMap.comp_apply, classTwoChar_transpose,
        ContinuousMulEquiv.coe_toContinuousMonoidHom, he', hconj, classTwoChar_transpose,
        ContinuousMulEquiv.coe_toContinuousMonoidHom, he, ArtinSchreierQuotient.map_mk,
        classTwoChar_mk, classTwoChar_mk, artinSchreierChar_apply_mk, artinSchreierChar_apply_mk,
        artinSchreierCharacter_map_eq τ' hρ' x hσ₁']

end Naturality

/-! ## The Galois groups of finite Galois subextensions -/

section GaloisGroup

variable {E : Type*} [Field E] {n : ℕ} {α : SolvableQuotient E n ≃ₜ* SolvableQuotient E n}
  {M P : IntermediateField E (AlgebraicClosure E)}

variable (n) in
/-- The restriction to a normal intermediate field `M` fixed by `closedDerived E n`, as a
homomorphism from `SolvableQuotient E n`. -/
def solvableRestrictNormalHom (M : IntermediateField E (AlgebraicClosure E)) [Normal E M]
    (hM : closedDerived E n ≤ M.fixingSubgroup) : SolvableQuotient E n →* (M ≃ₐ[E] M) :=
  QuotientGroup.lift _
    (AlgEquiv.restrictNormalHom M : Field.absoluteGaloisGroup E →* (M ≃ₐ[E] M))
    (hM.trans M.restrictNormalHom_ker.ge)

/-- `solvableRestrictNormalHom n M hM` sends the class of `σ` to the restriction of `σ` to `M`. -/
@[simp]
theorem solvableRestrictNormalHom_mk [Normal E M] (hM : closedDerived E n ≤ M.fixingSubgroup)
    (σ : Field.absoluteGaloisGroup E) :
    solvableRestrictNormalHom n M hM (QuotientGroup.mk σ) = AlgEquiv.restrictNormalHom M σ :=
  rfl

/-- `solvableRestrictNormalHom n M hM` is onto. -/
theorem solvableRestrictNormalHom_surjective [Normal E M]
    (hM : closedDerived E n ≤ M.fixingSubgroup) :
    Function.Surjective (solvableRestrictNormalHom n M hM) := fun g ↦ by
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := M) (AlgebraicClosure E) g
  exact ⟨QuotientGroup.mk σ, rfl⟩

/-- The kernel of `solvableRestrictNormalHom n M hM` is `solvableFixingSubgroup n M`. -/
theorem ker_solvableRestrictNormalHom [Normal E M] (hM : closedDerived E n ≤ M.fixingSubgroup) :
    (solvableRestrictNormalHom n M hM).ker = solvableFixingSubgroup n M := by
  ext x
  induction x using QuotientGroup.induction_on with
  | H σ =>
    refine (MonoidHom.mem_ker.trans (MonoidHom.mem_ker.symm.trans
      (SetLike.ext_iff.1 M.restrictNormalHom_ker σ))).trans ?_
    have h := Subgroup.comap_map_eq (QuotientGroup.mk' (closedDerived E n))
      (M.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup E))
    rw [QuotientGroup.ker_mk', sup_eq_left.mpr hM] at h
    exact (SetLike.ext_iff.1 h σ).symm

/-- The isomorphism of the Galois groups of `M` and `P` over `E` induced by `α`, for `M` and `P`
normal over `E` and fixed by `closedDerived E n`, with `α` mapping the image of the fixing subgroup
of `M` in `SolvableQuotient E n` onto that of `P` (`hMP`): the Galois groups are the quotients of
`SolvableQuotient E n` by these images. -/
def solvableGaloisGroupEquiv [Normal E M] [Normal E P] (hM : closedDerived E n ≤ M.fixingSubgroup)
    (hP : closedDerived E n ≤ P.fixingSubgroup)
    (hMP : ((M.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup E)).map
        (QuotientGroup.mk' (closedDerived E n))).map
        (α : SolvableQuotient E n →* SolvableQuotient E n) =
      (P.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup E)).map
        (QuotientGroup.mk' (closedDerived E n))) :
    (M ≃ₐ[E] M) ≃* (P ≃ₐ[E] P) :=
  (QuotientGroup.quotientKerEquivOfSurjective _
      (solvableRestrictNormalHom_surjective hM)).symm.trans
    ((QuotientGroup.congr _ _ (α : SolvableQuotient E n ≃* SolvableQuotient E n) (by
        rw [ker_solvableRestrictNormalHom, ker_solvableRestrictNormalHom]
        exact hMP)).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ (solvableRestrictNormalHom_surjective hP)))

/-- `solvableGaloisGroupEquiv hM hP hMP` maps the restriction of `x` to `M` to the restriction of
`α x` to `P`. -/
theorem solvableGaloisGroupEquiv_solvableRestrictNormalHom [Normal E M] [Normal E P]
    (hM : closedDerived E n ≤ M.fixingSubgroup) (hP : closedDerived E n ≤ P.fixingSubgroup)
    (hMP : ((M.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup E)).map
        (QuotientGroup.mk' (closedDerived E n))).map
        (α : SolvableQuotient E n →* SolvableQuotient E n) =
      (P.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup E)).map
        (QuotientGroup.mk' (closedDerived E n)))
    (x : SolvableQuotient E n) :
    solvableGaloisGroupEquiv hM hP hMP (solvableRestrictNormalHom n M hM x) =
      solvableRestrictNormalHom n P hP (α x) := by
  have h : (QuotientGroup.quotientKerEquivOfSurjective _
      (solvableRestrictNormalHom_surjective hM)).symm (solvableRestrictNormalHom n M hM x) =
        QuotientGroup.mk x :=
    (MulEquiv.symm_apply_eq _).2 rfl
  rw [solvableGaloisGroupEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply, h]
  rfl

end GaloisGroup

/-! ## Compatibility with the ramification filtrations -/

section Filtration

open TauCeti TauCeti.LocalFieldsRamification

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  {n : ℕ} {α : SolvableQuotient E n ≃ₜ* SolvableQuotient E n}
  {M P : IntermediateField E (AlgebraicClosure E)} [FiniteDimensional E M] [IsGalois E M]
  [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M] [ValuativeExtension E M]
  [FiniteDimensional E P] [IsGalois E P] [ValuativeRel P] [TopologicalSpace P]
  [IsNonarchimedeanLocalField P] [ValuativeExtension E P]

variable (n) in
/-- `solvableRestrictNormalHom n M hM` maps `solvableFiltration E n v` onto the upper ramification
group of `M` over `E` of index `v` ([Serre 1979, Chap. IV, §3, Prop. 14][Serre1979]). -/
theorem map_solvableRestrictNormalHom_solvableFiltration
    (hM : closedDerived E n ≤ M.fixingSubgroup) (v : RamificationIndexDomain) :
    (solvableFiltration E n v).map (solvableRestrictNormalHom n M hM) =
      upperRamificationGroup E M v := by
  rw [solvableFiltration, Subgroup.map_map]
  exact map_restrictNormalHom_localAbsoluteUpperRamificationGroup M v

variable (hM : closedDerived E n ≤ M.fixingSubgroup) (hP : closedDerived E n ≤ P.fixingSubgroup)
  (hMP : ((M.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup E)).map
      (QuotientGroup.mk' (closedDerived E n))).map
      (α : SolvableQuotient E n →* SolvableQuotient E n) =
    (P.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup E)).map
      (QuotientGroup.mk' (closedDerived E n)))
  (hα : ∀ v : RamificationIndexDomain, 0 ≤ (v : ℝ) →
    (solvableFiltration E n v).map (α : SolvableQuotient E n →* SolvableQuotient E n) =
      solvableFiltration E n v)
include hM hP hMP hα

/-- For `α` respecting the filtration, `solvableGaloisGroupEquiv hM hP hMP` maps the upper
ramification group of `M` over `E` of every index `v` with `0 ≤ (v : ℝ)` onto that of `P`. -/
theorem map_solvableGaloisGroupEquiv_upperRamificationGroup (v : RamificationIndexDomain)
    (hv : 0 ≤ (v : ℝ)) :
    (upperRamificationGroup E M v).map
        (solvableGaloisGroupEquiv hM hP hMP : (M ≃ₐ[E] M) →* (P ≃ₐ[E] P)) =
      upperRamificationGroup E P v := by
  have hc : (solvableGaloisGroupEquiv hM hP hMP : (M ≃ₐ[E] M) →* (P ≃ₐ[E] P)).comp
      (solvableRestrictNormalHom n M hM) = (solvableRestrictNormalHom n P hP).comp
        (α : SolvableQuotient E n →* SolvableQuotient E n) :=
    MonoidHom.ext fun x ↦ solvableGaloisGroupEquiv_solvableRestrictNormalHom hM hP hMP x
  rw [← map_solvableRestrictNormalHom_solvableFiltration n hM,
    ← map_solvableRestrictNormalHom_solvableFiltration n hP, Subgroup.map_map, hc,
    ← Subgroup.map_map, hα v hv]

/-- For `α` respecting the filtration, the upper ramification groups of `P` and of `M` over `E` of
every index `v` with `0 ≤ (v : ℝ)` have the same order. -/
theorem natCard_upperRamificationGroup_eq_of_solvable (v : RamificationIndexDomain)
    (hv : 0 ≤ (v : ℝ)) :
    Nat.card (upperRamificationGroup E P v) = Nat.card (upperRamificationGroup E M v) := by
  rw [← map_solvableGaloisGroupEquiv_upperRamificationGroup hM hP hMP hα v hv]
  exact Nat.card_congr ((upperRamificationGroup E M v).equivMapOfInjective _
    (solvableGaloisGroupEquiv hM hP hMP).injective).toEquiv.symm

/-- For `α` respecting the filtration, `M` and `P` have the same Herbrand function over `E`, which
the orders of the upper ramification groups determine
([Serre 1979, Chap. IV, §3, p.74][Serre1979]). -/
theorem herbrand_eq_of_solvable : herbrand E M = herbrand E P :=
  herbrand_eq_of_natCard_upperRamificationGroup_eq E M E P
    fun v hv ↦ (natCard_upperRamificationGroup_eq_of_solvable hM hP hMP hα v hv).symm

/-- For `α` respecting the filtration, `P` has the ramification index of `M` over `E`: both are the
order of the upper ramification group of index `0`, the inertia group. -/
theorem ramificationIndex_eq_of_solvable :
    TauCeti.ramificationIndex E P = TauCeti.ramificationIndex E M := by
  rw [← natCard_lowerRamificationGroup_zero E P, ← natCard_lowerRamificationGroup_zero E M,
    ← upperRamificationGroup_zero, ← upperRamificationGroup_zero]
  exact natCard_upperRamificationGroup_eq_of_solvable hM hP hMP hα _ le_rfl

omit [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [ValuativeRel M]
  [TopologicalSpace M] [IsNonarchimedeanLocalField M] [ValuativeExtension E M] [ValuativeRel P]
  [TopologicalSpace P] [IsNonarchimedeanLocalField P] [ValuativeExtension E P] hα in
/-- `P` has the degree of `M` over `E`: their Galois groups are isomorphic. -/
theorem finrank_eq_of_solvable : Module.finrank E P = Module.finrank E M := by
  rw [← IsGalois.card_aut_eq_finrank, ← IsGalois.card_aut_eq_finrank]
  exact Nat.card_congr (solvableGaloisGroupEquiv hM hP hMP).toEquiv.symm

/-- For `α` respecting the filtration, `P` has the inertia degree of `M` over `E`, as it has the
same ramification index and degree. -/
theorem inertiaDegree_eq_of_solvable :
    TauCeti.inertiaDegree E P = TauCeti.inertiaDegree E M := by
  have h := ramificationIndex_mul_inertiaDegree E P
  rw [ramificationIndex_eq_of_solvable hM hP hMP hα, finrank_eq_of_solvable hM hP hMP,
    ← ramificationIndex_mul_inertiaDegree E M] at h
  exact Nat.eq_of_mul_eq_mul_left (TauCeti.ramificationIndex_pos (K := E) (L := M)) h

/-- For `α` respecting the filtration, the residue fields of `P` and of `M` have the same number of
elements, the two fields having the same inertia degree over `E`. -/
theorem natCard_residueField_eq_of_solvable : Nat.card 𝓀[P] = Nat.card 𝓀[M] := by
  rw [TauCeti.natCard_residueField E P, TauCeti.natCard_residueField E M,
    inertiaDegree_eq_of_solvable hM hP hMP hα]

end Filtration

/-! ## The filtrations of the class-two quotients -/

section ClassTwoFiltration

open TauCeti TauCeti.LocalFieldsRamification

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  {n : ℕ} {α : SolvableQuotient E n ≃ₜ* SolvableQuotient E n}
  {M P : IntermediateField E (AlgebraicClosure E)} [FiniteDimensional E M] [IsGalois E M]
  [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M] [ValuativeExtension E M]
  [FiniteDimensional E P] [IsGalois E P] [ValuativeRel P] [TopologicalSpace P]
  [IsNonarchimedeanLocalField P] [ValuativeExtension E P]

omit [IsGalois E P] [ValuativeRel P] [TopologicalSpace P] [IsNonarchimedeanLocalField P]
  [ValuativeExtension E P] [FiniteDimensional E P] in
variable (n) in
/-- For `M` fixed by `closedDerived E n`, the image in `SolvableQuotient E n` of the upper
ramification group of `M` of index `u` under `absoluteGaloisGroupIncl M` is the part in the image of
the fixing subgroup of `M` of `solvableFiltration E n (herbrand E M u)`. -/
theorem map_absoluteGaloisGroupIncl_localAbsoluteUpperRamificationGroup_mk
    (hM : closedDerived E n ≤ M.fixingSubgroup) (u : RamificationIndexDomain) :
    (localAbsoluteUpperRamificationGroup M u).map ((QuotientGroup.mk' (closedDerived E n)).comp
        (absoluteGaloisGroupIncl M).toMonoidHom) =
      solvableFixingSubgroup n M ⊓ solvableFiltration E n (herbrand E M u) := by
  rw [← Subgroup.map_map]
  refine (congrArg (Subgroup.map (QuotientGroup.mk' (closedDerived E n)))
    (map_absoluteGaloisGroupIncl_localAbsoluteUpperRamificationGroup M u)).trans ?_
  exact Subgroup.map_inf_of_ker_le ((QuotientGroup.ker_mk' _).trans_le hM)

omit [IsGalois E M] [IsGalois E P] [FiniteDimensional E M] [FiniteDimensional E P]
  [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M] [ValuativeExtension E M]
  [ValuativeRel P] [TopologicalSpace P] [IsNonarchimedeanLocalField P]
  [ValuativeExtension E P] in
/-- The Herbrand function of a finite Galois extension is nonnegative at nonnegative indices. -/
private theorem coe_herbrand_nonneg (L : IntermediateField E (AlgebraicClosure E))
    [FiniteDimensional E L] [IsGalois E L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [ValuativeExtension E L] {u : RamificationIndexDomain}
    (hu : 0 ≤ (u : ℝ)) : 0 ≤ (herbrand E L u : ℝ) := by
  have h := (herbrand_strictMono E L).monotone
    (show (⟨0, by norm_num⟩ : RamificationIndexDomain) ≤ u from hu)
  rwa [herbrand_of_coe_le_zero E L le_rfl] at h

variable (p : ℕ) {k : ℕ}

/-- For `k + 2 ≤ n`, `M` and `P` finite Galois over `E` and fixed by `closedDerived E k`, `α`
mapping the image of the fixing subgroup of `M` in `SolvableQuotient E n` onto that of `P` (`hMP`)
and respecting the filtration (`hα`), `classTwoEquiv p hkn hM hP hMP` maps the filtration of
`ClassTwoQuotient M p` at every positive index `v` onto that of `ClassTwoQuotient P p`. In
`SolvableQuotient E n`, the upper ramification group of `M` of index `v` has image the part in the
image of the fixing subgroup of `M` of the filtration at `herbrand E M v`, and likewise for `P`,
with the same Herbrand function (`LocalFieldReconstruction.herbrand_eq_of_solvable`); `α` maps the
one onto the other. -/
theorem map_classTwoEquiv_classTwoFiltration (hkn : k + 2 ≤ n)
    (hM : closedDerived E k ≤ M.fixingSubgroup) (hP : closedDerived E k ≤ P.fixingSubgroup)
    (hMP : ((M.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup E)).map
        (QuotientGroup.mk' (closedDerived E n))).map
        (α : SolvableQuotient E n →* SolvableQuotient E n) =
      (P.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup E)).map
        (QuotientGroup.mk' (closedDerived E n)))
    (hα : ∀ v : RamificationIndexDomain, 0 ≤ (v : ℝ) →
      (solvableFiltration E n v).map (α : SolvableQuotient E n →* SolvableQuotient E n) =
        solvableFiltration E n v)
    (v : RamificationIndexDomain) (hv : 0 < (v : ℝ)) :
    (classTwoFiltration M p v).map
        (classTwoEquiv p hkn hM hP hMP : ClassTwoQuotient M p →* ClassTwoQuotient P p) =
      classTwoFiltration P p v := by
  -- step 1: `α` maps the image of the filtration of `M` onto that of `P`
  have hkn' : k ≤ n := by omega
  have hMn := (closedDerived_anti E hkn').trans hM
  have hPn := (closedDerived_anti E hkn').trans hP
  have key : ((localAbsoluteUpperRamificationGroup M v).map
      ((QuotientGroup.mk' (closedDerived E n)).comp
        (absoluteGaloisGroupIncl M).toMonoidHom)).map
        (α : SolvableQuotient E n →* SolvableQuotient E n) =
      (localAbsoluteUpperRamificationGroup P v).map
        ((QuotientGroup.mk' (closedDerived E n)).comp (absoluteGaloisGroupIncl P).toMonoidHom) := by
    rw [map_absoluteGaloisGroupIncl_localAbsoluteUpperRamificationGroup_mk n hMn,
      map_absoluteGaloisGroupIncl_localAbsoluteUpperRamificationGroup_mk n hPn,
      Subgroup.map_inf_eq _ _ _ α.injective, hMP, hα _ (coe_herbrand_nonneg M hv.le),
      herbrand_eq_of_solvable hMn hPn hMP hα]
  -- step 2: read through `classTwoEquiv_mk`
  ext y
  constructor
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    have hmem : α (QuotientGroup.mk (absoluteGaloisGroupIncl M σ)) ∈
        (localAbsoluteUpperRamificationGroup P v).map
          ((QuotientGroup.mk' (closedDerived E n)).comp
            (absoluteGaloisGroupIncl P).toMonoidHom) :=
      key ▸ ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    obtain ⟨σ', hσ', heq⟩ := hmem
    exact ⟨σ', hσ', (classTwoEquiv_mk p hkn hM hP hMP heq.symm).symm⟩
  · rintro ⟨σ', hσ', rfl⟩
    have hmem : (QuotientGroup.mk (absoluteGaloisGroupIncl P σ') : SolvableQuotient E n) ∈
        ((localAbsoluteUpperRamificationGroup M v).map
          ((QuotientGroup.mk' (closedDerived E n)).comp
            (absoluteGaloisGroupIncl M).toMonoidHom)).map
          (α : SolvableQuotient E n →* SolvableQuotient E n) :=
      key.symm ▸ ⟨σ', hσ', rfl⟩
    obtain ⟨_, ⟨σ, hσ, rfl⟩, heq⟩ := hmem
    exact ⟨QuotientGroup.mk σ, ⟨σ, hσ, rfl⟩, classTwoEquiv_mk p hkn hM hP hMP heq⟩

end ClassTwoFiltration

/-! ## The unramified towers -/

section Unramified

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

/-- The closure of the commutator subgroup of `Field.absoluteGaloisGroup E` fixes every unramified
extension `TauCeti.unramifiedExtension E (AlgebraicClosure E) f`: every element of
`Field.absoluteGaloisGroup E` acts on the roots of `X ^ Nat.card 𝓀[E] ^ f - X` as a power of the
Frobenius `x ↦ x ^ Nat.card 𝓀[E]`, so every commutator fixes them. -/
theorem closedDerived_one_le_fixingSubgroup_unramifiedExtension (f : ℕ) :
    closedDerived E 1 ≤ (TauCeti.unramifiedExtension E (AlgebraicClosure E) f).fixingSubgroup := by
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · rw [TauCeti.unramifiedExtension_zero, fixingSubgroup_bot]
    exact le_top
  refine Subgroup.topologicalClosure_minimal _ ?_
    (fixingSubgroup_isClosed_of_isAlgebraic _)
  rw [Subgroup.derivedSeries_one, commutator_def]
  refine Subgroup.commutator_le.mpr fun σ _ τ _ ↦ ?_
  -- step 1: the commutator fixes the roots of `X ^ Nat.card 𝓀[E] ^ f - X`
  have hfix (x : AlgebraicClosure E) (hx : x ^ Nat.card 𝓀[E] ^ f = x) :
      galoisAut (σ * τ * σ⁻¹ * τ⁻¹) x = x := by
    obtain ⟨a, -, ha⟩ :=
      TauCeti.exists_lt_forall_apply_eq_pow_natCard_pow_of_pow_natCard_pow_eq_self
        hf.ne' (galoisAut σ)
    obtain ⟨b, -, hb⟩ :=
      TauCeti.exists_lt_forall_apply_eq_pow_natCard_pow_of_pow_natCard_pow_eq_self
        hf.ne' (galoisAut τ)
    obtain ⟨a', -, ha'⟩ :=
      TauCeti.exists_lt_forall_apply_eq_pow_natCard_pow_of_pow_natCard_pow_eq_self
        hf.ne' (galoisAut σ⁻¹)
    obtain ⟨b', -, hb'⟩ :=
      TauCeti.exists_lt_forall_apply_eq_pow_natCard_pow_of_pow_natCard_pow_eq_self
        hf.ne' (galoisAut τ⁻¹)
    have hσ : x ^ (Nat.card 𝓀[E] ^ a * Nat.card 𝓀[E] ^ a') = x := by
      have h : galoisAut σ (galoisAut σ⁻¹ x) = x := by
        change galoisAut (σ * σ⁻¹) x = x
        rw [mul_inv_cancel]
        rfl
      rwa [ha' x hx, map_pow, ha x hx, ← pow_mul] at h
    have hτ : x ^ (Nat.card 𝓀[E] ^ b * Nat.card 𝓀[E] ^ b') = x := by
      have h : galoisAut τ (galoisAut τ⁻¹ x) = x := by
        change galoisAut (τ * τ⁻¹) x = x
        rw [mul_inv_cancel]
        rfl
      rwa [hb' x hx, map_pow, hb x hx, ← pow_mul] at h
    change galoisAut σ (galoisAut τ (galoisAut σ⁻¹ (galoisAut τ⁻¹ x))) = x
    simp only [map_pow, hb' x hx, ha' x hx, hb x hx, ha x hx, ← pow_mul]
    rw [show Nat.card 𝓀[E] ^ a * (Nat.card 𝓀[E] ^ b * (Nat.card 𝓀[E] ^ a' * Nat.card 𝓀[E] ^ b')) =
      Nat.card 𝓀[E] ^ a * Nat.card 𝓀[E] ^ a' * (Nat.card 𝓀[E] ^ b * Nat.card 𝓀[E] ^ b') by ring,
      pow_mul, hσ, hτ]
  -- step 2: so it fixes the field they generate
  have hle : TauCeti.unramifiedExtension E (AlgebraicClosure E) f ≤
      fixedField (Subgroup.zpowers (galoisAut (σ * τ * σ⁻¹ * τ⁻¹))) :=
    TauCeti.unramifiedExtension_le_iff.mpr fun x hx ↦
      (mem_fixedField_zpowers_iff _ x).mpr (hfix x (by
        simp only [Polynomial.mem_rootSet, map_sub, map_pow, Polynomial.aeval_X,
          sub_eq_zero] at hx
        exact hx.2))
  rw [commutatorElement_def]
  exact (mem_fixingSubgroup_iff _ _).mpr fun y hy ↦ (mem_fixedField_zpowers_iff _ y).mp (hle hy)

/-- For `1 ≤ k` and `M` fixed by `closedDerived E k`, every level `unramifiedTower M p s` of the
unramified tower of `M` is fixed by `closedDerived E k`: it is the compositum of `M` with an
unramified extension of `E`, which `closedDerived E 1` fixes. -/
theorem closedDerived_le_fixingSubgroup_unramifiedTower {k : ℕ} (hk : 1 ≤ k)
    {M : IntermediateField E (AlgebraicClosure E)} [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M] [ValuativeExtension E M] (p : ℕ) [Fact p.Prime]
    (hM : closedDerived E k ≤ M.fixingSubgroup) (s : ℕ) :
    closedDerived E k ≤ (unramifiedTower M p s).fixingSubgroup := by
  rw [unramifiedTower_eq_sup, fixingSubgroup_sup]
  exact le_inf hM ((closedDerived_anti E hk).trans
    (closedDerived_one_le_fixingSubgroup_unramifiedExtension _))

end Unramified

/-! ## The towers matched by `α` -/

section Tower

open TauCeti.LocalFieldsRamification

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  (p : ℕ) [Fact p.Prime] [CharP E p] {n : ℕ} {α : SolvableQuotient E n ≃ₜ* SolvableQuotient E n}
  (hα : ∀ v : RamificationIndexDomain, 0 ≤ (v : ℝ) →
    (solvableFiltration E n v).map (α : SolvableQuotient E n →* SolvableQuotient E n) =
      solvableFiltration E n v)
  (M : IntermediateField E (AlgebraicClosure E)) [FiniteDimensional E M] [IsGalois E M]
  [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M] [ValuativeExtension E M]
  [ValuativeRel (solvableCorrespondingField α M)]
  [TopologicalSpace (solvableCorrespondingField α M)]
  [IsNonarchimedeanLocalField (solvableCorrespondingField α M)]
  [ValuativeExtension E (solvableCorrespondingField α M)]
  {k : ℕ}

include hα in
/-- For `1 ≤ k ≤ n`, `M` finite Galois over `E` and fixed by `closedDerived E k`, and `α`
respecting the filtration (`hα`), the field corresponding under `α` to the level `s` of the
unramified tower of `M` is the level `s` of the unramified tower of
`solvableCorrespondingField α M`: it contains `solvableCorrespondingField α M`, and has the inertia
degree and the degree over `E` of that level. -/
theorem solvableCorrespondingField_unramifiedTower (hk : 1 ≤ k) (hkn : k ≤ n)
    (hM : closedDerived E k ≤ M.fixingSubgroup) (s : ℕ) :
    solvableCorrespondingField α (unramifiedTower M p s) =
      unramifiedTower (solvableCorrespondingField α M) p s := by
  have hMn := (closedDerived_anti E hkn).trans hM
  have hMs := (closedDerived_anti E hkn).trans
    (closedDerived_le_fixingSubgroup_unramifiedTower hk p hM s)
  have hP := closedDerived_le_fixingSubgroup_solvableCorrespondingField_self α M
  have hL := closedDerived_le_fixingSubgroup_solvableCorrespondingField_self α
    (unramifiedTower M p s)
  let := TauCeti.finiteIntermediateFieldValuativeRel E _ (unramifiedTower M p s)
  let := TauCeti.finiteIntermediateFieldTopology E _ (unramifiedTower M p s)
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _ (unramifiedTower M p s)
  have := TauCeti.finiteIntermediateField_valuativeExtension E _ (unramifiedTower M p s)
  let := TauCeti.finiteIntermediateFieldValuativeRel E _
    (solvableCorrespondingField α (unramifiedTower M p s))
  let := TauCeti.finiteIntermediateFieldTopology E _
    (solvableCorrespondingField α (unramifiedTower M p s))
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _
    (solvableCorrespondingField α (unramifiedTower M p s))
  have := TauCeti.finiteIntermediateField_valuativeExtension E _
    (solvableCorrespondingField α (unramifiedTower M p s))
  refine eq_unramifiedTower_of_le (solvableCorrespondingField α M) p
    (solvableCorrespondingField_mono α (le_unramifiedTower M p s)) ?_ ?_
  · rw [inertiaDegree_eq_of_solvable hMs hL (map_map_fixingSubgroup_eq α _) hα,
      inertiaDegree_unramifiedTower,
      inertiaDegree_eq_of_solvable hMn hP (map_map_fixingSubgroup_eq α M) hα]
  · rw [finrank_eq_of_solvable hMs hL (map_map_fixingSubgroup_eq α _), finrank_unramifiedTower,
      finrank_eq_of_solvable hMn hP (map_map_fixingSubgroup_eq α M)]

include hα in
/-- For `1 ≤ k ≤ n`, `M` finite Galois over `E` and fixed by `closedDerived E k`, and `α`
respecting the filtration (`hα`), `α` maps the image in `SolvableQuotient E n` of the fixing
subgroup of the level `s` of the unramified tower of `M` onto that of the level `s` of the
unramified tower of `solvableCorrespondingField α M`. -/
theorem map_map_fixingSubgroup_unramifiedTower (hk : 1 ≤ k) (hkn : k ≤ n)
    (hM : closedDerived E k ≤ M.fixingSubgroup) (s : ℕ) :
    (((unramifiedTower M p s).fixingSubgroup : Subgroup (Field.absoluteGaloisGroup E)).map
        (QuotientGroup.mk' (closedDerived E n))).map
        (α : SolvableQuotient E n →* SolvableQuotient E n) =
      ((unramifiedTower (solvableCorrespondingField α M) p s).fixingSubgroup :
        Subgroup (Field.absoluteGaloisGroup E)).map (QuotientGroup.mk' (closedDerived E n)) := by
  rw [← solvableCorrespondingField_unramifiedTower p hα M hk hkn hM s]
  exact map_map_fixingSubgroup_eq α _

/-- The isomorphism of the class-two quotients of the levels `s` of the unramified towers of `M` and
of `solvableCorrespondingField α M` induced by `α`, for `1 ≤ k`, `k + 2 ≤ n`, `M` finite Galois over
`E` and fixed by `closedDerived E k`, and `α` respecting the filtration (`hα`): `classTwoEquiv` for
the two levels. -/
def classTwoTowerEquiv (hk : 1 ≤ k) (hkn : k + 2 ≤ n) (hM : closedDerived E k ≤ M.fixingSubgroup)
    (s : ℕ) : ClassTwoQuotient (unramifiedTower M p s) p ≃ₜ*
      ClassTwoQuotient (unramifiedTower (solvableCorrespondingField α M) p s) p :=
  classTwoEquiv p hkn (closedDerived_le_fixingSubgroup_unramifiedTower hk p hM s)
    (closedDerived_le_fixingSubgroup_unramifiedTower hk p
      (closedDerived_le_fixingSubgroup_solvableCorrespondingField α (by omega) hM) s)
    (map_map_fixingSubgroup_unramifiedTower p hα M hk (by omega) hM s)

/-- `classTwoTowerEquiv p hα M hk hkn hM s` maps the class of `σ` to the class of `σ'` when `α`
maps the image of `absoluteGaloisGroupIncl _ σ` in `SolvableQuotient E n` to that of
`absoluteGaloisGroupIncl _ σ'`. -/
theorem classTwoTowerEquiv_mk (hk : 1 ≤ k) (hkn : k + 2 ≤ n)
    (hM : closedDerived E k ≤ M.fixingSubgroup) (s : ℕ)
    {σ : Field.absoluteGaloisGroup (unramifiedTower M p s)}
    {σ' : Field.absoluteGaloisGroup (unramifiedTower (solvableCorrespondingField α M) p s)}
    (h : α (QuotientGroup.mk (absoluteGaloisGroupIncl _ σ)) =
      QuotientGroup.mk (absoluteGaloisGroupIncl _ σ')) :
    classTwoTowerEquiv p hα M hk hkn hM s (QuotientGroup.mk σ) = QuotientGroup.mk σ' :=
  classTwoEquiv_mk p hkn _ _ _ h

/-- For `1 ≤ k`, `k + 2 ≤ n`, `M` finite Galois over `E` and fixed by `closedDerived E k`, and `α`
respecting the filtration (`hα`), `classTwoTowerEquiv p hα M hk hkn hM s` maps the filtration of
the class-two quotient of the level `s` of the tower of `M` at every positive index `w` onto that of
the level `s` of the tower of `solvableCorrespondingField α M`, for Tau Ceti's structures of local
fields on the levels. -/
theorem map_classTwoTowerEquiv_classTwoFiltration (hk : 1 ≤ k) (hkn : k + 2 ≤ n)
    (hM : closedDerived E k ≤ M.fixingSubgroup) (s : ℕ) (w : RamificationIndexDomain)
    (hw : 0 < (w : ℝ)) :
    letI := TauCeti.finiteIntermediateFieldValuativeRel E _ (unramifiedTower M p s)
    letI := TauCeti.finiteIntermediateFieldTopology E _ (unramifiedTower M p s)
    haveI := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _ (unramifiedTower M p s)
    letI := TauCeti.finiteIntermediateFieldValuativeRel E _
      (unramifiedTower (solvableCorrespondingField α M) p s)
    letI := TauCeti.finiteIntermediateFieldTopology E _
      (unramifiedTower (solvableCorrespondingField α M) p s)
    haveI := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _
      (unramifiedTower (solvableCorrespondingField α M) p s)
    (classTwoFiltration (unramifiedTower M p s) p w).map (classTwoTowerEquiv p hα M hk hkn hM s :
        ClassTwoQuotient (unramifiedTower M p s) p →*
          ClassTwoQuotient (unramifiedTower (solvableCorrespondingField α M) p s) p) =
      classTwoFiltration (unramifiedTower (solvableCorrespondingField α M) p s) p w := by
  let := TauCeti.finiteIntermediateFieldValuativeRel E _ (unramifiedTower M p s)
  let := TauCeti.finiteIntermediateFieldTopology E _ (unramifiedTower M p s)
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _ (unramifiedTower M p s)
  have := TauCeti.finiteIntermediateField_valuativeExtension E _ (unramifiedTower M p s)
  let := TauCeti.finiteIntermediateFieldValuativeRel E _
    (unramifiedTower (solvableCorrespondingField α M) p s)
  let := TauCeti.finiteIntermediateFieldTopology E _
    (unramifiedTower (solvableCorrespondingField α M) p s)
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _
    (unramifiedTower (solvableCorrespondingField α M) p s)
  have := TauCeti.finiteIntermediateField_valuativeExtension E _
    (unramifiedTower (solvableCorrespondingField α M) p s)
  exact map_classTwoEquiv_classTwoFiltration p hkn _ _ _ hα w hw

omit [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [CharP E p] in
/-- `α` fixes the class of `1`. -/
private theorem map_mk_one :
    α (QuotientGroup.mk 1) = QuotientGroup.mk 1 := by
  rw [QuotientGroup.mk_one, map_one]

/-- For `1 ≤ k`, `k + 2 ≤ n`, `M` finite Galois over `E` and fixed by `closedDerived E k`, and `α`
respecting the filtration (`hα`), the transposes of `classTwoTowerEquiv p hα M hk hkn hM s` commute
with the maps induced by the inclusions of the levels `s` and `s + 1` of the two towers. -/
theorem classTwoTowerTranspose_comp_map_inclusion (hk : 1 ≤ k) (hkn : k + 2 ≤ n)
    (hM : closedDerived E k ≤ M.fixingSubgroup) (s : ℕ) :
    classTwoTranspose p (classTwoTowerEquiv p hα M hk hkn hM (s + 1)).toContinuousMonoidHom ∘ₗ
        ArtinSchreierQuotient.map p (IntermediateField.inclusion
          (unramifiedTower_mono (solvableCorrespondingField α M) p (Nat.le_succ s))).toRingHom =
      ArtinSchreierQuotient.map p
          (IntermediateField.inclusion (unramifiedTower_mono M p (Nat.le_succ s))).toRingHom ∘ₗ
        classTwoTranspose p (classTwoTowerEquiv p hα M hk hkn hM s).toContinuousMonoidHom :=
  classTwoTranspose_comp_map_eq_map_comp p hkn _ _ _ _ _ _ map_mk_one (fun _ ↦ rfl) (fun _ ↦ rfl)

end Tower

end LocalFieldReconstruction
