module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.Magnus.QuotientRealization
public import LocalFieldReconstruction.EqualChar.ProP.ArrayBridge
public import LocalFieldReconstruction.EqualChar.Solvable.ClassTwoQuotient

/-!
# Automorphisms of the class-two quotient realized on Abrashkin's algebra

Let `K` be a local field of characteristic `p`. The Magnus embedding `proPMagnusEmbedding d` of
the maximal pro-`p` quotient `ProPQuotient K p` sends the kernel of the projection
`classTwoProj K p` onto the class-two quotient into `1 + filtration 3`: that kernel is the class-two
kernel of `ProPQuotient K p`, and the units congruent to `1` modulo `filtration 3` plus a level
ideal pull back to an open normal subgroup with `p`-group quotient containing the third lower
central term. So an automorphism `g` of `ClassTwoQuotient K p` is realized modulo `filtration 3` by
a continuous automorphism `F` of Abrashkin's algebra
(`LocalFieldReconstruction.exists_algEquiv_sub_mem_filtration`).

If `g` maps the filtration `classTwoFiltration K p` onto itself in positive indices, `F` preserves
the explicit ideals, because by Theorem B of the paper the sum of an explicit ideal with
`filtration 3` is the sum of the ramification ideal with `filtration 3`
([Abrashkin 2010, Thm. B][Abrashkin2010]), and `F` acts on the one-letter coefficients modulo `p`
as the dual of the transpose `classTwoTranspose p g` of `g`. So `F` realizes that transpose, in the
sense of `LocalFieldReconstruction.IsMagnusRealization`, and the results of §5 of the paper on the
array of residues hold for it. Only these results on one field are used for the class-two quotient;
they need the automorphism modulo `filtration 3` only ([Abrashkin 2010, §§3, 5][Abrashkin2010]).

## Main statements

* `LocalFieldReconstruction.sub_one_mem_filtration_three_of_classTwoProj_eq_one`: the Magnus
  embedding sends the kernel of `classTwoProj K p` into `1 + filtration 3`.
* `LocalFieldReconstruction.exists_isMagnusRealization_classTwoTranspose`: the transpose of an
  automorphism of the class-two quotient preserving its filtration is realized on Abrashkin's
  algebra.
* `LocalFieldReconstruction.preservesFiltrationAnnihilators_classTwoTranspose`: that transpose
  preserves the annihilators of the filtration.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

namespace LocalFieldReconstruction

open ValuativeRel
open TauCeti (WordSeries)
open TauCeti.WordSeries (X filtration)
open scoped TauCeti.WordSeries.WithPiTopology

/-! ## Units congruent to `1` modulo a two-sided ideal -/

section Units

variable {A : Type*} [Ring A] (I : Ideal A) [I.IsTwoSided]

/-- The units congruent to `1` modulo a two-sided ideal `I`, a normal subgroup of the units. -/
def unitsSubOneMem : Subgroup Aˣ where
  carrier := {u | (u : A) - 1 ∈ I}
  one_mem' := by simp
  mul_mem' {u v} hu hv := by
    have h := mul_sub_mul_mem_of_sub_mem (I := I) hu hv
    rwa [one_mul, ← Units.val_mul] at h
  inv_mem' {u} hu := by
    have h := units_inv_sub_mem_of_sub_mem (I := I) (u' := 1) (by simpa using hu)
    simpa using h

variable {I} in
/-- A unit lies in `unitsSubOneMem I` when it is congruent to `1` modulo `I`. -/
theorem mem_unitsSubOneMem {u : Aˣ} : u ∈ unitsSubOneMem I ↔ (u : A) - 1 ∈ I :=
  Iff.rfl

/-- `unitsSubOneMem I` is normal: a conjugate of `u` minus `1` is the conjugate of `u - 1`. -/
instance normal_unitsSubOneMem : (unitsSubOneMem I).Normal where
  conj_mem u hu g := by
    rw [mem_unitsSubOneMem] at hu ⊢
    have e : ((g * u * g⁻¹ : Aˣ) : A) - 1 = g * ((u : A) - 1) * (g⁻¹ : Aˣ) := by
      rw [Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
    rw [e]
    exact I.mul_mem_right _ (I.mul_mem_left _ hu)

end Units

/-! ## The kernel of the projection onto the class-two quotient -/

section Kernel

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {p : ℕ} [Fact p.Prime] [CharP K p] {N0 : ℕ}
  (d : MagnusData K p N0)

/-- The third lower central term of a group whose image under `ρ` consists of units congruent to
`1` modulo `filtration 1` maps into the units congruent to `1` modulo `filtration 3`. -/
theorem map_lowerCentralSeries_two_le_oneAddFiltration {G ι R : Type*} [Group G] [CommRing R]
    (ρ : G →* (WordSeries ι R)ˣ) (hρ : ∀ γ, ρ γ ∈ TauCeti.WordSeries.oneAddFiltration 1) :
    ((⊤ : Subgroup G).lowerCentralSeries 2).map ρ ≤ TauCeti.WordSeries.oneAddFiltration 3 := by
  have h1 : (⊤ : Subgroup G).map ρ ≤ TauCeti.WordSeries.oneAddFiltration 1 := by
    rintro _ ⟨γ, -, rfl⟩
    exact hρ γ
  rw [Subgroup.map_lowerCentralSeries, Subgroup.lowerCentralSeries_succ,
    Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]
  calc ⁅⁅(⊤ : Subgroup G).map ρ, (⊤ : Subgroup G).map ρ⁆, (⊤ : Subgroup G).map ρ⁆
      ≤ ⁅⁅TauCeti.WordSeries.oneAddFiltration 1, TauCeti.WordSeries.oneAddFiltration 1⁆,
          TauCeti.WordSeries.oneAddFiltration 1⁆ :=
        Subgroup.commutator_mono (Subgroup.commutator_mono h1 h1) h1
    _ ≤ ⁅TauCeti.WordSeries.oneAddFiltration (1 + 1), TauCeti.WordSeries.oneAddFiltration 1⁆ :=
        Subgroup.commutator_mono (TauCeti.WordSeries.commutator_oneAddFiltration_le 1 1) le_rfl
    _ ≤ TauCeti.WordSeries.oneAddFiltration (1 + 1 + 1) :=
        TauCeti.WordSeries.commutator_oneAddFiltration_le _ _

/-- The Magnus embedding `proPMagnusEmbedding d` sends the kernel of the projection
`classTwoProj K p` onto the class-two quotient into `1 + filtration 3`. That kernel lies in the
class-two kernel of `ProPQuotient K p`. For a level ideal `L`, the elements whose image minus `1`
lies in `filtration 3 ⊔ L` form an open normal subgroup with `p`-group quotient that contains the
third lower central term, hence the class-two kernel; and `filtration 3`, which is closed, is the
intersection of the ideals `filtration 3 ⊔ L`. -/
theorem sub_one_mem_filtration_three_of_classTwoProj_eq_one {k : ProPQuotient K p}
    (hk : classTwoProj K p k = 1) :
    (proPMagnusEmbedding d k : WordSeries (MagnusLetter p N0) ℤ_[p]) - 1 ∈ filtration 3 := by
  set ρ := proPMagnusEmbedding d
  -- step 1: `k` lies in the class-two kernel of `ProPQuotient K p`
  have hk' : k ∈ classTwoKernel p (ProPQuotient K p) := by
    induction k using QuotientGroup.induction_on with
    | H σ =>
      rw [classTwoProj_mk, QuotientGroup.eq_one_iff σ] at hk
      exact classTwoKernel_le_comap (p := p)
        (⟨QuotientGroup.mk' (proPKernel K p), QuotientGroup.continuous_mk⟩ :
          Field.absoluteGaloisGroup K →ₜ* ProPQuotient K p) hk
  -- step 2: reduce to the ideals `filtration 3 ⊔ L` for the level ideals `L`
  rw [← SetLike.mem_coe, ← (TauCeti.WordSeries.WithPiTopology.isClosed_filtration
    (ι := MagnusLetter p N0) (R := ℤ_[p]) 3).closure_eq,
    closure_eq_iInter_sup_magnusLevelIdeal]
  simp only [Set.mem_iInter, SetLike.mem_coe]
  intro C M n
  set I : Ideal (magnusAlgebra p N0) := filtration 3 ⊔ magnusLevelIdeal C M n
  set U : Subgroup (ProPQuotient K p) := (unitsSubOneMem I).comap ρ
  -- step 3: `U` is open, normal, with `p`-group quotient, and contains the third central term
  have hU : IsOpen (U : Set (ProPQuotient K p)) := by
    have hI : IsOpen (I : Set (magnusAlgebra p N0)) :=
      AddSubgroup.isOpen_mono (H₁ := (magnusLevelIdeal C M n).toAddSubgroup)
        (H₂ := I.toAddSubgroup) (fun _ hx ↦ Ideal.mem_sup_right hx)
        (isOpen_magnusLevelIdeal C M n)
    exact hI.preimage ((continuous_sub_right 1).comp
      (isMagnusEmbedding_proPMagnusEmbedding d).continuous)
  have hn : U.Normal := Subgroup.Normal.comap inferInstance ρ
  have hpg : IsPGroup p (ProPQuotient K p ⧸ U) := TauCeti.isProP_iff.1 (isProP_proPQuotient K p)
    ⟨⟨U, hU⟩, hn⟩
  have h3 : (⊤ : Subgroup (ProPQuotient K p)).lowerCentralSeries 2 ≤ U := by
    rw [← Subgroup.map_le_iff_le_comap]
    refine (map_lowerCentralSeries_two_le_oneAddFiltration ρ fun γ ↦ ?_).trans fun u hu ↦ ?_
    · exact TauCeti.WordSeries.mem_oneAddFiltration_one_iff.2
        ((isMagnusEmbedding_proPMagnusEmbedding d).constantCoeff_eq_one γ)
    · exact Ideal.mem_sup_left (TauCeti.WordSeries.mem_oneAddFiltration.1 hu)
  exact classTwoKernel_le hU hpg h3 hk'

end Kernel

/-! ## The realization of a filtered automorphism of the class-two quotient -/

section Realization

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]

/-- The transpose `classTwoTranspose p g` of a topological automorphism `g` of
`ClassTwoQuotient K p` that maps the filtration `classTwoFiltration K p` onto itself in positive
indices (`hg`) preserves the annihilators of the filtration `proPFiltration K p`: the pairing of
`τ` with the transpose is the pairing of `g` applied to the image of `τ` in the class-two quotient,
and that image runs over the image of the filtration. -/
theorem preservesFiltrationAnnihilators_classTwoTranspose
    (g : ClassTwoQuotient K p ≃ₜ* ClassTwoQuotient K p)
    (hg : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (classTwoFiltration K p v).map (g : ClassTwoQuotient K p →* ClassTwoQuotient K p) =
        classTwoFiltration K p v) :
    PreservesFiltrationAnnihilators p (classTwoTranspose p g.toContinuousMonoidHom) :=
  fun v hv q hq τ hτ ↦ by
    rw [← classTwoChar_classTwoProj, classTwoChar_transpose]
    have hgτ : g (classTwoProj K p τ) ∈ classTwoFiltration K p v := by
      rw [← hg v hv, ← map_proPFiltration_classTwoProj]
      exact ⟨classTwoProj K p τ, ⟨τ, hτ, rfl⟩, rfl⟩
    rw [← map_proPFiltration_classTwoProj] at hgτ
    obtain ⟨τ', hτ', he⟩ := hgτ
    rw [ContinuousMulEquiv.coe_toContinuousMonoidHom, ← he]
    exact (classTwoChar_classTwoProj p τ').symm ▸ hq τ' hτ'

variable (π : 𝒪[K]) [Fact (Irreducible π)] {N0 : ℕ} (hN : Nat.card 𝓀[K] = p ^ N0)

/-- Let `K` be a local field of characteristic `p` with a uniformizer `π` and `p ^ N0` residues
(`hN`), and `g` a topological automorphism of `ClassTwoQuotient K p` that maps the filtration
`classTwoFiltration K p` onto itself in positive indices (`hg`). Then the transpose of `g` is
realized on Abrashkin's algebra: some automorphism `F` preserves the explicit ideals and acts on the
one-letter coefficients modulo `p` as the dual of the transpose. The automorphism `F` realizes `g`
modulo `filtration 3` (`LocalFieldReconstruction.exists_algEquiv_sub_mem_filtration`); it preserves
the sums of the ramification ideals with `filtration 3`, which are those of the explicit ideals by
Theorem B ([Abrashkin 2010, Thm. B][Abrashkin2010]). -/
theorem exists_isMagnusRealization_classTwoTranspose [Algebra (ZMod p) 𝓀[K]]
    (g : ClassTwoQuotient K p ≃ₜ* ClassTwoQuotient K p)
    (hg : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (classTwoFiltration K p v).map (g : ClassTwoQuotient K p →* ClassTwoQuotient K p) =
        classTwoFiltration K p v) :
    ∃ F : magnusAlgebra p N0 ≃ₐ[ℤ_[p]] magnusAlgebra p N0,
      IsMagnusRealization p π hN F (classTwoTranspose p g.toContinuousMonoidHom) := by
  set d := traceMagnusData π hN
  set ρ := proPMagnusEmbedding d
  have hρ := isMagnusEmbedding_proPMagnusEmbedding d
  -- step 1: the realization modulo `filtration 3`
  obtain ⟨F, hFc, hF⟩ := exists_algEquiv_sub_mem_filtration (classTwoProj K p)
    (fun k hk ↦ sub_one_mem_filtration_three_of_classTwoProj_eq_one d hk) hρ
    (isProP_proPQuotient K p) classTwoProj_surjective (by norm_num) g
  have hlift : ∀ γ, ∃ γ', classTwoProj K p γ' = g (classTwoProj K p γ) := fun γ ↦
    classTwoProj_surjective _
  have hFm : ∀ (m : ℕ) (x : magnusAlgebra p N0), x ∈ filtration m → F x ∈ filtration m :=
    fun m x hx ↦ apply_mem_filtration_of_forall_sub_mem hρ (isProP_proPQuotient K p)
      (n := 3) (by norm_num) (F := F.toAlgHom) hFc
      (fun γ ↦ (hlift γ).imp fun γ' h ↦ hF γ γ' h) hx
  refine ⟨F, ⟨hFm, fun v hv x hx ↦ ?_⟩, ?_⟩
  · -- step 2: `F` preserves the explicit ideals, by Theorem B
    let w : TauCeti.LocalFieldsRamification.RamificationIndexDomain :=
      ⟨v, show (-1 : ℝ) ≤ v by linarith⟩
    have hw : 0 < (w : ℝ) := hv
    have hB := ramificationIdeal_sup_filtration_three_eq_limit (coe_traceMagnusData_α π hN) hw
    change x ∈ explicitIdeal d.hN w ⊔ _ at hx
    change _ ∈ explicitIdeal d.hN w ⊔ _
    rw [← hB] at hx ⊢
    set J := ramificationIdeal d w ⊔ filtration 3
    have hJ : J ≤ J.comap F.toRingHom := by
      refine sup_le ?_ fun y hy ↦ Ideal.mem_sup_right (hFm 3 y hy)
      rw [ramificationIdeal, magnusIdeal_le_iff _
        ((isClosed_ramificationIdeal_sup_filtration d w 3).preimage hFc)]
      intro γ hγ
      have hgγ : g (classTwoProj K p γ) ∈ classTwoFiltration K p w := by
        rw [← hg w hw, ← map_proPFiltration_classTwoProj]
        exact ⟨classTwoProj K p γ, ⟨γ, hγ, rfl⟩, rfl⟩
      rw [← map_proPFiltration_classTwoProj] at hgγ
      obtain ⟨γ', hγ', he⟩ := hgγ
      have e : F ((ρ γ : magnusAlgebra p N0) - 1) =
          (F (ρ γ) - ρ γ') + ((ρ γ' : magnusAlgebra p N0) - 1) := by
        rw [map_sub, map_one]
        abel
      change F ((ρ γ : magnusAlgebra p N0) - 1) ∈ J
      rw [e]
      exact add_mem (Ideal.mem_sup_right (hF γ γ' he))
        (Ideal.mem_sup_left (sub_one_mem_magnusIdeal _ hγ'))
    exact hJ hx
  · -- step 3: the action on the one-letter coefficients modulo `p`
    intro u hu
    refine linearModP_map_eq_of_forall ρ hρ.constantCoeff_eq_one
      (surjective_linearModP_proPMagnusEmbedding d) F.toLinearMap
      (fun w hw ↦ hFm 2 w hw)
      ((magnusDual d.hπ (WittVector.basisResidue d.α)
          (WittVector.trace_coeff_zero_eq_one d.hN d.hα₀) (ZMod p)).toLinearMap ∘ₗ
        (classTwoTranspose p g.toContinuousMonoidHom).dualMap ∘ₗ
        (magnusDual d.hπ (WittVector.basisResidue d.α)
          (WittVector.trace_coeff_zero_eq_one d.hN d.hα₀) (ZMod p)).symm.toLinearMap).toAddMonoidHom
      (fun γ ↦ ?_) u hu
    obtain ⟨γ', hγ'⟩ := hlift γ
    have h2 : linearModP (F (ρ γ) - ρ γ' : magnusAlgebra p N0) = 0 :=
      linearModP_eq_zero_of_mem_filtration_two
        (TauCeti.WordSeries.filtration_antitone (by norm_num) (hF γ γ' hγ'))
    simp only [AlgEquiv.toLinearMap_apply, LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
    rw [map_sub, map_one, map_sub, linearModP_one, sub_zero, ← sub_add_cancel (F (ρ γ) : _)
      (ρ γ' : magnusAlgebra p N0), map_add, h2, zero_add, linearModP_proPMagnusEmbedding,
      linearModP_proPMagnusEmbedding, map_neg, LinearEquiv.symm_apply_apply, map_neg, map_neg]
    refine congrArg _ (congrArg _ (LinearMap.ext fun q ↦ ?_))
    rw [LinearMap.dualMap_apply, ← classTwoChar_classTwoProj, ← classTwoChar_classTwoProj,
      classTwoChar_transpose, ContinuousMulEquiv.coe_toContinuousMonoidHom, hγ']

end Realization

end LocalFieldReconstruction
