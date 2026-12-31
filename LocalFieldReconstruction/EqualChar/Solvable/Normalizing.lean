module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.CompatibleSystem.GaloisType
public import LocalFieldReconstruction.EqualChar.CompatibleSystem.TowerAutomorphism
public import LocalFieldReconstruction.EqualChar.Reduction.MaximalPExtensionTransport
public import LocalFieldReconstruction.EqualChar.Solvable.ClassTwoSystem

/-!
# The normalizing family of a tower of filtered class-two isomorphisms

Let `E` be a nonarchimedean local field of characteristic `p`, and `K`, `K'` finite extensions of
`E` in `AlgebraicClosure E` whose residue fields have `p ^ N0` elements, with uniformizers `π` and
`π'`. Let `e s` be isomorphisms of the class-two quotients of the levels `unramifiedTower K p s` and
`unramifiedTower K' p s` that map the ramification filtrations onto each other in positive indices,
and whose transposes commute with the inclusions of the levels. Their transposes, read in the charts
of the two towers, form a compatible system `classTwoTowerSystem`. This file shows:

* the system is of Galois type: the results on one field of the paper apply at every level, through
  the realization of the class-two automorphisms on Abrashkin's algebra;
* there is exactly one family `ν` of field isomorphisms of the levels of the tower of `K'` onto
  those of the tower of `K`, commuting with the inclusions, such that the composite of the system
  with the system of `ν` is normalized: its analytic part is the identity, the family being built
  from the twist index and the coordinate of the system;
* the family `ν` is equivariant: if automorphisms `σ s` and `τ s` of the levels of the two towers
  commute with the transposes, then `ν` intertwines `τ` and `σ`.

These are the field isomorphism of the paper attached to a compatible system of Galois type, and
its uniqueness, adapted to the class-two quotients ([Abrashkin 2010, §§3, 5, 6][Abrashkin2010]).

## Main definitions

* `LocalFieldReconstruction.classTwoTowerSystem`: the compatible system of a tower of filtered
  class-two isomorphisms.

## Main statements

* `LocalFieldReconstruction.isGaloisType_classTwoTowerSystem`: the system is of Galois type.
* `LocalFieldReconstruction.exists_isNormalized_classTwoTowerSystem_comp`: a normalizing family
  exists.
* `LocalFieldReconstruction.eq_of_isNormalized_classTwoTowerSystem_comp`: it is unique.
* `LocalFieldReconstruction.apply_eq_of_isNormalized_classTwoTowerSystem_comp`: it is equivariant.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

open ValuativeRel IsLocalRing TauCeti.LocalFieldsRamification
open scoped LaurentSeries PowerSeries

namespace LocalFieldReconstruction

/-! ## Analytic and Frobenius systems -/

namespace CompatibleSystem

variable {Ω : Type*} [Field Ω] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p] {N0 : ℕ} [NeZero N0]

/-- The analytic system of the identity coordinate is the identity system. -/
theorem analyticSystem_one :
    analyticSystem (1 : TauCeti.FormalCoordinate (powFixedSubfield Ω p (N0 * p ^ 0))) =
      CompatibleSystem.id :=
  CompatibleSystem.ext fun s ↦ by
    rw [analyticSystem_toLinearMap, map_one, substDual_one, LinearEquiv.coe_toLinearMap_one,
      id_toLinearMap]

/-- The analytic system of `ψ⁻¹`, composed with that of `ψ`, is the identity system. -/
theorem analyticSystem_inv_comp
    (ψ : TauCeti.FormalCoordinate (powFixedSubfield Ω p (N0 * p ^ 0))) :
    (analyticSystem ψ⁻¹).comp (analyticSystem ψ) = CompatibleSystem.id := by
  rw [← analyticSystem_mul, inv_mul_cancel, analyticSystem_one]

/-- The analytic system of `ψ`, composed with that of `ψ⁻¹`, is the identity system. -/
theorem analyticSystem_comp_inv
    (ψ : TauCeti.FormalCoordinate (powFixedSubfield Ω p (N0 * p ^ 0))) :
    (analyticSystem ψ).comp (analyticSystem ψ⁻¹) = CompatibleSystem.id := by
  rw [← analyticSystem_mul, mul_inv_cancel, analyticSystem_one]

/-- The Frobenius system of a compatible family `n`, composed with that of the negated family, is
the identity system. -/
theorem frobeniusSystem_comp_neg (n : ∀ s, ZMod (N0 * p ^ s))
    (hn : ∀ s, levelRed p N0 (Nat.le_succ s) (n (s + 1)) = n s) :
    (frobeniusSystem (Ω := Ω) n hn).comp (frobeniusSystem (fun s ↦ -n s) (levelRed_neg n hn)) =
      CompatibleSystem.id :=
  CompatibleSystem.ext fun s ↦ LinearMap.ext fun v ↦ by
    have h : (((n s).val + (-n s).val : ℕ) : ZMod (N0 * p ^ s)) = 0 := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_neg_cancel]
    rw [comp_toLinearMap, frobeniusSystem_toLinearMap, frobeniusSystem_toLinearMap, id_toLinearMap,
      LinearMap.id_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap, ← mul_apply_eq_comp, ← frobeniusDual_add,
      ← frobeniusDual_val_cast, h, ZMod.val_zero, frobeniusDual_zero]
    rfl

variable [IsAlgClosed Ω]

/-- If two special systems `φ` and `φ'` have the same limit coefficients of index `0`, so have their
composites with a special system `ψ`. -/
theorem infCoeff_comp_congr_left {φ φ' ψ : CompatibleSystem Ω p N0} (hφ : φ.IsSpecial)
    (hφ' : φ'.IsSpecial) (hψ : ψ.IsSpecial)
    (h : ∀ a b : PrimeToPNat p, φ.infCoeff a b 0 = φ'.infCoeff a b 0) (a b : PrimeToPNat p) :
    (φ.comp ψ).infCoeff a b 0 = (φ'.comp ψ).infCoeff a b 0 := by
  rw [infCoeff_comp_zero hφ.1 hψ.1 (fun s ↦ (hψ.2 s).2),
    infCoeff_comp_zero hφ'.1 hψ.1 (fun s ↦ (hψ.2 s).2)]
  simp only [h]

end CompatibleSystem

/-! ## Transposes of filtered class-two isomorphisms in the charts -/

section Pole

variable {Ω : Type*} [Field Ω] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]
  {F F' : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharP F p] [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
  [CharP F' p] (ι : F →+* Ω) (ι' : F' →+* Ω) {M : ℕ} (hM : Nat.card 𝓀[F] = p ^ M)
  (hM' : Nat.card 𝓀[F'] = p ^ M) {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {ϖ' : 𝒪[F']}
  (hϖ' : Irreducible ϖ')

/-- A linear endomorphism `T` of the Artin–Schreier quotient of `F` that preserves the annihilators
of the filtration maps the class of the image of a Laurent series `z` with a pole of order at most
`n` under the chart `constantsChart ι hM hϖ` to the class of the image of such a series. This is
`LocalFieldReconstruction.PreservesFiltrationAnnihilators.exists_mk_laurentSeriesEquiv` after the
change of coefficients `powFixedSubfieldEquiv ι hM`. -/
theorem PreservesFiltrationAnnihilators.exists_mk_constantsChart
    {T : ArtinSchreierQuotient F p →ₗ[ZMod p] ArtinSchreierQuotient F p}
    (hT : PreservesFiltrationAnnihilators p T) (n : ℕ) (z : LaurentSeries (powFixedSubfield Ω p M))
    (hz : ∀ j < -(n : ℤ), z.coeff j = 0) :
    ∃ z' : LaurentSeries (powFixedSubfield Ω p M), (∀ j < -(n : ℤ), z'.coeff j = 0) ∧
      T (ArtinSchreierQuotient.mk p (constantsChart ι hM hϖ z)) =
        ArtinSchreierQuotient.mk p (constantsChart ι hM hϖ z') := by
  set c := powFixedSubfieldEquiv ι hM
  have hi : ∀ z, constantsChart ι hM hϖ z =
      laurentSeriesEquiv p hϖ (HahnSeries.mapRingHom c.toRingHom z) := fun _ ↦ rfl
  obtain ⟨z', hz', hgz⟩ := hT.exists_mk_laurentSeriesEquiv hϖ n
    (HahnSeries.mapRingHom c.toRingHom z) fun j hj ↦ by
      rw [HahnSeries.coeff_mapRingHom, hz j hj, map_zero]
  refine ⟨HahnSeries.mapRingHom c.symm.toRingHom z', fun j hj ↦ ?_, ?_⟩
  · rw [HahnSeries.coeff_mapRingHom, hz' j hj, map_zero]
  · have hc : HahnSeries.mapRingHom c.toRingHom (HahnSeries.mapRingHom c.symm.toRingHom z') = z' :=
      HahnSeries.ext <| funext fun j ↦ by simp
    rw [hi, hi, hgz, hc]

omit hp [CharP F p] [CharP F' p] in
/-- The inverse of an isomorphism of class-two quotients that maps the filtration of the source onto
that of the target maps the filtration of the target onto that of the source. -/
theorem map_symm_classTwoFiltration_of_map {g : ClassTwoQuotient F p ≃ₜ* ClassTwoQuotient F' p}
    {v : RamificationIndexDomain}
    (hg : (classTwoFiltration F p v).map (g : ClassTwoQuotient F p →* ClassTwoQuotient F' p) =
      classTwoFiltration F' p v) :
    (classTwoFiltration F' p v).map (g.symm : ClassTwoQuotient F' p →* ClassTwoQuotient F p) =
      classTwoFiltration F p v := by
  rw [← hg, Subgroup.map_map]
  convert Subgroup.map_id (classTwoFiltration F p v)
  ext x
  exact g.symm_apply_apply x

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [ValuativeRel F']
  [TopologicalSpace F'] [IsNonarchimedeanLocalField F'] in
/-- The transpose of the inverse of an isomorphism `g` of class-two quotients is a left inverse of
the transpose of `g`. -/
theorem classTwoTranspose_symm_comp_of_equiv (g : ClassTwoQuotient F p ≃ₜ* ClassTwoQuotient F' p) :
    classTwoTranspose p g.symm.toContinuousMonoidHom ∘ₗ
        classTwoTranspose p g.toContinuousMonoidHom = LinearMap.id := by
  rw [← classTwoTranspose_comp, ← classTwoTranspose_id]
  congr 1
  ext x
  exact g.apply_symm_apply x

/-- The transpose of an isomorphism `g` of class-two quotients of `F` and `F'` that maps the
filtrations onto each other in positive indices (`hg`) maps the class of the image of a Laurent
series `z` with a pole of order at most `n` under the chart `constantsChart ι' hM' hϖ'` of `F'` to
the class of the image of such a series under the chart `constantsChart ι hM hϖ` of `F`. Composed
with the isomorphism induced by the field isomorphism `ρ` of `F'` onto `F` that matches the two
charts, `g` becomes a filtered automorphism of the class-two quotient of `F`, whose transpose
preserves the annihilators of the filtration. -/
theorem exists_mk_constantsChart_classTwoTranspose
    (g : ClassTwoQuotient F p ≃ₜ* ClassTwoQuotient F' p)
    (hg : ∀ v : RamificationIndexDomain, 0 < (v : ℝ) →
      (classTwoFiltration F p v).map (g : ClassTwoQuotient F p →* ClassTwoQuotient F' p) =
        classTwoFiltration F' p v)
    (n : ℕ) (z : LaurentSeries (powFixedSubfield Ω p M)) (hz : ∀ j < -(n : ℤ), z.coeff j = 0) :
    ∃ z' : LaurentSeries (powFixedSubfield Ω p M), (∀ j < -(n : ℤ), z'.coeff j = 0) ∧
      classTwoTranspose p g.toContinuousMonoidHom
          (ArtinSchreierQuotient.mk p (constantsChart ι' hM' hϖ' z)) =
        ArtinSchreierQuotient.mk p (constantsChart ι hM hϖ z') := by
  set ρ : F' ≃+* F := (constantsChart ι' hM' hϖ').symm.trans (constantsChart ι hM hϖ)
  obtain ⟨θ, hθ⟩ := exists_algebraicClosure_ringEquiv ρ
  set a : ClassTwoQuotient F p ≃ₜ* ClassTwoQuotient F p := g.trans (classTwoQuotientCongr hθ p)
  have ha : ∀ v : RamificationIndexDomain, 0 < (v : ℝ) →
      (classTwoFiltration F p v).map (a : ClassTwoQuotient F p →* ClassTwoQuotient F p) =
        classTwoFiltration F p v := fun v hv ↦
    calc (classTwoFiltration F p v).map (a : ClassTwoQuotient F p →* ClassTwoQuotient F p)
        _ = ((classTwoFiltration F p v).map
            (g : ClassTwoQuotient F p →* ClassTwoQuotient F' p)).map
              (classTwoQuotientCongr hθ p : ClassTwoQuotient F' p →* ClassTwoQuotient F p) := by
          rw [Subgroup.map_map]
          rfl
        _ = classTwoFiltration F p v := by
          rw [hg v hv, map_classTwoQuotientCongr_classTwoFiltration]
  have hT : classTwoTranspose p a.toContinuousMonoidHom =
      classTwoTranspose p g.toContinuousMonoidHom ∘ₗ
        ArtinSchreierQuotient.map p ρ.symm.toRingHom := by
    rw [← classTwoTranspose_classTwoQuotientCongr hθ p, ← classTwoTranspose_comp]
    rfl
  obtain ⟨z', hz', h⟩ := (preservesFiltrationAnnihilators_classTwoTranspose p a
    ha).exists_mk_constantsChart ι hM hϖ n z hz
  refine ⟨z', hz', ?_⟩
  rw [← h, hT, LinearMap.comp_apply, ArtinSchreierQuotient.map_mk]
  congr 2
  simp [ρ]

end Pole

/-! ## Results on one field for filtered class-two automorphisms in a chart -/

section LevelSpec

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p] {N0 : ℕ}
  [NeZero N0] {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP F p] (ι : F →+* Ω) {s : ℕ}
  (hM : Nat.card 𝓀[F] = p ^ (N0 * p ^ s)) {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ)

/-- `LocalFieldReconstruction.levelSpec_classTwoTranspose` for a chart `c` equal to
`constantsChart ι hM hϖ` (`hc`) and a linear map `T` equal to the transpose of `g` (`hT`): a
compatible system whose endomorphism of level `s` is `T` read in the chart `c` has the outputs
`LevelSpec` of the paper's results on one field at the level `s`
([Abrashkin 2010, Props. 5.6 and 5.9][Abrashkin2010]). -/
theorem levelSpec_of_eq_constantsChart
    {c : LaurentSeries (powFixedSubfield Ω p (N0 * p ^ s)) ≃+* F}
    (hc : c = constantsChart ι hM hϖ) (g : ClassTwoQuotient F p ≃ₜ* ClassTwoQuotient F p)
    (hg : ∀ v : RamificationIndexDomain, 0 < (v : ℝ) →
      (classTwoFiltration F p v).map (g : ClassTwoQuotient F p →* ClassTwoQuotient F p) =
        classTwoFiltration F p v)
    (hs : 3 ≤ N0 * p ^ s) (L : CompatibleSystem Ω p N0)
    {T : ArtinSchreierQuotient F p →ₗ[ZMod p] ArtinSchreierQuotient F p}
    (hT : T = classTwoTranspose p g.toContinuousMonoidHom)
    (hint : ∀ z ∈ integralPart (powFixedSubfield Ω p (N0 * p ^ s)),
      ∃ z' ∈ integralPart (powFixedSubfield Ω p (N0 * p ^ s)),
        T (ArtinSchreierQuotient.mk p (c z)) = ArtinSchreierQuotient.mk p (c z'))
    (hL : L.toLinearMap s = polarConj p c c T hint) : L.LevelSpec s := by
  subst hc hT
  exact levelSpec_classTwoTranspose ι hM hϖ g hg hs L hint hL

end LevelSpec

/-! ## The compatible system of a tower of filtered class-two isomorphisms -/

section Tower

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  {p : ℕ} [hp : Fact p.Prime] [CharP E p]
  {K K' : IntermediateField E (AlgebraicClosure E)} [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [ValuativeExtension E K] [FiniteDimensional E K]
  [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']
  [ValuativeExtension E K'] [FiniteDimensional E K']
  {N0 : ℕ} (hN : Nat.card 𝓀[K] = p ^ N0) {π : 𝒪[K]} (hπ : Irreducible π)
  (hN' : Nat.card 𝓀[K'] = p ^ N0) {π' : 𝒪[K']} (hπ' : Irreducible π')

/-- The transpose of an isomorphism `g` of the class-two quotients of the levels `s` of the towers
of `K` and `K'` that maps the filtrations onto each other in positive indices (`hg`), for Tau Ceti's
structures of local fields on the levels, maps the class of the image of a Laurent series with a
pole of order at most `n` under the chart of the level of `K'` to the class of the image of such a
series under the chart of the level of `K`. -/
theorem exists_mk_unramifiedTowerChart_classTwoTranspose {s : ℕ}
    (g : ClassTwoQuotient (unramifiedTower K p s) p ≃ₜ*
      ClassTwoQuotient (unramifiedTower K' p s) p)
    (hg : letI := TauCeti.finiteIntermediateFieldValuativeRel E _ (unramifiedTower K p s)
      letI := TauCeti.finiteIntermediateFieldTopology E _ (unramifiedTower K p s)
      haveI := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _
        (unramifiedTower K p s)
      letI := TauCeti.finiteIntermediateFieldValuativeRel E _ (unramifiedTower K' p s)
      letI := TauCeti.finiteIntermediateFieldTopology E _ (unramifiedTower K' p s)
      haveI := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _
        (unramifiedTower K' p s)
      ∀ w : RamificationIndexDomain, 0 < (w : ℝ) →
        (classTwoFiltration (unramifiedTower K p s) p w).map
            (g : ClassTwoQuotient (unramifiedTower K p s) p →*
              ClassTwoQuotient (unramifiedTower K' p s) p) =
          classTwoFiltration (unramifiedTower K' p s) p w)
    (n : ℕ) (z : LaurentSeries (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s)))
    (hz : ∀ j < -(n : ℤ), z.coeff j = 0) :
    ∃ z' : LaurentSeries (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s)),
      (∀ j < -(n : ℤ), z'.coeff j = 0) ∧
        classTwoTranspose p g.toContinuousMonoidHom
            (ArtinSchreierQuotient.mk p (unramifiedTowerChart hN' hπ' s z)) =
          ArtinSchreierQuotient.mk p (unramifiedTowerChart hN hπ s z') := by
  let := TauCeti.finiteIntermediateFieldValuativeRel E _ (unramifiedTower K p s)
  let := TauCeti.finiteIntermediateFieldTopology E _ (unramifiedTower K p s)
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _ (unramifiedTower K p s)
  have := TauCeti.finiteIntermediateField_valuativeExtension E _ (unramifiedTower K p s)
  let := TauCeti.finiteIntermediateFieldValuativeRel E _ (unramifiedTower K' p s)
  let := TauCeti.finiteIntermediateFieldTopology E _ (unramifiedTower K' p s)
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _ (unramifiedTower K' p s)
  have := TauCeti.finiteIntermediateField_valuativeExtension E _ (unramifiedTower K' p s)
  have hM := natCard_residueField_unramifiedTower_eq_pow K p hN s
  have hM' := natCard_residueField_unramifiedTower_eq_pow K' p hN' s
  rw [unramifiedTowerChart_eq_constantsChart (hN := hN) (hπ := hπ) s hM,
    unramifiedTowerChart_eq_constantsChart (hN := hN') (hπ := hπ') s hM']
  exact exists_mk_constantsChart_classTwoTranspose _ _ hM hM' _ _ g hg n z hz

variable [NeZero N0]
  (e : ∀ s, ClassTwoQuotient (unramifiedTower K p s) p ≃ₜ*
    ClassTwoQuotient (unramifiedTower K' p s) p)
  (he : ∀ s, letI := TauCeti.finiteIntermediateFieldValuativeRel E _ (unramifiedTower K p s)
    letI := TauCeti.finiteIntermediateFieldTopology E _ (unramifiedTower K p s)
    haveI := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _
      (unramifiedTower K p s)
    letI := TauCeti.finiteIntermediateFieldValuativeRel E _ (unramifiedTower K' p s)
    letI := TauCeti.finiteIntermediateFieldTopology E _ (unramifiedTower K' p s)
    haveI := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _
      (unramifiedTower K' p s)
    ∀ w : RamificationIndexDomain, 0 < (w : ℝ) →
      (classTwoFiltration (unramifiedTower K p s) p w).map
          (e s : ClassTwoQuotient (unramifiedTower K p s) p →*
            ClassTwoQuotient (unramifiedTower K' p s) p) =
        classTwoFiltration (unramifiedTower K' p s) p w)
  (hei : ∀ s, classTwoTranspose p (e (s + 1)).toContinuousMonoidHom ∘ₗ
      ArtinSchreierQuotient.map p
        (IntermediateField.inclusion (unramifiedTower_mono K' p (Nat.le_succ s))).toRingHom =
    ArtinSchreierQuotient.map p
        (IntermediateField.inclusion (unramifiedTower_mono K p (Nat.le_succ s))).toRingHom ∘ₗ
      classTwoTranspose p (e s).toContinuousMonoidHom)

/-- The compatible system of a family `e` of isomorphisms of the class-two quotients of the levels
of the towers of `K` and `K'` that map the filtrations onto each other in positive indices (`he`)
and whose transposes commute with the inclusions of the levels (`hei`): the transposes, read in the
charts of the two towers in `π` and `π'`. It is the compatible system that the paper attaches to an
isomorphism of Galois groups that respects the ramification filtrations, built from the class-two
quotients of the levels ([Abrashkin 2010, §§3, 6][Abrashkin2010]). -/
def classTwoTowerSystem : CompatibleSystem (AlgebraicClosure E) p N0 :=
  CompatibleSystem.ofUnramifiedTower hN hπ hN' hπ'
    (fun s ↦ classTwoTranspose p (e s).toContinuousMonoidHom)
    (fun s ↦ polarConj_cond_of_pole p fun n z hz ↦
      exists_mk_unramifiedTowerChart_classTwoTranspose hN hπ hN' hπ' (e s) (he s) n z hz) hei

omit [NeZero N0] in
/-- The endomorphism of level `s` of `classTwoTowerSystem hN hπ hN' hπ' e he hei` is the transpose
of `e s`, read in the charts of the levels. -/
theorem classTwoTowerSystem_toLinearMap (s : ℕ) :
    (classTwoTowerSystem hN hπ hN' hπ' e he hei).toLinearMap s =
      polarConj p (unramifiedTowerChart hN hπ s) (unramifiedTowerChart hN' hπ' s)
        (classTwoTranspose p (e s).toContinuousMonoidHom)
        (polarConj_cond_of_pole p fun n z hz ↦
          exists_mk_unramifiedTowerChart_classTwoTranspose hN hπ hN' hπ' (e s) (he s) n z hz) :=
  rfl

/-- `classTwoTowerSystem hN hπ hN' hπ' e he hei` is filtered: the transpose of the inverse of `e s`
is a left inverse of the transpose of `e s`, and both map the classes of series with poles of order
at most `n` to such classes. -/
theorem isFiltered_classTwoTowerSystem :
    (classTwoTowerSystem hN hπ hN' hπ' e he hei).IsFiltered := fun s ↦ by
  have hs := fun n z hz ↦ exists_mk_unramifiedTowerChart_classTwoTranspose hN' hπ' hN hπ
    (e s).symm (by
      let := TauCeti.finiteIntermediateFieldValuativeRel E _ (unramifiedTower K p s)
      let := TauCeti.finiteIntermediateFieldTopology E _ (unramifiedTower K p s)
      have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _
        (unramifiedTower K p s)
      let := TauCeti.finiteIntermediateFieldValuativeRel E _ (unramifiedTower K' p s)
      let := TauCeti.finiteIntermediateFieldTopology E _ (unramifiedTower K' p s)
      have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _
        (unramifiedTower K' p s)
      exact fun w hw ↦ map_symm_classTwoFiltration_of_map (he s w hw)) n z hz
  rw [classTwoTowerSystem_toLinearMap]
  exact ⟨injective_polarConj p _ _ _ _ _ (polarConj_cond_of_pole p hs)
    (classTwoTranspose_symm_comp_of_equiv (e s)), mapsPoleFiltration_polarConj p fun n z hz ↦
      exists_mk_unramifiedTowerChart_classTwoTranspose hN hπ hN' hπ' (e s) (he s) n z hz⟩

/-- The composite of `classTwoTowerSystem hN hπ hN' hπ' e he hei` with the system of a family `θ`
of field isomorphisms of the levels of the tower of `K'` onto those of the tower of `K` that
commutes with the inclusions has the outputs `LevelSpec` of the paper's results on one field at
every level `s` with `3 ≤ N0 * p ^ s`: its endomorphism of level `s` is the transpose of the
filtered automorphism of the class-two quotient of the level of `K` obtained from `e s` and the
isomorphism induced by `θ s` ([Abrashkin 2010, Props. 5.6 and 5.9][Abrashkin2010]). -/
theorem levelSpec_classTwoTowerSystem_comp
    {θ : ∀ s, unramifiedTower K' p s ≃+* unramifiedTower K p s} (hθ : IsTowerFamily p K' K θ)
    {s : ℕ} (hs : 3 ≤ N0 * p ^ s) :
    ((classTwoTowerSystem hN hπ hN' hπ' e he hei).comp
      (towerSystem hN' hπ' hN hπ θ hθ)).LevelSpec s := by
  let := TauCeti.finiteIntermediateFieldValuativeRel E _ (unramifiedTower K p s)
  let := TauCeti.finiteIntermediateFieldTopology E _ (unramifiedTower K p s)
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _ (unramifiedTower K p s)
  have := TauCeti.finiteIntermediateField_valuativeExtension E _ (unramifiedTower K p s)
  let := TauCeti.finiteIntermediateFieldValuativeRel E _ (unramifiedTower K' p s)
  let := TauCeti.finiteIntermediateFieldTopology E _ (unramifiedTower K' p s)
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _ (unramifiedTower K' p s)
  have hM := natCard_residueField_unramifiedTower_eq_pow K p hN s
  obtain ⟨Θ, hΘ⟩ := exists_algebraicClosure_ringEquiv (θ s)
  have hg : ∀ v : RamificationIndexDomain, 0 < (v : ℝ) →
      (classTwoFiltration (unramifiedTower K p s) p v).map
          ((e s).trans (classTwoQuotientCongr hΘ p) : ClassTwoQuotient (unramifiedTower K p s) p →*
            ClassTwoQuotient (unramifiedTower K p s) p) =
        classTwoFiltration (unramifiedTower K p s) p v := fun v hv ↦
    calc (classTwoFiltration (unramifiedTower K p s) p v).map
          ((e s).trans (classTwoQuotientCongr hΘ p) : ClassTwoQuotient (unramifiedTower K p s) p →*
            ClassTwoQuotient (unramifiedTower K p s) p)
        _ = ((classTwoFiltration (unramifiedTower K p s) p v).map
            (e s : ClassTwoQuotient (unramifiedTower K p s) p →*
              ClassTwoQuotient (unramifiedTower K' p s) p)).map
              (classTwoQuotientCongr hΘ p : ClassTwoQuotient (unramifiedTower K' p s) p →*
                ClassTwoQuotient (unramifiedTower K p s) p) := by
          rw [Subgroup.map_map]
          rfl
        _ = classTwoFiltration (unramifiedTower K p s) p v := by
          rw [he s v hv, map_classTwoQuotientCongr_classTwoFiltration]
  refine levelSpec_of_eq_constantsChart (unramifiedTower K p s).val.toRingHom hM
    (irreducible_algebraMap_unramifiedTower K p s hπ)
    (unramifiedTowerChart_eq_constantsChart (hN := hN) (hπ := hπ) s hM)
    ((e s).trans (classTwoQuotientCongr hΘ p)) hg hs _ ?_
    (polarConj_comp_cond p (polarConj_cond_of_pole p fun n z hz ↦
      exists_mk_unramifiedTowerChart_classTwoTranspose hN hπ hN' hπ' (e s) (he s) n z hz)
      (polarConj_map_symm_cond p _ _ (θ s))) ?_
  · rw [← classTwoTranspose_classTwoQuotientCongr hΘ p, ← classTwoTranspose_comp]
    rfl
  · rw [CompatibleSystem.comp_toLinearMap, classTwoTowerSystem_toLinearMap,
      towerSystem_toLinearMap, polarConj_comp]

/-- `classTwoTowerSystem hN hπ hN' hπ' e he hei` is of Galois type: it is filtered, and its
composite with the Frobenius system of a natural number `x` is its composite with the system of the
family of the level isomorphisms of the identity coordinate followed by the powers of exponent `x`
of the level Frobenius, which has the outputs of the results on one field
([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem isGaloisType_classTwoTowerSystem :
    (classTwoTowerSystem hN hπ hN' hπ' e he hei).IsGaloisType := by
  refine ⟨isFiltered_classTwoTowerSystem hN hπ hN' hπ' e he hei, fun s x hs ↦ ?_⟩
  have hx : ∀ s, levelRed p N0 (Nat.le_succ s) ((x : ZMod (N0 * p ^ (s + 1)))) =
      (x : ZMod (N0 * p ^ s)) := fun _ ↦ map_natCast _ x
  have h := levelSpec_classTwoTowerSystem_comp hN hπ hN' hπ' e he hei
    ((isTowerFamily_levelIso hN' hπ' hN hπ 1).trans
      (isTowerFamily_levelFrobeniusFamily hN hπ (n := fun s ↦ (x : ZMod (N0 * p ^ s))) hx)) hs
  rw [towerSystem_trans hN' hπ' hN hπ hN hπ (isTowerFamily_levelIso hN' hπ' hN hπ 1)
      (isTowerFamily_levelFrobeniusFamily hN hπ (n := fun s ↦ (x : ZMod (N0 * p ^ s))) hx),
    towerSystem_levelIso,
    towerSystem_levelFrobeniusFamily, CompatibleSystem.analyticSystem_one,
    CompatibleSystem.id_comp] at h
  exact h

/-! ## The normalizing family -/

/-- There is a family `ν` of field isomorphisms of the levels of the tower of `K'` onto those of the
tower of `K`, commuting with the inclusions, such that the composite of
`classTwoTowerSystem hN hπ hN' hπ' e he hei` with the system of `ν` is normalized: the family of the
level isomorphisms of the identity coordinate, followed by the level Frobenius of the twist index
and by the level isomorphisms of the inverse of the coordinate of the system. The composite is then
the twisted system composed with the analytic system of the inverse coordinate, whose analytic part
is the identity ([Abrashkin 2010, §§3.5, 6][Abrashkin2010]). -/
theorem exists_isNormalized_classTwoTowerSystem_comp :
    ∃ (ν : ∀ s, unramifiedTower K' p s ≃+* unramifiedTower K p s)
      (hν : IsTowerFamily p K' K ν),
        ((classTwoTowerSystem hN hπ hN' hπ' e he hei).comp
          (towerSystem hN' hπ' hN hπ ν hν)).IsNormalized := by
  have hG := isGaloisType_classTwoTowerSystem hN hπ hN' hπ' e he hei
  refine ⟨_, (isTowerFamily_levelIso hN' hπ' hN hπ 1).trans
    ((isTowerFamily_levelFrobeniusFamily hN hπ hG.levelRed_twistIndex).trans
      (isTowerFamily_levelIso hN hπ hN hπ hG.coordinate⁻¹)), ?_⟩
  rw [towerSystem_trans hN' hπ' hN hπ hN hπ (isTowerFamily_levelIso hN' hπ' hN hπ 1)
      ((isTowerFamily_levelFrobeniusFamily hN hπ hG.levelRed_twistIndex).trans
        (isTowerFamily_levelIso hN hπ hN hπ hG.coordinate⁻¹)),
    towerSystem_trans hN hπ hN hπ hN hπ (isTowerFamily_levelFrobeniusFamily hN hπ
      hG.levelRed_twistIndex) (isTowerFamily_levelIso hN hπ hN hπ hG.coordinate⁻¹),
    towerSystem_levelIso, towerSystem_levelFrobeniusFamily hN hπ hG.levelRed_twistIndex,
    towerSystem_levelIso,
    CompatibleSystem.analyticSystem_one, CompatibleSystem.id_comp,
    ← CompatibleSystem.comp_assoc]
  have hT : (classTwoTowerSystem hN hπ hN' hπ' e he hei).comp
      (CompatibleSystem.frobeniusSystem hG.twistIndex hG.levelRed_twistIndex) =
        hG.twistedSystem := rfl
  rw [hT]
  refine ⟨hG.isSpecial_twistedSystem.comp (CompatibleSystem.isSpecial_analyticSystem _),
    fun a b ↦ ?_⟩
  rw [CompatibleSystem.infCoeff_comp_congr_left hG.isSpecial_twistedSystem
    (CompatibleSystem.isSpecial_analyticSystem hG.coordinate)
    (CompatibleSystem.isSpecial_analyticSystem _)
    (fun a b ↦ (hG.infCoeff_twistedSystem_eq a b).trans
      (CompatibleSystem.infCoeff_analyticSystem_zero _ a b).symm),
    CompatibleSystem.analyticSystem_comp_inv, CompatibleSystem.infCoeff_id_zero]

/-- The family `ν` of `LocalFieldReconstruction.exists_isNormalized_classTwoTowerSystem_comp` is
unique: if `ν` and `ν'` both normalize `classTwoTowerSystem hN hπ hN' hπ' e he hei`, the system of
the automorphism family "first the inverse of `ν s`, then `ν' s`" of the tower of `K` is normalized,
so this family is the identity ([Abrashkin 2010, §3.5][Abrashkin2010]). -/
theorem eq_of_isNormalized_classTwoTowerSystem_comp
    {ν ν' : ∀ s, unramifiedTower K' p s ≃+* unramifiedTower K p s} (hν : IsTowerFamily p K' K ν)
    (hν' : IsTowerFamily p K' K ν')
    (h : ((classTwoTowerSystem hN hπ hN' hπ' e he hei).comp
      (towerSystem hN' hπ' hN hπ ν hν)).IsNormalized)
    (h' : ((classTwoTowerSystem hN hπ hN' hπ' e he hei).comp
      (towerSystem hN' hπ' hN hπ ν' hν')).IsNormalized) :
    ν = ν' := by
  have hχ := hν.symm.trans hν'
  have h1 : towerSystem hN' hπ' hN hπ ν' hν' = (towerSystem hN' hπ' hN hπ ν hν).comp
      (towerSystem hN hπ hN hπ (fun s ↦ (ν s).symm.trans (ν' s)) hχ) := by
    rw [← towerSystem_trans hN' hπ' hN hπ hN hπ hν hχ]
    exact towerSystem_congr hN' hπ' hN hπ hν' _
      (funext fun s ↦ RingEquiv.ext fun y ↦ by simp)
  have h2 : towerSystem hN hπ hN hπ (fun s ↦ (ν s).symm.trans (ν' s)) hχ =
      (((classTwoTowerSystem hN hπ hN' hπ' e he hei).comp
        (towerSystem hN' hπ' hN hπ ν hν)).symm h.1.2).comp
        ((classTwoTowerSystem hN hπ hN' hπ' e he hei).comp
          (towerSystem hN' hπ' hN hπ ν' hν')) := by
    rw [h1, ← CompatibleSystem.comp_assoc (classTwoTowerSystem hN hπ hN' hπ' e he hei),
      ← CompatibleSystem.comp_assoc, CompatibleSystem.symm_comp, CompatibleSystem.id_comp]
  have h3 := eq_refl_of_isNormalized_towerSystem hN hπ hχ (h2 ▸ h.symm.comp h')
  refine funext fun s ↦ RingEquiv.ext fun y ↦ ?_
  have h4 := DFunLike.congr_fun (h3 s) (ν s y)
  simp only [RingEquiv.trans_apply, RingEquiv.symm_apply_apply, RingEquiv.refl_apply] at h4
  exact h4.symm

/-- The conjugate of a normalized system `X` by the system of an automorphism family `σ` of the
tower of `K` that commutes with the inclusions is normalized: the system of the inverse family is a
Frobenius system composed with an analytic system, and the conjugates of a normalized system by
these are normalized ([Abrashkin 2010, §3.5][Abrashkin2010]). -/
theorem CompatibleSystem.IsNormalized.towerSystem_conj
    {X : CompatibleSystem (AlgebraicClosure E) p N0} (hX : X.IsNormalized)
    {σ : ∀ s, unramifiedTower K p s ≃+* unramifiedTower K p s} (hσ : IsTowerFamily p K K σ) :
    ((towerSystem hN hπ hN hπ σ hσ).comp
      (X.comp (towerSystem hN hπ hN hπ (fun s ↦ (σ s).symm) hσ.symm))).IsNormalized := by
  obtain ⟨m, hm, ψ, hW⟩ : ∃ (m : ∀ s, ZMod (N0 * p ^ s))
      (hm : ∀ s, levelRed p N0 (Nat.le_succ s) (m (s + 1)) = m s)
      (ψ : TauCeti.FormalCoordinate (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ 0))),
        towerSystem hN hπ hN hπ (fun s ↦ (σ s).symm) hσ.symm =
          (CompatibleSystem.frobeniusSystem m hm).comp (CompatibleSystem.analyticSystem ψ) :=
    ⟨_, _, _, towerSystem_eq_frobeniusSystem_comp hN hπ hσ.symm⟩
  have hSW : (towerSystem hN hπ hN hπ σ hσ).comp
      (towerSystem hN hπ hN hπ (fun s ↦ (σ s).symm) hσ.symm) = CompatibleSystem.id := by
    rw [← towerSystem_trans hN hπ hN hπ hN hπ hσ hσ.symm, ← towerSystem_refl hN hπ]
    exact towerSystem_congr hN hπ hN hπ _ _ (funext fun s ↦ RingEquiv.ext fun y ↦ by simp)
  have hWY : (towerSystem hN hπ hN hπ (fun s ↦ (σ s).symm) hσ.symm).comp
      ((CompatibleSystem.analyticSystem ψ⁻¹).comp
        (CompatibleSystem.frobeniusSystem (fun s ↦ -m s) (CompatibleSystem.levelRed_neg m hm))) =
      CompatibleSystem.id := by
    rw [hW, CompatibleSystem.comp_assoc, ← CompatibleSystem.comp_assoc
      (CompatibleSystem.analyticSystem ψ), CompatibleSystem.analyticSystem_comp_inv,
      CompatibleSystem.id_comp, CompatibleSystem.frobeniusSystem_comp_neg]
  have hY : towerSystem hN hπ hN hπ σ hσ = (CompatibleSystem.analyticSystem ψ⁻¹).comp
      (CompatibleSystem.frobeniusSystem (fun s ↦ -m s) (CompatibleSystem.levelRed_neg m hm)) := by
    rw [← CompatibleSystem.comp_id (towerSystem hN hπ hN hπ σ hσ), ← hWY,
      ← CompatibleSystem.comp_assoc, hSW, CompatibleSystem.id_comp]
  have hc := (hX.frobeniusConj m hm).conj (CompatibleSystem.isSpecial_analyticSystem ψ)
    (CompatibleSystem.isSpecial_analyticSystem ψ⁻¹) (CompatibleSystem.analyticSystem_inv_comp ψ)
  rw [hY, hW]
  simp only [CompatibleSystem.comp_assoc] at hc ⊢
  exact hc

/-- The normalizing family `ν` of `classTwoTowerSystem hN hπ hN' hπ' e he hei` is equivariant: if
automorphism families `σ` and `τ` of the towers of `K` and `K'`, commuting with the inclusions,
satisfy `T ∘ τ = σ ∘ T` for the transposes `T` of the `e s` and the maps induced by the inverses of
`σ s` and `τ s` (`hστ`), then `ν s (τ s y) = σ s (ν s y)`. The family "first `τ s`, then `ν s`,
then the inverse of `σ s`" normalizes the system as well, its composite being the conjugate of the
normalized composite by the system of `σ`, so it is `ν` by uniqueness
([Abrashkin 2010, §§3.5, 6][Abrashkin2010]). -/
theorem apply_eq_of_isNormalized_classTwoTowerSystem_comp
    {ν : ∀ s, unramifiedTower K' p s ≃+* unramifiedTower K p s} (hν : IsTowerFamily p K' K ν)
    (h : ((classTwoTowerSystem hN hπ hN' hπ' e he hei).comp
      (towerSystem hN' hπ' hN hπ ν hν)).IsNormalized)
    {σ : ∀ s, unramifiedTower K p s ≃+* unramifiedTower K p s} (hσ : IsTowerFamily p K K σ)
    {τ : ∀ s, unramifiedTower K' p s ≃+* unramifiedTower K' p s} (hτ : IsTowerFamily p K' K' τ)
    (hστ : ∀ s, classTwoTranspose p (e s).toContinuousMonoidHom ∘ₗ
        ArtinSchreierQuotient.map p (τ s).symm.toRingHom =
      ArtinSchreierQuotient.map p (σ s).symm.toRingHom ∘ₗ
        classTwoTranspose p (e s).toContinuousMonoidHom)
    (s : ℕ) (y : unramifiedTower K' p s) : ν s (τ s y) = σ s (ν s y) := by
  have h1 : (classTwoTowerSystem hN hπ hN' hπ' e he hei).comp
      (towerSystem hN' hπ' hN' hπ' τ hτ) =
      (towerSystem hN hπ hN hπ σ hσ).comp (classTwoTowerSystem hN hπ hN' hπ' e he hei) :=
    CompatibleSystem.ext fun s ↦ by
      rw [CompatibleSystem.comp_toLinearMap, CompatibleSystem.comp_toLinearMap,
        classTwoTowerSystem_toLinearMap, towerSystem_toLinearMap, towerSystem_toLinearMap,
        polarConj_comp, polarConj_comp]
      congr 1
      exact hστ s
  have hν' := hτ.trans (hν.trans hσ.symm)
  have hEq : (classTwoTowerSystem hN hπ hN' hπ' e he hei).comp
      (towerSystem hN' hπ' hN hπ _ hν') = (towerSystem hN hπ hN hπ σ hσ).comp
        (((classTwoTowerSystem hN hπ hN' hπ' e he hei).comp
          (towerSystem hN' hπ' hN hπ ν hν)).comp
          (towerSystem hN hπ hN hπ (fun s ↦ (σ s).symm) hσ.symm)) := by
    rw [towerSystem_trans hN' hπ' hN' hπ' hN hπ hτ (hν.trans hσ.symm),
      towerSystem_trans hN' hπ' hN hπ hN hπ hν hσ.symm, ← CompatibleSystem.comp_assoc, h1]
    simp only [CompatibleSystem.comp_assoc]
  have hu := eq_of_isNormalized_classTwoTowerSystem_comp hN hπ hN' hπ' e he hei hν hν' h
    (hEq ▸ h.towerSystem_conj hN hπ hσ)
  have h4 := DFunLike.congr_fun (congr_fun hu s) y
  simp only [RingEquiv.trans_apply] at h4
  rw [h4, RingEquiv.apply_symm_apply]

end Tower

end LocalFieldReconstruction
