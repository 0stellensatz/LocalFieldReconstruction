module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.ProP.SystemFieldIsomorphism
public import LocalFieldReconstruction.EqualChar.CompatibleSystem.TwistRigidity
public import LocalFieldReconstruction.EqualChar.CompatibleSystem.TraceCompatibility

/-!
# Comparability at infinity

Let `K ≤ L` be finite Galois extensions of a local field `E` of characteristic `p` inside its
maximal `p`-extension, and let `g` be an automorphism of the maximal pro-`p` quotient of the
absolute Galois group of `E` that respects the ramification filtration at the positive indices. This
file expresses a uniformizer `π` of `K` in a uniformizer `ϖ` of `L`, as a power series over the
constants of `L`, and compares the special admissible limit maps
`LocalFieldReconstruction.specialMapOf` of `K` and of `L` along this chart: the systems that `g`
induces for `K` and for `L` are comparable at infinity, their twists are equal, and the twisted
systems are comparable for the chart of the paper's field K″ ([Abrashkin 2010, §6][Abrashkin2010]).

## Main definitions

* `LocalFieldReconstruction.chartCoeff`: the series that the chart of `L` sends to the uniformizer
  of `K`, and `LocalFieldReconstruction.chartInf`, the same series over
  `maximalPExtensionConstantField E p`.
* `LocalFieldReconstruction.levelRestrict`: the map between the quotients of the levels that the
  inclusion of the levels induces, read in the charts.
* `LocalFieldReconstruction.twistedChartInf`: the chart of the smaller field in the larger one on
  the side of `proPCorrespondingField g L`, twisted by `LocalFieldReconstruction.twistAut` of `L`.

## Main statements

* `LocalFieldReconstruction.derivative_chartCoeff_ne_zero`: the chart has a nonzero derivative.
* `LocalFieldReconstruction.inclusion_constantsChart_le` and
  `LocalFieldReconstruction.inclusion_unramifiedTowerChart_le`: the inclusions of the fields and of
  their levels, read in the charts, are substitutions of the chart.
* `LocalFieldReconstruction.levelRestrict_galoisSystem`: the square of every level in the charts.
* `LocalFieldReconstruction.polarSubst_levelToInf` and
  `LocalFieldReconstruction.frobeniusTwist_levelToInf`: the restriction and the twists at infinity
  are the limits of those of the levels.
* `LocalFieldReconstruction.restrictionDual_comparable`: the systems of `L` and of `K`, twisted, are
  comparable.
* `LocalFieldReconstruction.twistAut_eq`: the twists of `L` and of `K` are equal.
* `LocalFieldReconstruction.restrictionCoeff_comp_specialMapOf`: the twisted limit maps are
  comparable for the chart `LocalFieldReconstruction.twistedChartInf`.

## Implementation notes

The paper passes from the levels to infinity without writing the argument out; here it is
`LocalFieldReconstruction.polarSubst_levelToInf`,
`LocalFieldReconstruction.frobeniusTwist_levelToInf` and `LocalFieldReconstruction.ext_levelToInf`.
The last rests on `LocalFieldReconstruction.exists_levelToInf_polarQuotientMonomial_eq`: every
monomial over `maximalPExtensionConstantField E p` comes from the same monomial at some level. The
twists of `K` and of `L` are equal by `LocalFieldReconstruction.twistAut_eq`, which the paper does
not state although its proof of Prop. 6.1(a) needs it: the paper appeals to its Prop. 3.5 instead,
whose proof uses that the map which the inclusion of the fields induces is surjective, which fails
for the ramified extensions. Here the equality is proved by the twist rigidity
`LocalFieldReconstruction.eq_of_comparable_frobeniusTwist`. The fields K″ and the isomorphisms α and
β of the paper are not constructed: they enter only through the chart
`LocalFieldReconstruction.twistedChartInf`. The series `LocalFieldReconstruction.chartInf` and
`LocalFieldReconstruction.twistedChartInf` have instances of `Fact` for their zero constant
coefficient and for being nonzero, which need the irreducibility of the uniformizer as an instance
of `Fact`.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

open ValuativeRel
open scoped PowerSeries LaurentSeries

namespace LocalFieldReconstruction

/-! ## The levels of two nested fields -/

section Mono

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  {p : ℕ} [hp : Fact p.Prime]

/-- For intermediate fields `K₁ ≤ L₁` (`h`) of `AlgebraicClosure E` that are local fields, with `K₁`
finite over `E`, the level `s` of the tower of `K₁` lies in the level `s` of the tower of `L₁`: the
unramified extension of degree `p ^ s` of `K₁` lies in that of `L₁`
([Abrashkin 2010, §3.7][Abrashkin2010]). -/
theorem unramifiedTower_mono_base {K₁ L₁ : IntermediateField E (AlgebraicClosure E)}
    [FiniteDimensional E K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
    [IsNonarchimedeanLocalField K₁] [ValuativeExtension E K₁] [ValuativeRel L₁]
    [TopologicalSpace L₁] [IsNonarchimedeanLocalField L₁] [ValuativeExtension E L₁]
    (h : K₁ ≤ L₁) (s : ℕ) :
    unramifiedTower K₁ p s ≤ unramifiedTower L₁ p s := by
  let := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have := isScalarTower_inclusion h
  have := valuativeExtension_inclusion h
  rw [unramifiedTower_eq_sup, unramifiedTower_eq_sup]
  exact sup_le_sup h (TauCeti.unramifiedExtension_le_of_dvd
    (Nat.mul_ne_zero TauCeti.inertiaDegree_pos.ne' (pow_ne_zero s hp.out.ne_zero))
    (mul_dvd_mul_right (Dvd.intro _ (TauCeti.inertiaDegree_tower E K₁ L₁).symm) _))

end Mono

section Transpose

variable (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  (p : ℕ) [hp : Fact p.Prime] [CharP E p] (g : ProPQuotient E p ≃ₜ* ProPQuotient E p)
  (hg : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
    (proPFiltration E p v).map (g : ProPQuotient E p →* ProPQuotient E p) = proPFiltration E p v)
  (K : IntermediateField E (AlgebraicClosure E)) [FiniteDimensional E K] [IsGalois E K]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeExtension E K]
  [ValuativeRel (proPCorrespondingField g K)] [TopologicalSpace (proPCorrespondingField g K)]
  [IsNonarchimedeanLocalField (proPCorrespondingField g K)]
  [ValuativeExtension E (proPCorrespondingField g K)] (hK : K ≤ maximalPExtension E p)

/-- Let `K ≤ L` (`hKL`) be finite Galois over `E` inside `maximalPExtension E p` (`hK`, `hL`), and
let `g` respect the filtrations at the positive indices (`hg`). Then the transposes
`towerTranspose E p g hg K hK s` and `towerTranspose E p g hg L hL s` commute with the maps that the
inclusions of the levels `s` of the towers, of `K` in `L` and of `proPCorrespondingField g K` in
`proPCorrespondingField g L`, induce on the Artin–Schreier quotients. This is the square of the
level `s` for the restriction from `L` to `K` ([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem towerTranspose_comp_map_le {L : IntermediateField E (AlgebraicClosure E)}
    [FiniteDimensional E L] [IsGalois E L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [ValuativeExtension E L]
    [ValuativeRel (proPCorrespondingField g L)] [TopologicalSpace (proPCorrespondingField g L)]
    [IsNonarchimedeanLocalField (proPCorrespondingField g L)]
    [ValuativeExtension E (proPCorrespondingField g L)] (hL : L ≤ maximalPExtension E p)
    (hKL : K ≤ L) (s : ℕ) :
    ArtinSchreierQuotient.map p
        (IntermediateField.inclusion (unramifiedTower_mono_base hKL s)).toRingHom ∘ₗ
          towerTranspose E p g hg K hK s =
      towerTranspose E p g hg L hL s ∘ₗ ArtinSchreierQuotient.map p
        (IntermediateField.inclusion
          (unramifiedTower_mono_base (proPCorrespondingField_mono g hKL) s)).toRingHom :=
  (artinSchreierTranspose_comp_map_eq_map_comp 1 (fun _ ↦ rfl)
    (unramifiedTower_le_maximalPExtension K p hK s)
    (unramifiedTower_le_maximalPExtension _ p (proPCorrespondingField_le_maximalPExtension g K) s)
    g (proPIncl_towerEquiv E p g hg K hK s) (proPIncl_towerEquiv E p g hg L hL s)
    (by rw [QuotientGroup.mk_one, map_one]) (fun _ ↦ rfl)).symm

/-- Let `K` be finite Galois over `E` inside `maximalPExtension E p` (`hK`), and let `g` respect the
filtrations at the positive indices (`hg`). For elements `τ` and `τ'` of the absolute Galois group
of `E` whose classes `g` matches (`hτ`), the transpose `towerTranspose E p g hg K hK s` intertwines
the maps that the restrictions of `galoisAut τ'` and of `galoisAut τ` to the levels `s` of the
towers induce on the Artin–Schreier quotients ([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem towerTranspose_comp_map_restrictNormal {τ τ' : Field.absoluteGaloisGroup E}
    (hτ : g (QuotientGroup.mk τ) = QuotientGroup.mk τ') (s : ℕ) :
    towerTranspose E p g hg K hK s ∘ₗ ArtinSchreierQuotient.map p
        ((galoisAut τ').restrictNormal
          (unramifiedTower (proPCorrespondingField g K) p s)).toRingEquiv.toRingHom =
      ArtinSchreierQuotient.map p
          ((galoisAut τ).restrictNormal (unramifiedTower K p s)).toRingEquiv.toRingHom ∘ₗ
        towerTranspose E p g hg K hK s :=
  artinSchreierTranspose_comp_map_eq_map_comp τ
    (fun x ↦ AlgEquiv.restrictNormal_commutes (galoisAut τ) (unramifiedTower K p s) x)
    (unramifiedTower_le_maximalPExtension K p hK s)
    (unramifiedTower_le_maximalPExtension _ p (proPCorrespondingField_le_maximalPExtension g K) s)
    g (proPIncl_towerEquiv E p g hg K hK s) (proPIncl_towerEquiv E p g hg K hK s) hτ
    (fun x ↦ AlgEquiv.restrictNormal_commutes (galoisAut τ') _ x)

end Transpose

/-! ## The chart of the smaller field in the larger one -/

section Chart

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  {p : ℕ} [hp : Fact p.Prime] [CharP E p]

section Generic

variable {K₁ L₁ : IntermediateField E (AlgebraicClosure E)} [ValuativeRel K₁]
  [ValuativeExtension E K₁] [ValuativeRel L₁] [ValuativeExtension E L₁] (h : K₁ ≤ L₁)

omit [CharP E p] in
theorem inclusion_mem_integer (x : 𝒪[K₁]) :
    IntermediateField.inclusion h (x : K₁) ∈ 𝒪[L₁] := by
  let := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have := valuativeExtension_inclusion h
  exact (algebraMap 𝒪[K₁] 𝒪[L₁] x).property

omit [CharP E p] in
private theorem valuation_inclusion_lt_one {x : K₁} (hx : valuation K₁ x < 1) :
    valuation L₁ (IntermediateField.inclusion h x) < 1 := by
  let := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have := valuativeExtension_inclusion h
  have h1 := (valuation K₁).vlt_one_iff.2 hx
  rw [← ValuativeExtension.vlt_iff_vlt (B := L₁), map_one] at h1
  exact (valuation L₁).vlt_one_iff.1 h1

omit [CharP E p] in
private theorem not_isUnit_inclusion {x : 𝒪[K₁]} (hx : ¬ IsUnit x) :
    ¬ IsUnit (⟨_, inclusion_mem_integer h x⟩ : 𝒪[L₁]) :=
  Valuation.Integer.not_isUnit_iff_valuation_lt_one.2
    (valuation_inclusion_lt_one h (Valuation.Integer.not_isUnit_iff_valuation_lt_one.1 hx))

/-- Let `K₁ ≤ L₁` (`h`) be intermediate fields of `AlgebraicClosure E` that are local fields, with
uniformizers `π₁` and `ϖ₁` and residue fields of `p ^ N` and `p ^ N'` elements, where `N` divides
`N'`. If a nonzero power series `θ` with zero constant coefficient expresses `π₁` in the chart of
`L₁` (`hθπ`), the inclusion of `K₁` in `L₁` reads in the charts as the substitution of `θ` after the
inclusion of the coefficients. -/
private theorem inclusion_constantsChart_eq [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]
    [TopologicalSpace L₁] [IsNonarchimedeanLocalField L₁] {N N' : ℕ} (hN : Nat.card 𝓀[K₁] = p ^ N)
    (hN' : Nat.card 𝓀[L₁] = p ^ N') (hNN : N ∣ N') {π₁ : 𝒪[K₁]} (hπ₁ : Irreducible π₁)
    {ϖ₁ : 𝒪[L₁]} (hϖ₁ : Irreducible ϖ₁)
    {θ : PowerSeries (powFixedSubfield (AlgebraicClosure E) p N')}
    (hθ : PowerSeries.constantCoeff θ = 0) (hθ₀ : θ ≠ 0)
    (hθπ : ((constantsChart L₁.val.toRingHom hN' hϖ₁ θ : L₁) : AlgebraicClosure E) =
      ((π₁ : K₁) : AlgebraicClosure E))
    (z : LaurentSeries (powFixedSubfield (AlgebraicClosure E) p N)) :
    IntermediateField.inclusion h (constantsChart K₁.val.toRingHom hN hπ₁ z) =
      constantsChart L₁.val.toRingHom hN' hϖ₁ (TauCeti.LaurentSeries.substAlgHom hθ hθ₀
        (HahnSeries.mapRingHom (Subfield.inclusion (powFixedSubfield_mono _ p hNN)) z)) := by
  have key : (IntermediateField.inclusion h).toRingHom.comp
      (constantsChart K₁.val.toRingHom hN hπ₁).toRingHom =
      (constantsChart L₁.val.toRingHom hN' hϖ₁).toRingHom.comp
        ((TauCeti.LaurentSeries.substAlgHom hθ hθ₀).toRingHom.comp
          (HahnSeries.mapRingHom (Subfield.inclusion (powFixedSubfield_mono _ p hNN)))) := by
    refine laurentSeries_ringHom_ext_of_valuation_lt_one (fun f ↦ ?_) (fun f ↦ ?_) (fun c ↦ ?_)
      ?_ ?_
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe]
      exact inclusion_mem_integer h ⟨_, constantsChart_ofPowerSeries_mem K₁.val.toRingHom hN hπ₁ f⟩
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      rw [HahnSeries.mapRingHom_apply, HahnSeries.map_ofPowerSeries,
        TauCeti.LaurentSeries.substAlgHom_coe]
      exact constantsChart_ofPowerSeries_mem L₁.val.toRingHom hN' hϖ₁ _
    · apply Subtype.val_injective
      change ((constantsChart K₁.val.toRingHom hN hπ₁ (HahnSeries.C c) : K₁) :
          AlgebraicClosure E) =
        ((constantsChart L₁.val.toRingHom hN' hϖ₁ (TauCeti.LaurentSeries.substAlgHom hθ hθ₀
          (HahnSeries.mapRingHom _ (HahnSeries.C c))) : L₁) : AlgebraicClosure E)
      rw [HahnSeries.mapRingHom_apply, HahnSeries.map_C]
      conv_rhs => rw [HahnSeries.C_apply, TauCeti.LaurentSeries.substAlgHom_single, zpow_zero,
        mul_one]
      exact (ι_constantsChart_C K₁.val.toRingHom hN hπ₁ c).trans
        (ι_constantsChart_C L₁.val.toRingHom hN' hϖ₁
          (Subfield.inclusion (powFixedSubfield_mono _ p hNN) c)).symm
    · apply Subtype.val_injective
      change ((constantsChart K₁.val.toRingHom hN hπ₁ _ : K₁) : AlgebraicClosure E) =
        ((constantsChart L₁.val.toRingHom hN' hϖ₁ (TauCeti.LaurentSeries.substAlgHom hθ hθ₀
          (HahnSeries.mapRingHom _ _)) : L₁) : AlgebraicClosure E)
      rw [constantsChart_X, HahnSeries.mapRingHom_apply, HahnSeries.map_ofPowerSeries,
        PowerSeries.map_X, HahnSeries.ofPowerSeries_X,
        TauCeti.LaurentSeries.substAlgHom_single_one, hθπ]
    · change valuation L₁ (IntermediateField.inclusion h
        (constantsChart K₁.val.toRingHom hN hπ₁ _)) < 1
      rw [constantsChart_X]
      exact valuation_inclusion_lt_one h
        (Valuation.Integer.not_isUnit_iff_valuation_lt_one.1 hπ₁.not_isUnit)
  have hz := RingHom.congr_fun key z
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at hz
  exact hz

end Generic

variable {K L : IntermediateField E (AlgebraicClosure E)} [ValuativeRel K] [ValuativeExtension E K]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension E L]
  (hKL : K ≤ L)

omit [CharP E p] in
include hKL in
/-- For intermediate fields `K ≤ L` (`hKL`) of `AlgebraicClosure E` that are local fields, whose
residue fields have `p ^ N` and `p ^ M` elements (`hNK`, `hML`), `N` divides `M`: the residue field
of `L` is an extension of that of `K`, of degree the residue degree of `L` over `K`. -/
theorem dvd_of_natCard_residueField_eq_pow [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {N M : ℕ} (hNK : Nat.card 𝓀[K] = p ^ N)
    (hML : Nat.card 𝓀[L] = p ^ M) : N ∣ M := by
  let := (IntermediateField.inclusion hKL).toRingHom.toAlgebra
  have := valuativeExtension_inclusion hKL
  have h := TauCeti.natCard_residueField K L
  rw [hNK, hML, ← pow_mul] at h
  exact Dvd.intro _ (Nat.pow_right_injective hp.out.two_le h).symm

variable (hK : K ≤ maximalPExtension E p) (hL : L ≤ maximalPExtension E p) {N0 M0 : ℕ}
  (hN : Nat.card 𝓀[K] = p ^ N0) (hM : Nat.card 𝓀[L] = p ^ M0) {π : 𝒪[K]} (hπ : Irreducible π)
  {ϖ : 𝒪[L]} (hϖ : Irreducible ϖ)

variable (π) in
/-- For intermediate fields `K ≤ L` (`hKL`) of `AlgebraicClosure E` that are local fields, the
residue field of `L` having `p ^ M0` elements (`hM`), an element `π` of `𝒪[K]` and a uniformizer `ϖ`
of `L` (`hϖ`), the power series over `powFixedSubfield (AlgebraicClosure E) p M0` that the chart
`constantsChart L.val.toRingHom hM hϖ` sends to `π`. When `π` is a uniformizer of `K`, it expresses
`π` as a power series in `ϖ`. The paper names uniformizers of `K` and of `L` but does not write this
series down ([Abrashkin 2010, §6][Abrashkin2010]). -/
def chartCoeff : PowerSeries (powFixedSubfield (AlgebraicClosure E) p M0) :=
  PowerSeries.map (powFixedSubfieldEquiv L.val.toRingHom hM).symm.toRingHom
    ((powerSeriesEquiv p hϖ).symm ⟨_, inclusion_mem_integer hKL π⟩)

variable (π) in
/-- Under the hypotheses of `LocalFieldReconstruction.chartCoeff`, the chart of `L` in `ϖ` sends
`chartCoeff hKL hM π hϖ` to `π`. -/
theorem constantsChart_chartCoeff :
    constantsChart L.val.toRingHom hM hϖ (chartCoeff hKL hM π hϖ) =
      IntermediateField.inclusion hKL (π : K) := by
  rw [constantsChart_ofPowerSeries, chartCoeff, ← RingHom.comp_apply, ← PowerSeries.map_comp,
    RingEquiv.toRingHom_comp_symm_toRingHom, PowerSeries.map_id, id_eq,
    RingEquiv.apply_symm_apply]

variable (π) in
/-- Under the hypotheses of `LocalFieldReconstruction.chartCoeff`, the chart of `L` in `ϖ` sends
`chartCoeff hKL hM π hϖ` to `π`, read in `AlgebraicClosure E`. -/
theorem coe_constantsChart_chartCoeff :
    ((constantsChart L.val.toRingHom hM hϖ (chartCoeff hKL hM π hϖ) : L) :
      AlgebraicClosure E) = ((π : K) : AlgebraicClosure E) :=
  congrArg Subtype.val (constantsChart_chartCoeff hKL hM π hϖ)

include hπ in
/-- Under the hypotheses of `LocalFieldReconstruction.chartCoeff`, with `π` a uniformizer of `K`
(`hπ`), the series `chartCoeff hKL hM π hϖ` has zero constant coefficient: `π` is not a unit of
`𝒪[L]`. -/
theorem constantCoeff_chartCoeff : PowerSeries.constantCoeff (chartCoeff hKL hM π hϖ) = 0 := by
  have hy : ¬ IsUnit ((powerSeriesEquiv p hϖ).symm ⟨_, inclusion_mem_integer hKL π⟩) := fun h ↦
    not_isUnit_inclusion hKL hπ.not_isUnit (by simpa using h.map (powerSeriesEquiv p hϖ))
  rw [chartCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]
  by_contra h0
  refine hy (PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 fun h1 ↦ h0 ?_))
  rw [h1, map_zero]

include hπ in
/-- Under the hypotheses of `LocalFieldReconstruction.chartCoeff`, with `π` a uniformizer of `K`
(`hπ`), the series `chartCoeff hKL hM π hϖ` is nonzero. -/
theorem chartCoeff_ne_zero : chartCoeff hKL hM π hϖ ≠ 0 := fun h0 ↦ by
  have h := constantsChart_chartCoeff hKL hM π hϖ
  rw [h0, map_zero, map_zero] at h
  exact hπ.ne_zero (Subtype.ext (Subtype.ext (congrArg Subtype.val h).symm))

include hπ in
/-- Under the hypotheses of `LocalFieldReconstruction.chartCoeff`, with `π` a uniformizer of `K`
(`hπ`) and `L` Galois over `E`, the series `chartCoeff hKL hM π hϖ` has a nonzero derivative.
Otherwise it is a `p`-th power, so `π` is the `p`-th power of an element of `L`; that element is
separable over `K` and purely inseparable over `K`, so it lies in `K`, which contradicts the
irreducibility of `π`. -/
theorem derivative_chartCoeff_ne_zero [IsGalois E L] : d⁄dX (chartCoeff hKL hM π hϖ) ≠ 0 := by
  intro hd
  have hM0 : 0 < M0 := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    rw [h0, pow_zero, Nat.card_eq_one_iff_unique] at hM
    exact not_subsingleton _ hM.1
  have := perfectRing_of_le_constantSubfield (powFixedSubfield (AlgebraicClosure E) p M0)
    (powFixedSubfield_le_constantSubfield _ p hM0)
  set f := chartCoeff hKL hM π hϖ
  set u := PowerSeries.map
    (frobeniusEquiv (powFixedSubfield (AlgebraicClosure E) p M0) p).symm.toRingHom
    (PowerSeries.cartier (powFixedSubfield (AlgebraicClosure E) p M0) p 0 f)
  have hu : u ^ p = f := by
    have hmap : PowerSeries.map (frobenius _ p) u =
        PowerSeries.cartier (powFixedSubfield (AlgebraicClosure E) p M0) p 0 f := by
      ext n
      simp [u, PowerSeries.coeff_map]
    rw [← PowerSeries.map_frobenius_expand p hp.out.ne_zero, PowerSeries.map_expand, hmap,
      PowerSeries.expand_cartier_of_derivative_eq_zero hd]
  -- the image `y` of `u` in `L` is a `p`-th root of `π`
  set y : L := constantsChart L.val.toRingHom hM hϖ u
  have hy : y ^ p = IntermediateField.inclusion hKL (π : K) := by
    rw [← constantsChart_chartCoeff hKL hM π hϖ, show chartCoeff hKL hM π hϖ = u ^ p from hu.symm,
      map_pow, map_pow]
  have hyΩ : (y : AlgebraicClosure E) ^ p = ((π : K) : AlgebraicClosure E) :=
    congrArg Subtype.val hy
  -- `y` is separable over `K`, so it lies in `K`
  have hsep : IsSeparable K (y : AlgebraicClosure E) := by
    have h1 : IsSeparable E y := Algebra.IsSeparable.isSeparable E y
    rw [IsSeparable, IntermediateField.minpoly_eq] at h1
    exact IsSeparable.tower_top K h1
  have hbot : (y : AlgebraicClosure E) ∈ (⊥ : IntermediateField K (AlgebraicClosure E)) := by
    rw [← separableClosure_inf_perfectClosure]
    exact ⟨mem_separableClosure_iff.2 hsep, (mem_perfectClosure_iff_pow_mem p).2
      ⟨1, by rw [pow_one, hyΩ]; exact ⟨π, rfl⟩⟩⟩
  obtain ⟨z, hz⟩ := IntermediateField.mem_bot.1 hbot
  have hzp : z ^ p = (π : K) := Subtype.ext <| by
    rw [IntermediateField.coe_pow, ← hyΩ]
    exact congrArg (· ^ p) hz
  -- so `π` is a `p`-th power in `𝒪[K]`
  have hzO : z ∈ 𝒪[K] := by
    have h1 : valuation K (π : K) ≤ 1 := π.property
    rw [← hzp, map_pow] at h1
    exact (pow_le_one_iff hp.out.ne_zero).1 h1
  have hw : (⟨z, hzO⟩ : 𝒪[K]) ^ p = π := Subtype.ext (by simpa using hzp)
  exact not_irreducible_pow hp.out.one_lt.ne' (hw ▸ hπ)

include hπ in
/-- Under the hypotheses of `LocalFieldReconstruction.constantCoeff_chartCoeff`, the image of
`chartCoeff hKL hM π hϖ` under a ring homomorphism `γ` to a field has zero constant coefficient. -/
theorem constantCoeff_map_chartCoeff {k : Type*} [Field k]
    (γ : powFixedSubfield (AlgebraicClosure E) p M0 →+* k) :
    PowerSeries.constantCoeff (PowerSeries.map γ (chartCoeff hKL hM π hϖ)) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_chartCoeff hKL hM hπ hϖ, map_zero]

include hπ in
/-- Under the hypotheses of `LocalFieldReconstruction.chartCoeff_ne_zero`, the image of
`chartCoeff hKL hM π hϖ` under a ring homomorphism `γ` to a field is nonzero. -/
theorem map_chartCoeff_ne_zero {k : Type*} [Field k]
    (γ : powFixedSubfield (AlgebraicClosure E) p M0 →+* k) :
    PowerSeries.map γ (chartCoeff hKL hM π hϖ) ≠ 0 :=
  (PowerSeries.map_eq_zero _ γ).not.2 (chartCoeff_ne_zero hKL hM hπ hϖ)

include hπ in
/-- Under the hypotheses of `LocalFieldReconstruction.derivative_chartCoeff_ne_zero`, the image of
`chartCoeff hKL hM π hϖ` under a ring homomorphism `γ` to a field has a nonzero derivative. -/
theorem derivative_map_chartCoeff_ne_zero [IsGalois E L] {k : Type*} [Field k]
    (γ : powFixedSubfield (AlgebraicClosure E) p M0 →+* k) :
    d⁄dX (PowerSeries.map γ (chartCoeff hKL hM π hϖ)) ≠ 0 := by
  rw [PowerSeries.derivative_map, Ne, PowerSeries.map_eq_zero]
  exact derivative_chartCoeff_ne_zero hKL hM hπ hϖ

variable (π) in
/-- Under the hypotheses of `LocalFieldReconstruction.chartCoeff`, the series
`chartCoeff hKL hM π hϖ` with its coefficients in
`powFixedSubfield (AlgebraicClosure E) p (M0 * p ^ s)`, the residue field of the level `s` of the
tower of `L`. -/
def levelChartCoeff (s : ℕ) : PowerSeries (powFixedSubfield (AlgebraicClosure E) p (M0 * p ^ s)) :=
  PowerSeries.map (Subfield.inclusion (powFixedSubfield_mono _ p (dvd_mul_right M0 (p ^ s))))
    (chartCoeff hKL hM π hϖ)

include hπ in
/-- Under the hypotheses of `LocalFieldReconstruction.constantCoeff_chartCoeff`, the series
`levelChartCoeff hKL hM π hϖ s` has zero constant coefficient. -/
theorem constantCoeff_levelChartCoeff (s : ℕ) :
    PowerSeries.constantCoeff (levelChartCoeff hKL hM π hϖ s) = 0 :=
  constantCoeff_map_chartCoeff hKL hM hπ hϖ _

include hπ in
/-- Under the hypotheses of `LocalFieldReconstruction.chartCoeff_ne_zero`, the series
`levelChartCoeff hKL hM π hϖ s` is nonzero. -/
theorem levelChartCoeff_ne_zero (s : ℕ) : levelChartCoeff hKL hM π hϖ s ≠ 0 :=
  map_chartCoeff_ne_zero hKL hM hπ hϖ _

variable [FiniteDimensional E L]

variable (π) in
/-- Under the hypotheses of `LocalFieldReconstruction.chartCoeff`, with `L` finite over `E` inside
`maximalPExtension E p` (`hL`), the series `chartCoeff hKL hM π hϖ` with its coefficients in
`maximalPExtensionConstantField E p`, the residue field of `maximalPExtension E p`. When `π` is a
uniformizer of `K`, it expresses `π` as a power series in `ϖ` over that field. -/
def chartInf : PowerSeries (maximalPExtensionConstantField E p) :=
  PowerSeries.map (Subfield.inclusion ((powFixedSubfield_mono _ p (dvd_mul_right M0 (p ^ 0))).trans
    (powFixedSubfield_le_maximalPExtensionConstantField L p hL hM 0))) (chartCoeff hKL hM π hϖ)

include hπ in
/-- Under the hypotheses of `LocalFieldReconstruction.chartInf`, with `π` a uniformizer of `K`
(`hπ`), the series `chartInf hKL hL hM π hϖ` has zero constant coefficient. -/
theorem constantCoeff_chartInf : PowerSeries.constantCoeff (chartInf hKL hL hM π hϖ) = 0 :=
  constantCoeff_map_chartCoeff hKL hM hπ hϖ _

include hπ in
/-- Under the hypotheses of `LocalFieldReconstruction.chartInf`, with `π` a uniformizer of `K`
(`hπ`), the series `chartInf hKL hL hM π hϖ` is nonzero. -/
theorem chartInf_ne_zero : chartInf hKL hL hM π hϖ ≠ 0 :=
  map_chartCoeff_ne_zero hKL hM hπ hϖ _

include hπ in
/-- Under the hypotheses of `LocalFieldReconstruction.chartInf`, with `π` a uniformizer of `K`
(`hπ`) and `L` Galois over `E`, the series `chartInf hKL hL hM π hϖ` has a nonzero derivative. -/
theorem derivative_chartInf_ne_zero [IsGalois E L] : d⁄dX (chartInf hKL hL hM π hϖ) ≠ 0 :=
  derivative_map_chartCoeff_ne_zero hKL hM hπ hϖ _

/-- Under the hypotheses of `LocalFieldReconstruction.chartInf`, with the irreducibility of `π`
given as an instance of `Fact`, the series `chartInf hKL hL hM π hϖ` has zero constant
coefficient. -/
instance fact_constantCoeff_chartInf [Fact (Irreducible π)] :
    Fact (PowerSeries.constantCoeff (chartInf hKL hL hM π hϖ) = 0) :=
  ⟨constantCoeff_chartInf hKL hL hM Fact.out hϖ⟩

/-- Under the hypotheses of `LocalFieldReconstruction.chartInf`, with the irreducibility of `π`
given as an instance of `Fact`, the series `chartInf hKL hL hM π hϖ` is nonzero. -/
instance fact_chartInf_ne_zero [Fact (Irreducible π)] : Fact (chartInf hKL hL hM π hϖ ≠ 0) :=
  ⟨chartInf_ne_zero hKL hL hM Fact.out hϖ⟩

variable [TopologicalSpace K] [IsNonarchimedeanLocalField K]

omit [FiniteDimensional E L] in
/-- Let `K ≤ L` (`hKL`) be intermediate fields of `AlgebraicClosure E` that are local fields, with
uniformizers `π` and `ϖ` (`hπ`, `hϖ`) and residue fields of `p ^ N` and `p ^ M0` elements (`hNK`,
`hM`), where `N` divides `M0` (`hNM`). In the charts of `K` and of `L`, the inclusion of `K` in `L`
is the substitution of `chartCoeff hKL hM π hϖ` for the variable, after the inclusion of the
coefficients ([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem inclusion_constantsChart_le {N : ℕ} (hNK : Nat.card 𝓀[K] = p ^ N) (hNM : N ∣ M0)
    (z : LaurentSeries (powFixedSubfield (AlgebraicClosure E) p N)) :
    IntermediateField.inclusion hKL (constantsChart K.val.toRingHom hNK hπ z) =
      constantsChart L.val.toRingHom hM hϖ (TauCeti.LaurentSeries.substAlgHom
        (constantCoeff_chartCoeff hKL hM hπ hϖ) (chartCoeff_ne_zero hKL hM hπ hϖ)
        (HahnSeries.mapRingHom (Subfield.inclusion (powFixedSubfield_mono _ p hNM)) z)) :=
  inclusion_constantsChart_eq hKL hNK hM hNM hπ hϖ _ _ (coe_constantsChart_chartCoeff hKL hM π hϖ)
    z

variable [FiniteDimensional E K]

/-- Let `K ≤ L` (`hKL`) be intermediate fields of `AlgebraicClosure E` that are local fields finite
over `E`, with uniformizers `π` and `ϖ` (`hπ`, `hϖ`) and residue fields of `p ^ N0` and `p ^ M0`
elements (`hN`, `hM`). In the charts of the levels `s` of the towers, the inclusion of the level of
`K` in that of `L` is the substitution of `levelChartCoeff hKL hM π hϖ s` for the variable, after
the inclusion of the coefficients ([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem inclusion_unramifiedTowerChart_le (s : ℕ)
    (z : LaurentSeries (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s))) :
    IntermediateField.inclusion (unramifiedTower_mono_base hKL s)
        (unramifiedTowerChart hN hπ s z) =
      unramifiedTowerChart hM hϖ s (TauCeti.LaurentSeries.substAlgHom
        (constantCoeff_levelChartCoeff hKL hM hπ hϖ s) (levelChartCoeff_ne_zero hKL hM hπ hϖ s)
        (HahnSeries.mapRingHom (Subfield.inclusion (powFixedSubfield_mono _ p
          (mul_dvd_mul_right (dvd_of_natCard_residueField_eq_pow hKL hN hM) (p ^ s)))) z)) := by
  let := TauCeti.finiteIntermediateFieldValuativeRel E _ (unramifiedTower K p s)
  let := TauCeti.finiteIntermediateFieldTopology E _ (unramifiedTower K p s)
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _ (unramifiedTower K p s)
  have := TauCeti.finiteIntermediateField_valuativeExtension E _ (unramifiedTower K p s)
  let := TauCeti.finiteIntermediateFieldValuativeRel E _ (unramifiedTower L p s)
  let := TauCeti.finiteIntermediateFieldTopology E _ (unramifiedTower L p s)
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _ (unramifiedTower L p s)
  have := TauCeti.finiteIntermediateField_valuativeExtension E _ (unramifiedTower L p s)
  have hNs : Nat.card 𝓀[unramifiedTower K p s] = p ^ (N0 * p ^ s) := by
    rw [natCard_residueField_unramifiedTower, hN, ← pow_mul]
  have hMs : Nat.card 𝓀[unramifiedTower L p s] = p ^ (M0 * p ^ s) := by
    rw [natCard_residueField_unramifiedTower, hM, ← pow_mul]
  -- the uniformizers of the levels, read in `AlgebraicClosure E`
  have hX := coe_unramifiedTowerChart_X (hN := hN) (hπ := hπ) (s := s)
  rw [unramifiedTowerChart_eq_constantsChart s hNs, constantsChart_X] at hX
  have hθ := coe_unramifiedTowerChart_mapRingHom_eq_constantsChart (hN := hM) (hπ := hϖ) s
    ((chartCoeff hKL hM π hϖ : PowerSeries _) : LaurentSeries _)
  rw [HahnSeries.mapRingHom_apply, HahnSeries.map_ofPowerSeries,
    unramifiedTowerChart_eq_constantsChart s hMs, coe_constantsChart_chartCoeff, ← hX] at hθ
  rw [unramifiedTowerChart_eq_constantsChart s hNs, unramifiedTowerChart_eq_constantsChart s hMs]
  exact inclusion_constantsChart_eq (unramifiedTower_mono_base hKL s) hNs hMs
    (mul_dvd_mul_right (dvd_of_natCard_residueField_eq_pow hKL hN hM) (p ^ s)) _ _ _ _ hθ z

/-- Under the hypotheses of `LocalFieldReconstruction.inclusion_unramifiedTowerChart_le`, the map
from the quotient of the level `s` of `K` to that of `L` that the inclusion of the levels induces,
read in the charts: the inclusion of the coefficients followed by the substitution of
`levelChartCoeff hKL hM π hϖ s`. It is the transpose of the map that the inclusion of the Galois
group of the level `s` of `L` in that of `K` induces on the abelianized inertia groups modulo `p`
([Abrashkin 2010, §6][Abrashkin2010]). -/
def levelRestrict (s : ℕ) :
    levelSpace (AlgebraicClosure E) p N0 s →+ levelSpace (AlgebraicClosure E) p M0 s :=
  (polarSubst p (constantCoeff_levelChartCoeff hKL hM hπ hϖ s)
    (levelChartCoeff_ne_zero hKL hM hπ hϖ s)).comp
      (polarQuotientMap p (Subfield.inclusion (powFixedSubfield_mono _ p
        (mul_dvd_mul_right (dvd_of_natCard_residueField_eq_pow hKL hN hM) (p ^ s)))))

omit [FiniteDimensional E K] [FiniteDimensional E L] in
/-- `levelRestrict hKL hN hM hπ hϖ s` sends the class of `z` to the class of the substitution of
`levelChartCoeff hKL hM π hϖ s` into `z`, with its coefficients included in the level field of
`L`. -/
theorem levelRestrict_mk (s : ℕ)
    (z : LaurentSeries (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s))) :
    levelRestrict hKL hN hM hπ hϖ s (ArtinSchreierPolarQuotient.mk p (integralPart _) z) =
      ArtinSchreierPolarQuotient.mk p (integralPart _) (TauCeti.LaurentSeries.substAlgHom
        (constantCoeff_levelChartCoeff hKL hM hπ hϖ s) (levelChartCoeff_ne_zero hKL hM hπ hϖ s)
        (HahnSeries.mapRingHom (Subfield.inclusion (powFixedSubfield_mono _ p
          (mul_dvd_mul_right (dvd_of_natCard_residueField_eq_pow hKL hN hM) (p ^ s)))) z)) :=
  rfl

/-- Let `K ≤ L` (`hKL`) be intermediate fields of `AlgebraicClosure E` that are local fields finite
over `E` inside `maximalPExtension E p` (`hK`, `hL`), with uniformizers `π` and `ϖ` (`hπ`, `hϖ`) and
residue fields of `p ^ N0` and `p ^ M0` elements (`hN`, `hM`). On the image of the level `s`, the
substitution of `chartInf hKL hL hM π hϖ` is `levelRestrict hKL hN hM hπ hϖ s`: the restriction at
infinity is the limit of the restrictions of the levels. The paper uses this passage to the limit
without writing it out ([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem polarSubst_levelToInf (s : ℕ) (v : levelSpace (AlgebraicClosure E) p N0 s) :
    polarSubst p (constantCoeff_chartInf hKL hL hM hπ hϖ) (chartInf_ne_zero hKL hL hM hπ hϖ)
        (levelToInf p N0 (maximalPExtensionConstantField E p)
          (powFixedSubfield_le_maximalPExtensionConstantField K p hK hN) s v) =
      levelToInf p M0 (maximalPExtensionConstantField E p)
        (powFixedSubfield_le_maximalPExtensionConstantField L p hL hM) s
        (levelRestrict hKL hN hM hπ hϖ s v) := by
  have hcomp : Subfield.inclusion (powFixedSubfield_le_maximalPExtensionConstantField K p hK hN s) =
      (Subfield.inclusion (powFixedSubfield_le_maximalPExtensionConstantField L p hL hM s)).comp
        (Subfield.inclusion (powFixedSubfield_mono _ p
          (mul_dvd_mul_right (dvd_of_natCard_residueField_eq_pow hKL hN hM) (p ^ s)))) :=
    RingHom.ext fun _ ↦ rfl
  have hθ : PowerSeries.map
      (Subfield.inclusion (powFixedSubfield_le_maximalPExtensionConstantField L p hL hM s))
      (levelChartCoeff hKL hM π hϖ s) = chartInf hKL hL hM π hϖ := by
    rw [levelChartCoeff, chartInf, ← RingHom.comp_apply, ← PowerSeries.map_comp]
    rfl
  rw [levelToInf, levelToInf, hcomp, polarQuotientMap_comp, AddMonoidHom.comp_apply]
  exact (polarQuotientMap_polarSubst p _ _ _ _ _ hθ _).symm

end Chart

/-! ## The limit of the levels -/

section Limit

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  {p : ℕ} [hp : Fact p.Prime] [CharP E p] {K : IntermediateField E (AlgebraicClosure E)}
  [FiniteDimensional E K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [ValuativeExtension E K] (hK : K ≤ maximalPExtension E p) {N0 : ℕ}
  (hN : Nat.card 𝓀[K] = p ^ N0) [NeZero N0]

/-- Let `K` be an intermediate field of `AlgebraicClosure E` that is a local field finite over `E`
inside `maximalPExtension E p` (`hK`), with residue field of `p ^ N0` elements (`hN`) and `N0 ≠ 0`.
The class of the monomial `polarQuotientMonomial p b x` over `maximalPExtensionConstantField E p`
comes from the class of the same monomial at some level `s`. -/
theorem exists_levelToInf_polarQuotientMonomial_eq (b : PrimeToPNat p)
    (x : maximalPExtensionConstantField E p) :
    ∃ (s : ℕ) (y : powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s)),
      levelToInf p N0 (maximalPExtensionConstantField E p)
        (powFixedSubfield_le_maximalPExtensionConstantField K p hK hN) s
        (polarQuotientMonomial p b y) = polarQuotientMonomial p b x := by
  obtain ⟨s, hs⟩ := mem_powFixedSubfield_of_mem_maximalPExtensionConstantField K p hN x.property
  exact ⟨s, ⟨x, hs⟩, by rw [levelToInf_monomial]; rfl⟩

/-- Under the hypotheses of `LocalFieldReconstruction.exists_levelToInf_polarQuotientMonomial_eq`,
two additive maps `Φ` and `Ψ` from the quotient over `maximalPExtensionConstantField E p` to that
field that agree on the images of all the levels (`h`) are equal. -/
theorem ext_levelToInf {Φ Ψ : ArtinSchreierPolarQuotient (maximalPExtensionConstantField E p)⸨X⸩ p
      (integralPart (maximalPExtensionConstantField E p)) →+ maximalPExtensionConstantField E p}
    (h : ∀ (s : ℕ) (v : levelSpace (AlgebraicClosure E) p N0 s),
      Φ (levelToInf p N0 (maximalPExtensionConstantField E p)
        (powFixedSubfield_le_maximalPExtensionConstantField K p hK hN) s v) =
      Ψ (levelToInf p N0 (maximalPExtensionConstantField E p)
        (powFixedSubfield_le_maximalPExtensionConstantField K p hK hN) s v)) :
    Φ = Ψ := by
  refine AddMonoidHom.ext fun v ↦ ?_
  rw [eq_sum_polarQuotientMonomial p v ((polarQuotientEquiv p).symm v).support fun b hb ↦
    (polarQuotientCoord_apply p b v).trans (Finsupp.notMem_support_iff.1 hb), map_sum, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  obtain ⟨s, y, hy⟩ := exists_levelToInf_polarQuotientMonomial_eq hK hN b (polarQuotientCoord p b v)
  rw [← hy]
  exact h s _

end Limit

/-! ## The comparability of the systems at infinity -/

section Tower

variable (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  (p : ℕ) [hp : Fact p.Prime] [CharP E p] (g : ProPQuotient E p ≃ₜ* ProPQuotient E p)
  (hg : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
    (proPFiltration E p v).map (g : ProPQuotient E p →* ProPQuotient E p) = proPFiltration E p v)
  {K L : IntermediateField E (AlgebraicClosure E)} [FiniteDimensional E K] [IsGalois E K]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeExtension E K]
  [ValuativeRel (proPCorrespondingField g K)] [TopologicalSpace (proPCorrespondingField g K)]
  [IsNonarchimedeanLocalField (proPCorrespondingField g K)]
  [ValuativeExtension E (proPCorrespondingField g K)]
  [FiniteDimensional E L] [IsGalois E L]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension E L]
  [ValuativeRel (proPCorrespondingField g L)] [TopologicalSpace (proPCorrespondingField g L)]
  [IsNonarchimedeanLocalField (proPCorrespondingField g L)]
  [ValuativeExtension E (proPCorrespondingField g L)]
  (hK : K ≤ maximalPExtension E p) (hL : L ≤ maximalPExtension E p) (hKL : K ≤ L) {N0 M0 : ℕ}
  (hN : Nat.card 𝓀[K] = p ^ N0) (hM : Nat.card 𝓀[L] = p ^ M0) {π : 𝒪[K]} (hπ : Irreducible π)
  {π' : 𝒪[proPCorrespondingField g K]} (hπ' : Irreducible π') {ϖ : 𝒪[L]} (hϖ : Irreducible ϖ)
  {ϖ' : 𝒪[proPCorrespondingField g L]} (hϖ' : Irreducible ϖ')

/-- Let `K ≤ L` (`hKL`) be finite Galois over `E` inside `maximalPExtension E p` (`hK`, `hL`), let
`g` respect the filtrations at the positive indices (`hg`), let the residue fields of `K` and of `L`
have `p ^ N0` and `p ^ M0` elements (`hN`, `hM`), and let `π`, `π'`, `ϖ` and `ϖ'` be uniformizers of
`K`, `proPCorrespondingField g K`, `L` and `proPCorrespondingField g L` (`hπ`, `hπ'`, `hϖ`, `hϖ'`).
Then the level restrictions intertwine the endomorphisms of the level `s` of the systems
`galoisSystem` of `K` and of `L`: this is the square of the level `s` in the charts
([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem levelRestrict_galoisSystem (s : ℕ) (w : levelSpace (AlgebraicClosure E) p N0 s) :
    levelRestrict hKL hN hM hπ hϖ s ((galoisSystem E p g hg K hK hN hπ
        (natCard_residueField_proPCorrespondingField_eq_pow E p g hg K hK hN) hπ').toLinearMap s
          w) =
      (galoisSystem E p g hg L hL hM hϖ
        (natCard_residueField_proPCorrespondingField_eq_pow E p g hg L hL hM) hϖ').toLinearMap s
        (levelRestrict (proPCorrespondingField_mono g hKL)
          (natCard_residueField_proPCorrespondingField_eq_pow E p g hg K hK hN)
          (natCard_residueField_proPCorrespondingField_eq_pow E p g hg L hL hM) hπ' hϖ' s w) := by
  refine ArtinSchreierPolarQuotient.induction_on p w fun z ↦ ?_
  obtain ⟨y, hy⟩ := ArtinSchreierQuotient.mk_surjective p (towerTranspose E p g hg K hK s
    (ArtinSchreierQuotient.mk p (unramifiedTowerChart
      (natCard_residueField_proPCorrespondingField_eq_pow E p g hg K hK hN) hπ' s z)))
  have hT := LinearMap.congr_fun (towerTranspose_comp_map_le E p g hg K hK hL hKL s)
    (ArtinSchreierQuotient.mk p (unramifiedTowerChart
      (natCard_residueField_proPCorrespondingField_eq_pow E p g hg K hK hN) hπ' s z))
  simp only [LinearMap.comp_apply, ← hy, ArtinSchreierQuotient.map_mk, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe] at hT
  rw [inclusion_unramifiedTowerChart_le (proPCorrespondingField_mono g hKL)
    (natCard_residueField_proPCorrespondingField_eq_pow E p g hg K hK hN)
    (natCard_residueField_proPCorrespondingField_eq_pow E p g hg L hL hM) hπ' hϖ' s z] at hT
  have hy' := inclusion_unramifiedTowerChart_le hKL hN hM hπ hϖ s
    ((unramifiedTowerChart hN hπ s).symm y)
  rw [RingEquiv.apply_symm_apply] at hy'
  rw [galoisSystem_toLinearMap, galoisSystem_toLinearMap, polarConj_mk, levelRestrict_mk,
    polarConj_mk, ← hy, ← hT]
  change levelRestrict hKL hN hM hπ hϖ s
      (ArtinSchreierPolarQuotient.mk p _ ((unramifiedTowerChart hN hπ s).symm y)) =
    ArtinSchreierPolarQuotient.mk p _ ((unramifiedTowerChart hM hϖ s).symm
      (IntermediateField.inclusion (unramifiedTower_mono_base hKL s) y))
  rw [levelRestrict_mk, hy', RingEquiv.symm_apply_apply]

variable [NeZero N0] [NeZero M0]

/-- Let `K` be finite Galois over `E` inside `maximalPExtension E p` (`hK`), let `g` respect the
filtrations at the positive indices (`hg`), let the residue field of `K` have `p ^ N0` elements
(`hN`), with `N0 ≠ 0`, and let `π` and `π'` be uniformizers of `K` and of
`proPCorrespondingField g K` (`hπ`, `hπ'`). On the image of the level `s`, the twist of an additive
map `Φ` by the inverse of `twistAut E p g hg K hK hN hπ hπ'` is `Φ` after `frobeniusDual p` of the
representative of `-twistIndex E p g hg K hK hN hπ hπ' s`: at the levels, the twist is a power of
the Frobenius. The paper uses this without writing it out ([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem frobeniusTwist_levelToInf (s : ℕ)
    (Φ : ArtinSchreierPolarQuotient (maximalPExtensionConstantField E p)⸨X⸩ p
      (integralPart (maximalPExtensionConstantField E p)) →+ maximalPExtensionConstantField E p)
    (v : levelSpace (AlgebraicClosure E) p N0 s) :
    frobeniusTwist p (twistAut E p g hg K hK hN hπ hπ').symm Φ
        (levelToInf p N0 (maximalPExtensionConstantField E p)
          (powFixedSubfield_le_maximalPExtensionConstantField K p hK hN) s v) =
      Φ (levelToInf p N0 (maximalPExtensionConstantField E p)
        (powFixedSubfield_le_maximalPExtensionConstantField K p hK hN) s
        (frobeniusDual p (-twistIndex E p g hg K hK hN hπ hπ' s).val v)) := by
  rw [frobeniusTwist_apply, RingEquiv.symm_symm]
  congr 1
  refine polarQuotientCoord_injective p fun a ↦ ?_
  rw [polarQuotientCoord_apply, polarQuotientEquiv_symm_polarQuotientMap, Finsupp.mapRange_apply,
    ← polarQuotientCoord_apply, polarQuotientCoord_levelToInf, polarQuotientCoord_levelToInf,
    polarQuotientCoord_frobeniusDual, RingHom.coe_coe]
  apply (twistAut E p g hg K hK hN hπ hπ').symm.injective
  rw [RingEquiv.symm_apply_apply]
  apply Subtype.ext
  rw [twistAut_symm_apply_of_mem E p g hg K hK hN hπ hπ' s (SetLike.coe_mem _)]
  have hc := congrArg (fun x : powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s) ↦
      (x : AlgebraicClosure E))
    ((iterateFrobeniusEquiv _ p (-twistIndex E p g hg K hK hN hπ hπ' s).val).apply_symm_apply
      (polarQuotientCoord p a v))
  rw [iterateFrobeniusEquiv_def] at hc
  exact hc.symm

omit [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
private theorem frobeniusDual_val_neg {s : ℕ} (n : ZMod (N0 * p ^ s))
    (v : levelSpace (AlgebraicClosure E) p N0 s) :
    frobeniusDual p n.val (frobeniusDual p (-n).val v) = v := by
  have h : ((n.val + (-n).val : ℕ) : ZMod (N0 * p ^ s)) = 0 := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_neg_cancel]
  rw [← mul_apply_eq_comp, ← frobeniusDual_add, ← frobeniusDual_val_cast, h, ZMod.val_zero,
    frobeniusDual_zero]
  rfl

private theorem frobeniusTwist_evalPolar_specialMapOf
    (D : SpecialCoeff p (maximalPExtensionConstantField E p)) (s : ℕ)
    (v : levelSpace (AlgebraicClosure E) p N0 s) :
    frobeniusTwist p (twistAut E p g hg K hK hN hπ hπ').symm
        (evalPolar p (specialMapOf E p g hg K hK hN hπ hπ' D))
        (levelToInf p N0 (maximalPExtensionConstantField E p)
          (powFixedSubfield_le_maximalPExtensionConstantField K p hK hN) s v) =
      evalPolar p D (levelToInf p N0 (maximalPExtensionConstantField E p)
        (powFixedSubfield_le_maximalPExtensionConstantField K p hK hN) s
        ((galoisSystem E p g hg K hK hN hπ
          (natCard_residueField_proPCorrespondingField_eq_pow E p g hg K hK hN) hπ').toLinearMap s
          v)) := by
  rw [frobeniusTwist_levelToInf, specialMapOf, CompatibleSystem.evalPolar_specialMap _ _
    (eventuallyAdmissible_twistedSystem E p g hg K hK hN hπ hπ'), twistedSystem,
    CompatibleSystem.comp_toLinearMap, LinearMap.comp_apply,
    CompatibleSystem.frobeniusSystem_toLinearMap, LinearEquiv.coe_toLinearMap,
    frobeniusDual_val_neg]

/-- Under the hypotheses of `LocalFieldReconstruction.levelRestrict_galoisSystem`, with `N0 ≠ 0` and
`M0 ≠ 0`, the systems of `L` and of `K`, twisted by the inverses of their automorphisms `twistAut`,
are comparable: the restriction along the chart of `proPCorrespondingField g K` in
`proPCorrespondingField g L` of the twisted action of `specialMapOf E p g hg L hL hM hϖ hϖ' D` is
the twisted action of `specialMapOf` of `K` at the restriction of `D` along
`chartInf hKL hL hM π hϖ` ([Abrashkin 2010, §§3.7, 6][Abrashkin2010]). -/
theorem restrictionDual_comparable (D : SpecialCoeff p (maximalPExtensionConstantField E p)) :
    restrictionDual p
        (constantCoeff_chartInf (proPCorrespondingField_mono g hKL)
          (proPCorrespondingField_le_maximalPExtension g L)
          (natCard_residueField_proPCorrespondingField_eq_pow E p g hg L hL hM) hπ' hϖ')
        (chartInf_ne_zero (proPCorrespondingField_mono g hKL)
          (proPCorrespondingField_le_maximalPExtension g L)
          (natCard_residueField_proPCorrespondingField_eq_pow E p g hg L hL hM) hπ' hϖ')
        (frobeniusTwist p (twistAut E p g hg L hL hM hϖ hϖ').symm
          (evalPolar p (specialMapOf E p g hg L hL hM hϖ hϖ' D))) =
      frobeniusTwist p (twistAut E p g hg K hK hN hπ hπ').symm
        (evalPolar p (specialMapOf E p g hg K hK hN hπ hπ'
          (restrictionCoeff p (chartInf hKL hL hM π hϖ) D))) := by
  refine ext_levelToInf (proPCorrespondingField_le_maximalPExtension g K)
    (natCard_residueField_proPCorrespondingField_eq_pow E p g hg K hK hN) fun s v ↦ ?_
  rw [restrictionDual_apply, polarSubst_levelToInf (proPCorrespondingField_mono g hKL)
      (proPCorrespondingField_le_maximalPExtension g K)
      (proPCorrespondingField_le_maximalPExtension g L)
      (natCard_residueField_proPCorrespondingField_eq_pow E p g hg K hK hN)
      (natCard_residueField_proPCorrespondingField_eq_pow E p g hg L hL hM) hπ' hϖ' s v,
    frobeniusTwist_evalPolar_specialMapOf E p g hg hL hM hϖ hϖ' D s,
    frobeniusTwist_evalPolar_specialMapOf E p g hg hK hN hπ hπ' _ s,
    evalPolar_restrictionCoeff p (constantCoeff_chartInf hKL hL hM hπ hϖ)
      (chartInf_ne_zero hKL hL hM hπ hϖ),
    polarSubst_levelToInf hKL hK hL hN hM hπ hϖ s,
    levelRestrict_galoisSystem E p g hg hK hL hKL hN hM hπ hπ' hϖ hϖ' s v]

include hKL in
/-- Under the hypotheses of `LocalFieldReconstruction.restrictionDual_comparable`, the automorphisms
`twistAut` of `L` and of `K` are equal. It follows from
`LocalFieldReconstruction.restrictionDual_comparable` by the twist rigidity
`LocalFieldReconstruction.eq_of_comparable_frobeniusTwist`. The paper does not state this equality,
but its proof of Prop. 6.1(a) needs it; it applies its Prop. 3.5 instead, whose proof uses that the
map which the inclusion of the fields induces is surjective, which fails for the ramified extensions
([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem twistAut_eq :
    twistAut E p g hg L hL hM hϖ hϖ' = twistAut E p g hg K hK hN hπ hπ' :=
  eq_of_comparable_frobeniusTwist p (isSpecialAdmissible_specialMapOf E p g hg K hK hN hπ hπ')
    (isSpecialAdmissible_specialMapOf E p g hg L hL hM hϖ hϖ')
    (constantCoeff_chartInf hKL hL hM hπ hϖ) (chartInf_ne_zero hKL hL hM hπ hϖ)
    (derivative_chartInf_ne_zero hKL hL hM hπ hϖ)
    (constantCoeff_chartInf (proPCorrespondingField_mono g hKL)
      (proPCorrespondingField_le_maximalPExtension g L)
      (natCard_residueField_proPCorrespondingField_eq_pow E p g hg L hL hM) hπ' hϖ')
    (chartInf_ne_zero (proPCorrespondingField_mono g hKL)
      (proPCorrespondingField_le_maximalPExtension g L)
      (natCard_residueField_proPCorrespondingField_eq_pow E p g hg L hL hM) hπ' hϖ')
    (derivative_chartInf_ne_zero (proPCorrespondingField_mono g hKL)
      (proPCorrespondingField_le_maximalPExtension g L)
      (natCard_residueField_proPCorrespondingField_eq_pow E p g hg L hL hM) hπ' hϖ') _ _
    (restrictionDual_comparable E p g hg hK hL hKL hN hM hπ hπ' hϖ hϖ')

variable (π') in
/-- Under the hypotheses of `LocalFieldReconstruction.chartInf` for `proPCorrespondingField g K` and
`proPCorrespondingField g L`, and of `LocalFieldReconstruction.twistAut` for `L`, the chart
`chartInf` of `proPCorrespondingField g K` in `proPCorrespondingField g L` with
`twistAut E p g hg L hL hM hϖ hϖ'` applied to its coefficients. When `π'` is a uniformizer, it
expresses the image of `π'` under the paper's isomorphism β, a uniformizer of the paper's field K″,
as a power series in `ϖ'`. The paper does not write this series down, and K″ is not constructed here
([Abrashkin 2010, §6][Abrashkin2010]). -/
def twistedChartInf : PowerSeries (maximalPExtensionConstantField E p) :=
  PowerSeries.map (twistAut E p g hg L hL hM hϖ hϖ' :
      maximalPExtensionConstantField E p →+* maximalPExtensionConstantField E p)
    (chartInf (proPCorrespondingField_mono g hKL) (proPCorrespondingField_le_maximalPExtension g L)
      (natCard_residueField_proPCorrespondingField_eq_pow E p g hg L hL hM) π' hϖ')

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeExtension E K]
  [TopologicalSpace (proPCorrespondingField g K)]
  [IsNonarchimedeanLocalField (proPCorrespondingField g K)] in
include hπ' in
/-- Under the hypotheses of `LocalFieldReconstruction.twistedChartInf`, with `π'` a uniformizer of
`proPCorrespondingField g K` (`hπ'`), the series `twistedChartInf E p g hg hL hKL hM π' hϖ hϖ'` has
zero constant coefficient. -/
theorem constantCoeff_twistedChartInf :
    PowerSeries.constantCoeff (twistedChartInf E p g hg hL hKL hM π' hϖ hϖ') = 0 := by
  rw [twistedChartInf, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_chartInf _ _ _ hπ', map_zero]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeExtension E K]
  [TopologicalSpace (proPCorrespondingField g K)]
  [IsNonarchimedeanLocalField (proPCorrespondingField g K)] in
include hπ' in
/-- Under the hypotheses of `LocalFieldReconstruction.twistedChartInf`, with `π'` a uniformizer of
`proPCorrespondingField g K` (`hπ'`), the series `twistedChartInf E p g hg hL hKL hM π' hϖ hϖ'` is
nonzero. -/
theorem twistedChartInf_ne_zero : twistedChartInf E p g hg hL hKL hM π' hϖ hϖ' ≠ 0 :=
  (PowerSeries.map_eq_zero _ _).not.2 (chartInf_ne_zero _ _ _ hπ' _)

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeExtension E K]
  [TopologicalSpace (proPCorrespondingField g K)]
  [IsNonarchimedeanLocalField (proPCorrespondingField g K)] in
include hπ' in
/-- Under the hypotheses of `LocalFieldReconstruction.twistedChartInf`, with `π'` a uniformizer of
`proPCorrespondingField g K` (`hπ'`), the series `twistedChartInf E p g hg hL hKL hM π' hϖ hϖ'` has
a nonzero derivative. -/
theorem derivative_twistedChartInf_ne_zero :
    d⁄dX (twistedChartInf E p g hg hL hKL hM π' hϖ hϖ') ≠ 0 := by
  rw [twistedChartInf, PowerSeries.derivative_map]
  exact (PowerSeries.map_eq_zero _ _).not.2 (derivative_chartInf_ne_zero _ _ _ hπ' _)

/-- Under the hypotheses of `LocalFieldReconstruction.twistedChartInf`, with the irreducibility of
`π'` given as an instance of `Fact`, the series `twistedChartInf E p g hg hL hKL hM π' hϖ hϖ'` has
zero constant coefficient. -/
instance fact_constantCoeff_twistedChartInf [Fact (Irreducible π')] :
    Fact (PowerSeries.constantCoeff (twistedChartInf E p g hg hL hKL hM π' hϖ hϖ') = 0) :=
  ⟨constantCoeff_twistedChartInf E p g hg hL hKL hM Fact.out hϖ hϖ'⟩

/-- Under the hypotheses of `LocalFieldReconstruction.twistedChartInf`, with the irreducibility of
`π'` given as an instance of `Fact`, the series `twistedChartInf E p g hg hL hKL hM π' hϖ hϖ'` is
nonzero. -/
instance fact_twistedChartInf_ne_zero [Fact (Irreducible π')] :
    Fact (twistedChartInf E p g hg hL hKL hM π' hϖ hϖ' ≠ 0) :=
  ⟨twistedChartInf_ne_zero E p g hg hL hKL hM Fact.out hϖ hϖ'⟩

/-- Under the hypotheses of `LocalFieldReconstruction.restrictionDual_comparable`, the limit maps
`specialMapOf E p g hg L hL hM hϖ hϖ'` and `specialMapOf E p g hg K hK hN hπ hπ'` are comparable for
the charts `twistedChartInf E p g hg hL hKL hM π' hϖ hϖ'` and `chartInf hKL hL hM π hϖ`. In the
paper's notation, let $L'$ and $K'$ be the fields `proPCorrespondingField g L` and
`proPCorrespondingField g K`, let $\alpha = \mathrm{Fr} (t_{L'})^{\bar n_{L L'}}$, let
$K'' = \alpha (K')$ and let $\beta$ be the restriction of $\alpha$ to the maximal unramified
extension of $K'$. This is the comparability of the paper's systems $g'_{L L'} = g_{L L'} \alpha^*$
and $f_{K K''} = g_{K K'} \beta^*$, read in charts: the factor $\beta^*$ enters through the chart
`twistedChartInf E p g hg hL hKL hM π' hϖ hϖ'`, which is the chart of $K''$ in $L'$. The paper
deduces this comparability, in its proof of Prop. 6.1, from the compatibility of the isomorphisms of
Galois groups that `g` induces; here it follows from
`LocalFieldReconstruction.restrictionDual_comparable` and `LocalFieldReconstruction.twistAut_eq`
([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem restrictionCoeff_comp_specialMapOf :
    restrictionCoeff p (twistedChartInf E p g hg hL hKL hM π' hϖ hϖ') ∘ₗ
        specialMapOf E p g hg L hL hM hϖ hϖ' =
      specialMapOf E p g hg K hK hN hπ hπ' ∘ₗ restrictionCoeff p (chartInf hKL hL hM π hϖ) := by
  refine LinearMap.ext fun D ↦ evalPolar_injective p fun v ↦ ?_
  have h := congrArg (frobeniusTwist p (twistAut E p g hg L hL hM hϖ hϖ'))
    (restrictionDual_comparable E p g hg hK hL hKL hN hM hπ hπ' hϖ hϖ' D)
  have hL1 : twistAut E p g hg L hL hM hϖ hϖ' * (twistAut E p g hg L hL hM hϖ hϖ').symm =
      RingEquiv.refl _ := mul_inv_cancel _
  have hL2 : twistAut E p g hg L hL hM hϖ hϖ' * (twistAut E p g hg K hK hN hπ hπ').symm =
      RingEquiv.refl _ := by
    rw [twistAut_eq E p g hg hK hL hKL hN hM hπ hπ' hϖ hϖ']
    exact mul_inv_cancel _
  rw [← restrictionDual_frobeniusTwist p _ _ _
      (constantCoeff_twistedChartInf E p g hg hL hKL hM hπ' hϖ hϖ')
      (twistedChartInf_ne_zero E p g hg hL hKL hM hπ' hϖ hϖ') rfl,
    ← frobeniusTwist_mul, ← frobeniusTwist_mul, hL1, hL2, frobeniusTwist_refl, frobeniusTwist_refl,
    restrictionDual_evalPolar] at h
  exact DFunLike.congr_fun h v

end Tower

end LocalFieldReconstruction
