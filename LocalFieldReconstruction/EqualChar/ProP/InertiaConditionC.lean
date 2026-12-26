module

public import Mathlib
public import TauCeti.RingTheory.PowerSeries.Order
public import LocalFieldReconstruction.EqualChar.ProP.InfinityComparability

/-!
# Inertia in the chart and condition C at infinity

Let `K ≤ L` be finite extensions of a local field `E` of characteristic `p` inside its maximal
`p`-extension, with `L` Galois over `E`, and let `g` be an automorphism of the maximal pro-`p`
quotient of the absolute Galois group of `E` that respects the ramification filtration at the
positive indices. Read in the chart of `L` in a uniformizer `ϖ`, an element τ of the inertia group
of `L` over `K` is the substitution of a formal coordinate ρ_τ that fixes the chart of `K` in `L`.
This file proves the trace formula of the paper: the trace from the field of the chart, applied to a
power series `y`, is the sum of the substitutions of the ρ_τ into `y`, and the same for the twisted
chart of the paper's field K″, with the coordinates ρ′_τ of the images of the τ under `g`. It also
proves condition C at infinity: the limit map `LocalFieldReconstruction.specialMapOf` of `L`
intertwines the restrictions along the inverses of ρ_τ and of ρ′_τ
([Abrashkin 2010, §6][Abrashkin2010]).

## Main definitions

* `LocalFieldReconstruction.inertiaCoord`, `LocalFieldReconstruction.inertiaCoord₀` and
  `LocalFieldReconstruction.inertiaCoordInf`: the coordinate ρ_τ of τ in the chart of `L`, over the
  constants of `L`, over the level field of level `0`, and over
  `maximalPExtensionConstantField E p`.
* `LocalFieldReconstruction.inertiaLift` and `LocalFieldReconstruction.inertiaImageLift`: chosen
  lifts of τ and of its image under `g` to the inertia subgroup of the absolute Galois group of `E`.
* `LocalFieldReconstruction.inertiaImage`: the image τ′ of τ in the inertia group of
  `proPCorrespondingField g L` over `proPCorrespondingField g K`.
* `LocalFieldReconstruction.twistedInertiaCoord`: the coordinate ρ′_τ of τ′, twisted by
  `LocalFieldReconstruction.twistAut`.

## Main statements

* `LocalFieldReconstruction.trace_eq_sum_subst_of_card`: the trace from the field of a chart with as
  many automorphisms as the order of the chart is the sum over them.
* `LocalFieldReconstruction.trace_eq_sum_subst` and
  `LocalFieldReconstruction.trace_eq_sum_subst_twisted`: the trace formulas for the chart of `K` in
  `L` and for the twisted chart.
* `LocalFieldReconstruction.restrictNormal_eq_levelIso`: a lift of τ acts on the levels of the
  unramified tower of `L` as `LocalFieldReconstruction.levelIso` of ρ_τ.
* `LocalFieldReconstruction.CompatibleSystem.frobeniusSystem_comp_analyticSystem`: the Frobenius
  systems conjugate the analytic systems into those of the twisted coordinates.
* `LocalFieldReconstruction.specialMapOf_comp_restrictionCoeff_inv`: condition C at infinity.

## Implementation notes

* The inertia group of `L` over `K` is the lower ramification group of index `0`,
  `TauCeti.LocalFieldsRamification.lowerRamificationGroup K L 0`, for the algebra
  `(IntermediateField.inclusion hKL).toRingHom.toAlgebra`, with the instances
  `LocalFieldReconstruction.valuativeExtension_inclusion hKL` and
  `LocalFieldReconstruction.moduleFinite_inclusion hKL`. This file writes it through a local macro;
  a statement elsewhere must write this prelude in full. Its finiteness is the instance
  `LocalFieldReconstruction.fintype_lowerRamificationGroup`, which every sum over it uses.
* The trace formulas take the irreducibility of the uniformizer of the smaller field as an instance
  of `Fact`, which the instances of `Fact` on `LocalFieldReconstruction.chartInf` and
  `LocalFieldReconstruction.twistedChartInf` need.
* Condition C at infinity is proved from the levels, as the paper does: a lift of τ acts on the
  levels as `LocalFieldReconstruction.levelIso` of ρ_τ, so that the system of the inverse lifts is
  the analytic system of ρ_τ, and `g` matches the inverse lifts. The Frobenius system in the twisted
  system is moved past the analytic system by
  `LocalFieldReconstruction.CompatibleSystem.frobeniusSystem_comp_analyticSystem`, which twists the
  coordinate; the limit maps are then those of `LocalFieldReconstruction.CompatibleSystem`.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
* [Serre1979] J.-P. Serre, *Local Fields*, translated by M. J. Greenberg, Graduate Texts in
  Mathematics **67**, Springer, New York (1979).
-/

@[expose] public section

noncomputable section

open ValuativeRel
open scoped PowerSeries LaurentSeries

namespace LocalFieldReconstruction

/-! ## The trace as a sum over substitutions -/

section Trace

variable {κ : Type*} [Field κ]

private theorem substAlgHom_congr {φ ψ : κ⟦X⟧} (h : φ = ψ) (hφ : PowerSeries.constantCoeff φ = 0)
    (hφ₀ : φ ≠ 0) (hψ : PowerSeries.constantCoeff ψ = 0) (hψ₀ : ψ ≠ 0) :
    TauCeti.LaurentSeries.substAlgHom hφ hφ₀ = TauCeti.LaurentSeries.substAlgHom hψ hψ₀ := by
  subst h
  rfl

variable {θ : κ⟦X⟧} [Fact (PowerSeries.constantCoeff θ = 0)] [Fact (θ ≠ 0)]

/-- The automorphism of `SubstChart κ θ` over `κ⸨X⸩` that the substitution of a formal coordinate
`ρ` fixing `θ` induces on the underlying Laurent series. -/
def substChartAut (ρ : TauCeti.FormalCoordinate κ) (hρ : θ.subst ρ.toPowerSeries = θ) :
    SubstChart κ θ ≃ₐ[κ⸨X⸩] SubstChart κ θ :=
  AlgEquiv.ofCommutes (e := ((SubstChart.ringEquivLaurentSeries θ).trans
      (TauCeti.LaurentSeries.substAlgEquiv ρ).toRingEquiv).trans
      (SubstChart.ringEquivLaurentSeries θ).symm) fun f ↦ by
    refine SubstChart.ext ?_
    rw [RingEquiv.trans_apply, RingEquiv.trans_apply, SubstChart.ringEquivLaurentSeries_symm_apply,
      SubstChart.toLaurentSeries_ofLaurentSeries, SubstChart.ringEquivLaurentSeries_apply,
      AlgEquiv.coe_toRingEquiv, SubstChart.toLaurentSeries_algebraMap,
      TauCeti.LaurentSeries.coe_substAlgEquiv,
      TauCeti.LaurentSeries.substAlgHom_comp_substAlgHom_apply]
    exact congrFun (congrArg DFunLike.coe (substAlgHom_congr hρ _ _ _ _)) f

private theorem toLaurentSeries_substChartAut (ρ : TauCeti.FormalCoordinate κ)
    (hρ : θ.subst ρ.toPowerSeries = θ) (x : SubstChart κ θ) :
    (substChartAut ρ hρ x).toLaurentSeries =
      TauCeti.LaurentSeries.substAlgEquiv ρ x.toLaurentSeries :=
  rfl

/-- Let `θ` be a nonzero power series over a field `κ` with zero constant coefficient, and let `ρ`
be an injective family of formal coordinates indexed by a finite type `ι`, each fixing `θ` under
substitution (`hfix`), with as many members as the order of `θ` (`hcard`). If the trace of `y` from
`SubstChart κ θ` down to `κ⸨X⸩` is the power series `q` (`h`), then `q.subst θ` is the sum of the
`y.subst (ρ i).toPowerSeries`: the substitutions of the `ρ i` are all the automorphisms of the
chart, which is Galois ([Abrashkin 2010, Prop. 3.6][Abrashkin2010]). -/
theorem trace_eq_sum_subst_of_card {ι : Type*} [Fintype ι] (ρ : ι → TauCeti.FormalCoordinate κ)
    (hρ : Function.Injective ρ) (hfix : ∀ i, θ.subst (ρ i).toPowerSeries = θ)
    (hcard : Nat.card ι = θ.order.toNat) (y q : κ⟦X⟧)
    (h : Algebra.trace κ⸨X⸩ (SubstChart κ θ) (.ofLaurentSeries (y : κ⸨X⸩)) = (q : κ⸨X⸩)) :
    q.subst θ = ∑ i, y.subst (ρ i).toPowerSeries := by
  let a : ι → SubstChart κ θ ≃ₐ[κ⸨X⸩] SubstChart κ θ := fun i ↦ substChartAut (ρ i) (hfix i)
  have hinj : Function.Injective a := by
    intro i j hij
    refine hρ (TauCeti.FormalCoordinate.ext (HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_))
    have hx := congrArg SubstChart.toLaurentSeries (AlgEquiv.congr_fun hij (SubstChart.parameter θ))
    rwa [toLaurentSeries_substChartAut, toLaurentSeries_substChartAut,
      SubstChart.toLaurentSeries_parameter, TauCeti.LaurentSeries.coe_substAlgEquiv,
      TauCeti.LaurentSeries.coe_substAlgEquiv, TauCeti.LaurentSeries.substAlgHom_single_one,
      TauCeti.LaurentSeries.substAlgHom_single_one] at hx
  have hle : Nat.card ι ≤ Nat.card (SubstChart κ θ ≃ₐ[κ⸨X⸩] SubstChart κ θ) :=
    Nat.card_le_card_of_injective a hinj
  have hge : Nat.card (SubstChart κ θ ≃ₐ[κ⸨X⸩] SubstChart κ θ) ≤
      Module.finrank κ⸨X⸩ (SubstChart κ θ) := by
    rw [Nat.card_eq_fintype_card]
    exact AlgEquiv.card_le
  rw [SubstChart.finrank_eq θ, ← hcard] at hge
  have : IsGalois κ⸨X⸩ (SubstChart κ θ) :=
    IsGalois.of_card_aut_eq_finrank (F := κ⸨X⸩) (E := SubstChart κ θ)
      (by rw [SubstChart.finrank_eq θ, ← hcard]; omega)
  have hbij : Function.Bijective a := hinj.bijective_of_nat_card_le (by omega)
  have ht := trace_eq_sum_automorphisms (K := κ⸨X⸩) (L := SubstChart κ θ)
    (.ofLaurentSeries (y : κ⸨X⸩))
  rw [h, ← Fintype.sum_bijective a hbij (fun i ↦ a i (.ofLaurentSeries (y : κ⸨X⸩)))
    (fun σ ↦ σ (.ofLaurentSeries (y : κ⸨X⸩))) fun _ ↦ rfl] at ht
  have h2 := congrArg (SubstChart.ringEquivLaurentSeries θ) ht
  rw [map_sum, SubstChart.ringEquivLaurentSeries_apply, SubstChart.toLaurentSeries_algebraMap,
    TauCeti.LaurentSeries.substAlgHom_coe] at h2
  refine HahnSeries.ofPowerSeries_injective (Γ := ℤ) (h2.trans ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [SubstChart.ringEquivLaurentSeries_apply, toLaurentSeries_substChartAut,
    SubstChart.toLaurentSeries_ofLaurentSeries, TauCeti.LaurentSeries.coe_substAlgEquiv,
    TauCeti.LaurentSeries.substAlgHom_coe]

end Trace

/-! ## The inertia group in the chart -/

section Finite

variable {E : Type*} [Field E]

/-- For intermediate fields `K ≤ L` (`h`) of `AlgebraicClosure E` with `L` finite over `E`, the
field `L` is finite over `K` for the algebra structure of the inclusion. -/
theorem moduleFinite_inclusion {K L : IntermediateField E (AlgebraicClosure E)}
    [FiniteDimensional E L] (h : K ≤ L) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    Module.Finite K L :=
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI := isScalarTower_inclusion h
  Module.Finite.of_restrictScalars_finite E K L

end Finite

/-- The inertia group `TauCeti.LocalFieldsRamification.lowerRamificationGroup K L 0` of a finite
extension of local fields is a finite type. The sums over the inertia group in this file are taken
with this instance. -/
instance fintype_lowerRamificationGroup {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Module.Finite K L] : Fintype (TauCeti.LocalFieldsRamification.lowerRamificationGroup K L 0) :=
  Fintype.ofFinite _

/-- The inertia group of `L` over `K`, for `K ≤ L` (`h`), with the algebra structure of the
inclusion. -/
local macro "𝕀[" K:term ", " L:term ", " h:term "]" : term =>
  `((letI := (IntermediateField.inclusion $h).toRingHom.toAlgebra
    haveI := valuativeExtension_inclusion $h
    haveI := moduleFinite_inclusion $h
    TauCeti.LocalFieldsRamification.lowerRamificationGroup $K $L 0))

section Restrict

variable {E : Type*} [Field E] {K L : IntermediateField E (AlgebraicClosure E)} [IsGalois E L]
  (hKL : K ≤ L)

/-- Let `K ≤ L` (`hKL`) be intermediate fields of `AlgebraicClosure E`, with `L` Galois over `E`. An
element `σ` of the absolute Galois group of `E` that fixes `K` (`hσK`) restricts to an automorphism
of `L` over `K`. -/
def restrictInertia (σ : Field.absoluteGaloisGroup E)
    (hσK : ∀ x ∈ K, galoisAut σ x = x) :
    letI := (IntermediateField.inclusion hKL).toRingHom.toAlgebra
    L ≃ₐ[K] L :=
  letI := (IntermediateField.inclusion hKL).toRingHom.toAlgebra
  AlgEquiv.ofCommutes (e := ((galoisAut σ).restrictNormal L).toRingEquiv) fun x ↦
    Subtype.ext ((AlgEquiv.restrictNormal_commutes (galoisAut σ) L _).trans (hσK x x.property))

/-- Under the hypotheses of `LocalFieldReconstruction.restrictInertia`, the restriction
`restrictInertia hKL σ hσK` acts on `L` as `σ` does. -/
theorem coe_restrictInertia_apply (σ : Field.absoluteGaloisGroup E)
    (hσK : ∀ x ∈ K, galoisAut σ x = x) (x : L) :
    (restrictInertia hKL σ hσK x : AlgebraicClosure E) = galoisAut σ x :=
  AlgEquiv.restrictNormal_commutes (galoisAut σ) L x

end Restrict

section Inertia

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  {p : ℕ} [hp : Fact p.Prime] [CharP E p]
  {K L : IntermediateField E (AlgebraicClosure E)} [ValuativeRel K]
  [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeExtension E K]
  [FiniteDimensional E L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [ValuativeExtension E L] (hKL : K ≤ L)

/-- Let `K ≤ L` (`hKL`) be intermediate fields of `AlgebraicClosure E`, finite over `E`. An element
`τ` of the inertia group of `L` over `K` fixes every constant `c` of `L`: `τ.1 c - c` is a constant
in the maximal ideal, hence `0`. -/
theorem apply_eq_self_of_mem_inertia (τ : 𝕀[K, L, hKL]) {c : L}
    (hc : (c : AlgebraicClosure E) ∈ constantSubfield (AlgebraicClosure E) p) : τ.val c = c := by
  let := (IntermediateField.inclusion hKL).toRingHom.toAlgebra
  have := valuativeExtension_inclusion hKL
  have := moduleFinite_inclusion hKL
  have hcL : c ∈ constantSubfield L p := by
    rw [← comap_constantSubfield p L.val.toRingHom]
    exact hc
  have hτc : τ.val c ∈ constantSubfield L p := by
    obtain ⟨n, hn, hcn⟩ := hcL
    exact ⟨n, hn, by rw [← map_pow, hcn]⟩
  have hint : c ∈ 𝒪[L] := valuation_le_one_of_mem_constantSubfield hcL
  have hmem := TauCeti.LocalFieldsRamification.mem_lowerRamificationGroup_iff.1 τ.property ⟨c, hint⟩
  rw [show ((0 : ℤ) + 1).toNat = 1 from rfl, pow_one] at hmem
  rw [← sub_eq_zero, ← valuation_lt_one_iff_eq_zero_of_mem_constantSubfield (sub_mem hτc hcL)]
  exact (valuation L).mem_maximalIdeal_iff.mp hmem

/-- Let `K ≤ L` (`hKL`) be intermediate fields of `AlgebraicClosure E`, with `L` finite Galois over
`E`. Every element `τ` of the inertia group of `L` over `K` lifts to an element of the inertia
subgroup of the absolute Galois group of `E` that fixes `K`: the inertia group of `L` over `E` is
the upper ramification group at `0`, onto which the inertia subgroup of `E` maps. -/
theorem exists_lift_inertia [IsGalois E L] (τ : 𝕀[K, L, hKL]) :
    ∃ σ : Field.absoluteGaloisGroup E, σ ∈ TauCeti.inertiaSubgroup E ∧
      (∀ x ∈ K, galoisAut σ x = x) ∧
        ∀ x : L, galoisAut σ (x : AlgebraicClosure E) = (τ.val x : AlgebraicClosure E) := by
  let := (IntermediateField.inclusion hKL).toRingHom.toAlgebra
  have := valuativeExtension_inclusion hKL
  have := moduleFinite_inclusion hKL
  have := isScalarTower_inclusion hKL
  let τE : L ≃ₐ[E] L := τ.val.restrictScalars E
  have hτE : τE ∈ TauCeti.LocalFieldsRamification.lowerRamificationGroup E L 0 :=
    TauCeti.LocalFieldsRamification.mem_lowerRamificationGroup_iff.2 fun x ↦
      TauCeti.LocalFieldsRamification.mem_lowerRamificationGroup_iff.1 τ.property x
  have h0 : (0 : ℝ) = ((0 : ℤ) : ℝ) := Int.cast_zero.symm
  have hup : τE ∈ TauCeti.LocalFieldsRamification.upperRamificationGroup E L
      ⟨0, by norm_num⟩ := by
    rw [TauCeti.LocalFieldsRamification.upperRamificationGroup_of_coe_le_zero E L
        (v := ⟨0, by norm_num⟩) le_rfl, Subtype.coe_mk, h0,
      TauCeti.LocalFieldsRamification.lowerRamificationGroupReal_intCast]
    exact hτE
  obtain ⟨σ, hσ, hσL⟩ :=
    TauCeti.exists_mem_localAbsoluteUpperRamificationGroup_restrictNormal_eq L hup
  rw [TauCeti.localAbsoluteUpperRamificationGroup_zero] at hσ
  refine ⟨σ, hσ, fun x hx ↦ ?_, fun x ↦ ?_⟩
  · have h1 := AlgEquiv.restrictNormal_commutes σ L (IntermediateField.inclusion hKL ⟨x, hx⟩)
    have h2 : τE (IntermediateField.inclusion hKL ⟨x, hx⟩) =
        IntermediateField.inclusion hKL ⟨x, hx⟩ :=
      τ.val.commutes ⟨x, hx⟩
    rw [hσL, h2] at h1
    exact h1.symm
  · have h1 := AlgEquiv.restrictNormal_commutes σ L x
    rw [hσL] at h1
    exact h1.symm

/-- Under the hypotheses of `LocalFieldReconstruction.restrictInertia`, with `σ` in the inertia
subgroup of the absolute Galois group of `E` (`hσ`), the restriction `restrictInertia hKL σ hσK`
lies in the inertia group of `L` over `K`. -/
theorem mem_lowerRamificationGroup_zero_restrictInertia [IsGalois E L]
    {σ : Field.absoluteGaloisGroup E} (hσ : σ ∈ TauCeti.inertiaSubgroup E)
    (hσK : ∀ x ∈ K, galoisAut σ x = x) : restrictInertia hKL σ hσK ∈ 𝕀[K, L, hKL] := by
  let := (IntermediateField.inclusion hKL).toRingHom.toAlgebra
  have := valuativeExtension_inclusion hKL
  have := moduleFinite_inclusion hKL
  exact TauCeti.LocalFieldsRamification.mem_lowerRamificationGroup_iff.2 fun x ↦
    TauCeti.LocalFieldsRamification.mem_lowerRamificationGroup_iff.1
      (TauCeti.restrictNormal_mem_lowerRamificationGroup_zero L hσ) x

/-- Under the hypotheses of `LocalFieldReconstruction.exists_lift_inertia`, a chosen lift of an
element `τ` of the inertia group of `L` over `K` to the inertia subgroup of the absolute Galois
group of `E`, fixing `K`. -/
def inertiaLift [IsGalois E L] (τ : 𝕀[K, L, hKL]) : Field.absoluteGaloisGroup E :=
  (exists_lift_inertia hKL τ).choose

/-- The lift `inertiaLift hKL τ` is in the inertia subgroup of the absolute Galois group of `E`. -/
theorem inertiaLift_mem_inertiaSubgroup [IsGalois E L] (τ : 𝕀[K, L, hKL]) :
    inertiaLift hKL τ ∈ TauCeti.inertiaSubgroup E :=
  (exists_lift_inertia hKL τ).choose_spec.1

/-- The lift `inertiaLift hKL τ` fixes `K`. -/
theorem galoisAut_inertiaLift_of_mem [IsGalois E L] (τ : 𝕀[K, L, hKL]) {x : AlgebraicClosure E}
    (hx : x ∈ K) : galoisAut (inertiaLift hKL τ) x = x :=
  (exists_lift_inertia hKL τ).choose_spec.2.1 x hx

/-- The lift `inertiaLift hKL τ` acts on `L` as `τ` does. -/
theorem galoisAut_inertiaLift [IsGalois E L] (τ : 𝕀[K, L, hKL]) (x : L) :
    galoisAut (inertiaLift hKL τ) (x : AlgebraicClosure E) = (τ.val x : AlgebraicClosure E) :=
  (exists_lift_inertia hKL τ).choose_spec.2.2 x

/-- An element `σ` of the inertia subgroup of the absolute Galois group of `E` fixes
`maximalPExtensionConstantField E p`: each of its elements is fixed by a power of the
`Nat.card 𝓀[E]`-th power map, and so is fixed by `σ`. -/
theorem apply_eq_self_of_mem_inertiaSubgroup_of_mem_kp {σ : Field.absoluteGaloisGroup E}
    (hσ : σ ∈ TauCeti.inertiaSubgroup E) {x : AlgebraicClosure E}
    (hx : x ∈ maximalPExtensionConstantField E p) : galoisAut σ x = x := by
  obtain ⟨s, hs⟩ := (mem_maximalPExtensionConstantField_iff E p).1 hx
  exact TauCeti.mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self.1 hσ x (p ^ s)
    (pow_ne_zero _ hp.out.ne_zero) hs

variable (hL : L ≤ maximalPExtension E p) {M0 : ℕ} (hM : Nat.card 𝓀[L] = p ^ M0) [NeZero M0]
  {ϖ : 𝒪[L]} (hϖ : Irreducible ϖ)

/-- Let `K ≤ L` (`hKL`) be intermediate fields of `AlgebraicClosure E`, finite over `E`, the residue
field of `L` having `p ^ M0` elements (`hM`), with `M0 ≠ 0`, and let `ϖ` be a uniformizer of `L`
(`hϖ`). An element `τ` of the inertia group of `L` over `K`, read in the chart
`constantsChart L.val.toRingHom hM hϖ`, is the substitution of a formal coordinate: this is that
coordinate. -/
def inertiaCoord (τ : 𝕀[K, L, hKL]) :
    TauCeti.FormalCoordinate (powFixedSubfield (AlgebraicClosure E) p M0) :=
  coordOfRingEquiv (((constantsChart L.val.toRingHom hM hϖ).trans (τ.val : L ≃+* L)).trans
    (constantsChart L.val.toRingHom hM hϖ).symm)

/-- Under the hypotheses of `LocalFieldReconstruction.inertiaCoord`, the element `τ` of the inertia
group, read in the chart `constantsChart L.val.toRingHom hM hϖ`, is the substitution of
`inertiaCoord hKL hM hϖ τ`: it fixes the constants. -/
theorem chart_inertiaCoord (τ : 𝕀[K, L, hKL]) :
    ((constantsChart L.val.toRingHom hM hϖ).trans (τ.val : L ≃+* L)).trans
        (constantsChart L.val.toRingHom hM hϖ).symm =
      (TauCeti.LaurentSeries.substAlgEquiv (inertiaCoord hKL hM hϖ τ)).toRingEquiv :=
  eq_substAlgEquiv_coordOfRingEquiv _ fun c ↦ by
    rw [RingEquiv.trans_apply, RingEquiv.trans_apply, RingEquiv.symm_apply_eq]
    refine apply_eq_self_of_mem_inertia hKL τ ?_
    have h : ((constantsChart L.val.toRingHom hM hϖ (HahnSeries.C c) : L) :
        AlgebraicClosure E) = c := ι_constantsChart_C L.val.toRingHom hM hϖ c
    rw [h]
    exact powFixedSubfield_le_constantSubfield _ p (Nat.pos_of_neZero M0) c.property

/-- Under the hypotheses of `LocalFieldReconstruction.inertiaCoord`, the series
`chartCoeff hKL hM π hϖ`, which the chart of `L` sends to `π`, is fixed by the substitution of
`inertiaCoord hKL hM hϖ τ`: `τ` fixes `π`. -/
theorem chartCoeff_subst_inertiaCoord (π : 𝒪[K]) (τ : 𝕀[K, L, hKL]) :
    (chartCoeff hKL hM π hϖ).subst (inertiaCoord hKL hM hϖ τ).toPowerSeries =
      chartCoeff hKL hM π hϖ := by
  let := (IntermediateField.inclusion hKL).toRingHom.toAlgebra
  have hτ : τ.val (IntermediateField.inclusion hKL (π : K)) = IntermediateField.inclusion hKL π :=
    τ.val.commutes (π : K)
  refine HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_
  have h := DFunLike.congr_fun (chart_inertiaCoord hKL hM hϖ τ)
    (chartCoeff hKL hM π hϖ : LaurentSeries _)
  rw [RingEquiv.trans_apply, RingEquiv.trans_apply, constantsChart_chartCoeff,
    AlgEquiv.coe_toRingEquiv, hτ, AlgEquiv.coe_toRingEquiv,
    TauCeti.LaurentSeries.coe_substAlgEquiv, TauCeti.LaurentSeries.substAlgHom_coe,
    ← constantsChart_chartCoeff hKL hM π hϖ, RingEquiv.symm_apply_apply] at h
  exact h.symm

/-- Under the hypotheses of `LocalFieldReconstruction.inertiaCoord`, distinct elements of the
inertia group have distinct coordinates. -/
theorem injective_inertiaCoord : Function.Injective (inertiaCoord hKL hM hϖ) := by
  intro τ₁ τ₂ h
  let := (IntermediateField.inclusion hKL).toRingHom.toAlgebra
  have h' := (chart_inertiaCoord hKL hM hϖ τ₁).trans
    ((congrArg (fun ρ ↦ (TauCeti.LaurentSeries.substAlgEquiv ρ).toRingEquiv) h).trans
      (chart_inertiaCoord hKL hM hϖ τ₂).symm)
  refine Subtype.ext (AlgEquiv.ext fun x ↦ ?_)
  have hx := DFunLike.congr_fun h' ((constantsChart L.val.toRingHom hM hϖ).symm x)
  rw [RingEquiv.trans_apply, RingEquiv.trans_apply, RingEquiv.trans_apply,
    RingEquiv.trans_apply, RingEquiv.apply_symm_apply,
    (constantsChart L.val.toRingHom hM hϖ).symm.injective.eq_iff] at hx
  exact hx

/-- Under the hypotheses of `LocalFieldReconstruction.inertiaCoord`, with `L` inside
`maximalPExtension E p` (`hL`), the coordinate `inertiaCoord hKL hM hϖ τ` with its coefficients in
`maximalPExtensionConstantField E p`, as for `LocalFieldReconstruction.chartInf`. The paper writes
it ρ_τ ([Abrashkin 2010, §6][Abrashkin2010]). -/
def inertiaCoordInf (τ : 𝕀[K, L, hKL]) :
    TauCeti.FormalCoordinate (maximalPExtensionConstantField E p) :=
  TauCeti.FormalCoordinate.map (Subfield.inclusion
    ((powFixedSubfield_mono _ p (dvd_mul_right M0 (p ^ 0))).trans
      (powFixedSubfield_le_maximalPExtensionConstantField L p hL hM 0)))
    (inertiaCoord hKL hM hϖ τ)

/-- Under the hypotheses of `LocalFieldReconstruction.inertiaCoordInf`, the chart
`chartInf hKL hL hM π hϖ` is fixed by the substitution of `inertiaCoordInf hKL hL hM hϖ τ`. -/
theorem chartInf_subst_inertiaCoordInf (π : 𝒪[K]) (τ : 𝕀[K, L, hKL]) :
    (chartInf hKL hL hM π hϖ).subst (inertiaCoordInf hKL hL hM hϖ τ).toPowerSeries =
      chartInf hKL hL hM π hϖ := by
  rw [chartInf, ← TauCeti.FormalCoordinate.substAlgEquiv_apply, inertiaCoordInf,
    ← TauCeti.FormalCoordinate.map_substAlgEquiv, TauCeti.FormalCoordinate.substAlgEquiv_apply,
    chartCoeff_subst_inertiaCoord]

/-- Under the hypotheses of `LocalFieldReconstruction.inertiaCoordInf`, distinct elements of the
inertia group have distinct coordinates over `maximalPExtensionConstantField E p`. -/
theorem injective_inertiaCoordInf : Function.Injective (inertiaCoordInf hKL hL hM hϖ) :=
  fun _ _ h ↦ injective_inertiaCoord hKL hM hϖ (TauCeti.FormalCoordinate.ext
    (PowerSeries.map_injective _ (RingHom.injective _) (by
      simpa only [inertiaCoordInf, TauCeti.FormalCoordinate.toPowerSeries_map] using
        congrArg TauCeti.FormalCoordinate.toPowerSeries h)))

/-- Under the hypotheses of `LocalFieldReconstruction.inertiaCoord`, the coordinate
`inertiaCoord hKL hM hϖ τ` read over the level field of level `0` of the tower of `L`, whose
exponent `M0 * p ^ 0` is not definitionally `M0`. -/
def inertiaCoord₀ (τ : 𝕀[K, L, hKL]) :
    TauCeti.FormalCoordinate (powFixedSubfield (AlgebraicClosure E) p (M0 * p ^ 0)) :=
  TauCeti.FormalCoordinate.map
    (Subfield.inclusion (powFixedSubfield_mono _ p (dvd_mul_right M0 (p ^ 0))))
    (inertiaCoord hKL hM hϖ τ)

include hL in
/-- Under the hypotheses of `LocalFieldReconstruction.inertiaCoordInf`, with `L` Galois over `E`,
let `σ` be an element of the inertia subgroup of the absolute Galois group of `E` (`hσ`) that acts
on `L` as `τ` does (`hτ`). Its restriction to the level `s` of the unramified tower of `L` is
`levelIso` of `inertiaCoord₀ hKL hM hϖ τ`: it fixes the constants of the level and sends `ϖ` to
ρ_τ(`ϖ`) ([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem restrictNormal_eq_levelIso [IsGalois E L] {σ : Field.absoluteGaloisGroup E}
    (hσ : σ ∈ TauCeti.inertiaSubgroup E) (τ : 𝕀[K, L, hKL])
    (hτ : ∀ x : L, galoisAut σ (x : AlgebraicClosure E) = (τ.val x : AlgebraicClosure E))
    (s : ℕ) :
    ((galoisAut σ).restrictNormal (unramifiedTower L p s)).toRingEquiv =
      levelIso hM hϖ hM hϖ (inertiaCoord₀ hKL hM hϖ τ) s := by
  set f := unramifiedTowerChart hM hϖ s
  set r := ((galoisAut σ).restrictNormal (unramifiedTower L p s)).toRingEquiv
  have hr' (y : unramifiedTower L p s) :
      (r y : AlgebraicClosure E) = galoisAut σ (y : AlgebraicClosure E) :=
    AlgEquiv.restrictNormal_commutes (galoisAut σ) (unramifiedTower L p s) y
  set ε := (f.trans r).trans f.symm with hε
  have hC (c : powFixedSubfield (AlgebraicClosure E) p (M0 * p ^ s)) :
      ε (HahnSeries.C c) = HahnSeries.C c := by
    rw [hε, RingEquiv.trans_apply, RingEquiv.trans_apply, RingEquiv.symm_apply_eq]
    refine Subtype.ext ?_
    rw [hr', coe_unramifiedTowerChart_C]
    exact apply_eq_self_of_mem_inertiaSubgroup_of_mem_kp hσ
      (powFixedSubfield_le_maximalPExtensionConstantField L p hL hM s c.property)
  -- in the chart of `L`, the coordinate of `τ` is the image of `ϖ` under `τ`
  have hρ : (constantsChart L.val.toRingHom hM hϖ
      ((inertiaCoord hKL hM hϖ τ).toPowerSeries : LaurentSeries _) : L) =
      (τ.val : L ≃+* L) (ϖ : L) := by
    let := (IntermediateField.inclusion hKL).toRingHom.toAlgebra
    have h := DFunLike.congr_fun (chart_inertiaCoord hKL hM hϖ τ) (HahnSeries.single 1 1)
    rw [RingEquiv.trans_apply, RingEquiv.trans_apply, RingEquiv.symm_apply_eq,
      AlgEquiv.coe_toRingEquiv, AlgEquiv.coe_toRingEquiv, TauCeti.LaurentSeries.coe_substAlgEquiv,
      TauCeti.LaurentSeries.substAlgHom_single_one, ← HahnSeries.ofPowerSeries_X,
      constantsChart_X] at h
    exact h.symm
  have hι : (Subfield.inclusion
        (powFixedSubfield_mul_pow_le (F := AlgebraicClosure E) p M0 (Nat.zero_le s))).comp
      (Subfield.inclusion (powFixedSubfield_mono _ p (dvd_mul_right M0 (p ^ 0)))) =
      Subfield.inclusion (powFixedSubfield_mono _ p (dvd_mul_right M0 (p ^ s))) :=
    RingHom.ext fun _ ↦ rfl
  have hmap : HahnSeries.mapRingHom
      (Subfield.inclusion (powFixedSubfield_mono _ p (dvd_mul_right M0 (p ^ s))))
      (HahnSeries.ofPowerSeries ℤ _ (inertiaCoord hKL hM hϖ τ).toPowerSeries) =
      HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map (Subfield.inclusion (powFixedSubfield_mono _ p
        (dvd_mul_right M0 (p ^ s)))) (inertiaCoord hKL hM hϖ τ).toPowerSeries) :=
    by
      ext n
      rw [HahnSeries.coeff_mapRingHom, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
      split_ifs <;> simp
  have hX : ε (HahnSeries.single 1 1) = ((TauCeti.FormalCoordinate.map (Subfield.inclusion
      (powFixedSubfield_mul_pow_le (F := AlgebraicClosure E) p M0 (Nat.zero_le s)))
        (inertiaCoord₀ hKL hM hϖ τ)).toPowerSeries : LaurentSeries _) := by
    rw [hε, RingEquiv.trans_apply, RingEquiv.trans_apply, RingEquiv.symm_apply_eq]
    refine Subtype.ext ?_
    rw [hr', ← HahnSeries.ofPowerSeries_X, coe_unramifiedTowerChart_X, hτ, inertiaCoord₀,
      ← TauCeti.FormalCoordinate.map_comp, hι, TauCeti.FormalCoordinate.toPowerSeries_map, ← hmap,
      coe_unramifiedTowerChart_mapRingHom_eq_constantsChart]
    exact congrArg Subtype.val hρ.symm
  have hcoord : coordOfRingEquiv ε = TauCeti.FormalCoordinate.map (Subfield.inclusion
      (powFixedSubfield_mul_pow_le (F := AlgebraicClosure E) p M0 (Nat.zero_le s)))
        (inertiaCoord₀ hKL hM hϖ τ) :=
    TauCeti.FormalCoordinate.ext (HahnSeries.ofPowerSeries_injective (Γ := ℤ)
      ((coe_coordOfRingEquiv ε).trans hX))
  refine RingEquiv.ext fun y ↦ ?_
  obtain ⟨z, rfl⟩ := f.surjective y
  have hz := DFunLike.congr_fun (eq_substAlgEquiv_coordOfRingEquiv ε hC) z
  rw [hcoord, hε, RingEquiv.trans_apply, RingEquiv.trans_apply, RingEquiv.symm_apply_eq,
    AlgEquiv.coe_toRingEquiv] at hz
  rw [levelIso_chart]
  exact hz

omit [FiniteDimensional E L] [NeZero M0] in
/-- Under the hypotheses of `LocalFieldReconstruction.chartCoeff`, with `π` a uniformizer of `K`
(`hπ`), the ramification index of `L` over `K` is the order of `chartCoeff hKL hM π hϖ`: `π` is `ϖ`
to that power times a unit. -/
theorem ramificationIndex_eq_order_chartCoeff {π : 𝒪[K]} (hπ : Irreducible π) :
    letI := (IntermediateField.inclusion hKL).toRingHom.toAlgebra
    TauCeti.ramificationIndex K L = (chartCoeff hKL hM π hϖ).order.toNat := by
  let := (IntermediateField.inclusion hKL).toRingHom.toAlgebra
  have := valuativeExtension_inclusion hKL
  have hf0 : chartCoeff hKL hM π hϖ ≠ 0 := chartCoeff_ne_zero hKL hM hπ hϖ
  have hu : IsUnit (powerSeriesEquiv p hϖ (PowerSeries.map
      (powFixedSubfieldEquiv L.val.toRingHom hM).toRingHom
      (chartCoeff hKL hM π hϖ).divXPowOrder)) :=
    ((PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 fun h ↦
      hf0 (PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.1 h))).map _).map _
  have h1 : powerSeriesEquiv p hϖ (PowerSeries.map
      (powFixedSubfieldEquiv L.val.toRingHom hM).toRingHom (chartCoeff hKL hM π hϖ)) =
      hu.unit * ϖ ^ (chartCoeff hKL hM π hϖ).order.toNat := by
    conv_lhs => rw [← PowerSeries.X_pow_order_mul_divXPowOrder (f := chartCoeff hKL hM π hϖ)]
    rw [IsUnit.unit_spec, map_mul, map_mul, map_pow, map_pow, PowerSeries.map_X,
      powerSeriesEquiv_X, mul_comm]
  have ha : algebraMap 𝒪[K] 𝒪[L] π = hu.unit * ϖ ^ (chartCoeff hKL hM π hϖ).order.toNat := by
    rw [← h1]
    refine Subtype.ext ?_
    rw [← constantsChart_ofPowerSeries, constantsChart_chartCoeff]
    rfl
  have h := TauCeti.addVal_algebraMap (K := K) (L := L) π
  rw [IsDiscreteValuationRing.addVal_def _ hu.unit hϖ _ ha,
    IsDiscreteValuationRing.addVal_uniformizer hπ, nsmul_one] at h
  exact_mod_cast h.symm

/-- Let `K ≤ L` (`hKL`) be intermediate fields of `AlgebraicClosure E` inside
`maximalPExtension E p` (`hL`), `L` finite Galois over `E`, the residue field of `L` having `p ^ M0`
elements (`hM`), with `M0 ≠ 0`, and let `π` and `ϖ` be uniformizers of `K` and of `L` (the first as
an instance of `Fact`, `hϖ`). If the trace of `y` from `SubstChart` of the chart
`chartInf hKL hL hM π hϖ` down to the Laurent series is the power series `q` (`h`), then
`q.subst (chartInf hKL hL hM π hϖ)` is the sum, over the elements τ of the inertia group of `L` over
`K`, of the substitutions into `y` of the coordinates ρ_τ given by `inertiaCoordInf hKL hL hM hϖ`
([Abrashkin 2010, Prop. 3.6, §6][Abrashkin2010]). -/
theorem trace_eq_sum_subst [IsGalois E L] {π : 𝒪[K]} [Fact (Irreducible π)]
    (y q : (maximalPExtensionConstantField E p)⟦X⟧)
    (h : Algebra.trace (maximalPExtensionConstantField E p)⸨X⸩
        (SubstChart (maximalPExtensionConstantField E p) (chartInf hKL hL hM π hϖ))
        (.ofLaurentSeries (y : (maximalPExtensionConstantField E p)⸨X⸩)) =
      (q : (maximalPExtensionConstantField E p)⸨X⸩)) :
    q.subst (chartInf hKL hL hM π hϖ) =
      ∑ τ : 𝕀[K, L, hKL], y.subst (inertiaCoordInf hKL hL hM hϖ τ).toPowerSeries := by
  refine trace_eq_sum_subst_of_card _ (injective_inertiaCoordInf hKL hL hM hϖ)
    (chartInf_subst_inertiaCoordInf hKL hL hM hϖ π) ?_ y q h
  let := (IntermediateField.inclusion hKL).toRingHom.toAlgebra
  have := valuativeExtension_inclusion hKL
  have := moduleFinite_inclusion hKL
  have := isScalarTower_inclusion hKL
  have : IsGalois K L := IsGalois.tower_top_of_isGalois E K L
  refine (TauCeti.LocalFieldsRamification.natCard_lowerRamificationGroup_zero K L).trans ?_
  rw [ramificationIndex_eq_order_chartCoeff hKL hM hϖ (Fact.out : Irreducible π), chartInf,
    PowerSeries.order_map_of_injective (RingHom.injective _)]

end Inertia

/-! ## The twist conjugation -/

namespace CompatibleSystem

variable {Ω : Type*} [Field Ω] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p] {N0 : ℕ} [NeZero N0]

/-- For `N0 ≠ 0`, a perfect subfield `M` of `Ω` that contains the level field of level `s`, and
natural numbers `x`, `x'` with the same class modulo `N0 * p ^ s`, the inverse of the `x'`-th power
of the Frobenius of `M` sends an element `c` of the level field, read in `M`, to the image of `c`
under the inverse of the `x`-th power of the Frobenius of the level field. -/
private theorem iterateFrobeniusEquiv_symm_inclusion {s : ℕ} {M : Subfield Ω} [PerfectRing M p]
    (hM : powFixedSubfield Ω p (N0 * p ^ s) ≤ M) {x x' : ℕ}
    (h : (x' : ZMod (N0 * p ^ s)) = x) (c : powFixedSubfield Ω p (N0 * p ^ s)) :
    (iterateFrobeniusEquiv M p x').symm (Subfield.inclusion hM c) = Subfield.inclusion hM
      ((iterateFrobeniusEquiv (powFixedSubfield Ω p (N0 * p ^ s)) p x).symm c) := by
  have hx : Subfield.inclusion hM ((iterateFrobeniusEquiv _ p x).symm c) =
      (iterateFrobeniusEquiv M p x).symm (Subfield.inclusion hM c) :=
    (iterateFrobeniusEquiv M p x).injective <| by
      rw [RingEquiv.apply_symm_apply, iterateFrobeniusEquiv_def, ← map_pow,
        ← iterateFrobeniusEquiv_def, RingEquiv.apply_symm_apply]
  rw [hx, ← frobeniusZPow_neg_natCast_eq, ← frobeniusZPow_neg_natCast_eq]
  exact frobeniusZPow_eq_of_pow_eq p (N := N0 * p ^ s)
    (Subtype.ext (mem_powFixedSubfield_iff.1 c.property))
    (by rw [Int.cast_neg, Int.cast_neg, Int.cast_natCast, Int.cast_natCast, h])

/-- For `N0 ≠ 0`, a family `n` of compatible classes `n s` modulo `N0 * p ^ s` and a formal
coordinate `ψ` over the level field of level `0`, the Frobenius system of `n` conjugates the
analytic system of `ψ` into that of the coefficientwise twist of `ψ` by the inverse of the
`(n 0).val`-th power of the Frobenius ([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem frobeniusSystem_comp_analyticSystem (n : ∀ s, ZMod (N0 * p ^ s))
    (hn : ∀ s, levelRed p N0 (Nat.le_succ s) (n (s + 1)) = n s)
    (ψ : TauCeti.FormalCoordinate (powFixedSubfield Ω p (N0 * p ^ 0))) :
    (frobeniusSystem n hn).comp (analyticSystem ψ) =
      (analyticSystem (TauCeti.FormalCoordinate.map
        ((iterateFrobeniusEquiv (powFixedSubfield Ω p (N0 * p ^ 0)) p (n 0).val).symm :
          powFixedSubfield Ω p (N0 * p ^ 0) →+* powFixedSubfield Ω p (N0 * p ^ 0)) ψ)).comp
        (frobeniusSystem n hn) :=
  CompatibleSystem.ext fun s ↦ LinearMap.ext fun v ↦
    ArtinSchreierPolarQuotient.induction_on p v fun z ↦ by
      have hcast : (((n s).val : ℕ) : ZMod (N0 * p ^ 0)) = ((n 0).val : ℕ) := by
        rw [← levelRed_natCast p N0 (Nat.zero_le s) (n s).val, ZMod.natCast_zmod_val,
          levelRed_of_le hn, ZMod.natCast_zmod_val]
      have hcomp : ((iterateFrobeniusEquiv (powFixedSubfield Ω p (N0 * p ^ s)) p
          (n s).val).symm : _ →+* _).comp
          (Subfield.inclusion (powFixedSubfield_mul_pow_le (F := Ω) p N0 (Nat.zero_le s))) =
          (Subfield.inclusion (powFixedSubfield_mul_pow_le (F := Ω) p N0 (Nat.zero_le s))).comp
            ((iterateFrobeniusEquiv (powFixedSubfield Ω p (N0 * p ^ 0)) p (n 0).val).symm :
              _ →+* _) :=
        RingHom.ext fun c ↦ iterateFrobeniusEquiv_symm_inclusion _ hcast c
      rw [comp_toLinearMap, comp_toLinearMap, LinearMap.comp_apply, LinearMap.comp_apply,
        frobeniusSystem_toLinearMap, analyticSystem_toLinearMap, analyticSystem_toLinearMap,
        LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
        substDual, substDual,
        frobeniusDual, polarAut_mk, polarAut_mk, polarAut_mk, polarAut_mk]
      congr 1
      have h := TauCeti.LaurentSeries.mapRingHom_substAlgEquiv
        ((iterateFrobeniusEquiv (powFixedSubfield Ω p (N0 * p ^ s)) p (n s).val).symm :
          powFixedSubfield Ω p (N0 * p ^ s) →+* powFixedSubfield Ω p (N0 * p ^ s))
        (TauCeti.FormalCoordinate.map
          (Subfield.inclusion (powFixedSubfield_mul_pow_le (F := Ω) p N0 (Nat.zero_le s))) ψ)⁻¹ z
      rw [map_inv, ← TauCeti.FormalCoordinate.map_comp, hcomp,
        TauCeti.FormalCoordinate.map_comp] at h
      rw [AlgEquiv.coe_toRingEquiv, AlgEquiv.coe_toRingEquiv]
      exact h

end CompatibleSystem

/-! ## The image of the inertia group under `g` -/

/-- Two elements `σ` and `τ` of the absolute Galois group of `E` agree on `M` exactly when `σ⁻¹ * τ`
fixes `M`. -/
private theorem inv_mul_mem_fixingSubgroup_iff {E : Type*} [Field E]
    {M : IntermediateField E (AlgebraicClosure E)} {σ τ : Field.absoluteGaloisGroup E} :
    σ⁻¹ * τ ∈ (M.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup E)) ↔
      ∀ x ∈ M, galoisAut τ x = galoisAut σ x := by
  refine (IntermediateField.mem_fixingSubgroup_iff M (σ⁻¹ * τ)).trans
    (forall₂_congr fun x _ ↦ ?_)
  exact AlgEquiv.symm_apply_eq (galoisAut σ)

/-- The restriction of the inverse of `σ` to a normal intermediate field `M` is the inverse of the
restriction of `σ`. -/
private theorem toRingEquiv_restrictNormal_inv {E : Type*} [Field E]
    (σ : Field.absoluteGaloisGroup E) (M : IntermediateField E (AlgebraicClosure E)) [Normal E M] :
    ((galoisAut σ⁻¹).restrictNormal M).toRingEquiv =
      ((galoisAut σ).restrictNormal M).toRingEquiv.symm :=
  RingEquiv.ext fun x ↦ ((galoisAut σ).restrictNormal M).toRingEquiv.injective <| by
    rw [RingEquiv.apply_symm_apply]
    refine Subtype.ext ?_
    have h1 := AlgEquiv.restrictNormal_commutes (galoisAut σ) M
      (((galoisAut σ⁻¹).restrictNormal M).toRingEquiv x)
    have h2 := AlgEquiv.restrictNormal_commutes (galoisAut σ⁻¹) M x
    exact h1.trans ((congrArg (galoisAut σ) h2).trans (AlgEquiv.apply_symm_apply σ _))

section Tower

variable (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  (p : ℕ) [hp : Fact p.Prime] [CharP E p] (g : ProPQuotient E p ≃ₜ* ProPQuotient E p)
  (hg : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
    (proPFiltration E p v).map (g : ProPQuotient E p →* ProPQuotient E p) = proPFiltration E p v)
  {K L : IntermediateField E (AlgebraicClosure E)} [FiniteDimensional E K] [IsGalois E K]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeExtension E K]
  [FiniteDimensional E L] [IsGalois E L]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension E L]
  (hK : K ≤ maximalPExtension E p) (hL : L ≤ maximalPExtension E p) (hKL : K ≤ L)

omit [FiniteDimensional E K] [IsGalois E K] in
include hg in
theorem exists_inertiaImageLift (τ : 𝕀[K, L, hKL]) :
    ∃ ι ∈ TauCeti.inertiaSubgroup E,
      (QuotientGroup.mk ι : ProPQuotient E p) = g (QuotientGroup.mk (inertiaLift hKL τ)) := by
  have h₀ := ringChar_residueField_of_charP E p hp.out.ne_zero
  have hmem : g (QuotientGroup.mk (inertiaLift hKL τ)) ∈ proPInertiaSubgroup E p := by
    rw [← map_proPInertiaSubgroup_of_forall_pos g h₀ h₀ hg]
    exact Subgroup.mem_map_of_mem _
      (Subgroup.mem_map_of_mem _ (inertiaLift_mem_inertiaSubgroup hKL τ))
  obtain ⟨ι, hι, h⟩ := Subgroup.mem_map.1 hmem
  exact ⟨ι, hι, h⟩

/-- Let `K ≤ L` (`hKL`) be finite Galois over `E`, and let `g` respect the filtrations at the
positive indices (`hg`). For `τ` in the inertia group of `L` over `K`, a chosen element of the
inertia subgroup of the absolute Galois group of `E` whose class is the image under `g` of the class
of `inertiaLift hKL τ`. -/
def inertiaImageLift (τ : 𝕀[K, L, hKL]) : Field.absoluteGaloisGroup E :=
  (exists_inertiaImageLift E p g hg hKL τ).choose

omit [FiniteDimensional E K] [IsGalois E K] in
/-- The element `inertiaImageLift E p g hg hKL τ` lies in the inertia subgroup of the absolute
Galois group of `E`. -/
theorem inertiaImageLift_mem_inertiaSubgroup (τ : 𝕀[K, L, hKL]) :
    inertiaImageLift E p g hg hKL τ ∈ TauCeti.inertiaSubgroup E :=
  (exists_inertiaImageLift E p g hg hKL τ).choose_spec.1

omit [FiniteDimensional E K] [IsGalois E K] in
/-- The class of `inertiaImageLift E p g hg hKL τ` is the image under `g` of the class of
`inertiaLift hKL τ`. -/
theorem mk_inertiaImageLift (τ : 𝕀[K, L, hKL]) :
    g (QuotientGroup.mk (inertiaLift hKL τ)) =
      (QuotientGroup.mk (inertiaImageLift E p g hg hKL τ) : ProPQuotient E p) :=
  (exists_inertiaImageLift E p g hg hKL τ).choose_spec.2.symm

/-- The element `inertiaImageLift E p g hg hKL τ` fixes `proPCorrespondingField g K`: the class of
`inertiaLift hKL τ` lies in `proPFixingSubgroup K p`, which `g` maps onto
`proPFixingSubgroup (proPCorrespondingField g K) p`. -/
theorem galoisAut_inertiaImageLift_of_mem (τ : 𝕀[K, L, hKL]) {x : AlgebraicClosure E}
    (hx : x ∈ proPCorrespondingField g K) : galoisAut (inertiaImageLift E p g hg hKL τ) x = x := by
  have h1 : (QuotientGroup.mk (inertiaLift hKL τ) : ProPQuotient E p) ∈
      proPFixingSubgroup K p :=
    Subgroup.mem_map_of_mem _ ((IntermediateField.mem_fixingSubgroup_iff _ _).2
      fun y hy ↦ galoisAut_inertiaLift_of_mem hKL τ hy)
  rw [← apply_mem_proPFixingSubgroup_proPCorrespondingField_iff g K, mk_inertiaImageLift] at h1
  have h2 : inertiaImageLift E p g hg hKL τ ∈
      ((proPCorrespondingField g K).fixingSubgroup : Subgroup (Field.absoluteGaloisGroup E)) := by
    rw [← comap_mk_proPFixingSubgroup (proPCorrespondingField_le_maximalPExtension g K)]
    exact h1
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 h2 x hx

variable [ValuativeRel (proPCorrespondingField g K)] [TopologicalSpace (proPCorrespondingField g K)]
  [IsNonarchimedeanLocalField (proPCorrespondingField g K)]
  [ValuativeExtension E (proPCorrespondingField g K)]
  [ValuativeRel (proPCorrespondingField g L)] [TopologicalSpace (proPCorrespondingField g L)]
  [IsNonarchimedeanLocalField (proPCorrespondingField g L)]
  [ValuativeExtension E (proPCorrespondingField g L)]

/-- Under the hypotheses of `LocalFieldReconstruction.inertiaImageLift`, the restriction of
`inertiaImageLift E p g hg hKL τ` to `proPCorrespondingField g L`, an element of the inertia group
of `proPCorrespondingField g L` over `proPCorrespondingField g K`. The paper writes it τ′
([Abrashkin 2010, §6][Abrashkin2010]). -/
def inertiaImage (τ : 𝕀[K, L, hKL]) :
    𝕀[proPCorrespondingField g K, proPCorrespondingField g L, proPCorrespondingField_mono g hKL] :=
  ⟨restrictInertia (proPCorrespondingField_mono g hKL) (inertiaImageLift E p g hg hKL τ)
      fun _ hx ↦ galoisAut_inertiaImageLift_of_mem E p g hg hKL τ hx,
    mem_lowerRamificationGroup_zero_restrictInertia (proPCorrespondingField_mono g hKL)
      (inertiaImageLift_mem_inertiaSubgroup E p g hg hKL τ) _⟩

/-- The element `inertiaImageLift E p g hg hKL τ` acts on `proPCorrespondingField g L` as
`inertiaImage E p g hg hKL τ` does. -/
theorem galoisAut_inertiaImageLift (τ : 𝕀[K, L, hKL]) (x : proPCorrespondingField g L) :
    galoisAut (inertiaImageLift E p g hg hKL τ) (x : AlgebraicClosure E) =
      ((inertiaImage E p g hg hKL τ).val x : AlgebraicClosure E) :=
  (coe_restrictInertia_apply (proPCorrespondingField_mono g hKL) (inertiaImageLift E p g hg hKL τ)
    (fun _ hx ↦ galoisAut_inertiaImageLift_of_mem E p g hg hKL τ hx) x).symm

/-- Let `σ` act on `L` as `τ` does (`hσ`), and let the class of `σ'` be the image under `g` of that
of `σ` (`h`). Then `σ'` acts on `proPCorrespondingField g L` as `inertiaImage E p g hg hKL τ` does,
whatever the choice of `σ` and `σ'`: `σ⁻¹ * inertiaLift hKL τ` fixes `L`, so the image of its class
fixes `proPCorrespondingField g L`. Neither `σ` nor `σ'` need lie in the inertia subgroup. -/
theorem galoisAut_eq_inertiaImage (τ : 𝕀[K, L, hKL]) {σ σ' : Field.absoluteGaloisGroup E}
    (hσ : ∀ x : L, galoisAut σ (x : AlgebraicClosure E) = (τ.val x : AlgebraicClosure E))
    (h : g (QuotientGroup.mk σ) = QuotientGroup.mk σ') (x : proPCorrespondingField g L) :
    galoisAut σ' (x : AlgebraicClosure E) =
      ((inertiaImage E p g hg hKL τ).val x : AlgebraicClosure E) := by
  have h1 : (QuotientGroup.mk (σ⁻¹ * inertiaLift hKL τ) : ProPQuotient E p) ∈
      proPFixingSubgroup L p :=
    Subgroup.mem_map_of_mem _ (inv_mul_mem_fixingSubgroup_iff.2 fun y hy ↦
      (galoisAut_inertiaLift hKL τ ⟨y, hy⟩).trans (hσ ⟨y, hy⟩).symm)
  rw [← apply_mem_proPFixingSubgroup_proPCorrespondingField_iff g L, QuotientGroup.mk_mul,
    QuotientGroup.mk_inv, map_mul, map_inv, h, mk_inertiaImageLift, ← QuotientGroup.mk_inv,
    ← QuotientGroup.mk_mul] at h1
  have h2 : σ'⁻¹ * inertiaImageLift E p g hg hKL τ ∈
      ((proPCorrespondingField g L).fixingSubgroup : Subgroup (Field.absoluteGaloisGroup E)) := by
    rw [← comap_mk_proPFixingSubgroup (proPCorrespondingField_le_maximalPExtension g L)]
    exact h1
  exact ((inv_mul_mem_fixingSubgroup_iff.1 h2 x x.property).symm.trans
    (galoisAut_inertiaImageLift E p g hg hKL τ x))

include hL in
/-- The map `inertiaImage E p g hg hKL` from the inertia group of `L` over `K` to that of
`proPCorrespondingField g L` over `proPCorrespondingField g K` is injective. -/
theorem injective_inertiaImage : Function.Injective (inertiaImage E p g hg hKL) := by
  intro τ₁ τ₂ h
  let := (IntermediateField.inclusion hKL).toRingHom.toAlgebra
  have h1 : (QuotientGroup.mk ((inertiaImageLift E p g hg hKL τ₁)⁻¹ *
      inertiaImageLift E p g hg hKL τ₂) : ProPQuotient E p) ∈
      proPFixingSubgroup (proPCorrespondingField g L) p := by
    refine Subgroup.mem_map_of_mem _ (inv_mul_mem_fixingSubgroup_iff.2 fun y hy ↦ ?_)
    rw [galoisAut_inertiaImageLift E p g hg hKL τ₂ ⟨y, hy⟩,
      galoisAut_inertiaImageLift E p g hg hKL τ₁ ⟨y, hy⟩, h]
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, ← mk_inertiaImageLift, ← mk_inertiaImageLift,
    ← map_inv, ← map_mul,
    apply_mem_proPFixingSubgroup_proPCorrespondingField_iff g L, ← QuotientGroup.mk_inv,
    ← QuotientGroup.mk_mul] at h1
  have h2 : (inertiaLift hKL τ₁)⁻¹ * inertiaLift hKL τ₂ ∈
      (L.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup E)) := by
    rw [← comap_mk_proPFixingSubgroup hL]
    exact h1
  refine Subtype.ext (AlgEquiv.ext fun x ↦ Subtype.ext ?_)
  rw [← galoisAut_inertiaLift hKL τ₁ x, ← galoisAut_inertiaLift hKL τ₂ x]
  exact (inv_mul_mem_fixingSubgroup_iff.1 h2 x x.property).symm

include hK hL hg in
/-- Let `K ≤ L` (`hKL`) be finite Galois over `E` inside `maximalPExtension E p` (`hK`, `hL`), and
let `g` respect the filtrations at the positive indices (`hg`). The ramification index of
`proPCorrespondingField g L` over `proPCorrespondingField g K` is that of `L` over `K`: `g`
preserves the ramification indices over `E`, which are multiplicative in towers. -/
theorem ramificationIndex_proPCorrespondingField_eq :
    letI := (IntermediateField.inclusion hKL).toRingHom.toAlgebra
    letI := (IntermediateField.inclusion (proPCorrespondingField_mono g hKL)).toRingHom.toAlgebra
    TauCeti.ramificationIndex (proPCorrespondingField g K) (proPCorrespondingField g L) =
      TauCeti.ramificationIndex K L := by
  let := (IntermediateField.inclusion hKL).toRingHom.toAlgebra
  let := (IntermediateField.inclusion (proPCorrespondingField_mono g hKL)).toRingHom.toAlgebra
  have := valuativeExtension_inclusion hKL
  have := valuativeExtension_inclusion (proPCorrespondingField_mono g hKL)
  have := isScalarTower_inclusion hKL
  have := isScalarTower_inclusion (proPCorrespondingField_mono g hKL)
  have h₀ := ringChar_residueField_of_charP E p hp.out.ne_zero
  have h1 := TauCeti.ramificationIndex_tower (K := E) (L := K) L
  have h2 := TauCeti.ramificationIndex_tower (K := E) (L := proPCorrespondingField g K)
    (proPCorrespondingField g L)
  rw [ramificationIndex_proPCorrespondingField g L hL h₀ h₀ hg,
    ramificationIndex_proPCorrespondingField g K hK h₀ h₀ hg] at h2
  exact Nat.eq_of_mul_eq_mul_left TauCeti.ramificationIndex_pos (h2.symm.trans h1)

include hK hL hg in
/-- Under the hypotheses of `LocalFieldReconstruction.ramificationIndex_proPCorrespondingField_eq`,
the inertia group of `proPCorrespondingField g L` over `proPCorrespondingField g K` has as many
elements as that of `L` over `K`: both have the ramification index as order
([Serre 1979, Chap. IV, §1, Cor. to Prop. 2][Serre1979]). -/
theorem natCard_lowerRamificationGroup_zero_proPCorrespondingField :
    Nat.card 𝕀[proPCorrespondingField g K, proPCorrespondingField g L,
        proPCorrespondingField_mono g hKL] =
      Nat.card 𝕀[K, L, hKL] := by
  let := (IntermediateField.inclusion hKL).toRingHom.toAlgebra
  let := (IntermediateField.inclusion (proPCorrespondingField_mono g hKL)).toRingHom.toAlgebra
  have := valuativeExtension_inclusion hKL
  have := valuativeExtension_inclusion (proPCorrespondingField_mono g hKL)
  have := isScalarTower_inclusion hKL
  have := isScalarTower_inclusion (proPCorrespondingField_mono g hKL)
  have := moduleFinite_inclusion hKL
  have := moduleFinite_inclusion (proPCorrespondingField_mono g hKL)
  have : IsGalois K L := IsGalois.tower_top_of_isGalois E K L
  have : IsGalois (proPCorrespondingField g K) (proPCorrespondingField g L) :=
    IsGalois.tower_top_of_isGalois E (proPCorrespondingField g K) (proPCorrespondingField g L)
  have h : TauCeti.ramificationIndex (proPCorrespondingField g K) (proPCorrespondingField g L) =
      TauCeti.ramificationIndex K L :=
    ramificationIndex_proPCorrespondingField_eq E p g hg hK hL hKL
  exact (TauCeti.LocalFieldsRamification.natCard_lowerRamificationGroup_zero _ _).trans
    (h.trans (TauCeti.LocalFieldsRamification.natCard_lowerRamificationGroup_zero K L).symm)

variable {M0 : ℕ} (hM : Nat.card 𝓀[L] = p ^ M0) [NeZero M0] {π' : 𝒪[proPCorrespondingField g K]}
  {ϖ : 𝒪[L]} (hϖ : Irreducible ϖ) {ϖ' : 𝒪[proPCorrespondingField g L]} (hϖ' : Irreducible ϖ')

/-- Let `K ≤ L` (`hKL`) be finite Galois over `E` inside `maximalPExtension E p` (`hL`), let `g`
respect the filtrations at the positive indices (`hg`), let the residue field of `L` have `p ^ M0`
elements (`hM`), with `M0 ≠ 0`, and let `ϖ` and `ϖ'` be uniformizers of `L` and of
`proPCorrespondingField g L` (`hϖ`, `hϖ'`). For `τ` in the inertia group of `L` over `K`, the
coordinate of `inertiaImage E p g hg hKL τ` over `maximalPExtensionConstantField E p` with
`twistAut E p g hg L hL hM hϖ hϖ'` applied to its coefficients. This is the paper's ρ′_τ, the
coordinate of τ″, the conjugate of τ′ by a power of the Frobenius
([Abrashkin 2010, §6][Abrashkin2010]). -/
def twistedInertiaCoord (τ : 𝕀[K, L, hKL]) :
    TauCeti.FormalCoordinate (maximalPExtensionConstantField E p) :=
  TauCeti.FormalCoordinate.map (twistAut E p g hg L hL hM hϖ hϖ' :
      maximalPExtensionConstantField E p →+* maximalPExtensionConstantField E p)
    (inertiaCoordInf (proPCorrespondingField_mono g hKL)
      (proPCorrespondingField_le_maximalPExtension g L)
      (natCard_residueField_proPCorrespondingField_eq_pow E p g hg L hL hM) hϖ'
      (inertiaImage E p g hg hKL τ))

include hK in
/-- Under the hypotheses of `LocalFieldReconstruction.twistedChartInf`, with `K` inside
`maximalPExtension E p` (`hK`) and the irreducibility of `π'` given as an instance of `Fact`: if the
trace of `y` from `SubstChart` of the chart `twistedChartInf E p g hg hL hKL hM π' hϖ hϖ'` to the
Laurent series is the power series `q` (`h`), then the substitution of that chart into `q` is the
sum, over the elements τ of the inertia group of `L` over `K`, of the substitutions into `y` of the
coordinates ρ′_τ given by `twistedInertiaCoord E p g hg hL hKL hM hϖ hϖ'`
([Abrashkin 2010, Prop. 3.6, §6][Abrashkin2010]). -/
theorem trace_eq_sum_subst_twisted [Fact (Irreducible π')]
    (y q : (maximalPExtensionConstantField E p)⟦X⟧)
    (h : Algebra.trace (maximalPExtensionConstantField E p)⸨X⸩
        (SubstChart (maximalPExtensionConstantField E p)
          (twistedChartInf E p g hg hL hKL hM π' hϖ hϖ'))
        (.ofLaurentSeries (y : (maximalPExtensionConstantField E p)⸨X⸩)) =
      (q : (maximalPExtensionConstantField E p)⸨X⸩)) :
    q.subst (twistedChartInf E p g hg hL hKL hM π' hϖ hϖ') =
      ∑ τ : 𝕀[K, L, hKL],
        y.subst (twistedInertiaCoord E p g hg hL hKL hM hϖ hϖ' τ).toPowerSeries := by
  refine trace_eq_sum_subst_of_card _ (fun τ₁ τ₂ h ↦ injective_inertiaImage E p g hg hL hKL
    (injective_inertiaCoordInf _ _ _ hϖ' (TauCeti.FormalCoordinate.ext
      (PowerSeries.map_injective _ (RingHom.injective _) (by
        simpa only [twistedInertiaCoord, TauCeti.FormalCoordinate.toPowerSeries_map] using
          congrArg TauCeti.FormalCoordinate.toPowerSeries h))))) (fun τ ↦ ?_) ?_ y q h
  · rw [twistedChartInf, ← TauCeti.FormalCoordinate.substAlgEquiv_apply, twistedInertiaCoord,
      ← TauCeti.FormalCoordinate.map_substAlgEquiv, TauCeti.FormalCoordinate.substAlgEquiv_apply,
      chartInf_subst_inertiaCoordInf]
  · let := (IntermediateField.inclusion hKL).toRingHom.toAlgebra
    let := (IntermediateField.inclusion (proPCorrespondingField_mono g hKL)).toRingHom.toAlgebra
    have := valuativeExtension_inclusion hKL
    have := isScalarTower_inclusion hKL
    have := moduleFinite_inclusion hKL
    have : IsGalois K L := IsGalois.tower_top_of_isGalois E K L
    have h1 : TauCeti.ramificationIndex (proPCorrespondingField g K) (proPCorrespondingField g L) =
        TauCeti.ramificationIndex K L :=
      ramificationIndex_proPCorrespondingField_eq E p g hg hK hL hKL
    refine (TauCeti.LocalFieldsRamification.natCard_lowerRamificationGroup_zero K L).trans ?_
    rw [← h1, ramificationIndex_eq_order_chartCoeff (proPCorrespondingField_mono g hKL)
        (natCard_residueField_proPCorrespondingField_eq_pow E p g hg L hL hM) hϖ'
        (Fact.out : Irreducible π'), twistedChartInf, chartInf,
      PowerSeries.order_map_of_injective (RingHom.injective _),
      PowerSeries.order_map_of_injective (RingHom.injective _)]

/-- Under the hypotheses of `LocalFieldReconstruction.twistedInertiaCoord`, condition C at infinity:
the map `specialMapOf E p g hg L hL hM hϖ hϖ'` intertwines the restriction along the inverse of ρ_τ
= `inertiaCoordInf hKL hL hM hϖ τ` with the restriction along the inverse of ρ′_τ =
`twistedInertiaCoord E p g hg hL hKL hM hϖ hϖ' τ` ([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem specialMapOf_comp_restrictionCoeff_inv (τ : 𝕀[K, L, hKL]) :
    specialMapOf E p g hg L hL hM hϖ hϖ' ∘ₗ
        restrictionCoeff p (inertiaCoordInf hKL hL hM hϖ τ)⁻¹.toPowerSeries =
      restrictionCoeff p (twistedInertiaCoord E p g hg hL hKL hM hϖ hϖ' τ)⁻¹.toPowerSeries ∘ₗ
        specialMapOf E p g hg L hL hM hϖ hϖ' := by
  have hM' := natCard_residueField_proPCorrespondingField_eq_pow E p g hg L hL hM
  have hL' := proPCorrespondingField_le_maximalPExtension g L
  set ρ₀ := inertiaCoord₀ hKL hM hϖ τ with hρ₀
  set ρ₀' := inertiaCoord₀ (proPCorrespondingField_mono g hKL) hM' hϖ'
    (inertiaImage E p g hg hKL τ) with hρ₀'
  set σ₀ := iterateFrobeniusEquiv (powFixedSubfield (AlgebraicClosure E) p (M0 * p ^ 0)) p
    (twistIndex E p g hg L hL hM hϖ hϖ' 0).val with hσ₀
  set ψ := TauCeti.FormalCoordinate.map
    (σ₀ : powFixedSubfield (AlgebraicClosure E) p (M0 * p ^ 0) →+*
      powFixedSubfield (AlgebraicClosure E) p (M0 * p ^ 0)) ρ₀' with hψ
  set G := galoisSystem E p g hg L hL hM hϖ hM' hϖ' with hG
  -- condition C at every level: the analytic systems of `ρ₀'` and `ρ₀` correspond under `G`
  have hGρ : G.comp (CompatibleSystem.analyticSystem ρ₀') =
      (CompatibleSystem.analyticSystem ρ₀).comp G := CompatibleSystem.ext fun s ↦ by
    have hinv : g (QuotientGroup.mk (inertiaLift hKL τ)⁻¹) =
        (QuotientGroup.mk (inertiaImageLift E p g hg hKL τ)⁻¹ : ProPQuotient E p) := by
      rw [QuotientGroup.mk_inv, map_inv, mk_inertiaImageLift, QuotientGroup.mk_inv]
    have hT := towerTranspose_comp_map_restrictNormal E p g hg L hL hinv s
    rw [toRingEquiv_restrictNormal_inv, toRingEquiv_restrictNormal_inv,
      restrictNormal_eq_levelIso hKL hL hM hϖ (inertiaLift_mem_inertiaSubgroup hKL τ) τ
        (galoisAut_inertiaLift hKL τ),
      restrictNormal_eq_levelIso (proPCorrespondingField_mono g hKL) hL' hM' hϖ'
        (inertiaImageLift_mem_inertiaSubgroup E p g hg hKL τ) (inertiaImage E p g hg hKL τ)
        (galoisAut_inertiaImageLift E p g hg hKL τ)] at hT
    rw [CompatibleSystem.comp_toLinearMap, CompatibleSystem.comp_toLinearMap, hG,
      galoisSystem_toLinearMap, CompatibleSystem.analyticSystem_toLinearMap,
      CompatibleSystem.analyticSystem_toLinearMap, ← polarConj_levelIso hM' hϖ' hM' hϖ' ρ₀' s,
      ← polarConj_levelIso hM hϖ hM hϖ ρ₀ s, polarConj_comp, polarConj_comp]
    congr 1
  -- the twist conjugation, with `ψ` twisted back to `ρ₀'`
  have hψ' : TauCeti.FormalCoordinate.map (σ₀.symm :
      powFixedSubfield (AlgebraicClosure E) p (M0 * p ^ 0) →+*
        powFixedSubfield (AlgebraicClosure E) p (M0 * p ^ 0)) ψ = ρ₀' := by
    rw [hψ, ← TauCeti.FormalCoordinate.map_comp]
    have h : (σ₀.symm : powFixedSubfield (AlgebraicClosure E) p (M0 * p ^ 0) →+*
        powFixedSubfield (AlgebraicClosure E) p (M0 * p ^ 0)).comp (σ₀ :
          powFixedSubfield (AlgebraicClosure E) p (M0 * p ^ 0) →+*
            powFixedSubfield (AlgebraicClosure E) p (M0 * p ^ 0)) = RingHom.id _ :=
      RingHom.ext fun x ↦ σ₀.symm_apply_apply x
    rw [h, TauCeti.FormalCoordinate.map_id, MonoidHom.id_apply]
  have hF := CompatibleSystem.frobeniusSystem_comp_analyticSystem
    (twistIndex E p g hg L hL hM hϖ hϖ') (levelRed_twistIndex E p g hg L hL hM hϖ hϖ') ψ
  rw [← hσ₀, hψ'] at hF
  have hTw : (twistedSystem E p g hg L hL hM hϖ hϖ').comp (CompatibleSystem.analyticSystem ψ) =
      (CompatibleSystem.analyticSystem ρ₀).comp (twistedSystem E p g hg L hL hM hϖ hϖ') :=
    CompatibleSystem.ext fun s ↦ by
      have h1 := congrArg (fun φ ↦ CompatibleSystem.toLinearMap φ s) hGρ
      have h2 := congrArg (fun φ ↦ CompatibleSystem.toLinearMap φ s) hF
      simp only [CompatibleSystem.comp_toLinearMap] at h1 h2
      rw [twistedSystem, CompatibleSystem.comp_toLinearMap, CompatibleSystem.comp_toLinearMap,
        CompatibleSystem.comp_toLinearMap, ← hG, LinearMap.comp_assoc, h2,
        ← LinearMap.comp_assoc, h1, LinearMap.comp_assoc, CompatibleSystem.comp_toLinearMap]
  -- the limit maps
  have hkp := powFixedSubfield_le_maximalPExtensionConstantField L p hL hM
  have h := congrArg (CompatibleSystem.specialMap (maximalPExtensionConstantField E p) hkp) hTw
  rw [CompatibleSystem.specialMap_comp _ hkp
      (eventuallyAdmissible_twistedSystem E p g hg L hL hM hϖ hϖ')
      (CompatibleSystem.isSpecial_analyticSystem ψ).1
      fun s ↦ ((CompatibleSystem.isSpecial_analyticSystem ψ).2 s).2,
    CompatibleSystem.specialMap_comp _ hkp (CompatibleSystem.isSpecial_analyticSystem ρ₀).1
      (eventuallyAdmissible_twistedSystem E p g hg L hL hM hϖ hϖ')
      fun s ↦ (isFiltered_twistedSystem E p g hg L hL hM hϖ hϖ' s).2,
    CompatibleSystem.specialMap_analyticSystem, CompatibleSystem.specialMap_analyticSystem] at h
  have hρ : TauCeti.FormalCoordinate.map (Subfield.inclusion (hkp 0)) ρ₀ =
      inertiaCoordInf hKL hL hM hϖ τ := by
    rw [hρ₀, inertiaCoord₀, inertiaCoordInf, ← TauCeti.FormalCoordinate.map_comp]
    exact congrArg (fun f ↦ TauCeti.FormalCoordinate.map f _) (RingHom.ext fun _ ↦ rfl)
  have hψk : TauCeti.FormalCoordinate.map (Subfield.inclusion (hkp 0)) ψ =
      twistedInertiaCoord E p g hg hL hKL hM hϖ hϖ' τ := by
    rw [hψ, hρ₀', inertiaCoord₀, twistedInertiaCoord, inertiaCoordInf,
      ← TauCeti.FormalCoordinate.map_comp, ← TauCeti.FormalCoordinate.map_comp,
      ← TauCeti.FormalCoordinate.map_comp]
    refine congrArg (fun f ↦ TauCeti.FormalCoordinate.map f _) (RingHom.ext fun c ↦ ?_)
    refine Subtype.ext ?_
    -- both sides are `c ^ p ^ (twistIndex E p g hg L hL hM hϖ hϖ' 0).val`
    exact (SubmonoidClass.coe_pow (Subfield.inclusion (powFixedSubfield_mono (AlgebraicClosure E) p
      (dvd_mul_right M0 (p ^ 0))) c) (p ^ (twistIndex E p g hg L hL hM hϖ hϖ' 0).val)).trans
        (twistAut_apply_of_mem E p g hg L hL hM hϖ hϖ' 0 (x := Subfield.inclusion
          ((powFixedSubfield_mono _ p (dvd_mul_right M0 (p ^ 0))).trans (hkp 0)) c)
          (powFixedSubfield_mono _ p (dvd_mul_right M0 (p ^ 0)) c.property)).symm
  rw [hρ, hψk] at h
  exact h.symm

end Tower

end LocalFieldReconstruction
