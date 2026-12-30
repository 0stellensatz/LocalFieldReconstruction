module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.ProP.TwistIndex
public import LocalFieldReconstruction.EqualChar.CompatibleSystem.LocallyAnalytic

/-!
# The field isomorphism defined by the twisted system of an automorphism of the pro-`p` group

Let `E` be a nonarchimedean local field of characteristic `p`, `g` an automorphism of
`ProPQuotient E p` that maps the filtration `proPFiltration E p` onto itself at every positive
index, and `K` a finite Galois extension of `E` inside `maximalPExtension E p` whose residue field
has `p ^ N0` elements, with `N0 ≠ 0`, and fix uniformizers `π` of `K` and `π'` of
`proPCorrespondingField g K`. The system `twistedSystem E p g hg K hK hN hπ hπ'` is special and
locally analytic. So its limit map over `maximalPExtensionConstantField E p` is special admissible,
and there is a unique formal coordinate `coordinate E p g hg K hK hN hπ hπ'` over the constants of
`K` whose analytic coefficients are the limit coefficients of index `0` of the system: the paper's
Prop. 3.4 gives its existence. Read in the charts of `K` and of `proPCorrespondingField g K` in `π`
and `π'`, the substitution of that coordinate is a field isomorphism `etaField`, which fixes the
constants; followed by the inverse of the power of the Frobenius of the constants given by the twist
index of the level `0`, it is the field isomorphism `muField`.

## Main definitions

* `LocalFieldReconstruction.specialMapOf`: the limit map of the twisted system.
* `LocalFieldReconstruction.coordinate`: the formal coordinate of the twisted system.
* `LocalFieldReconstruction.coordinateInf`: that coordinate over
  `maximalPExtensionConstantField E p`.
* `LocalFieldReconstruction.etaField`: the isomorphism of `K` onto `proPCorrespondingField g K`
  defined by the coordinate.
* `LocalFieldReconstruction.muField`: `etaField` followed by the inverse of the power of the
  Frobenius of the constants given by the twist index.

## Main statements

* `LocalFieldReconstruction.isSpecial_twistedSystem`,
  `LocalFieldReconstruction.locallyAnalytic_twistedSystem`: the twisted system is special and
  locally analytic.
* `LocalFieldReconstruction.infCoeff_twistedSystem_eq`,
  `LocalFieldReconstruction.coordinate_unique`: the coordinate is the unique one whose analytic
  coefficients are the limit coefficients of index `0` of the twisted system.
* `LocalFieldReconstruction.arrayOf_specialMapOf`: the entries of index `0` of the array of the
  limit map are the analytic coefficients of `coordinateInf`.
* `LocalFieldReconstruction.muField_chart`, `LocalFieldReconstruction.coe_muField_const`,
  `LocalFieldReconstruction.muField_uniformizer`: `muField` in the charts, on the constants and on
  the uniformizer.
* `LocalFieldReconstruction.constantsChart_congr_exponent`: charts whose exponents are equal but not
  definitionally equal agree after the change of coefficients.

## Implementation notes

* The charts of `K` and of `proPCorrespondingField g K` are
  `LocalFieldReconstruction.constantsChart` for the inclusions into `AlgebraicClosure E`, with the
  exponent `N0 * p ^ 0` of the level `0`, so that their coefficients are exactly the field over
  which the paper's Prop. 3.4 gives the coordinate.
  `LocalFieldReconstruction.constantsChart_congr_exponent` passes to charts of exponent `N0`, whose
  coefficient field is equal to that one only propositionally.
* The sign of the twist is fixed here. Let σ be the power of the Frobenius of the constants of `K`
  whose exponent is the value of the twist index of the level `0`, and x₀ the value of the negative
  of that index. The inverse of σ is the power of the Frobenius of exponent x₀, which is how the
  inverse of `LocalFieldReconstruction.twistAut` acts on these constants
  (`LocalFieldReconstruction.coe_muField_const`). In the charts, `LocalFieldReconstruction.muField`
  is the substitution of the coordinate followed by this power of exponent x₀ on the coefficients,
  so its contravariant action on the Artin–Schreier classes is the product, in this order, of
  `LocalFieldReconstruction.substDual` of the coordinate and
  `LocalFieldReconstruction.frobeniusDual` of x₀. That undoes the twist by the Frobenius system of
  the twist indices in `LocalFieldReconstruction.twistedSystem`, so the analytic data of level `0`
  of `LocalFieldReconstruction.galoisSystem` and of the field isomorphism agree.
* The paper writes μ as η composed with the power of the Frobenius of the uniformizer of the target
  whose exponent is minus the limit of the twist indices, in its order of right actions; here it is
  the composite of ring isomorphisms in which that power of the Frobenius comes last.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

open Filter
open scoped ValuativeRel

namespace LocalFieldReconstruction

/-! ## Charts with equal exponents -/

/-- A residue field with `p ^ N` elements has `p ^ (N * p ^ 0)` elements: the count read with the
exponent of the level `0`. -/
theorem natCard_residueField_eq_pow_mul_pow_zero {L : Type*} [Field L] [ValuativeRel L] {p N : ℕ}
    (hN : Nat.card 𝓀[L] = p ^ N) : Nat.card 𝓀[L] = p ^ (N * p ^ 0) := by
  rw [pow_zero, mul_one]
  exact hN

section Exponent

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {p : ℕ} [Fact p.Prime] [CharP L p] {Ω : Type*} [Field Ω] [CharP Ω p]

/-- For a local field `L` of characteristic `p` whose residue field has `p ^ N` elements (`hN`) and
`p ^ N'` elements (`hN'`), with `N = N'` (`h`), a uniformizer `π` (`hπ`) and a ring homomorphism
`ι : L →+* Ω`, the chart of exponent `N'` applied to a Laurent series whose coefficients are moved
from `powFixedSubfield Ω p N` to `powFixedSubfield Ω p N'` is the chart of exponent `N`. -/
theorem constantsChart_congr_exponent (ι : L →+* Ω) {N N' : ℕ} (h : N = N')
    (hN : Nat.card 𝓀[L] = p ^ N) (hN' : Nat.card 𝓀[L] = p ^ N') {π : 𝒪[L]} (hπ : Irreducible π)
    (z : LaurentSeries (powFixedSubfield Ω p N)) :
    constantsChart ι hN' hπ (laurentSeriesCongr (RingEquiv.subfieldCongr
      (congrArg (powFixedSubfield Ω p) h)) z) = constantsChart ι hN hπ z := by
  subst h
  congr 1
  ext n
  rw [coeff_laurentSeriesCongr]
  rfl

end Exponent

/-! ## The twisted system is special and locally analytic -/

section Tower

variable (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  (p : ℕ) [hp : Fact p.Prime] [CharP E p] (g : ProPQuotient E p ≃ₜ* ProPQuotient E p)
  (hg : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
    (proPFiltration E p v).map (g : ProPQuotient E p →* ProPQuotient E p) = proPFiltration E p v)
  (K : IntermediateField E (AlgebraicClosure E)) [FiniteDimensional E K] [IsGalois E K]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeExtension E K]
  [ValuativeRel (proPCorrespondingField g K)] [TopologicalSpace (proPCorrespondingField g K)]
  [IsNonarchimedeanLocalField (proPCorrespondingField g K)]
  [ValuativeExtension E (proPCorrespondingField g K)] (hK : K ≤ maximalPExtension E p)
  {N0 : ℕ} (hN : Nat.card 𝓀[K] = p ^ N0) [NeZero N0] {π : 𝒪[K]} (hπ : Irreducible π)
  {π' : 𝒪[proPCorrespondingField g K]} (hπ' : Irreducible π')

/-- Let `K` be finite Galois over `E` inside `maximalPExtension E p` (`hK`), `g` respect the
filtrations at the positive indices (`hg`), the residue field of `K` have `p ^ N0` elements (`hN`),
with `N0 ≠ 0`, and `π`, `π'` be uniformizers of `K` and of `proPCorrespondingField g K` (`hπ`,
`hπ'`). Then `twistedSystem` is special: eventually admissible and filtered
([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem isSpecial_twistedSystem : (twistedSystem E p g hg K hK hN hπ hπ').IsSpecial :=
  ⟨eventuallyAdmissible_twistedSystem E p g hg K hK hN hπ hπ',
    isFiltered_twistedSystem E p g hg K hK hN hπ hπ'⟩

/-- Under the hypotheses of `LocalFieldReconstruction.isSpecial_twistedSystem`, `twistedSystem` is
locally analytic. Below a given bound, its limit coefficients of index `0` are its coefficients of
index `0` at every large level. At a large level the bound lies below the bound of
`LocalFieldReconstruction.exists_coeff_twistedSystem_eq_analyticCoeff`, which gives a formal
coordinate over the level field whose analytic coefficients are these coefficients. Where the second
index is below the first, both vanish. In the terms of the paper's definition of locally analytic
systems, the bounds are `fun s : ℕ ↦ p ^ (N0 * p ^ s - 3)` at every level from `2` on, given by
Prop. 5.9 at that level; the paper derives local analyticity from Props. 3.3 and 5.9
([Abrashkin 2010, §3.6, Prop. 5.9 and §6][Abrashkin2010]). -/
theorem locallyAnalytic_twistedSystem :
    (twistedSystem E p g hg K hK hN hπ hπ').LocallyAnalytic := by
  intro B
  have hφ := eventuallyAdmissible_twistedSystem E p g hg K hK hN hπ hπ'
  have hcoeff : ∀ᶠ s in atTop, ∀ ab ∈ PrimeToPNat.finsetLE p B ×ˢ PrimeToPNat.finsetLE p B,
      (twistedSystem E p g hg K hK hN hπ hπ').coeff s ab.1 ab.2 0 =
        (twistedSystem E p g hg K hK hN hπ hπ').infCoeff ab.1 ab.2 0 :=
    (Filter.eventually_all_finset _).2 fun ab _ ↦ by
      simpa using hφ.eventually_coeff_eq_infCoeff ab.1 ab.2 0
  obtain ⟨s, hs, hsB⟩ := (hcoeff.and (eventually_ge_atTop (B + 3))).exists
  have h1 : s < p ^ s := Nat.lt_pow_self hp.out.one_lt
  have h2 : p ^ s ≤ N0 * p ^ s := Nat.le_mul_of_pos_left _ (NeZero.pos N0)
  have h3 : N0 * p ^ s - 3 < p ^ (N0 * p ^ s - 3) := Nat.lt_pow_self hp.out.one_lt
  obtain ⟨ψ, hψ⟩ :=
    exists_coeff_twistedSystem_eq_analyticCoeff E p g hg K hK hN hπ hπ' s (by omega)
  refine ⟨s, ψ, fun a b hb ↦ ?_⟩
  rcases le_or_gt (a : ℕ) b with hab | hab
  · rw [← hs (a, b) (Finset.mem_product.2 ⟨PrimeToPNat.mem_finsetLE.2 (show (a : ℕ) ≤ B by omega),
      PrimeToPNat.mem_finsetLE.2 hb.le⟩)]
    exact hψ a b hab (by omega)
  · rw [hφ.infCoeff_eq_zero_of_gt hab, analyticCoeff_of_lt ψ.constantCoeff_toPowerSeries hab,
      ZeroMemClass.coe_zero]

/-! ## The limit map and the formal coordinate -/

/-- Under the hypotheses of `LocalFieldReconstruction.isSpecial_twistedSystem`, the limit map of
`twistedSystem` over `maximalPExtensionConstantField E p`: the paper's map induced by the twisted
system on the module of the maximal unramified extension of `K`
([Abrashkin 2010, §6][Abrashkin2010]). -/
def specialMapOf :
    SpecialCoeff p (maximalPExtensionConstantField E p) →ₗ[maximalPExtensionConstantField E p]
      SpecialCoeff p (maximalPExtensionConstantField E p) :=
  (twistedSystem E p g hg K hK hN hπ hπ').specialMap (maximalPExtensionConstantField E p)
    (powFixedSubfield_le_maximalPExtensionConstantField K p hK hN)

/-- Under the hypotheses of `LocalFieldReconstruction.isSpecial_twistedSystem`, the limit map
`specialMapOf` is special admissible ([Abrashkin 2010, Prop. 3.3 and §6][Abrashkin2010]). -/
theorem isSpecialAdmissible_specialMapOf :
    IsSpecialAdmissible p (specialMapOf E p g hg K hK hN hπ hπ') :=
  (isSpecial_twistedSystem E p g hg K hK hN hπ hπ').isSpecialAdmissible_specialMap _ _

/-- Under the hypotheses of `LocalFieldReconstruction.isSpecial_twistedSystem`, the formal
coordinate over `powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ 0)` whose analytic coefficients
are the limit coefficients of index `0` of `twistedSystem`: the paper's coordinate of ηKK′
([Abrashkin 2010, Prop. 3.4][Abrashkin2010]). -/
def coordinate : TauCeti.FormalCoordinate (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ 0)) :=
  ((locallyAnalytic_twistedSystem E p g hg K hK hN hπ hπ').existsUnique_formalCoordinate
    (eventuallyAdmissible_twistedSystem E p g hg K hK hN hπ hπ')).exists.choose

/-- Under the hypotheses of `LocalFieldReconstruction.isSpecial_twistedSystem`, the limit
coefficient of indices `a`, `b` and `0` of `twistedSystem` is the analytic coefficient of indices
`a`, `b` of `coordinate` ([Abrashkin 2010, Prop. 3.4][Abrashkin2010]). -/
theorem infCoeff_twistedSystem_eq (a b : PrimeToPNat p) :
    (twistedSystem E p g hg K hK hN hπ hπ').infCoeff a b 0 =
      ((analyticCoeff (coordinate E p g hg K hK hN hπ hπ').toPowerSeries a b :
        powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ 0)) : AlgebraicClosure E) :=
  ((locallyAnalytic_twistedSystem E p g hg K hK hN hπ hπ').existsUnique_formalCoordinate
    (eventuallyAdmissible_twistedSystem E p g hg K hK hN hπ hπ')).exists.choose_spec a b

/-- Under the hypotheses of `LocalFieldReconstruction.isSpecial_twistedSystem`, a formal coordinate
`ψ` whose analytic coefficients are the limit coefficients of index `0` of `twistedSystem` (`hψ`) is
`coordinate`. This uniqueness, which the paper does not state, is the rigidity of the analytic
coefficients. -/
theorem coordinate_unique
    {ψ : TauCeti.FormalCoordinate (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ 0))}
    (hψ : ∀ a b : PrimeToPNat p, (twistedSystem E p g hg K hK hN hπ hπ').infCoeff a b 0 =
      ((analyticCoeff ψ.toPowerSeries a b : powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ 0)) :
        AlgebraicClosure E)) :
    ψ = coordinate E p g hg K hK hN hπ hπ' :=
  ((locallyAnalytic_twistedSystem E p g hg K hK hN hπ hπ').existsUnique_formalCoordinate
    (eventuallyAdmissible_twistedSystem E p g hg K hK hN hπ hπ')).unique hψ
      (infCoeff_twistedSystem_eq E p g hg K hK hN hπ hπ')

/-- Under the hypotheses of `LocalFieldReconstruction.isSpecial_twistedSystem`, `coordinate` with
its coefficients moved to `maximalPExtensionConstantField E p`. -/
def coordinateInf : TauCeti.FormalCoordinate (maximalPExtensionConstantField E p) :=
  TauCeti.FormalCoordinate.map
    (Subfield.inclusion (powFixedSubfield_le_maximalPExtensionConstantField K p hK hN 0))
    (coordinate E p g hg K hK hN hπ hπ')

/-- Under the hypotheses of `LocalFieldReconstruction.isSpecial_twistedSystem`, the entry of indices
`b` and `(a, 0)` of the array of `specialMapOf` is the analytic coefficient of indices `a`, `b` of
`coordinateInf`: the analytic part of the limit map is given by the coordinate
([Abrashkin 2010, Prop. 3.4 and §6][Abrashkin2010]). -/
theorem arrayOf_specialMapOf (a b : PrimeToPNat p) :
    arrayOf p (specialMapOf E p g hg K hK hN hπ hπ') b (a, 0) =
      analyticCoeff (coordinateInf E p g hg K hK hN hπ hπ').toPowerSeries a b := by
  apply Subtype.val_injective
  rw [specialMapOf, CompatibleSystem.arrayOf_specialMap _ _
    (eventuallyAdmissible_twistedSystem E p g hg K hK hN hπ hπ'), infCoeff_twistedSystem_eq,
    coordinateInf, analyticCoeff_formalCoordinate_map]
  rfl

/-! ## The field isomorphisms -/

/-- Under the hypotheses of `LocalFieldReconstruction.isSpecial_twistedSystem`, the isomorphism of
`K` onto `proPCorrespondingField g K` that the charts in `π` and `π'` turn into the substitution of
`coordinate`. It fixes the constants and sends `π` to the image of `coordinate` in `π'`: it is the
paper's ηKK′, an element of the paper's set of isomorphisms that are the identity on the residue
fields ([Abrashkin 2010, §6][Abrashkin2010]). -/
def etaField : K ≃+* proPCorrespondingField g K :=
  ((constantsChart K.val.toRingHom (natCard_residueField_eq_pow_mul_pow_zero hN) hπ).symm.trans
    (TauCeti.LaurentSeries.substAlgEquiv (coordinate E p g hg K hK hN hπ hπ')).toRingEquiv).trans
    (constantsChart (proPCorrespondingField g K).val.toRingHom
      (natCard_residueField_eq_pow_mul_pow_zero
        (natCard_residueField_proPCorrespondingField_eq_pow E p g hg K hK hN)) hπ')

/-- Under the hypotheses of `LocalFieldReconstruction.isSpecial_twistedSystem`, `etaField` in the
charts is the substitution of `coordinate`. -/
theorem etaField_chart
    (z : LaurentSeries (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ 0))) :
    etaField E p g hg K hK hN hπ hπ'
        (constantsChart K.val.toRingHom (natCard_residueField_eq_pow_mul_pow_zero hN) hπ z) =
      constantsChart (proPCorrespondingField g K).val.toRingHom
        (natCard_residueField_eq_pow_mul_pow_zero
          (natCard_residueField_proPCorrespondingField_eq_pow E p g hg K hK hN)) hπ'
        (TauCeti.LaurentSeries.substAlgEquiv (coordinate E p g hg K hK hN hπ hπ') z) := by
  rw [etaField, RingEquiv.trans_apply, RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
  rfl

/-- Under the hypotheses of `LocalFieldReconstruction.isSpecial_twistedSystem`, `etaField` fixes the
constants ([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem coe_etaField_const (c : powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ 0)) :
    (etaField E p g hg K hK hN hπ hπ'
        (constantsChart K.val.toRingHom (natCard_residueField_eq_pow_mul_pow_zero hN) hπ
          (HahnSeries.C c)) : AlgebraicClosure E) = c := by
  rw [etaField_chart]
  have hC : TauCeti.LaurentSeries.substAlgEquiv (coordinate E p g hg K hK hN hπ hπ')
      (HahnSeries.C c) = HahnSeries.C c := by
    rw [HahnSeries.C_apply, TauCeti.LaurentSeries.substAlgEquiv_single_zero]
  rw [hC]
  exact ι_constantsChart_C (proPCorrespondingField g K).val.toRingHom _ hπ' c

/-- Under the hypotheses of `LocalFieldReconstruction.isSpecial_twistedSystem`, `etaField` sends `π`
to the image of `coordinate` in `π'` ([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem etaField_uniformizer :
    etaField E p g hg K hK hN hπ hπ' (π : K) =
      constantsChart (proPCorrespondingField g K).val.toRingHom
        (natCard_residueField_eq_pow_mul_pow_zero
          (natCard_residueField_proPCorrespondingField_eq_pow E p g hg K hK hN)) hπ'
        (((coordinate E p g hg K hK hN hπ hπ').toPowerSeries :
          PowerSeries (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ 0))) :
          LaurentSeries (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ 0))) := by
  rw [← constantsChart_X K.val.toRingHom (natCard_residueField_eq_pow_mul_pow_zero hN) hπ,
    etaField_chart, TauCeti.LaurentSeries.substAlgEquiv_coe,
    TauCeti.FormalCoordinate.substAlgEquiv_X]

/-- Under the hypotheses of `LocalFieldReconstruction.isSpecial_twistedSystem`, the isomorphism of
`K` onto `proPCorrespondingField g K` that the charts in `π` and `π'` turn into the substitution of
`coordinate` followed by the inverse of the `(twistIndex E p g hg K hK hN hπ hπ' 0).val`-th power of
the Frobenius on the coefficients: `etaField` followed by that inverse power of the Frobenius of
`proPCorrespondingField g K` that fixes `π'`. It is the paper's μKK′, which the paper writes as ηKK′
followed by the power of exponent minus the limit of the indices in its order of right actions
([Abrashkin 2010, §6][Abrashkin2010]). -/
def muField : K ≃+* proPCorrespondingField g K :=
  ((constantsChart K.val.toRingHom (natCard_residueField_eq_pow_mul_pow_zero hN) hπ).symm.trans
    ((TauCeti.LaurentSeries.substAlgEquiv (coordinate E p g hg K hK hN hπ hπ')).toRingEquiv.trans
      (laurentSeriesCongr (iterateFrobeniusEquiv
        (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ 0)) p
          (twistIndex E p g hg K hK hN hπ hπ' 0).val).symm))).trans
    (constantsChart (proPCorrespondingField g K).val.toRingHom
      (natCard_residueField_eq_pow_mul_pow_zero
        (natCard_residueField_proPCorrespondingField_eq_pow E p g hg K hK hN)) hπ')

/-- Under the hypotheses of `LocalFieldReconstruction.isSpecial_twistedSystem`, `muField` in the
charts is the substitution of `coordinate` followed by the inverse of the
`(twistIndex E p g hg K hK hN hπ hπ' 0).val`-th power of the Frobenius on the coefficients. -/
theorem muField_chart
    (z : LaurentSeries (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ 0))) :
    muField E p g hg K hK hN hπ hπ'
        (constantsChart K.val.toRingHom (natCard_residueField_eq_pow_mul_pow_zero hN) hπ z) =
      constantsChart (proPCorrespondingField g K).val.toRingHom
        (natCard_residueField_eq_pow_mul_pow_zero
          (natCard_residueField_proPCorrespondingField_eq_pow E p g hg K hK hN)) hπ'
        ((laurentSeriesCongr (iterateFrobeniusEquiv
          (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ 0)) p
            (twistIndex E p g hg K hK hN hπ hπ' 0).val)).symm
          (TauCeti.LaurentSeries.substAlgEquiv (coordinate E p g hg K hK hN hπ hπ') z)) := by
  rw [muField, RingEquiv.trans_apply, RingEquiv.trans_apply, RingEquiv.trans_apply,
    RingEquiv.symm_apply_apply, laurentSeriesCongr_symm]
  rfl

/-- Under the hypotheses of `LocalFieldReconstruction.isSpecial_twistedSystem`, `muField` acts on
the constants as the inverse of `twistAut`: it raises them to the power
`p ^ (-twistIndex E p g hg K hK hN hπ hπ' 0).val` ([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem coe_muField_const (c : powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ 0)) :
    (muField E p g hg K hK hN hπ hπ'
        (constantsChart K.val.toRingHom (natCard_residueField_eq_pow_mul_pow_zero hN) hπ
          (HahnSeries.C c)) : AlgebraicClosure E) =
      ((twistAut E p g hg K hK hN hπ hπ').symm
        ⟨c, powFixedSubfield_le_maximalPExtensionConstantField K p hK hN 0 c.property⟩ :
          AlgebraicClosure E) := by
  set n := twistIndex E p g hg K hK hN hπ hπ' 0
  set σ := iterateFrobeniusEquiv (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ 0)) p n.val
  rw [muField_chart]
  have hC : TauCeti.LaurentSeries.substAlgEquiv (coordinate E p g hg K hK hN hπ hπ')
      (HahnSeries.C c) = HahnSeries.C c := by
    rw [HahnSeries.C_apply, TauCeti.LaurentSeries.substAlgEquiv_single_zero]
  have hσ : (laurentSeriesCongr σ).symm (HahnSeries.C c) = HahnSeries.C (σ.symm c) := by
    rw [laurentSeriesCongr_symm]
    refine HahnSeries.ext (funext fun m ↦ ?_)
    rw [coeff_laurentSeriesCongr]
    rw [HahnSeries.C_apply, HahnSeries.C_apply, HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs
    · rfl
    · exact map_zero _
  have hpow : σ.symm c = c ^ p ^ (-n).val := by
    rw [RingEquiv.symm_apply_eq, iterateFrobeniusEquiv_def, ← pow_mul, ← pow_add]
    have h : (((-n).val + n.val : ℕ) : ZMod (N0 * p ^ 0)) = ((0 : ℕ) : ZMod (N0 * p ^ 0)) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, neg_add_cancel, Nat.cast_zero]
    rw [pow_pow_eq_of_val_eq p N0 c h]
    exact (pow_one c).symm
  rw [hC, hσ, twistAut_symm_apply_of_mem E p g hg K hK hN hπ hπ' 0 c.property]
  refine (ι_constantsChart_C (proPCorrespondingField g K).val.toRingHom _ hπ' _).trans ?_
  rw [hpow, SubmonoidClass.coe_pow]

/-- Under the hypotheses of `LocalFieldReconstruction.isSpecial_twistedSystem`, `muField` sends `π`
to the image in `π'` of `coordinate` with the inverse of the
`(twistIndex E p g hg K hK hN hπ hπ' 0).val`-th power of the Frobenius applied to its coefficients
([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem muField_uniformizer :
    muField E p g hg K hK hN hπ hπ' (π : K) =
      constantsChart (proPCorrespondingField g K).val.toRingHom
        (natCard_residueField_eq_pow_mul_pow_zero
          (natCard_residueField_proPCorrespondingField_eq_pow E p g hg K hK hN)) hπ'
        ((PowerSeries.map ((iterateFrobeniusEquiv
          (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ 0)) p
            (twistIndex E p g hg K hK hN hπ hπ' 0).val).symm :
              powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ 0) →+*
                powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ 0))
          (coordinate E p g hg K hK hN hπ hπ').toPowerSeries :
            PowerSeries (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ 0))) :
          LaurentSeries (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ 0))) := by
  rw [← constantsChart_X K.val.toRingHom (natCard_residueField_eq_pow_mul_pow_zero hN) hπ,
    muField_chart, TauCeti.LaurentSeries.substAlgEquiv_coe,
    TauCeti.FormalCoordinate.substAlgEquiv_X, laurentSeriesCongr_symm,
    laurentSeriesCongr_ofPowerSeries]
  rfl

end Tower

end LocalFieldReconstruction
