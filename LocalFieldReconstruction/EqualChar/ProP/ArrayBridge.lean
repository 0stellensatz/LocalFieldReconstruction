module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.MagnusAutomorphism.Normalization
public import LocalFieldReconstruction.EqualChar.Magnus.ArtinSchreier
public import LocalFieldReconstruction.EqualChar.RamificationIdeal.Explicit
public import LocalFieldReconstruction.EqualChar.ProP.Automorphism
public import LocalFieldReconstruction.EqualChar.CompatibleSystem.Chart
public import LocalFieldReconstruction.EqualChar.CompatibleSystem.FrobeniusTwistDual

/-!
# The arrays of an automorphism of Abrashkin's algebra and of the dual automorphism

Let `K` be a local field of characteristic `p` with a uniformizer `π` and `p ^ N0` residues, and `h`
a topological automorphism of `ProPQuotient K p` that maps the ramification filtration onto itself
in positive indices. This file compares the two arrays attached to `h`: the array of residues of the
automorphism of Abrashkin's algebra that `h` induces through `traceMagnusData π hN`, and the array
of the transpose of `h` on the Artin–Schreier quotient of `K`, read in the chart
`laurentSeriesEquiv` in `π`. They are equal, so the results of the paper on the first array
([Abrashkin 2010, §5][Abrashkin2010]) hold for the second. The file also builds the automorphisms η*
of Abrashkin's algebra induced by the automorphisms η of `K` that substitute a formal coordinate for
the uniformizer, and the twists of `h` by the powers of the Frobenius of the coefficients of the
chart.

The comparison uses only two properties of the automorphism induced by `h`: it preserves the
explicit ideals, and it acts on the one-letter coefficients modulo `p` as the dual of the transpose
of `h`. An automorphism of Abrashkin's algebra with these two properties for a linear endomorphism
`T` of the Artin–Schreier quotient realizes `T`, and the results on the array are stated for every
realized `T`; those for `h` are the case of its transpose.

## Main definitions

* `LocalFieldReconstruction.PreservesFiltrationAnnihilators`: a linear endomorphism of the
  Artin–Schreier quotient maps the annihilator of each positive term of the filtration into itself.
* `LocalFieldReconstruction.IsMagnusRealization`: an automorphism of Abrashkin's algebra realizes a
  linear endomorphism of the Artin–Schreier quotient.

* `LocalFieldReconstruction.chartAut`: the automorphism of `K` that a formal coordinate induces
  through the chart.
* `LocalFieldReconstruction.realizeCoord`: the automorphism of Abrashkin's algebra that it induces.
* `LocalFieldReconstruction.chartFrobenius`, `LocalFieldReconstruction.chartTwistAut`: the
  automorphism of `K` acting by a power of the Frobenius on the coefficients of the chart, and the
  twist of `h` by it.

## Main statements

* `LocalFieldReconstruction.preservesExplicitIdeals_ramificationAlgEquiv`: the automorphism of
  Abrashkin's algebra induced by `h` preserves the explicit ideals.
* `LocalFieldReconstruction.residueArray_ramificationAlgEquiv`: its array of residues is the array
  of the transpose of `h` read in the chart.
* `LocalFieldReconstruction.isCoordinateRealization_realizeCoord`: the automorphisms η* have the two
  properties that the normalization of residue matrices uses.
* `LocalFieldReconstruction.artinSchreierCoeff_chartTwistAut`: twisting `h` by the `x`-th power of
  the Frobenius shifts the third index of its array by `x`.
* `LocalFieldReconstruction.artinSchreierCoeff_polarConj_constantsChart`: the array read in the
  chart `constantsChart`, with coefficients in a field of constants, is the image of the array read
  in the chart `laurentSeriesEquiv`.
* `LocalFieldReconstruction.residueArray_of_linearModP_X`: the array of residues of an automorphism
  of Abrashkin's algebra is the array of the linear map it realizes.
* `LocalFieldReconstruction.IsMagnusRealization.isAdmissibleBelow_polarConj`,
  `LocalFieldReconstruction.IsMagnusRealization.exists_formalCoordinate_artinSchreierCoeff_eq`,
  `LocalFieldReconstruction.IsMagnusRealization.existsUnique_artinSchreierCoeff_one_one`: the
  results of the paper on the array of residues, for a realized linear map.
* `LocalFieldReconstruction.isAdmissibleBelow_polarConj`,
  `LocalFieldReconstruction.exists_formalCoordinate_artinSchreierCoeff_eq`,
  `LocalFieldReconstruction.existsUnique_artinSchreierCoeff_one_one`: the results of the paper on
  the array of residues, for the array of the transpose of `h`, and the uniqueness of the index of
  its nonzero coefficient of indices `1`, `1` ([Abrashkin 2010, §6][Abrashkin2010]).

## Implementation notes

* The statements that mention `LocalFieldReconstruction.traceMagnusData`, and the definitions
  built on the chart, take the uniformizer `π` with the instance `Fact (Irreducible π)` that
  `LocalFieldReconstruction.traceMagnusData` requires, and write the chart
  `laurentSeriesEquiv p (Fact.out : Irreducible π)`. The other statements take the irreducibility
  `hπ` as an argument and write the chart `laurentSeriesEquiv p hπ`; the two charts agree by proof
  irrelevance.
* The statements about `polarConj` take the proof of its hypothesis as an argument `hint`. As a
  proof, it does not change the map, so any proof can be passed; for an automorphism that maps the
  ramification filtration onto itself,
  `LocalFieldReconstruction.polarConj_artinSchreierTranspose_cond` provides one.
* The structures `Algebra (ZMod p) 𝓀[K]` and `NeZero N0` are instance arguments of the statements
  that mention the arrays of linear maps, which need them.
  `LocalFieldReconstruction.isCoordinateRealization_realizeCoord`, whose statement mentions no
  array, builds them in its proof.
* The automorphism of `ProPQuotient K p` induced by a field automorphism `f` of `K`,
  `LocalFieldReconstruction.proPQuotientAut p f`, uses an extension of `f` to `AlgebraicClosure K`
  chosen with `Classical.choose`; its transpose does not depend on the choice.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

namespace LocalFieldReconstruction

open ValuativeRel
open TauCeti (WordSeries)
open scoped LaurentSeries

section Pole

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (p : ℕ) [hp : Fact p.Prime] [CharP K p] {π : 𝒪[K]}
  (hπ : Irreducible π)

/-- A linear endomorphism `T` of the Artin–Schreier quotient of a local field `K` of characteristic
`p` **preserves the annihilators of the filtration** if, for every positive index `v`, it maps a
class whose pairing with every element of `proPFiltration K p v` vanishes to such a class. The
transpose of an automorphism of `ProPQuotient K p` that maps the filtration onto itself in positive
indices does (`LocalFieldReconstruction.preservesFiltrationAnnihilators_artinSchreierTranspose`). -/
def PreservesFiltrationAnnihilators
    (T : ArtinSchreierQuotient K p →ₗ[ZMod p] ArtinSchreierQuotient K p) : Prop :=
  ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
    ∀ q : ArtinSchreierQuotient K p,
      (∀ τ ∈ proPFiltration K p v, (artinSchreierProPChar p τ).toAdd q = 0) →
        ∀ τ ∈ proPFiltration K p v, (artinSchreierProPChar p τ).toAdd (T q) = 0

/-- The transpose of a topological automorphism `h` of `ProPQuotient K p` that maps the ramification
filtration `proPFiltration K p` onto itself in positive indices (`hh`) preserves the annihilators of
the filtration. -/
theorem preservesFiltrationAnnihilators_artinSchreierTranspose
    (h : ProPQuotient K p ≃ₜ* ProPQuotient K p)
    (hh : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (proPFiltration K p v).map (h : ProPQuotient K p →* ProPQuotient K p) =
        proPFiltration K p v) :
    PreservesFiltrationAnnihilators p (artinSchreierTranspose p h.toContinuousMonoidHom) :=
  fun v hv q hq τ hτ ↦ by
    rw [artinSchreierProPChar_transpose]
    refine hq _ ?_
    rw [← hh v hv]
    exact ⟨τ, hτ, rfl⟩

variable {p} in
/-- Let `K` be a local field of characteristic `p` with a uniformizer `π` (`hπ`), and `T` a linear
endomorphism of its Artin–Schreier quotient that preserves the annihilators of the filtration
(`hT`). If the Laurent series `z` over `𝓀[K]` has a pole of order at most `n` (`hz`), `T` maps the
class of the image of `z` under the chart `laurentSeriesEquiv p hπ` to the class of the image of a
Laurent series with a pole of order at most `n`. -/
theorem PreservesFiltrationAnnihilators.exists_mk_laurentSeriesEquiv
    {T : ArtinSchreierQuotient K p →ₗ[ZMod p] ArtinSchreierQuotient K p}
    (hT : PreservesFiltrationAnnihilators p T)
    (n : ℕ) (z : 𝓀[K]⸨X⸩) (hz : ∀ j < -(n : ℤ), z.coeff j = 0) :
    ∃ z' : 𝓀[K]⸨X⸩, (∀ j < -(n : ℤ), z'.coeff j = 0) ∧
      T (ArtinSchreierQuotient.mk p (laurentSeriesEquiv p hπ z)) =
        ArtinSchreierQuotient.mk p (laurentSeriesEquiv p hπ z') := by
  let e := laurentSeriesEquiv p hπ
  let v : TauCeti.LocalFieldsRamification.RamificationIndexDomain :=
    ⟨((n + 1 : ℕ) : ℝ), Nat.cast_mem_ramificationIndexDomain _⟩
  have hv : 0 < (v : ℝ) := Nat.cast_pos.mpr n.succ_pos
  have hb : poleBound v = n := by
    change ⌈((n + 1 : ℕ) : ℝ)⌉₊ - 1 = n
    rw [Nat.ceil_natCast, Nat.add_sub_cancel]
  obtain ⟨x, hx⟩ := ArtinSchreierQuotient.mk_surjective p (T (ArtinSchreierQuotient.mk p (e z)))
  have hy : e z ∈ artinSchreierRange K p ⊔ poleLE π (poleBound v) := by
    rw [hb]
    refine AddSubgroup.mem_sup_right ((mem_poleLE_iff_symm_mem p hπ).2 ?_)
    rw [RingEquiv.symm_apply_apply]
    exact hz
  have hmem : x ∈ artinSchreierRange K p ⊔ poleLE π n := by
    rw [← hb, ← forall_mem_proPFiltration_iff p hπ hv.le x]
    intro τ hτ
    refine Multiplicative.toAdd.injective ?_
    rw [← artinSchreierProPChar_apply_mk, hx, toAdd_one]
    refine hT v hv _ (fun τ' hτ' ↦ ?_) τ hτ
    rw [artinSchreierProPChar_apply_mk,
      (forall_mem_proPFiltration_iff p hπ hv.le (e z)).mpr hy τ' hτ', toAdd_one]
  obtain ⟨a, ha, c, hc, hac⟩ := AddSubgroup.mem_sup.mp hmem
  refine ⟨e.symm c, (mem_poleLE_iff_symm_mem p hπ).1 hc, ?_⟩
  rw [RingEquiv.apply_symm_apply, ← hx, ← hac, map_add,
    (ArtinSchreierQuotient.mk_eq_zero_iff p).mpr ha, zero_add]

/-- Let `K` be a local field of characteristic `p` with a uniformizer `π` (`hπ`), and `h` a
topological automorphism of `ProPQuotient K p` that maps the ramification filtration
`proPFiltration K p` onto itself in positive indices (`hh`). If the Laurent series `z` over `𝓀[K]`
has a pole of order at most `n` (`hz`), the transpose of `h` maps the class of the image of `z`
under the chart `laurentSeriesEquiv p hπ` to the class of the image of a Laurent series with a pole
of order at most `n`. -/
theorem artinSchreierTranspose_mk_laurentSeriesEquiv (h : ProPQuotient K p ≃ₜ* ProPQuotient K p)
    (hh : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (proPFiltration K p v).map (h : ProPQuotient K p →* ProPQuotient K p) =
        proPFiltration K p v)
    (n : ℕ) (z : 𝓀[K]⸨X⸩) (hz : ∀ j < -(n : ℤ), z.coeff j = 0) :
    ∃ z' : 𝓀[K]⸨X⸩, (∀ j < -(n : ℤ), z'.coeff j = 0) ∧
      artinSchreierTranspose p h.toContinuousMonoidHom
          (ArtinSchreierQuotient.mk p (laurentSeriesEquiv p hπ z)) =
        ArtinSchreierQuotient.mk p (laurentSeriesEquiv p hπ z') :=
  (preservesFiltrationAnnihilators_artinSchreierTranspose p h hh).exists_mk_laurentSeriesEquiv
    hπ n z hz

/-- Let `K` be a local field of characteristic `p` with a uniformizer `π` (`hπ`), and `h` a
topological automorphism of `ProPQuotient K p` that maps the ramification filtration
`proPFiltration K p` onto itself in positive indices (`hh`). Then the transpose of `h` maps the
classes of the images of the power series under the chart `laurentSeriesEquiv p hπ` to such classes:
this is the hypothesis of `polarConj` for the transpose of `h` in that chart. -/
theorem polarConj_artinSchreierTranspose_cond (h : ProPQuotient K p ≃ₜ* ProPQuotient K p)
    (hh : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (proPFiltration K p v).map (h : ProPQuotient K p →* ProPQuotient K p) =
        proPFiltration K p v) :
    ∀ z ∈ integralPart 𝓀[K], ∃ z' ∈ integralPart 𝓀[K],
      artinSchreierTranspose p h.toContinuousMonoidHom
          (ArtinSchreierQuotient.mk p (laurentSeriesEquiv p hπ z)) =
        ArtinSchreierQuotient.mk p (laurentSeriesEquiv p hπ z') :=
  polarConj_cond_of_pole p (artinSchreierTranspose_mk_laurentSeriesEquiv p hπ h hh)

end Pole

section OneField

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (p : ℕ) [hp : Fact p.Prime] [CharP K p] (π : 𝒪[K])
  [Fact (Irreducible π)] {N0 : ℕ} (hN : Nat.card 𝓀[K] = p ^ N0)

/-- Let `K` be a local field of characteristic `p` with a uniformizer `π` and `p ^ N0` residues
(`hN`), and `h` a topological automorphism of `ProPQuotient K p` that maps the ramification
filtration `proPFiltration K p` onto itself in positive indices (`hh`). Then the automorphism of
Abrashkin's algebra induced by `h` through `traceMagnusData π hN` preserves the explicit ideals: it
preserves the filtration `TauCeti.WordSeries.filtration`, and it maps the sum of each explicit ideal
of positive index with the filtration in degree `3` into itself, because by Theorem B of the paper
that sum is the sum of the ramification ideal with the same filtration
([Abrashkin 2010, §4.2][Abrashkin2010]). -/
theorem preservesExplicitIdeals_ramificationAlgEquiv (h : ProPQuotient K p ≃ₜ* ProPQuotient K p)
    (hh : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (proPFiltration K p v).map (h : ProPQuotient K p →* ProPQuotient K p) =
        proPFiltration K p v) :
    PreservesExplicitIdeals hN
      (ramificationAlgEquiv (traceMagnusData π hN) (traceMagnusData π hN) h) := by
  set d := traceMagnusData π hN
  refine ⟨fun n x hx ↦ ?_, fun v hv x hx ↦ ?_⟩
  · rw [← map_filtration_ramificationAlgEquiv d d h n]
    exact Ideal.mem_map_of_mem _ hx
  · let w : TauCeti.LocalFieldsRamification.RamificationIndexDomain :=
      ⟨v, show (-1 : ℝ) ≤ v by linarith⟩
    have hw : 0 < (w : ℝ) := hv
    have hB := ramificationIdeal_sup_filtration_three_eq_limit (coe_traceMagnusData_α π hN) hw
    change x ∈ explicitIdeal d.hN w ⊔ _ at hx
    change _ ∈ explicitIdeal d.hN w ⊔ _
    rw [← hB] at hx ⊢
    have hx' := Ideal.mem_map_of_mem
      (ramificationAlgEquiv d d h : magnusAlgebra p N0 →+* magnusAlgebra p N0) hx
    rwa [Ideal.map_sup, map_ramificationIdeal_ramificationAlgEquiv d d h hh hw,
      map_filtration_ramificationAlgEquiv] at hx'

/-- An automorphism `f` of Abrashkin's algebra **realizes** a linear endomorphism `T` of the
Artin–Schreier quotient of `K` if it preserves the explicit ideals and acts on the one-letter
coefficients modulo `p` of the series without constant term as the dual of `T`, read through the
evaluation `LocalFieldReconstruction.magnusDual` on the classes of the letter elements of
`traceMagnusData π hN`. The automorphism induced by an automorphism of `ProPQuotient K p` that maps
the ramification filtration onto itself realizes its transpose
(`LocalFieldReconstruction.isMagnusRealization_ramificationAlgEquiv`); the results of §5 of the
paper on the array of residues use only these two properties
([Abrashkin 2010, §5][Abrashkin2010]). -/
structure IsMagnusRealization [Algebra (ZMod p) 𝓀[K]]
    (f : magnusAlgebra p N0 ≃ₐ[ℤ_[p]] magnusAlgebra p N0)
    (T : ArtinSchreierQuotient K p →ₗ[ZMod p] ArtinSchreierQuotient K p) : Prop where
  /-- `f` preserves the explicit ideals. -/
  preservesExplicitIdeals : PreservesExplicitIdeals hN f
  /-- `f` acts on the one-letter coefficients modulo `p` as the dual of `T`. -/
  linearModP_apply : ∀ u ∈ WordSeries.filtration (ι := MagnusLetter p N0) (R := ℤ_[p]) 1,
    linearModP (f u) =
      magnusDual (traceMagnusData π hN).hπ (WittVector.basisResidue (traceMagnusData π hN).α)
        (WittVector.trace_coeff_zero_eq_one (traceMagnusData π hN).hN
          (traceMagnusData π hN).hα₀) (ZMod p)
        (T.dualMap ((magnusDual (traceMagnusData π hN).hπ
          (WittVector.basisResidue (traceMagnusData π hN).α)
          (WittVector.trace_coeff_zero_eq_one (traceMagnusData π hN).hN
            (traceMagnusData π hN).hα₀) (ZMod p)).symm (linearModP u)))

/-- Let `K` be a local field of characteristic `p` with a uniformizer `π` and `p ^ N0` residues
(`hN`), and `h` a topological automorphism of `ProPQuotient K p` that maps the ramification
filtration `proPFiltration K p` onto itself in positive indices (`hh`). Then the automorphism of
Abrashkin's algebra induced by `h` through `traceMagnusData π hN` realizes the transpose of `h`. -/
theorem isMagnusRealization_ramificationAlgEquiv [Algebra (ZMod p) 𝓀[K]]
    (h : ProPQuotient K p ≃ₜ* ProPQuotient K p)
    (hh : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (proPFiltration K p v).map (h : ProPQuotient K p →* ProPQuotient K p) =
        proPFiltration K p v) :
    IsMagnusRealization p π hN
      (ramificationAlgEquiv (traceMagnusData π hN) (traceMagnusData π hN) h)
      (artinSchreierTranspose p h.toContinuousMonoidHom) :=
  ⟨preservesExplicitIdeals_ramificationAlgEquiv p π hN h hh, fun _ hu ↦
    linearModP_ramificationAlgEquiv _ _ h hu⟩

variable {p π hN} in
/-- If `f₁` realizes `T₁` and `f₂` realizes `T₂`, then `f₁.trans f₂`, which applies `f₁` first,
realizes `T₁ ∘ₗ T₂`. -/
theorem IsMagnusRealization.trans [Algebra (ZMod p) 𝓀[K]]
    {f₁ f₂ : magnusAlgebra p N0 ≃ₐ[ℤ_[p]] magnusAlgebra p N0}
    {T₁ T₂ : ArtinSchreierQuotient K p →ₗ[ZMod p] ArtinSchreierQuotient K p}
    (h₁ : IsMagnusRealization p π hN f₁ T₁) (h₂ : IsMagnusRealization p π hN f₂ T₂) :
    IsMagnusRealization p π hN (f₁.trans f₂) (T₁ ∘ₗ T₂) := by
  refine ⟨h₁.preservesExplicitIdeals.trans h₂.preservesExplicitIdeals, fun u hu ↦ ?_⟩
  rw [AlgEquiv.trans_apply,
    h₂.linearModP_apply _ (h₁.preservesExplicitIdeals.mem_filtration 1 u hu),
    h₁.linearModP_apply u hu, LinearEquiv.symm_apply_apply]
  rfl

variable {p π hN} in
/-- If `f` realizes `T`, the coefficient modulo `p` at the letter `y` of the image under `f` of
`X x` is the coordinate at `x` of the image under `T` of the class of the letter element of `y`. -/
theorem IsMagnusRealization.linearModP_X [Algebra (ZMod p) 𝓀[K]]
    {f : magnusAlgebra p N0 ≃ₐ[ℤ_[p]] magnusAlgebra p N0}
    {T : ArtinSchreierQuotient K p →ₗ[ZMod p] ArtinSchreierQuotient K p}
    (hf : IsMagnusRealization p π hN f T) (x y : MagnusLetter p N0) :
    linearModP (f (WordSeries.X x)) y =
      (asBasis (traceMagnusData π hN).hπ (WittVector.basisResidue (traceMagnusData π hN).α)
        (WittVector.trace_coeff_zero_eq_one (traceMagnusData π hN).hN
          (traceMagnusData π hN).hα₀)).repr
        (T (asBasis (traceMagnusData π hN).hπ (WittVector.basisResidue (traceMagnusData π hN).α)
          (WittVector.trace_coeff_zero_eq_one (traceMagnusData π hN).hN
            (traceMagnusData π hN).hα₀) y)) x := by
  rw [hf.linearModP_apply _ (by rw [WordSeries.filtration_one, RingHom.mem_ker,
      WordSeries.constantCoeff_X]),
    LocalFieldReconstruction.linearModP_X, magnusDual_symm_single, magnusDual_apply,
    LinearMap.dualMap_apply, Module.Basis.coord_apply, asBasis_apply]

/-- Let `K` be a local field of characteristic `p` with a uniformizer `π` and `p ^ N0` residues
(`hN`), with `N0` nonzero, `f` an automorphism of Abrashkin's algebra and `T` a linear endomorphism
of the Artin–Schreier quotient of `K` that satisfies the hypothesis `hint` of `polarConj` in the
chart `laurentSeriesEquiv`, such that the coefficient modulo `p` at the letter `y` of the image
under `f` of `X x` is the coordinate at `x` of the image under `T` of the class of the letter
element of `y` for `traceMagnusData π hN` (`hf`). Then the array of residues of `f` is the array of
`T` read in that chart ([Abrashkin 2010, §2.3][Abrashkin2010], [Abrashkin 2010, §5][Abrashkin2010]).
-/
theorem residueArray_of_linearModP_X [Algebra (ZMod p) 𝓀[K]] [NeZero N0]
    (f : magnusAlgebra p N0 ≃ₐ[ℤ_[p]] magnusAlgebra p N0)
    (T : ArtinSchreierQuotient K p →ₗ[ZMod p] ArtinSchreierQuotient K p)
    (hf : ∀ x y, linearModP (f (WordSeries.X x)) y =
      (asBasis (traceMagnusData π hN).hπ (WittVector.basisResidue (traceMagnusData π hN).α)
        (WittVector.trace_coeff_zero_eq_one (traceMagnusData π hN).hN
          (traceMagnusData π hN).hα₀)).repr
        (T (asBasis (traceMagnusData π hN).hπ (WittVector.basisResidue (traceMagnusData π hN).α)
          (WittVector.trace_coeff_zero_eq_one (traceMagnusData π hN).hN
            (traceMagnusData π hN).hα₀) y)) x)
    (hint : ∀ z ∈ integralPart 𝓀[K], ∃ z' ∈ integralPart 𝓀[K],
      T (ArtinSchreierQuotient.mk p (laurentSeriesEquiv p (Fact.out : Irreducible π) z)) =
        ArtinSchreierQuotient.mk p (laurentSeriesEquiv p (Fact.out : Irreducible π) z'))
    (a b : PrimeToPNat p) (m : ZMod N0) :
    residueArray hN f a b m =
      artinSchreierCoeff p hN (polarConj p (laurentSeriesEquiv p (Fact.out : Irreducible π))
        (laurentSeriesEquiv p (Fact.out : Irreducible π)) T hint) a b m := by
  have hπ : Irreducible π := Fact.out
  rw [artinSchreierCoeff_polarConj p hN a b (artinSchreierQuotientCoord hπ a)
    (fun y ↦ artinSchreierQuotientCoord_mk hπ a y) (artinSchreierQuotientMonomial π b)
    (fun x ↦ ?_) m]
  · refine Eq.trans ?_ (frobeniusCoeff_eq_coeff_zero_dCoeff_baseChange_of_linearModP_X
      (traceMagnusData π hN) (coe_traceMagnusData_α π hN) f.toAlgHom T hf a b
      ⟨m.val, m.val_lt⟩).symm
    rw [Fin.val_mk, ZMod.natCast_zmod_val]
    rfl
  · rw [artinSchreierQuotientMonomial_apply, laurentSeriesEquiv_single, teichmullerRingHom_apply,
      zpow_neg, zpow_natCast, inv_pow]

/-- Under the hypotheses of `LocalFieldReconstruction.residueArray_of_linearModP_X`, the residue
matrix of `f` is the array of index `0` of `T` read in the chart `laurentSeriesEquiv`, as a matrix
indexed by the natural numbers ([Abrashkin 2010, §5][Abrashkin2010]). -/
theorem residueMatrix_of_linearModP_X [Algebra (ZMod p) 𝓀[K]] [NeZero N0]
    (f : magnusAlgebra p N0 ≃ₐ[ℤ_[p]] magnusAlgebra p N0)
    (T : ArtinSchreierQuotient K p →ₗ[ZMod p] ArtinSchreierQuotient K p)
    (hf : ∀ x y, linearModP (f (WordSeries.X x)) y =
      (asBasis (traceMagnusData π hN).hπ (WittVector.basisResidue (traceMagnusData π hN).α)
        (WittVector.trace_coeff_zero_eq_one (traceMagnusData π hN).hN
          (traceMagnusData π hN).hα₀)).repr
        (T (asBasis (traceMagnusData π hN).hπ (WittVector.basisResidue (traceMagnusData π hN).α)
          (WittVector.trace_coeff_zero_eq_one (traceMagnusData π hN).hN
            (traceMagnusData π hN).hα₀) y)) x)
    (hint : ∀ z ∈ integralPart 𝓀[K], ∃ z' ∈ integralPart 𝓀[K],
      T (ArtinSchreierQuotient.mk p (laurentSeriesEquiv p (Fact.out : Irreducible π) z)) =
        ArtinSchreierQuotient.mk p (laurentSeriesEquiv p (Fact.out : Irreducible π) z'))
    (a b : ℕ) :
    residueMatrix hN f a b =
      analyticArray p hN (polarConj p (laurentSeriesEquiv p (Fact.out : Irreducible π))
        (laurentSeriesEquiv p (Fact.out : Irreducible π)) T hint) a b := by
  unfold residueMatrix analyticArray
  split_ifs
  · exact residueArray_of_linearModP_X p π hN f T hf hint _ _ 0
  · rfl

/-- Let `K` be a local field of characteristic `p` with a uniformizer `π` and `p ^ N0` residues
(`hN`), with `N0` nonzero, and `h` a topological automorphism of `ProPQuotient K p` whose transpose
satisfies the hypothesis `hint` of `polarConj` in the chart `laurentSeriesEquiv`. Then the array of
residues of the automorphism of Abrashkin's algebra induced by `h` through `traceMagnusData π hN` is
the array of the transpose of `h` read in that chart
([Abrashkin 2010, §2.3][Abrashkin2010], [Abrashkin 2010, §5][Abrashkin2010]). -/
theorem residueArray_ramificationAlgEquiv [Algebra (ZMod p) 𝓀[K]] [NeZero N0]
    (h : ProPQuotient K p ≃ₜ* ProPQuotient K p)
    (hint : ∀ z ∈ integralPart 𝓀[K], ∃ z' ∈ integralPart 𝓀[K],
      artinSchreierTranspose p h.toContinuousMonoidHom
          (ArtinSchreierQuotient.mk p (laurentSeriesEquiv p (Fact.out : Irreducible π) z)) =
        ArtinSchreierQuotient.mk p (laurentSeriesEquiv p (Fact.out : Irreducible π) z'))
    (a b : PrimeToPNat p) (m : ZMod N0) :
    residueArray hN (ramificationAlgEquiv (traceMagnusData π hN) (traceMagnusData π hN) h) a b m =
      artinSchreierCoeff p hN (polarConj p (laurentSeriesEquiv p (Fact.out : Irreducible π))
        (laurentSeriesEquiv p (Fact.out : Irreducible π))
        (artinSchreierTranspose p h.toContinuousMonoidHom) hint) a b m :=
  residueArray_of_linearModP_X p π hN _ _
    (linearModP_ramificationAlgEquiv_X (traceMagnusData π hN) (traceMagnusData π hN) h) hint a b m

/-- Under the hypotheses of `LocalFieldReconstruction.residueArray_ramificationAlgEquiv`, the
residue matrix of the automorphism of Abrashkin's algebra induced by `h` is the array of index `0`
of the transpose of `h` read in the chart `laurentSeriesEquiv`, as a matrix indexed by the natural
numbers ([Abrashkin 2010, §5][Abrashkin2010]). -/
theorem residueMatrix_ramificationAlgEquiv [Algebra (ZMod p) 𝓀[K]] [NeZero N0]
    (h : ProPQuotient K p ≃ₜ* ProPQuotient K p)
    (hint : ∀ z ∈ integralPart 𝓀[K], ∃ z' ∈ integralPart 𝓀[K],
      artinSchreierTranspose p h.toContinuousMonoidHom
          (ArtinSchreierQuotient.mk p (laurentSeriesEquiv p (Fact.out : Irreducible π) z)) =
        ArtinSchreierQuotient.mk p (laurentSeriesEquiv p (Fact.out : Irreducible π) z'))
    (a b : ℕ) :
    residueMatrix hN (ramificationAlgEquiv (traceMagnusData π hN) (traceMagnusData π hN) h) a b =
      analyticArray p hN (polarConj p (laurentSeriesEquiv p (Fact.out : Irreducible π))
        (laurentSeriesEquiv p (Fact.out : Irreducible π))
        (artinSchreierTranspose p h.toContinuousMonoidHom) hint) a b := by
  unfold residueMatrix analyticArray
  split_ifs
  · exact residueArray_ramificationAlgEquiv p π hN h hint _ _ 0
  · rfl

/-- Under the hypotheses of `LocalFieldReconstruction.residueArray_ramificationAlgEquiv`, the entry
of indices `1` and `1` of the residue matrix of the automorphism of Abrashkin's algebra induced by
`h` is the coefficient of indices `1`, `1`, `0` of the transpose of `h` read in the chart
`laurentSeriesEquiv`. -/
theorem residueMatrix_one_one_ramificationAlgEquiv [Algebra (ZMod p) 𝓀[K]] [NeZero N0]
    (h : ProPQuotient K p ≃ₜ* ProPQuotient K p)
    (hint : ∀ z ∈ integralPart 𝓀[K], ∃ z' ∈ integralPart 𝓀[K],
      artinSchreierTranspose p h.toContinuousMonoidHom
          (ArtinSchreierQuotient.mk p (laurentSeriesEquiv p (Fact.out : Irreducible π) z)) =
        ArtinSchreierQuotient.mk p (laurentSeriesEquiv p (Fact.out : Irreducible π) z')) :
    residueMatrix hN (ramificationAlgEquiv (traceMagnusData π hN) (traceMagnusData π hN) h) 1 1 =
      artinSchreierCoeff p hN (polarConj p (laurentSeriesEquiv p (Fact.out : Irreducible π))
        (laurentSeriesEquiv p (Fact.out : Irreducible π))
        (artinSchreierTranspose p h.toContinuousMonoidHom) hint)
        PrimeToPNat.one PrimeToPNat.one 0 := by
  refine (residueMatrix_one_one hN _).trans ?_
  exact residueArray_ramificationAlgEquiv p π hN h hint _ _ 0

/-- `polarConj` depends on the linear map only, and not on the proof of its hypothesis. -/
private theorem polarConj_eq_of_eq {F : Type*} [Field F] [CharP F p] (e : 𝓀[K]⸨X⸩ ≃+* F)
    {g₁ g₂ : ArtinSchreierQuotient F p →ₗ[ZMod p] ArtinSchreierQuotient F p}
    (hg₁ : ∀ z ∈ integralPart 𝓀[K], ∃ z' ∈ integralPart 𝓀[K],
      g₁ (ArtinSchreierQuotient.mk p (e z)) = ArtinSchreierQuotient.mk p (e z'))
    (hg₂ : ∀ z ∈ integralPart 𝓀[K], ∃ z' ∈ integralPart 𝓀[K],
      g₂ (ArtinSchreierQuotient.mk p (e z)) = ArtinSchreierQuotient.mk p (e z'))
    (hg : g₁ = g₂) : polarConj p e e g₁ hg₁ = polarConj p e e g₂ hg₂ := by
  subst hg
  rfl

end OneField

section FieldAut

variable {K : Type*} [Field K] (p : ℕ)

/-- The automorphism of `ProPQuotient K p` induced by a field automorphism `f` of `K`: the
conjugation by an automorphism of `AlgebraicClosure K` extending `f`, chosen with
`LocalFieldReconstruction.exists_algebraicClosure_ringEquiv`. -/
def proPQuotientAut (f : K ≃+* K) : ProPQuotient K p ≃ₜ* ProPQuotient K p :=
  proPQuotientCongr (Classical.choose_spec (exists_algebraicClosure_ringEquiv f)) p

/-- For a field `K` of characteristic `p`, the transpose of the automorphism of `ProPQuotient K p`
induced by a field automorphism `f` of `K` is the map induced by `f.symm` on the Artin–Schreier
quotient ([Abrashkin 2010, §2.1][Abrashkin2010]). -/
theorem artinSchreierTranspose_proPQuotientAut [Fact p.Prime] [CharP K p] (f : K ≃+* K) :
    artinSchreierTranspose p (proPQuotientAut p f).toContinuousMonoidHom =
      ArtinSchreierQuotient.map p f.symm.toRingHom :=
  artinSchreierTranspose_of_mk_conjugate p _ _
    (proPQuotientCongr_mk (Classical.choose_spec (exists_algebraicClosure_ringEquiv f)) p)

/-- For a local field `K`, the automorphism of `ProPQuotient K p` induced by a field automorphism
`f` of `K` maps `proPFiltration K p v` onto itself. -/
theorem map_proPQuotientAut_proPFiltration [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (f : K ≃+* K)
    (v : TauCeti.LocalFieldsRamification.RamificationIndexDomain) :
    (proPFiltration K p v).map (proPQuotientAut p f : ProPQuotient K p →* ProPQuotient K p) =
      proPFiltration K p v :=
  map_proPQuotientCongr_proPFiltration _ p v

end FieldAut

section Realization

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]

variable (π : 𝒪[K]) [Fact (Irreducible π)]

/-- The automorphism of a local field `K` of characteristic `p` that the formal coordinate `ψ` over
`𝓀[K]` induces through the chart `laurentSeriesEquiv` in the uniformizer `π`: it fixes the
Teichmüller lifts of the residues and maps `π` to the image of `ψ` under the chart. -/
def chartAut (ψ : TauCeti.FormalCoordinate 𝓀[K]) : K ≃+* K :=
  ((laurentSeriesEquiv p (Fact.out : Irreducible π)).symm.trans
    (TauCeti.LaurentSeries.substAlgEquiv ψ).toRingEquiv).trans
    (laurentSeriesEquiv p (Fact.out : Irreducible π))

/-- Read in the chart `laurentSeriesEquiv` in the uniformizer `π`, the map induced on the
Artin–Schreier quotient of `K` by the inverse of `chartAut p π ψ` is `substDual p ψ`. -/
theorem polarConj_map_chartAut_symm (ψ : TauCeti.FormalCoordinate 𝓀[K]) :
    polarConj p (laurentSeriesEquiv p (Fact.out : Irreducible π))
        (laurentSeriesEquiv p (Fact.out : Irreducible π))
        (ArtinSchreierQuotient.map p (chartAut p π ψ).symm.toRingHom)
        (polarConj_map_symm_cond p _ _ _) =
      (substDual p ψ : _ →ₗ[ZMod p] _) := by
  rw [polarConj_map_symm]
  have hc : ((laurentSeriesEquiv p (Fact.out : Irreducible π)).trans (chartAut p π ψ)).trans
      (laurentSeriesEquiv p (Fact.out : Irreducible π)).symm =
        (TauCeti.LaurentSeries.substAlgEquiv ψ).toRingEquiv :=
    RingEquiv.ext fun z ↦ by simp [chartAut]
  rw [hc, polarAut_substAlgEquiv_symm]

variable {N0 : ℕ} (hN : Nat.card 𝓀[K] = p ^ N0)

/-- The automorphism of Abrashkin's algebra induced, through `traceMagnusData π hN`, by the field
automorphism `chartAut p π ψ` of a local field `K` of characteristic `p` with `p ^ N0` residues
(`hN`): the automorphism η* of the paper for the automorphism η with η(t) = ψ(t)
([Abrashkin 2010, Prop. 2.1][Abrashkin2010]). -/
def realizeCoord (ψ : TauCeti.FormalCoordinate 𝓀[K]) :
    magnusAlgebra p N0 ≃ₐ[ℤ_[p]] magnusAlgebra p N0 :=
  ramificationAlgEquiv (traceMagnusData π hN) (traceMagnusData π hN)
    (proPQuotientAut p (chartAut p π ψ))

/-- For a local field `K` of characteristic `p` with a uniformizer `π` and `p ^ N0` residues (`hN`),
the automorphisms `realizeCoord p π hN` preserve the explicit ideals, and their residue matrices
agree with the matrices of analytic coefficients of the formal coordinates at the entries on and
above the diagonal whose column index is below `p ^ (N0 - 2)`
([Abrashkin 2010, Prop. 2.1][Abrashkin2010]). -/
theorem isCoordinateRealization_realizeCoord :
    IsCoordinateRealization hN (realizeCoord p π hN) := by
  let := ZMod.algebra 𝓀[K] p
  have := neZero_N0 hN
  refine ⟨fun ψ ↦ preservesExplicitIdeals_ramificationAlgEquiv p π hN _
    fun v _ ↦ map_proPQuotientAut_proPFiltration p _ v, fun ψ c b hcb hb ↦ ?_⟩
  have hfilt : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (proPFiltration K p v).map ((proPQuotientAut p (chartAut p π ψ) :
        ProPQuotient K p ≃ₜ* ProPQuotient K p) : ProPQuotient K p →* ProPQuotient K p) =
        proPFiltration K p v := fun v _ ↦ map_proPQuotientAut_proPFiltration p _ v
  rw [realizeCoord, residueMatrix_ramificationAlgEquiv p π hN _
    (polarConj_artinSchreierTranspose_cond p Fact.out _ hfilt),
    polarConj_eq_of_eq p _ _ (polarConj_map_symm_cond p _ _ (chartAut p π ψ))
      (artinSchreierTranspose_proPQuotientAut p _), polarConj_map_chartAut_symm]
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [analyticCoeff_of_natCast_eq_zero_left Nat.cast_zero]
    unfold analyticArray
    rw [dite_eq_right (fun h ↦ (lt_irrefl 0 h.1.1))]
  · refine analyticArray_substDual p hN ψ (lt_of_lt_of_le hb ?_)
    calc p ^ (N0 - 2) ≤ p ^ N0 := Nat.pow_le_pow_right hp.out.pos (Nat.sub_le N0 2)
      _ ≤ c * p ^ N0 := Nat.le_mul_of_pos_left _ hc

/-- The automorphism of a local field `K` of characteristic `p` that fixes the uniformizer `π` and
acts on the coefficients of the chart `laurentSeriesEquiv` by the `x`-th power of the Frobenius. -/
def chartFrobenius (x : ℕ) : K ≃+* K :=
  ((laurentSeriesEquiv p (Fact.out : Irreducible π)).symm.trans
    (laurentSeriesCongr (iterateFrobeniusEquiv 𝓀[K] p x))).trans
    (laurentSeriesEquiv p (Fact.out : Irreducible π))

/-- Read in the chart `laurentSeriesEquiv` in the uniformizer `π`, the map induced on the
Artin–Schreier quotient of `K` by the inverse of `chartFrobenius p π x` is the twist of index `x`,
`LocalFieldReconstruction.frobeniusDual` ([Abrashkin 2010, Prop. 2.1][Abrashkin2010]). -/
theorem polarConj_map_chartFrobenius_symm (x : ℕ) :
    polarConj p (laurentSeriesEquiv p (Fact.out : Irreducible π))
        (laurentSeriesEquiv p (Fact.out : Irreducible π))
        (ArtinSchreierQuotient.map p (chartFrobenius p π x).symm.toRingHom)
        (polarConj_map_symm_cond p _ _ _) =
      ((frobeniusDual p x : ArtinSchreierPolarQuotient 𝓀[K]⸨X⸩ p (integralPart 𝓀[K]) ≃ₗ[ZMod p]
        ArtinSchreierPolarQuotient 𝓀[K]⸨X⸩ p (integralPart 𝓀[K])) : _ →ₗ[ZMod p] _) := by
  rw [polarConj_map_symm]
  have hc : ((laurentSeriesEquiv p (Fact.out : Irreducible π)).trans (chartFrobenius p π x)).trans
      (laurentSeriesEquiv p (Fact.out : Irreducible π)).symm =
        laurentSeriesCongr (iterateFrobeniusEquiv 𝓀[K] p x) :=
    RingEquiv.ext fun z ↦ by simp [chartFrobenius]
  rw [hc]
  rfl

/-- The automorphism `h` of `ProPQuotient K p` followed by the automorphism induced by
`chartFrobenius p π x`. -/
def chartTwistAut (h : ProPQuotient K p ≃ₜ* ProPQuotient K p) (x : ℕ) :
    ProPQuotient K p ≃ₜ* ProPQuotient K p :=
  h.trans (proPQuotientAut p (chartFrobenius p π x))

/-- If the automorphism `h` of `ProPQuotient K p` maps the ramification filtration
`proPFiltration K p` onto itself in positive indices (`hh`), then `chartTwistAut p π h x` maps
`proPFiltration K p v` onto itself for positive `v` (`hv`). -/
theorem map_chartTwistAut_proPFiltration (h : ProPQuotient K p ≃ₜ* ProPQuotient K p)
    (hh : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (proPFiltration K p v).map (h : ProPQuotient K p →* ProPQuotient K p) =
        proPFiltration K p v)
    (x : ℕ) (v : TauCeti.LocalFieldsRamification.RamificationIndexDomain) (hv : 0 < (v : ℝ)) :
    (proPFiltration K p v).map (chartTwistAut p π h x : ProPQuotient K p →* ProPQuotient K p) =
      proPFiltration K p v := by
  have hc : (chartTwistAut p π h x : ProPQuotient K p →* ProPQuotient K p) =
      (proPQuotientAut p (chartFrobenius p π x) : ProPQuotient K p →* ProPQuotient K p).comp
        (h : ProPQuotient K p →* ProPQuotient K p) :=
    MonoidHom.ext fun _ ↦ rfl
  rw [hc, ← Subgroup.map_map, hh v hv, map_proPQuotientAut_proPFiltration]

/-- Let `K` be a local field of characteristic `p` with a uniformizer `π` and `p ^ N0` residues
(`hN`), with `N0` nonzero, and `T` a linear endomorphism of the Artin–Schreier quotient of `K` that
satisfies the hypothesis `hint` of `polarConj` in the chart `laurentSeriesEquiv`. Composing `T`
with the map induced by the inverse of `chartFrobenius p π x` shifts the third index of the arrays
read in that chart by `x`: the coefficient of index `m - x` for the composite is the coefficient of
index `m` for `T`. -/
theorem artinSchreierCoeff_comp_chartFrobenius [Algebra (ZMod p) 𝓀[K]] [NeZero N0]
    (T : ArtinSchreierQuotient K p →ₗ[ZMod p] ArtinSchreierQuotient K p) (x : ℕ)
    (hint : ∀ z ∈ integralPart 𝓀[K], ∃ z' ∈ integralPart 𝓀[K],
      T (ArtinSchreierQuotient.mk p (laurentSeriesEquiv p (Fact.out : Irreducible π) z)) =
        ArtinSchreierQuotient.mk p (laurentSeriesEquiv p (Fact.out : Irreducible π) z'))
    (a b : PrimeToPNat p) (m : ZMod N0) :
    artinSchreierCoeff p hN (polarConj p (laurentSeriesEquiv p (Fact.out : Irreducible π))
        (laurentSeriesEquiv p (Fact.out : Irreducible π))
        (T ∘ₗ ArtinSchreierQuotient.map p (chartFrobenius p π x).symm.toRingHom)
        (polarConj_comp_cond p hint (polarConj_map_symm_cond p _ _ _))) a b (m - x) =
      artinSchreierCoeff p hN (polarConj p (laurentSeriesEquiv p (Fact.out : Irreducible π))
        (laurentSeriesEquiv p (Fact.out : Irreducible π)) T hint) a b m := by
  rw [← polarConj_comp p _ _ _ _ hint _ (polarConj_map_symm_cond p _ _ (chartFrobenius p π x)),
    polarConj_map_chartFrobenius_symm, artinSchreierCoeff_comp_frobeniusDual, sub_add_cancel]

/-- The automorphism of Abrashkin's algebra induced through `traceMagnusData π hN` by the field
automorphism `chartFrobenius p π x` realizes the map induced by its inverse on the Artin–Schreier
quotient. -/
theorem isMagnusRealization_chartFrobenius [Algebra (ZMod p) 𝓀[K]] (x : ℕ) :
    IsMagnusRealization p π hN
      (ramificationAlgEquiv (traceMagnusData π hN) (traceMagnusData π hN)
        (proPQuotientAut p (chartFrobenius p π x)))
      (ArtinSchreierQuotient.map p (chartFrobenius p π x).symm.toRingHom) := by
  rw [← artinSchreierTranspose_proPQuotientAut]
  exact isMagnusRealization_ramificationAlgEquiv p π hN _
    fun v _ ↦ map_proPQuotientAut_proPFiltration p _ v

/-- Let `K` be a local field of characteristic `p` with a uniformizer `π` and `p ^ N0` residues
(`hN`), with `N0` nonzero, and `h` a topological automorphism of `ProPQuotient K p` whose transpose
satisfies the hypothesis `hint` of `polarConj` in the chart `laurentSeriesEquiv`, as does that of
`chartTwistAut p π h x` (`hint'`). Twisting `h` by `chartFrobenius p π x` shifts the third index of
the arrays read in that chart by `x`: the coefficient of index `m - x` for the twisted automorphism
is the coefficient of index `m` for `h`. -/
theorem artinSchreierCoeff_chartTwistAut [Algebra (ZMod p) 𝓀[K]] [NeZero N0]
    (h : ProPQuotient K p ≃ₜ* ProPQuotient K p) (x : ℕ)
    (hint : ∀ z ∈ integralPart 𝓀[K], ∃ z' ∈ integralPart 𝓀[K],
      artinSchreierTranspose p h.toContinuousMonoidHom
          (ArtinSchreierQuotient.mk p (laurentSeriesEquiv p (Fact.out : Irreducible π) z)) =
        ArtinSchreierQuotient.mk p (laurentSeriesEquiv p (Fact.out : Irreducible π) z'))
    (hint' : ∀ z ∈ integralPart 𝓀[K], ∃ z' ∈ integralPart 𝓀[K],
      artinSchreierTranspose p (chartTwistAut p π h x).toContinuousMonoidHom
          (ArtinSchreierQuotient.mk p (laurentSeriesEquiv p (Fact.out : Irreducible π) z)) =
        ArtinSchreierQuotient.mk p (laurentSeriesEquiv p (Fact.out : Irreducible π) z'))
    (a b : PrimeToPNat p) (m : ZMod N0) :
    artinSchreierCoeff p hN (polarConj p (laurentSeriesEquiv p (Fact.out : Irreducible π))
        (laurentSeriesEquiv p (Fact.out : Irreducible π))
        (artinSchreierTranspose p (chartTwistAut p π h x).toContinuousMonoidHom)
        hint') a b (m - x) =
      artinSchreierCoeff p hN (polarConj p (laurentSeriesEquiv p (Fact.out : Irreducible π))
        (laurentSeriesEquiv p (Fact.out : Irreducible π))
        (artinSchreierTranspose p h.toContinuousMonoidHom) hint) a b m := by
  have hc : (chartTwistAut p π h x).toContinuousMonoidHom =
      (proPQuotientAut p (chartFrobenius p π x)).toContinuousMonoidHom.comp
        h.toContinuousMonoidHom :=
    ContinuousMonoidHom.ext fun _ ↦ rfl
  have hT := artinSchreierTranspose_comp p
    (proPQuotientAut p (chartFrobenius p π x)).toContinuousMonoidHom
    h.toContinuousMonoidHom
  rw [← hc, artinSchreierTranspose_proPQuotientAut] at hT
  rw [polarConj_eq_of_eq p _ _ (polarConj_comp_cond p hint (polarConj_map_symm_cond p _ _ _)) hT]
  exact artinSchreierCoeff_comp_chartFrobenius p π hN _ x hint a b m

end Realization

section Coefficients

variable (p : ℕ) [hp : Fact p.Prime] {k k' : Type*} [Field k] [Field k'] [Finite k] [Finite k']
  [CharP k p] [CharP k' p]

/-- For finite fields `k` and `k'` of characteristic `p` and a ring homomorphism `f` from `k` to
`k'`, the coordinate of index `a` of the image of `q` under the base change `polarQuotientMap p f`
is the image under `f` of the coordinate of index `a` of `q`. -/
theorem polarQuotientCoord_polarQuotientMap (f : k →+* k') (a : PrimeToPNat p)
    (q : ArtinSchreierPolarQuotient k⸨X⸩ p (integralPart k)) :
    polarQuotientCoord p a (polarQuotientMap p f q) = f (polarQuotientCoord p a q) := by
  rw [polarQuotientCoord_apply, polarQuotientEquiv_symm_polarQuotientMap, Finsupp.mapRange_apply,
    polarQuotientCoord_apply]

/-- Let `k` and `k'` be finite fields of characteristic `p` with `p ^ N0` elements (`hN` and `hN'`),
with `N0` nonzero, `c` a ring isomorphism from `k` onto `k'`, and `G` a linear endomorphism of the
polar quotient over `k'`. The array of `G` conjugated back to `k` by the base changes along `c` and
`c.symm` is the image under `c.symm` of the array of `G`. -/
theorem artinSchreierCoeff_conj [Algebra (ZMod p) k] [Algebra (ZMod p) k'] {N0 : ℕ} [NeZero N0]
    (hN : Nat.card k = p ^ N0) (hN' : Nat.card k' = p ^ N0) (c : k ≃+* k')
    (G : ArtinSchreierPolarQuotient k'⸨X⸩ p (integralPart k') →ₗ[ZMod p]
      ArtinSchreierPolarQuotient k'⸨X⸩ p (integralPart k'))
    (a b : PrimeToPNat p) (m : ZMod N0) :
    artinSchreierCoeff p hN ((polarQuotientMap p c.symm.toRingHom).toZModLinearMap p ∘ₗ G ∘ₗ
        (polarQuotientMap p c.toRingHom).toZModLinearMap p) a b m =
      c.symm (artinSchreierCoeff p hN' G a b m) := by
  refine artinSchreierCoeff_eq_of_forall p hN (fun n ↦ c.symm (artinSchreierCoeff p hN' G a b n))
    (fun y ↦ ?_) m
  rw [LinearMap.comp_apply, LinearMap.comp_apply, AddMonoidHom.coe_toZModLinearMap,
    AddMonoidHom.coe_toZModLinearMap, polarQuotientMap_polarQuotientMonomial,
    polarQuotientCoord_polarQuotientMap, polarQuotientCoord_apply_monomial p hN', map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_mul, map_pow]
  simp

end Coefficients

section ConstantsChart

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (p : ℕ) [hp : Fact p.Prime] [CharP K p] {Ω : Type*} [Field Ω]
  [CharP Ω p]

/-- Let `K` be a local field of characteristic `p` with `p ^ N0` residues (`hN`) and a uniformizer
`π` (`hπ`), and `ι` a ring homomorphism from `K` to a field `Ω` of characteristic `p`. If a linear
endomorphism `g` of the Artin–Schreier quotient of `K` satisfies the hypothesis of `polarConj` in
the chart `laurentSeriesEquiv p hπ` (`hg`), it satisfies it in the chart `constantsChart ι hN hπ`,
which differs from the first by the isomorphism `powFixedSubfieldEquiv ι hN` of the coefficients. -/
theorem polarConj_constantsChart_cond (ι : K →+* Ω) {N0 : ℕ} (hN : Nat.card 𝓀[K] = p ^ N0)
    {π : 𝒪[K]} (hπ : Irreducible π)
    (g : ArtinSchreierQuotient K p →ₗ[ZMod p] ArtinSchreierQuotient K p)
    (hg : ∀ z ∈ integralPart 𝓀[K], ∃ z' ∈ integralPart 𝓀[K],
      g (ArtinSchreierQuotient.mk p (laurentSeriesEquiv p hπ z)) =
        ArtinSchreierQuotient.mk p (laurentSeriesEquiv p hπ z')) :
    ∀ z ∈ integralPart (powFixedSubfield Ω p N0), ∃ z' ∈ integralPart (powFixedSubfield Ω p N0),
      g (ArtinSchreierQuotient.mk p (constantsChart ι hN hπ z)) =
        ArtinSchreierQuotient.mk p (constantsChart ι hN hπ z') := by
  set c := powFixedSubfieldEquiv ι hN
  have hi : ∀ z, constantsChart ι hN hπ z =
      laurentSeriesEquiv p hπ (HahnSeries.mapRingHom c.toRingHom z) := fun _ ↦ rfl
  intro z hz
  obtain ⟨z', hz', hgz⟩ := hg (HahnSeries.mapRingHom c.toRingHom z)
    (mem_integralPart_iff.2 fun j hj ↦ by
      rw [HahnSeries.coeff_mapRingHom, mem_integralPart_iff.1 hz j hj, map_zero])
  refine ⟨HahnSeries.mapRingHom c.symm.toRingHom z', mem_integralPart_iff.2 fun j hj ↦ ?_, ?_⟩
  · rw [HahnSeries.coeff_mapRingHom, mem_integralPart_iff.1 hz' j hj, map_zero]
  · have hc : HahnSeries.mapRingHom c.toRingHom (HahnSeries.mapRingHom c.symm.toRingHom z') = z' :=
      HahnSeries.ext <| funext fun j ↦ by simp
    rw [hi, hi, hgz, hc]

/-- Let `K` be a local field of characteristic `p` with `p ^ N0` residues (`hN`), with `N0` nonzero,
a uniformizer `π` (`hπ`), and a ring homomorphism `ι` from `K` to a field `Ω` of characteristic `p`,
and let `powFixedSubfield Ω p N0` have `p ^ N0` elements (`hN'`). For a linear endomorphism `g` of
the Artin–Schreier quotient of `K` that satisfies the hypothesis of `polarConj` in the chart
`laurentSeriesEquiv p hπ` (`hg`), the array of `g` read in the chart `constantsChart ι hN hπ` is the
image under the inverse of `powFixedSubfieldEquiv ι hN` of its array read in the chart
`laurentSeriesEquiv p hπ`. The hypothesis of `polarConj` in the chart `constantsChart ι hN hπ` comes
from `hg` by `LocalFieldReconstruction.polarConj_constantsChart_cond`. -/
theorem artinSchreierCoeff_polarConj_constantsChart (ι : K →+* Ω) {N0 : ℕ} [NeZero N0]
    (hN : Nat.card 𝓀[K] = p ^ N0) (hN' : Nat.card (powFixedSubfield Ω p N0) = p ^ N0)
    [Algebra (ZMod p) 𝓀[K]] [Algebra (ZMod p) (powFixedSubfield Ω p N0)] {π : 𝒪[K]}
    (hπ : Irreducible π) (g : ArtinSchreierQuotient K p →ₗ[ZMod p] ArtinSchreierQuotient K p)
    (hg : ∀ z ∈ integralPart 𝓀[K], ∃ z' ∈ integralPart 𝓀[K],
      g (ArtinSchreierQuotient.mk p (laurentSeriesEquiv p hπ z)) =
        ArtinSchreierQuotient.mk p (laurentSeriesEquiv p hπ z'))
    (a b : PrimeToPNat p) (m : ZMod N0) :
    artinSchreierCoeff p hN' (polarConj p (constantsChart ι hN hπ) (constantsChart ι hN hπ) g
        (polarConj_constantsChart_cond p ι hN hπ g hg)) a b m =
      (powFixedSubfieldEquiv ι hN).symm (artinSchreierCoeff p hN
        (polarConj p (laurentSeriesEquiv p hπ) (laurentSeriesEquiv p hπ) g hg) a b m) := by
  set c := powFixedSubfieldEquiv ι hN
  have hi : ∀ z, RingHom.id K (constantsChart ι hN hπ z) =
      laurentSeriesEquiv p hπ (HahnSeries.mapRingHom c.toRingHom z) := fun _ ↦ rfl
  have hgi : g ∘ₗ ArtinSchreierQuotient.map p (RingHom.id K) =
      ArtinSchreierQuotient.map p (RingHom.id K) ∘ₗ g := by
    rw [ArtinSchreierQuotient.map_id, LinearMap.comp_id, LinearMap.id_comp]
  have hP : polarConj p (constantsChart ι hN hπ) (constantsChart ι hN hπ) g
      (polarConj_constantsChart_cond p ι hN hπ g hg) =
      (polarQuotientMap p c.symm.toRingHom).toZModLinearMap p ∘ₗ
        polarConj p (laurentSeriesEquiv p hπ) (laurentSeriesEquiv p hπ) g hg ∘ₗ
          (polarQuotientMap p c.toRingHom).toZModLinearMap p := by
    refine LinearMap.ext fun v ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, AddMonoidHom.coe_toZModLinearMap,
      AddMonoidHom.coe_toZModLinearMap, ← polarQuotientMap_polarConj p c.toRingHom _ _ _ _
        (RingHom.id K) (RingHom.id K) hi hi g
        (polarConj_constantsChart_cond p ι hN hπ g hg) g hg hgi v, ← AddMonoidHom.comp_apply,
      ← polarQuotientMap_comp]
    simp [polarQuotientMap_id]
  rw [hP, artinSchreierCoeff_conj p hN' hN c]

end ConstantsChart

section RealizedOutputs

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (p : ℕ) [hp : Fact p.Prime] [CharP K p] (π : 𝒪[K])
  [Fact (Irreducible π)] {N0 : ℕ} (hN : Nat.card 𝓀[K] = p ^ N0)

/-- Let `K` be a local field of characteristic `p` with a uniformizer `π` and `p ^ N0` residues
(`hN`), with `3 ≤ N0` (`h3`), and `T` a linear endomorphism of the Artin–Schreier quotient of `K`
realized by an automorphism `f` of Abrashkin's algebra (`hf`), that satisfies the hypothesis `hint`
of `polarConj` in the chart `laurentSeriesEquiv`, and whose array read in that chart has a nonzero
coefficient of indices `1`, `1`, `0` (`h1`). Then that array is admissible below `p ^ (N0 - 2)`
([Abrashkin 2010, Prop. 5.6][Abrashkin2010]). -/
theorem IsMagnusRealization.isAdmissibleBelow_polarConj [Algebra (ZMod p) 𝓀[K]] [NeZero N0]
    {f : magnusAlgebra p N0 ≃ₐ[ℤ_[p]] magnusAlgebra p N0}
    {T : ArtinSchreierQuotient K p →ₗ[ZMod p] ArtinSchreierQuotient K p}
    (hf : IsMagnusRealization p π hN f T) (h3 : 3 ≤ N0)
    (hint : ∀ z ∈ integralPart 𝓀[K], ∃ z' ∈ integralPart 𝓀[K],
      T (ArtinSchreierQuotient.mk p (laurentSeriesEquiv p (Fact.out : Irreducible π) z)) =
        ArtinSchreierQuotient.mk p (laurentSeriesEquiv p (Fact.out : Irreducible π) z'))
    (h1 : artinSchreierCoeff p hN (polarConj p (laurentSeriesEquiv p (Fact.out : Irreducible π))
        (laurentSeriesEquiv p (Fact.out : Irreducible π)) T hint)
        PrimeToPNat.one PrimeToPNat.one 0 ≠ 0) :
    IsAdmissibleBelow p hN (p ^ (N0 - 2))
      (polarConj p (laurentSeriesEquiv p (Fact.out : Irreducible π))
        (laurentSeriesEquiv p (Fact.out : Irreducible π)) T hint) := by
  have h1' := ((residueMatrix_one_one hN f).trans
    (residueArray_of_linearModP_X p π hN f T hf.linearModP_X hint _ _ 0)).trans_ne h1
  rw [isAdmissibleBelow_iff]
  intro a b _ hb m hm hlt
  rw [← residueArray_of_linearModP_X p π hN f T hf.linearModP_X hint]
  exact residueArray_eq_zero_of_lt_mul_pow hf.preservesExplicitIdeals h3 h1' hb hm hlt

/-- Under the hypotheses of
`LocalFieldReconstruction.IsMagnusRealization.isAdmissibleBelow_polarConj`, there is a formal
coordinate `ψ` over `𝓀[K]` whose analytic coefficients are the coefficients of index `0` of the
array of `T` read in the chart `laurentSeriesEquiv`, at the indices `a ≤ b` prime to `p` with
`b < p ^ (N0 - 3)` ([Abrashkin 2010, Prop. 5.9][Abrashkin2010]). -/
theorem IsMagnusRealization.exists_formalCoordinate_artinSchreierCoeff_eq [Algebra (ZMod p) 𝓀[K]]
    [NeZero N0] {f : magnusAlgebra p N0 ≃ₐ[ℤ_[p]] magnusAlgebra p N0}
    {T : ArtinSchreierQuotient K p →ₗ[ZMod p] ArtinSchreierQuotient K p}
    (hf : IsMagnusRealization p π hN f T) (h3 : 3 ≤ N0)
    (hint : ∀ z ∈ integralPart 𝓀[K], ∃ z' ∈ integralPart 𝓀[K],
      T (ArtinSchreierQuotient.mk p (laurentSeriesEquiv p (Fact.out : Irreducible π) z)) =
        ArtinSchreierQuotient.mk p (laurentSeriesEquiv p (Fact.out : Irreducible π) z'))
    (h1 : artinSchreierCoeff p hN (polarConj p (laurentSeriesEquiv p (Fact.out : Irreducible π))
        (laurentSeriesEquiv p (Fact.out : Irreducible π)) T hint)
        PrimeToPNat.one PrimeToPNat.one 0 ≠ 0) :
    ∃ ψ : TauCeti.FormalCoordinate 𝓀[K], ∀ a b : PrimeToPNat p, (a : ℕ) ≤ b →
      (b : ℕ) < p ^ (N0 - 3) →
        artinSchreierCoeff p hN (polarConj p (laurentSeriesEquiv p (Fact.out : Irreducible π))
          (laurentSeriesEquiv p (Fact.out : Irreducible π)) T hint) a b 0 =
          analyticCoeff ψ.toPowerSeries a b := by
  obtain ⟨ψ, hψ⟩ := exists_formalCoordinate_residueMatrix_eq hf.preservesExplicitIdeals h3
    (((residueMatrix_one_one hN f).trans
      (residueArray_of_linearModP_X p π hN f T hf.linearModP_X hint _ _ 0)).trans_ne h1)
    (isCoordinateRealization_realizeCoord p π hN)
  refine ⟨ψ, fun a b hab hb ↦ ?_⟩
  rw [← residueArray_of_linearModP_X p π hN f T hf.linearModP_X hint, ← residueMatrix_coe]
  exact hψ a b hab hb

/-- Let `K` be a local field of characteristic `p` with a uniformizer `π` and `p ^ N0` residues
(`hN`), with `3 ≤ N0` (`h3`), and `T` a linear endomorphism of the Artin–Schreier quotient of `K`
realized by an automorphism of Abrashkin's algebra (`hf`), that preserves the annihilators of the
filtration (`hT`), satisfies the hypothesis `hint` of `polarConj` in the chart
`laurentSeriesEquiv`, and has a left inverse `T'` (`hTT'`) satisfying that hypothesis (`hint'`).
Then, among the coefficients of indices `1`, `1` and an index in `ZMod N0` of the array of `T` read
in that chart, exactly one is nonzero. The paper chooses an index with a nonzero coefficient
([Abrashkin 2010, §6][Abrashkin2010]); its uniqueness follows from
`LocalFieldReconstruction.IsMagnusRealization.isAdmissibleBelow_polarConj` applied to the composite
of `T` with a power of the Frobenius of the coefficients. -/
theorem IsMagnusRealization.existsUnique_artinSchreierCoeff_one_one [Algebra (ZMod p) 𝓀[K]]
    [NeZero N0] {f : magnusAlgebra p N0 ≃ₐ[ℤ_[p]] magnusAlgebra p N0}
    {T : ArtinSchreierQuotient K p →ₗ[ZMod p] ArtinSchreierQuotient K p}
    (hf : IsMagnusRealization p π hN f T) (hT : PreservesFiltrationAnnihilators p T)
    (T' : ArtinSchreierQuotient K p →ₗ[ZMod p] ArtinSchreierQuotient K p)
    (hTT' : T' ∘ₗ T = LinearMap.id)
    (hint' : ∀ z ∈ integralPart 𝓀[K], ∃ z' ∈ integralPart 𝓀[K],
      T' (ArtinSchreierQuotient.mk p (laurentSeriesEquiv p (Fact.out : Irreducible π) z)) =
        ArtinSchreierQuotient.mk p (laurentSeriesEquiv p (Fact.out : Irreducible π) z'))
    (h3 : 3 ≤ N0)
    (hint : ∀ z ∈ integralPart 𝓀[K], ∃ z' ∈ integralPart 𝓀[K],
      T (ArtinSchreierQuotient.mk p (laurentSeriesEquiv p (Fact.out : Irreducible π) z)) =
        ArtinSchreierQuotient.mk p (laurentSeriesEquiv p (Fact.out : Irreducible π) z')) :
    ∃! n : ZMod N0, artinSchreierCoeff p hN
      (polarConj p (laurentSeriesEquiv p (Fact.out : Irreducible π))
        (laurentSeriesEquiv p (Fact.out : Irreducible π)) T hint)
        PrimeToPNat.one PrimeToPNat.one n ≠ 0 := by
  have hπ : Irreducible π := Fact.out
  have hinj := injective_polarConj p _ _ _ hint T' hint' hTT'
  obtain ⟨n, hn⟩ := exists_artinSchreierCoeff_self_ne_zero p hN
    (mapsPoleFiltration_polarConj p (hT.exists_mk_laurentSeriesEquiv hπ)) hinj PrimeToPNat.one
  refine ⟨n, hn, fun n' hn' ↦ ?_⟩
  by_contra hne
  have htw := artinSchreierCoeff_comp_chartFrobenius p π hN T n.val hint
  have h1 := htw PrimeToPNat.one PrimeToPNat.one n
  have h2 := htw PrimeToPNat.one PrimeToPNat.one n'
  rw [ZMod.natCast_zmod_val, sub_self] at h1
  rw [ZMod.natCast_zmod_val] at h2
  have hadm := IsMagnusRealization.isAdmissibleBelow_polarConj p π hN
    (hf.trans (isMagnusRealization_chartFrobenius p π hN n.val)) h3 _ (h1.trans_ne hn)
  rw [isAdmissibleBelow_iff] at hadm
  have hm0 : (n - n').val ≠ 0 := fun h0 ↦ hne (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h0)).symm
  have hlt1 : 1 < p ^ (N0 - 2) := Nat.one_lt_pow (by omega) hp.out.one_lt
  have hzero := hadm PrimeToPNat.one PrimeToPNat.one hlt1 hlt1 (n - n').val (ZMod.val_lt _)
    ((one_mul (p ^ (n - n').val)).symm ▸ Nat.one_lt_pow hm0 hp.out.one_lt)
  rw [ZMod.natCast_zmod_val, neg_sub, h2] at hzero
  exact hn' hzero

end RealizedOutputs

section Outputs

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (p : ℕ) [hp : Fact p.Prime] [CharP K p] {π : 𝒪[K]}
  (hπ : Irreducible π) {N0 : ℕ} (hN : Nat.card 𝓀[K] = p ^ N0)

/-- Let `K` be a local field of characteristic `p` with a uniformizer `π` (`hπ`) and `p ^ N0`
residues (`hN`), with `3 ≤ N0` (`h3`), and `h` a topological automorphism of `ProPQuotient K p` that
maps the ramification filtration `proPFiltration K p` onto itself in positive indices (`hh`), whose
transpose satisfies the hypothesis `hint` of `polarConj` in the chart `laurentSeriesEquiv p hπ`, and
whose array read in that chart has a nonzero coefficient of indices `1`, `1`, `0` (`h1`). Then that
array is admissible below `p ^ (N0 - 2)` ([Abrashkin 2010, Prop. 5.6][Abrashkin2010]). -/
theorem isAdmissibleBelow_polarConj [Algebra (ZMod p) 𝓀[K]] [NeZero N0]
    (h : ProPQuotient K p ≃ₜ* ProPQuotient K p)
    (hh : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (proPFiltration K p v).map (h : ProPQuotient K p →* ProPQuotient K p) =
        proPFiltration K p v)
    (h3 : 3 ≤ N0)
    (hint : ∀ z ∈ integralPart 𝓀[K], ∃ z' ∈ integralPart 𝓀[K],
      artinSchreierTranspose p h.toContinuousMonoidHom
          (ArtinSchreierQuotient.mk p (laurentSeriesEquiv p hπ z)) =
        ArtinSchreierQuotient.mk p (laurentSeriesEquiv p hπ z'))
    (h1 : artinSchreierCoeff p hN (polarConj p (laurentSeriesEquiv p hπ)
        (laurentSeriesEquiv p hπ)
        (artinSchreierTranspose p h.toContinuousMonoidHom) hint)
        PrimeToPNat.one PrimeToPNat.one 0 ≠ 0) :
    IsAdmissibleBelow p hN (p ^ (N0 - 2))
      (polarConj p (laurentSeriesEquiv p hπ) (laurentSeriesEquiv p hπ)
        (artinSchreierTranspose p h.toContinuousMonoidHom) hint) := by
  have : Fact (Irreducible π) := ⟨hπ⟩
  exact IsMagnusRealization.isAdmissibleBelow_polarConj p π hN
    (isMagnusRealization_ramificationAlgEquiv p π hN h hh) h3 hint h1

/-- Under the hypotheses of `LocalFieldReconstruction.isAdmissibleBelow_polarConj`, there is a
formal coordinate `ψ` over `𝓀[K]` whose analytic coefficients are the coefficients of index `0` of
the array of the transpose of `h` read in the chart `laurentSeriesEquiv p hπ`, at the indices
`a ≤ b` prime to `p` with `b < p ^ (N0 - 3)`. This is the form of the normalization of the paper
given by `LocalFieldReconstruction.exists_formalCoordinate_residueMatrix_eq`; the paper states that
the array of the composite of `h` with the automorphism induced by some automorphism of the field is
the identity in this range ([Abrashkin 2010, Prop. 5.9][Abrashkin2010]). -/
theorem exists_formalCoordinate_artinSchreierCoeff_eq [Algebra (ZMod p) 𝓀[K]] [NeZero N0]
    (h : ProPQuotient K p ≃ₜ* ProPQuotient K p)
    (hh : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (proPFiltration K p v).map (h : ProPQuotient K p →* ProPQuotient K p) =
        proPFiltration K p v)
    (h3 : 3 ≤ N0)
    (hint : ∀ z ∈ integralPart 𝓀[K], ∃ z' ∈ integralPart 𝓀[K],
      artinSchreierTranspose p h.toContinuousMonoidHom
          (ArtinSchreierQuotient.mk p (laurentSeriesEquiv p hπ z)) =
        ArtinSchreierQuotient.mk p (laurentSeriesEquiv p hπ z'))
    (h1 : artinSchreierCoeff p hN (polarConj p (laurentSeriesEquiv p hπ)
        (laurentSeriesEquiv p hπ)
        (artinSchreierTranspose p h.toContinuousMonoidHom) hint)
        PrimeToPNat.one PrimeToPNat.one 0 ≠ 0) :
    ∃ ψ : TauCeti.FormalCoordinate 𝓀[K], ∀ a b : PrimeToPNat p, (a : ℕ) ≤ b →
      (b : ℕ) < p ^ (N0 - 3) →
        artinSchreierCoeff p hN (polarConj p (laurentSeriesEquiv p hπ) (laurentSeriesEquiv p hπ)
          (artinSchreierTranspose p h.toContinuousMonoidHom) hint) a b 0 =
          analyticCoeff ψ.toPowerSeries a b := by
  have : Fact (Irreducible π) := ⟨hπ⟩
  exact IsMagnusRealization.exists_formalCoordinate_artinSchreierCoeff_eq p π hN
    (isMagnusRealization_ramificationAlgEquiv p π hN h hh) h3 hint h1

/-- Let `K` be a local field of characteristic `p` with a uniformizer `π` (`hπ`) and `p ^ N0`
residues (`hN`), with `3 ≤ N0` (`h3`), and `h` a topological automorphism of `ProPQuotient K p` that
maps the ramification filtration `proPFiltration K p` onto itself in positive indices (`hh`), whose
transpose satisfies the hypothesis `hint` of `polarConj` in the chart `laurentSeriesEquiv p hπ`.
Then, among the coefficients of indices `1`, `1` and an index in `ZMod N0` of the array of the
transpose of `h` read in that chart, exactly one is nonzero. The paper chooses an index with a
nonzero coefficient ([Abrashkin 2010, §6][Abrashkin2010]); its uniqueness follows from
`LocalFieldReconstruction.isAdmissibleBelow_polarConj` applied to the twist of `h` by a power of the
Frobenius of the coefficients. -/
theorem existsUnique_artinSchreierCoeff_one_one [Algebra (ZMod p) 𝓀[K]] [NeZero N0]
    (h : ProPQuotient K p ≃ₜ* ProPQuotient K p)
    (hh : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (proPFiltration K p v).map (h : ProPQuotient K p →* ProPQuotient K p) =
        proPFiltration K p v)
    (h3 : 3 ≤ N0)
    (hint : ∀ z ∈ integralPart 𝓀[K], ∃ z' ∈ integralPart 𝓀[K],
      artinSchreierTranspose p h.toContinuousMonoidHom
          (ArtinSchreierQuotient.mk p (laurentSeriesEquiv p hπ z)) =
        ArtinSchreierQuotient.mk p (laurentSeriesEquiv p hπ z')) :
    ∃! n : ZMod N0, artinSchreierCoeff p hN
      (polarConj p (laurentSeriesEquiv p hπ) (laurentSeriesEquiv p hπ)
        (artinSchreierTranspose p h.toContinuousMonoidHom) hint)
        PrimeToPNat.one PrimeToPNat.one n ≠ 0 := by
  have : Fact (Irreducible π) := ⟨hπ⟩
  have hh' : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (proPFiltration K p v).map (h.symm : ProPQuotient K p →* ProPQuotient K p) =
        proPFiltration K p v := fun v hv ↦
    (Subgroup.map_symm_eq_iff_map_eq (proPFiltration K p v)).mpr (hh v hv)
  exact IsMagnusRealization.existsUnique_artinSchreierCoeff_one_one p π hN
    (isMagnusRealization_ramificationAlgEquiv p π hN h hh)
    (preservesFiltrationAnnihilators_artinSchreierTranspose p h hh) _
    (LinearMap.ext fun q ↦ (artinSchreierTransposeEquiv p h).symm_apply_apply q)
    (polarConj_artinSchreierTranspose_cond p hπ h.symm hh') h3 hint

end Outputs

end LocalFieldReconstruction
