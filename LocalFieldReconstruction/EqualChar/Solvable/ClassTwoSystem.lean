module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.ProP.Automorphism
public import LocalFieldReconstruction.EqualChar.ProP.TwistIndex
public import LocalFieldReconstruction.EqualChar.Solvable.ClassTwoRealization

/-!
# The outputs on one field for filtered automorphisms of the class-two quotient

Let `F` be a nonarchimedean local field of characteristic `p` and `g` a topological automorphism of
`ClassTwoQuotient F p` that maps `classTwoFiltration F p v` onto itself at every positive index `v`.
Its transpose is realized by an automorphism of Abrashkin's algebra that preserves the explicit
ideals (`LocalFieldReconstruction.exists_isMagnusRealization_classTwoTranspose`), so the outputs of
the paper's results on one field hold for it: read in a chart of `F` over a level field of an
algebraically closed field, exactly one coefficient of indices `1`, `1` is nonzero, and if it is the
one of index `0`, the transpose is admissible and analytic below explicit bounds
([Abrashkin 2010, Props. 5.6 and 5.9][Abrashkin2010]). This is the property
`LocalFieldReconstruction.CompatibleSystem.LevelSpec` that the twist of a compatible system of
Galois type needs at its levels. This file also transports class-two quotients along field
isomorphisms, as `LocalFieldReconstruction.proPQuotientCongr` does for maximal pro-`p` quotients.

## Main definitions

* `LocalFieldReconstruction.classTwoQuotientCongr`: the isomorphism of class-two quotients induced
  by conjugation by an isomorphism of algebraic closures.

## Main statements

* `LocalFieldReconstruction.map_classTwoQuotientCongr_classTwoFiltration`: it maps the filtration
  onto the filtration.
* `LocalFieldReconstruction.classTwoTranspose_classTwoQuotientCongr`: its transpose is the map
  induced by the inverse field isomorphism.
* `LocalFieldReconstruction.levelSpec_of_isMagnusRealization`: the outputs on one field, in a chart
  over a level field, for a realized transpose.
* `LocalFieldReconstruction.levelSpec_classTwoTranspose`: the same for the transpose of a filtered
  automorphism of the class-two quotient.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

open ValuativeRel

namespace LocalFieldReconstruction

/-! ## Class-two quotients along a field isomorphism -/

section Congr

variable {K₀ K₁ : Type*} [Field K₀] [Field K₁] {f : K₀ ≃+* K₁}
  {θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁}
  (hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a)) (p : ℕ)

/-- The isomorphism of class-two quotients `ClassTwoQuotient K₀ p ≃ₜ* ClassTwoQuotient K₁ p` induced
by conjugation by `θ`: it maps the class of `σ` to that of `conjugate hθ σ`. -/
def classTwoQuotientCongr : ClassTwoQuotient K₀ p ≃ₜ* ClassTwoQuotient K₁ p :=
  (conjugateEquiv hθ).quotientCongr _ _ (map_classTwoKernel (p := p) (conjugateEquiv hθ))

/-- `classTwoQuotientCongr hθ p` maps the class of `σ` to that of `conjugate hθ σ`. -/
@[simp]
theorem classTwoQuotientCongr_mk (σ : Field.absoluteGaloisGroup K₀) :
    classTwoQuotientCongr hθ p (QuotientGroup.mk σ) = QuotientGroup.mk (conjugate hθ σ) :=
  ContinuousMulEquiv.quotientCongr_mk _ _ _ _ σ

/-- The transpose of `classTwoQuotientCongr hθ p` is the map induced by `f.symm` on the
Artin–Schreier quotients. -/
theorem classTwoTranspose_classTwoQuotientCongr [Fact p.Prime] [CharP K₀ p] [CharP K₁ p] :
    classTwoTranspose p (classTwoQuotientCongr hθ p).toContinuousMonoidHom =
      ArtinSchreierQuotient.map p f.symm.toRingHom :=
  (eq_classTwoTranspose_of_forall p _ _ fun q τ ↦ by
    induction τ using QuotientGroup.induction_on with
    | H σ =>
      rw [ContinuousMulEquiv.coe_toContinuousMonoidHom, classTwoQuotientCongr_mk, classTwoChar_mk,
        classTwoChar_mk, artinSchreierChar_conjugate p hθ, LinearMap.dualMap_apply]).symm

variable [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] [ValuativeRel K₁]
  [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]

/-- `classTwoQuotientCongr hθ p` maps `classTwoFiltration K₀ p v` onto `classTwoFiltration K₁ p v`,
for every `v`. -/
theorem map_classTwoQuotientCongr_classTwoFiltration
    (v : TauCeti.LocalFieldsRamification.RamificationIndexDomain) :
    (classTwoFiltration K₀ p v).map
        (classTwoQuotientCongr hθ p : ClassTwoQuotient K₀ p →* ClassTwoQuotient K₁ p) =
      classTwoFiltration K₁ p v := by
  have hsq : (classTwoQuotientCongr hθ p : ClassTwoQuotient K₀ p →* ClassTwoQuotient K₁ p).comp
        (QuotientGroup.mk' (classTwoKernel p (Field.absoluteGaloisGroup K₀))) =
      (QuotientGroup.mk' (classTwoKernel p (Field.absoluteGaloisGroup K₁))).comp
        ((conjugateEquiv hθ : Field.absoluteGaloisGroup K₀ ≃* Field.absoluteGaloisGroup K₁) :
          Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) :=
    MonoidHom.ext fun σ ↦ classTwoQuotientCongr_mk hθ p σ
  rw [classTwoFiltration, classTwoFiltration, Subgroup.map_map, hsq, ← Subgroup.map_map,
    map_conjugateEquiv_localAbsoluteUpperRamificationGroup hθ v]

end Congr

/-! ## Automorphisms that map the filtration onto itself -/

section Symm

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (p : ℕ)

/-- The inverse of an automorphism of `ClassTwoQuotient F p` that maps the filtration onto itself
at an index maps it onto itself at that index. -/
theorem map_symm_classTwoFiltration {g : ClassTwoQuotient F p ≃ₜ* ClassTwoQuotient F p}
    {v : TauCeti.LocalFieldsRamification.RamificationIndexDomain}
    (hg : (classTwoFiltration F p v).map (g : ClassTwoQuotient F p →* ClassTwoQuotient F p) =
      classTwoFiltration F p v) :
    (classTwoFiltration F p v).map (g.symm : ClassTwoQuotient F p →* ClassTwoQuotient F p) =
      classTwoFiltration F p v := by
  conv_lhs => rw [← hg]
  rw [Subgroup.map_map]
  convert Subgroup.map_id (classTwoFiltration F p v)
  exact MonoidHom.ext fun x ↦ g.symm_apply_apply x

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The transpose of the inverse of an automorphism `g` of `ClassTwoQuotient F p` is a left inverse
of the transpose of `g`. -/
theorem classTwoTranspose_symm_comp [Fact p.Prime] [CharP F p]
    (g : ClassTwoQuotient F p ≃ₜ* ClassTwoQuotient F p) :
    classTwoTranspose p g.symm.toContinuousMonoidHom ∘ₗ
        classTwoTranspose p g.toContinuousMonoidHom = LinearMap.id := by
  rw [← classTwoTranspose_comp, ← classTwoTranspose_id]
  congr 1
  ext x
  exact g.apply_symm_apply x

end Symm

/-! ## The outputs on one field in a chart over a level field -/

section LevelSpec

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p] {N0 : ℕ}
  [NeZero N0] {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP F p] (ι : F →+* Ω) {s : ℕ}
  (hM : Nat.card 𝓀[F] = p ^ (N0 * p ^ s))

/-- Let `F` be a local field of characteristic `p` with `p ^ (N0 * p ^ s)` residues (`hM`), with
`3 ≤ N0 * p ^ s` (`hs`), embedded in an algebraically closed field `Ω` by `ι`, with a uniformizer
`ϖ`. Let `T` be a linear endomorphism of its Artin–Schreier quotient that is realized by an
automorphism of Abrashkin's algebra (`hf`), preserves the annihilators of the filtration (`hT`),
and has a left inverse `T'` that preserves them as well (`hTT'`, `hT'`). Then a compatible system
`L` whose endomorphism of level `s` is `T` read in the chart `constantsChart ι hM` (`hL`) has the
outputs `LevelSpec` of the paper's results on one field at the level `s`
([Abrashkin 2010, Props. 5.6 and 5.9][Abrashkin2010]). -/
theorem levelSpec_of_isMagnusRealization [Algebra (ZMod p) 𝓀[F]] (ϖ : 𝒪[F])
    [Fact (Irreducible ϖ)] {f : magnusAlgebra p (N0 * p ^ s) ≃ₐ[ℤ_[p]] magnusAlgebra p (N0 * p ^ s)}
    {T : ArtinSchreierQuotient F p →ₗ[ZMod p] ArtinSchreierQuotient F p}
    (hf : IsMagnusRealization p ϖ hM f T) (hT : PreservesFiltrationAnnihilators p T)
    (T' : ArtinSchreierQuotient F p →ₗ[ZMod p] ArtinSchreierQuotient F p)
    (hTT' : T' ∘ₗ T = LinearMap.id) (hT' : PreservesFiltrationAnnihilators p T')
    (hs : 3 ≤ N0 * p ^ s) (L : CompatibleSystem Ω p N0)
    (hint : ∀ z ∈ integralPart (powFixedSubfield Ω p (N0 * p ^ s)),
      ∃ z' ∈ integralPart (powFixedSubfield Ω p (N0 * p ^ s)),
        T (ArtinSchreierQuotient.mk p (constantsChart ι hM (Fact.out : Irreducible ϖ) z)) =
          ArtinSchreierQuotient.mk p (constantsChart ι hM (Fact.out : Irreducible ϖ) z'))
    (hL : L.toLinearMap s = polarConj p (constantsChart ι hM (Fact.out : Irreducible ϖ))
      (constantsChart ι hM (Fact.out : Irreducible ϖ)) T hint) :
    L.LevelSpec s := by
  have hπ : Irreducible ϖ := Fact.out
  let := ZMod.algebra (powFixedSubfield Ω p (N0 * p ^ s)) p
  have hintT := polarConj_cond_of_pole p fun n z hz ↦ hT.exists_mk_laurentSeriesEquiv hπ n z hz
  have hintT' := polarConj_cond_of_pole p fun n z hz ↦ hT'.exists_mk_laurentSeriesEquiv hπ n z hz
  set c := powFixedSubfieldEquiv ι hM
  have key : ∀ a b n, L.coeff s a b n = (c.symm (artinSchreierCoeff p hM
      (polarConj p _ _ T hintT) a b n) : Ω) := fun a b n ↦ by
    rw [CompatibleSystem.coeff, hL]
    exact congrArg Subtype.val (artinSchreierCoeff_polarConj_constantsChart p ι hM
      (natCard_powFixedSubfield p (N0 * p ^ s)) hπ T hintT a b n)
  have hc : ∀ y, (c.symm y : Ω) = 0 ↔ y = 0 := fun y ↦ by simp
  obtain ⟨n, hn, hu⟩ := IsMagnusRealization.existsUnique_artinSchreierCoeff_one_one p ϖ hM hf hT T'
    hTT' hintT' hs hintT
  refine ⟨⟨n, ?_, fun m hm ↦ hu m ?_⟩, fun h1 ↦ ?_⟩
  · beta_reduce
    rwa [key, ne_eq, hc]
  · beta_reduce at hm ⊢
    rwa [key, ne_eq, hc] at hm
  rw [key, ne_eq, hc] at h1
  refine ⟨CompatibleSystem.admissibleBelow_iff.2 fun a b ha hb m hm hlt ↦ ?_, ?_⟩
  · rw [key, isAdmissibleBelow_iff.1 (IsMagnusRealization.isAdmissibleBelow_polarConj p ϖ hM hf hs
      hintT h1) a b ha hb m hm hlt, map_zero]
    rfl
  · obtain ⟨ψ, hψ⟩ := IsMagnusRealization.exists_formalCoordinate_artinSchreierCoeff_eq p ϖ hM hf hs
      hintT h1
    refine ⟨TauCeti.FormalCoordinate.map (c.symm : 𝓀[F] →+*
      powFixedSubfield Ω p (N0 * p ^ s)) ψ, fun a b hab hb ↦ ?_⟩
    rw [key, hψ a b hab hb, analyticCoeff_formalCoordinate_map]
    rfl

/-- Let `F` be a local field of characteristic `p` with `p ^ (N0 * p ^ s)` residues (`hM`), with
`3 ≤ N0 * p ^ s` (`hs`), embedded in an algebraically closed field `Ω` by `ι`, with a uniformizer
`ϖ` (`hϖ`), and let `g` be a topological automorphism of `ClassTwoQuotient F p` that maps the
filtration onto itself at every positive index (`hg`). Then a compatible system `L` whose
endomorphism of level `s` is the transpose of `g` read in the chart `constantsChart ι hM hϖ` (`hL`)
has the outputs `LevelSpec` of the paper's results on one field at the level `s`: the transpose is
realized on Abrashkin's algebra by
`LocalFieldReconstruction.exists_isMagnusRealization_classTwoTranspose`
([Abrashkin 2010, Props. 5.6 and 5.9][Abrashkin2010]). -/
theorem levelSpec_classTwoTranspose {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ)
    (g : ClassTwoQuotient F p ≃ₜ* ClassTwoQuotient F p)
    (hg : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (classTwoFiltration F p v).map (g : ClassTwoQuotient F p →* ClassTwoQuotient F p) =
        classTwoFiltration F p v)
    (hs : 3 ≤ N0 * p ^ s) (L : CompatibleSystem Ω p N0)
    (hint : ∀ z ∈ integralPart (powFixedSubfield Ω p (N0 * p ^ s)),
      ∃ z' ∈ integralPart (powFixedSubfield Ω p (N0 * p ^ s)),
        classTwoTranspose p g.toContinuousMonoidHom
            (ArtinSchreierQuotient.mk p (constantsChart ι hM hϖ z)) =
          ArtinSchreierQuotient.mk p (constantsChart ι hM hϖ z'))
    (hL : L.toLinearMap s = polarConj p (constantsChart ι hM hϖ) (constantsChart ι hM hϖ)
      (classTwoTranspose p g.toContinuousMonoidHom) hint) :
    L.LevelSpec s := by
  have := Fact.mk hϖ
  let := ZMod.algebra 𝓀[F] p
  obtain ⟨f, hf⟩ := exists_isMagnusRealization_classTwoTranspose p ϖ hM g hg
  exact levelSpec_of_isMagnusRealization ι hM ϖ hf
    (preservesFiltrationAnnihilators_classTwoTranspose p g hg) _ (classTwoTranspose_symm_comp p g)
    (preservesFiltrationAnnihilators_classTwoTranspose p g.symm fun v hv ↦
      map_symm_classTwoFiltration p (hg v hv)) hs L hint hL

end LevelSpec

end LocalFieldReconstruction
