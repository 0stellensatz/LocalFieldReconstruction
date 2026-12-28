module

public import Mathlib
public import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
public import TauCeti.NumberTheory.LocalField.InertiaDegree
public import LocalFieldReconstruction.AbsoluteGaloisGroup.Restriction
public import LocalFieldReconstruction.MixedChar.Characteristic
public import LocalFieldReconstruction.MixedChar.Rigidity
public import LocalFieldReconstruction.MixedChar.Reduction.Compatibility

/-!
# The theorem for absolute Galois groups from the one for pro-`p` quotients, in characteristic 0

Let `K₀`, `K₁` be nonarchimedean local fields, `K₀` of characteristic `0` and of residue
characteristic `p`, and `α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁` an
isomorphism mapping the upper ramification groups of positive index of `K₀` onto those of `K₁`.
Abrashkin's theorem for the maximal pro-`p` quotients implies that `α` is conjugation by an
isomorphism of algebraic closures extending a field isomorphism `K₀ ≃+* K₁`
([Abrashkin 2010, p.2][Abrashkin2010]). This file writes the deduction out, with the theorem for
maximal pro-`p` quotients in characteristic `0` as a hypothesis,
`LocalFieldReconstruction.MixedChar.ProPTheorem₀`, following the deduction in positive
characteristic, `LocalFieldReconstruction.exists_ringEquiv_eq_conjugate_of_proPTheorem`.

Let `N` be a finite Galois subextension of `AlgebraicClosure K₀` over `K₀`, and
`N' = correspondingField α N`. With the local-field structures Tau Ceti puts on finite intermediate
fields, `N` has characteristic `0` and residue characteristic `p`, and the isomorphism
`proPRestrictEquiv α N p` of maximal pro-`p` quotients that `α` induces respects the filtrations,
so the theorem for maximal pro-`p` quotients gives an isomorphism `θ` of algebraic closures of `N`
and `N'` such that `restrictEquiv α N σ` and the conjugate of `σ` by `θ` have the same image in the
maximal pro-`p` quotient. Read in `AlgebraicClosure K₀` and `AlgebraicClosure K₁`, `θ` becomes an
isomorphism `Θ` mapping `N` onto `N'`, compatible with `α` on the maximal `p`-extension of `N'`
(`LocalFieldReconstruction.MixedChar.IsPCompatible`). The same hypotheses show that `N'` has
characteristic `0` and residue characteristic `p`
(`LocalFieldReconstruction.MixedChar.ringChar_residueField_eq_of_proP`), so the rigidity theorem
`LocalFieldReconstruction.MixedChar.eq_refl_of_forall_commute_maximalPExtension` applies to it
(`LocalFieldReconstruction.MixedChar.IsPRigid`), and the gluing theorem
`LocalFieldReconstruction.MixedChar.exists_ringEquiv_eq_conjugate_of_forall_exists_isPCompatible`
concludes.

## Main definitions

* `LocalFieldReconstruction.MixedChar.ProPTheorem₀`: the theorem for maximal pro-`p` quotients for
  local fields of characteristic `0`, as a proposition.

## Main statements

* `LocalFieldReconstruction.MixedChar.ringChar_residueField_of_valuativeExtension`: a finite
  extension of local fields has the residue characteristic of its base.
* `LocalFieldReconstruction.MixedChar.exists_ringEquiv_mk_restrictEquiv_eq_of_proPTheorem₀`: the
  theorem for maximal pro-`p` quotients, applied to `N` and `correspondingField α N`.
* `LocalFieldReconstruction.MixedChar.ringChar_correspondingField`: `correspondingField α N` has
  characteristic `0` and residue characteristic `p`.
* `LocalFieldReconstruction.MixedChar.isPRigid_correspondingField`: rigidity of
  `correspondingField α N` on its maximal `p`-extension.
* `LocalFieldReconstruction.MixedChar.exists_isPCompatible_of_proPTheorem₀`: for each finite Galois
  `N`, an isomorphism of algebraic closures mapping `N` onto `correspondingField α N` and compatible
  with `α`.
* `LocalFieldReconstruction.MixedChar.exists_ringEquiv_eq_conjugate_of_proPTheorem₀`: the theorem
  for absolute Galois groups of local fields of characteristic `0`, from the one for maximal
  pro-`p` quotients.

## Implementation notes

* `LocalFieldReconstruction.MixedChar.ProPTheorem₀` is the statement of the theorem for maximal
  pro-`p` quotients for `K₀` of characteristic `0` in `LocalFieldReconstruction/Main.lean`,
  quantified over the two fields, in `Type` as there, as `LocalFieldReconstruction.ProPTheorem` is
  in positive characteristic.
* The local-field structures on `N` and on `correspondingField α N` are Tau Ceti's, installed
  inside the proofs; the statements about one `N` take any compatible ones as instance arguments.
* Nothing is assumed of `K₁`: the characteristic and residue characteristic of
  `correspondingField α N` are read off the isomorphism of maximal pro-`p` quotients, by
  `LocalFieldReconstruction.MixedChar.ringChar_residueField_eq_of_proP` and
  `LocalFieldReconstruction.MixedChar.ringChar_eq_zero_of_proP`.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

open IntermediateField ValuativeRel

namespace LocalFieldReconstruction.MixedChar

/-! ## The theorem for maximal pro-`p` quotients as a hypothesis -/

/-- The theorem for maximal pro-`p` quotients, for local fields `K₀` of characteristic `0`, as a
proposition: every isomorphism `g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p` respecting the upper
ramification filtrations, for `K₀` of residue characteristic `p`, is induced by an isomorphism `θ`
of algebraic closures extending a field isomorphism `f : K₀ ≃+* K₁`
([Abrashkin 2010, Thm. A, §7][Abrashkin2010]). It is word for word the statement in
`LocalFieldReconstruction/Main.lean`, quantified over `K₀` and `K₁`. -/
def ProPTheorem₀ : Prop :=
  ∀ (K₀ K₁ : Type) [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
    [IsNonarchimedeanLocalField K₁] (p : ℕ), ringChar K₀ = 0 →
    ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K₀))) = p →
    ∀ g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p,
      (∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
        (proPFiltration K₀ p v).map (g : ProPQuotient K₀ p →* ProPQuotient K₁ p) =
          proPFiltration K₁ p v) →
      ∃ f : K₀ ≃+* K₁, ∃ θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
        ∃ hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a),
          ∀ σ, g (QuotientGroup.mk σ) = QuotientGroup.mk (conjugate hθ σ)

/-! ## The residue characteristic of an extension -/

/-- An extension `L` of local fields `K`, with compatible valuations, has the residue
characteristic of `K`: the residue field of `L` is an algebra over that of `K`. -/
theorem ringChar_residueField_of_valuativeExtension {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] :
    ringChar 𝓀[L] = ringChar 𝓀[K] :=
  (Algebra.ringChar_eq 𝓀[K] 𝓀[L]).symm

/-! ## Rigidity of a local field of characteristic zero on its maximal `p`-extension -/

/-- An intermediate field `N'` of `AlgebraicClosure K₁` that is a local field of characteristic `0`
and residue characteristic `p` is rigid on its maximal `p`-extension. An automorphism `ν` of
`AlgebraicClosure K₁` preserving `N'`, read in `AlgebraicClosure N'` through
`algebraicClosureEquiv N'`, extends the automorphism `ν` induces on `N'`, and commutes on the
maximal `p`-extension of `N'` with the preimage of `U` in the absolute Galois group of `N'`, which
is open; so `LocalFieldReconstruction.MixedChar.eq_refl_of_forall_commute_maximalPExtension`
applies. -/
theorem isPRigid_of_ringChar_residueField {K₁ : Type} [Field K₁] {p : ℕ}
    (N' : IntermediateField K₁ (AlgebraicClosure K₁)) [ValuativeRel N'] [TopologicalSpace N']
    [IsNonarchimedeanLocalField N'] [CharZero N'] (hp : ringChar 𝓀[N'] = p) : IsPRigid p N' := by
  -- step 1: `ν`, read in `AlgebraicClosure N'`, extends the automorphism it induces on `N'`
  intro ν hν U hU hcomm x hx
  set j := algebraicClosureEquiv N'
  let ε : N' ≃+* N' := ν.restrict N' N' hν
  let ν' : AlgebraicClosure N' ≃+* AlgebraicClosure N' :=
    (j.toRingEquiv.trans ν).trans j.symm.toRingEquiv
  have hν' : ∀ a : N', ν' (algebraMap N' _ a) = algebraMap N' _ (ε a) := by
    intro a
    change j.symm (ν (j (algebraMap N' _ a))) = _
    rw [AlgEquiv.commutes, ← AlgEquiv.commutes j.symm]
    rfl
  -- step 2: it commutes on the maximal `p`-extension with the open subgroup mapped into `U`
  let H : Subgroup (Field.absoluteGaloisGroup N') :=
    U.comap (absoluteGaloisGroupIncl N' : Field.absoluteGaloisGroup N' →* _)
  have hH : IsOpen (H : Set (Field.absoluteGaloisGroup N')) :=
    hU.preimage (absoluteGaloisGroupIncl N').continuous
  have hcomm' : ∀ σ ∈ H, ∀ y ∈ maximalPExtension N' p,
      ν' (galoisAut σ y) = galoisAut σ (ν' y) := by
    intro σ hσ y hy
    have h := hcomm (absoluteGaloisGroupIncl N' σ) hσ (j y) (algebraicClosureEquiv_mem_pClosure hy)
    rw [galoisAut_absoluteGaloisGroupIncl_apply, galoisAut_absoluteGaloisGroupIncl_apply,
      AlgEquiv.symm_apply_apply] at h
    change j.symm (ν (j (galoisAut σ y))) = galoisAut σ (j.symm (ν (j y)))
    rw [h, AlgEquiv.symm_apply_apply]
  -- step 3: rigidity
  have hε := eq_refl_of_forall_commute_maximalPExtension N' p hp ε ν' hν' H hH hcomm'
  exact congrArg (fun e : N' ≃+* N' ↦ ((e ⟨x, hx⟩ : N') : AlgebraicClosure K₁)) hε

/-! ## The theorem for maximal pro-`p` quotients for the finite Galois subextensions -/

section Transport

variable {K₀ K₁ : Type} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
  [IsNonarchimedeanLocalField K₀] [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
  [IsNonarchimedeanLocalField K₁]
  (α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁)
  (hα : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
    (TauCeti.localAbsoluteUpperRamificationGroup K₀ v).map
        (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) =
      TauCeti.localAbsoluteUpperRamificationGroup K₁ v)
  {p : ℕ} (hK : ringChar K₀ = 0) (h₀ : ringChar 𝓀[K₀] = p)

include hα hK h₀ in
/-- The theorem for maximal pro-`p` quotients, applied to a finite Galois subextension `N` and to
`correspondingField α N`, with compatible local-field structures, and to the isomorphism
`proPRestrictEquiv α N p` of their maximal pro-`p` quotients induced by `α`: it gives a field
isomorphism `f : N ≃+* correspondingField α N`, extended to the algebraic closures by `θ`, such that
`restrictEquiv α N σ` and the conjugate of `σ` by `θ` have the same image in the maximal pro-`p`
quotient. Its hypotheses are that `N` has characteristic `0` and residue characteristic `p`, which
it inherits from `K₀`, and that `proPRestrictEquiv α N p` respects the filtrations
(`LocalFieldReconstruction.map_proPRestrictEquiv_proPFiltration`). -/
theorem exists_ringEquiv_mk_restrictEquiv_eq_of_proPTheorem₀ (hP : ProPTheorem₀)
    (N : IntermediateField K₀ (AlgebraicClosure K₀))
    [FiniteDimensional K₀ N] [IsGalois K₀ N] [ValuativeRel N] [TopologicalSpace N]
    [IsNonarchimedeanLocalField N] [ValuativeExtension K₀ N]
    [ValuativeRel (correspondingField α N)] [TopologicalSpace (correspondingField α N)]
    [IsNonarchimedeanLocalField (correspondingField α N)]
    [ValuativeExtension K₁ (correspondingField α N)] :
    ∃ f : N ≃+* correspondingField α N,
      ∃ θ : AlgebraicClosure N ≃+* AlgebraicClosure (correspondingField α N),
        ∃ hθ : ∀ a : N, θ (algebraMap N _ a) = algebraMap (correspondingField α N) _ (f a),
          ∀ σ, (QuotientGroup.mk (restrictEquiv α N σ) : ProPQuotient (correspondingField α N) p) =
            QuotientGroup.mk (conjugate hθ σ) := by
  obtain ⟨f, θ, hθ, h⟩ := hP N (correspondingField α N) p
    ((ringChar_intermediateField N).trans hK)
    (ringChar_residueField_of_valuativeExtension.trans h₀) (proPRestrictEquiv α N p)
    (map_proPRestrictEquiv_proPFiltration α N hα p)
  exact ⟨f, θ, hθ, fun σ ↦ (proPRestrictEquiv_mk α N p σ).symm.trans (h σ)⟩

include hα hK h₀ in
/-- `correspondingField α N`, with compatible local-field structures on it and on `N`, has
characteristic `0` and residue characteristic `p`: the isomorphism `proPRestrictEquiv α N p` of
maximal pro-`p` quotients respects the filtrations, and `N` has characteristic `0` and residue
characteristic `p` (`LocalFieldReconstruction.MixedChar.ringChar_eq_zero_of_proP`,
`LocalFieldReconstruction.MixedChar.ringChar_residueField_eq_of_proP`). -/
theorem ringChar_correspondingField (N : IntermediateField K₀ (AlgebraicClosure K₀))
    [FiniteDimensional K₀ N] [IsGalois K₀ N] [ValuativeRel N] [TopologicalSpace N]
    [IsNonarchimedeanLocalField N] [ValuativeExtension K₀ N]
    [ValuativeRel (correspondingField α N)] [TopologicalSpace (correspondingField α N)]
    [IsNonarchimedeanLocalField (correspondingField α N)]
    [ValuativeExtension K₁ (correspondingField α N)] :
    ringChar (correspondingField α N) = 0 ∧ ringChar 𝓀[correspondingField α N] = p := by
  have hN : ringChar N = 0 := (ringChar_intermediateField N).trans hK
  have hN₀ : ringChar 𝓀[N] = p := ringChar_residueField_of_valuativeExtension.trans h₀
  exact ⟨ringChar_eq_zero_of_proP hN hN₀ (proPRestrictEquiv α N p)
      (map_proPRestrictEquiv_proPFiltration α N hα p),
    ringChar_residueField_eq_of_proP hN hN₀ (proPRestrictEquiv α N p)
      (map_proPRestrictEquiv_proPFiltration α N hα p)⟩

include hα hK h₀ in
/-- `correspondingField α N` is rigid on its maximal `p`-extension, for `N` finite Galois: with
Tau Ceti's local-field structure it is a local field of characteristic `0` and residue
characteristic `p` (`LocalFieldReconstruction.MixedChar.ringChar_correspondingField`), so
`LocalFieldReconstruction.MixedChar.isPRigid_of_ringChar_residueField` applies. -/
theorem isPRigid_correspondingField (N : IntermediateField K₀ (AlgebraicClosure K₀))
    [FiniteDimensional K₀ N] [IsGalois K₀ N] : IsPRigid p (correspondingField α N) := by
  -- `correspondingField α N` is a local field of characteristic `0` and residue characteristic
  -- `p`
  let := TauCeti.finiteIntermediateFieldValuativeRel K₀ (AlgebraicClosure K₀) N
  let := TauCeti.finiteIntermediateFieldTopology K₀ (AlgebraicClosure K₀) N
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField K₀ (AlgebraicClosure K₀) N
  have := TauCeti.finiteIntermediateField_valuativeExtension K₀ (AlgebraicClosure K₀) N
  let := TauCeti.finiteIntermediateFieldValuativeRel K₁ (AlgebraicClosure K₁)
    (correspondingField α N)
  let := TauCeti.finiteIntermediateFieldTopology K₁ (AlgebraicClosure K₁) (correspondingField α N)
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField K₁ (AlgebraicClosure K₁)
    (correspondingField α N)
  have := TauCeti.finiteIntermediateField_valuativeExtension K₁ (AlgebraicClosure K₁)
    (correspondingField α N)
  obtain ⟨hN'0, hN'p⟩ := ringChar_correspondingField α hα hK h₀ N
  have : CharP (correspondingField α N) 0 := ringChar.of_eq hN'0
  have : CharZero (correspondingField α N) := CharP.charP_to_charZero _
  exact isPRigid_of_ringChar_residueField _ hN'p

include hα hK h₀ in
/-- For a finite Galois subextension `N`, the theorem for maximal pro-`p` quotients gives an
isomorphism `Θ` of algebraic closures mapping `N` onto `correspondingField α N` and compatible with
`α` on the maximal `p`-extension of `correspondingField α N`. It is the isomorphism `θ` of
`LocalFieldReconstruction.MixedChar.exists_ringEquiv_mk_restrictEquiv_eq_of_proPTheorem₀`, read
through `algebraicClosureEquiv N` and `algebraicClosureEquiv (correspondingField α N)`. For `σ`
fixing `N`, `α σ` and the conjugate of `σ` by `Θ` are, read through the same identifications,
`restrictEquiv α N σ'` and the conjugate of `σ'` by `θ`, for the element `σ'` of the absolute
Galois group of `N` that `σ` comes from; these differ by an element of the pro-`p` kernel of
`correspondingField α N`, which fixes its maximal `p`-extension. -/
theorem exists_isPCompatible_of_proPTheorem₀ (hP : ProPTheorem₀)
    (N : IntermediateField K₀ (AlgebraicClosure K₀)) [FiniteDimensional K₀ N] [IsGalois K₀ N] :
    ∃ Θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
      (∀ x, x ∈ N ↔ Θ x ∈ correspondingField α N) ∧
        IsPCompatible p α N (correspondingField α N) Θ := by
  -- step 1: the theorem for maximal pro-`p` quotients for `N` and `correspondingField α N`
  let := TauCeti.finiteIntermediateFieldValuativeRel K₀ (AlgebraicClosure K₀) N
  let := TauCeti.finiteIntermediateFieldTopology K₀ (AlgebraicClosure K₀) N
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField K₀ (AlgebraicClosure K₀) N
  have := TauCeti.finiteIntermediateField_valuativeExtension K₀ (AlgebraicClosure K₀) N
  let := TauCeti.finiteIntermediateFieldValuativeRel K₁ (AlgebraicClosure K₁)
    (correspondingField α N)
  let := TauCeti.finiteIntermediateFieldTopology K₁ (AlgebraicClosure K₁) (correspondingField α N)
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField K₁ (AlgebraicClosure K₁)
    (correspondingField α N)
  have := TauCeti.finiteIntermediateField_valuativeExtension K₁ (AlgebraicClosure K₁)
    (correspondingField α N)
  obtain ⟨f, θ, hθ, h⟩ := exists_ringEquiv_mk_restrictEquiv_eq_of_proPTheorem₀ α hα hK h₀ hP N
  -- step 2: `θ` read in `AlgebraicClosure K₀` and `AlgebraicClosure K₁` restricts to `f` on `N`
  set j := algebraicClosureEquiv N
  set j' := algebraicClosureEquiv (correspondingField α N)
  let Θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁ :=
    (j.symm.toRingEquiv.trans θ).trans j'.toRingEquiv
  have hΘ (a : N) : Θ (a : AlgebraicClosure K₀) = (f a : AlgebraicClosure K₁) := by
    change j' (θ (j.symm (algebraMap N _ a))) = algebraMap (correspondingField α N) _ (f a)
    rw [AlgEquiv.commutes, hθ, AlgEquiv.commutes]
  refine ⟨Θ, fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩, ?_⟩
  · exact (congrArg (· ∈ correspondingField α N) (hΘ ⟨x, hx⟩)).mpr (f ⟨x, hx⟩).property
  · have h' : Θ (f.symm ⟨Θ x, hx⟩ : AlgebraicClosure K₀) = Θ x := by
      rw [hΘ, RingEquiv.apply_symm_apply]
    exact (congrArg (· ∈ N) (Θ.injective h')).mp (f.symm _).property
  -- step 3: compatibility, from the equality in the maximal pro-`p` quotient
  intro σ hσ z hz
  obtain ⟨σ', rfl⟩ := (range_absoluteGaloisGroupIncl N).ge hσ
  have hfix : galoisAut ((restrictEquiv α N σ')⁻¹ * conjugate hθ σ') (j'.symm z) = j'.symm z :=
    hz _ (QuotientGroup.eq.mp (h σ'))
  have hτ : galoisAut (conjugate hθ σ') (j'.symm z) =
      galoisAut (restrictEquiv α N σ') (j'.symm z) :=
    calc galoisAut (conjugate hθ σ') (j'.symm z)
        = galoisAut (restrictEquiv α N σ' * ((restrictEquiv α N σ')⁻¹ * conjugate hθ σ'))
            (j'.symm z) := by rw [mul_inv_cancel_left]
      _ = galoisAut (restrictEquiv α N σ')
            (galoisAut ((restrictEquiv α N σ')⁻¹ * conjugate hθ σ') (j'.symm z)) := rfl
      _ = galoisAut (restrictEquiv α N σ') (j'.symm z) := by rw [hfix]
  have hα' : galoisAut (α (absoluteGaloisGroupIncl N σ')) z =
      j' (galoisAut (restrictEquiv α N σ') (j'.symm z)) :=
    (congrArg (fun τ ↦ galoisAut τ z) (absoluteGaloisGroupIncl_restrictEquiv α N σ')).symm.trans
      (galoisAut_absoluteGaloisGroupIncl_apply (correspondingField α N) _ z)
  refine Eq.trans ?_ hα'.symm
  change j' (θ (j.symm (j (galoisAut σ' (j.symm (j (θ.symm (j'.symm z)))))))) = _
  rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply, ← hτ, galoisAut_conjugate_apply]

end Transport

/-! ## The theorem for absolute Galois groups -/

/-- Every isomorphism `α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁` respecting
the upper ramification groups of positive index, from a local field `K₀` of characteristic `0` to a
local field `K₁`, is conjugation by an isomorphism `θ` of algebraic closures extending a field
isomorphism `f : K₀ ≃+* K₁`, given the theorem for maximal pro-`p` quotients in characteristic `0`
([Abrashkin 2010, p.2][Abrashkin2010]). With `p` the residue characteristic of `K₀`, the gluing
theorem
`LocalFieldReconstruction.MixedChar.exists_ringEquiv_eq_conjugate_of_forall_exists_isPCompatible`
applies, with rigidity from `LocalFieldReconstruction.MixedChar.isPRigid_correspondingField` and the
compatible isomorphisms from
`LocalFieldReconstruction.MixedChar.exists_isPCompatible_of_proPTheorem₀`. -/
theorem exists_ringEquiv_eq_conjugate_of_proPTheorem₀ (hP : ProPTheorem₀) (K₀ K₁ : Type)
    [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
    [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]
    (h₀ : ringChar K₀ = 0) (α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁)
    (hα : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (TauCeti.localAbsoluteUpperRamificationGroup K₀ v).map
          (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) =
        TauCeti.localAbsoluteUpperRamificationGroup K₁ v) :
    ∃ f : K₀ ≃+* K₁, ∃ θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
      ∃ hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a),
        ∀ σ, α σ = conjugate hθ σ := by
  obtain ⟨p, hp⟩ : ∃ p, ringChar 𝓀[K₀] = p := ⟨_, rfl⟩
  exact exists_ringEquiv_eq_conjugate_of_forall_exists_isPCompatible p α
    (fun N _ _ ↦ isPRigid_correspondingField α hα h₀ hp N)
    (fun N _ _ ↦ exists_isPCompatible_of_proPTheorem₀ α hα h₀ hp hP N)

end LocalFieldReconstruction.MixedChar
