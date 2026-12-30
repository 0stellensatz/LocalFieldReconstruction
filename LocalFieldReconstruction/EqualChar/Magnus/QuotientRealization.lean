module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.Magnus.CompletedGroupAlgebra

/-!
# Automorphisms of a quotient realized on the word series modulo a filtration ideal

Let `p` be a prime, `Γ` a pro-`p` group with an abstract Magnus embedding
`ρ : Γ →* (WordSeries ι ℤ_[p])ˣ`, and `q : Γ →ₜ* Q` a continuous surjection onto a Hausdorff group
whose kernel `ρ` sends into `1 + filtration n`. An isomorphism `g` of `Γ` induces an automorphism of
the word series (`LocalFieldReconstruction.magnusAlgEquiv`); this file shows that an automorphism
`g` of the quotient `Q` still induces one modulo `filtration n`, for `2 ≤ n`: a continuous
automorphism `F` of the word series with `F (ρ γ) - ρ γ' ∈ filtration n` whenever `q γ' = g (q γ)`.
For the maximal pro-`p` quotient of a local field and its class-two quotient, with `n = 3`, this is
the input on the word series of the results on one field of the paper
([Abrashkin 2010, §§3, 5][Abrashkin2010]), which need the automorphism only modulo `filtration 3`.

The construction follows the proof of [Abrashkin 2010, Prop. 1.2][Abrashkin2010] in this project.
Elements `τ x` of `Γ` with coefficients `Pi.single x 1` at the letters
(`LocalFieldReconstruction.IsMagnusEmbedding.exists_generators`) give the automorphism `S` of the
word series sending `X x` to `ρ (τ x) - 1`. A continuous section `s` of `q` gives elements
`s (g (q (τ x)))` tending to `1`, and the homomorphism `T` sending `X x` to
`ρ (s (g (q (τ x)))) - 1`. Then `F = T ∘ S⁻¹` sends `ρ (τ x)` to `ρ (s (g (q (τ x))))`; the
elements `γ` with `F (ρ γ) - ρ (s (g (q γ))) ∈ filtration n` form a closed subgroup containing the
`τ x`, hence all of `Γ` by the Frattini argument. The same construction for `g⁻¹` gives an inverse
modulo `filtration n`, and the automorphism criterion makes `F` bijective.

## Main statements

* `LocalFieldReconstruction.mem_of_isClosed_of_forall_magnusEmbedding`: a closed `ℤ_[p]`-submodule
  of the word series containing the `ρ γ` is everything.
* `LocalFieldReconstruction.exists_algHom_sub_mem_filtration`: a continuous endomorphism `g` of `Q`
  is realized modulo `filtration n` by a continuous algebra endomorphism of the word series.
* `LocalFieldReconstruction.apply_mem_filtration_of_forall_sub_mem`: such an endomorphism keeps
  every `filtration m`.
* `LocalFieldReconstruction.exists_algEquiv_sub_mem_filtration`: for `2 ≤ n`, an automorphism `g`
  of `Q` is realized modulo `filtration n` by a continuous algebra automorphism of the word series.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

namespace LocalFieldReconstruction

open Filter Topology
open TauCeti (WordSeries completedGroupAlgebra IsProP)
open TauCeti.completedGroupAlgebra (of)
open TauCeti.WordSeries (X C filtration)
open scoped TauCeti.WordSeries.WithPiTopology

variable {p : ℕ} [Fact p.Prime] {ι : Type*}

/-! ## Congruences modulo a two-sided ideal -/

section Congruence

variable {A : Type*} [Ring A] {I : Ideal A} [I.IsTwoSided]

/-- Products of elements congruent modulo a two-sided ideal `I` are congruent modulo `I`. -/
theorem mul_sub_mul_mem_of_sub_mem {a a' b b' : A} (ha : a - a' ∈ I) (hb : b - b' ∈ I) :
    a * b - a' * b' ∈ I := by
  have e : a * b - a' * b' = (a - a') * b + a' * (b - b') := by noncomm_ring
  rw [e]
  exact add_mem (I.mul_mem_right _ ha) (I.mul_mem_left _ hb)

/-- Inverses of units congruent modulo a two-sided ideal `I` are congruent modulo `I`. -/
theorem units_inv_sub_mem_of_sub_mem {u u' : Aˣ} (hu : (u : A) - u' ∈ I) :
    ((u⁻¹ : Aˣ) : A) - (u'⁻¹ : Aˣ) ∈ I := by
  have e : ((u⁻¹ : Aˣ) : A) - (u'⁻¹ : Aˣ) = -((u⁻¹ : Aˣ) * ((u : A) - u') * (u'⁻¹ : Aˣ)) := by
    rw [mul_sub, sub_mul, Units.inv_mul, one_mul, mul_assoc, Units.mul_inv, mul_one, neg_sub]
  rw [e]
  exact neg_mem (I.mul_mem_right _ (I.mul_mem_left _ hu))

end Congruence

/-! ## The realization -/

section Realization

variable {Γ Q : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  [TotallyDisconnectedSpace Γ] [Group Q] [TopologicalSpace Q] [T2Space Q]
  {ρ : Γ →* (WordSeries ι ℤ_[p])ˣ}

/-- For an abstract Magnus embedding `ρ` of a pro-`p` group `Γ`, a closed `ℤ_[p]`-submodule `M` of
the word series containing every `ρ γ` (`h`) is everything: its preimage in the completed group
algebra is closed and contains the group elements, whose span is dense. -/
theorem mem_of_isClosed_of_forall_magnusEmbedding (hρ : IsMagnusEmbedding ρ) (hΓ : IsProP p Γ)
    (M : Submodule ℤ_[p] (WordSeries ι ℤ_[p])) (hM : IsClosed (M : Set (WordSeries ι ℤ_[p])))
    (h : ∀ γ, (ρ γ : WordSeries ι ℤ_[p]) ∈ M) (a : WordSeries ι ℤ_[p]) : a ∈ M := by
  set Ψ := hρ.completedGroupAlgebraEquiv hΓ
  let M' := M.comap Ψ.toLinearMap
  have hM' : IsClosed (M' : Set (completedGroupAlgebra ℤ_[p] Γ)) :=
    hM.preimage (continuous_completedGroupAlgebraHom hρ)
  have hspan : Submodule.span ℤ_[p] (Set.range (of ℤ_[p] Γ)) ≤ M' :=
    Submodule.span_le.2 (by
      rintro _ ⟨γ, rfl⟩
      change Ψ (of ℤ_[p] Γ γ) ∈ M
      rw [IsMagnusEmbedding.completedGroupAlgebraEquiv_of]
      exact h γ)
  have hall : ∀ y, y ∈ M' := fun y ↦ by
    have hy : y ∈ closure (Submodule.span ℤ_[p] (Set.range (of ℤ_[p] Γ)) :
        Set (completedGroupAlgebra ℤ_[p] Γ)) := by
      rw [(TauCeti.completedGroupAlgebra.dense_span_range_of ℤ_[p] Γ).closure_eq]
      trivial
    exact hM'.closure_subset_iff.2 (fun z hz ↦ hspan hz) hy
  have := hall (Ψ.symm a)
  change Ψ (Ψ.symm a) ∈ M at this
  rwa [AlgEquiv.apply_symm_apply] at this

/-- The elements `a` with `F a - a ∈ I`, for a continuous `ℤ_[p]`-linear map `F` and a closed
ideal `I`, form a closed `ℤ_[p]`-submodule. -/
private theorem isClosed_setOf_sub_mem {F : WordSeries ι ℤ_[p] →ₗ[ℤ_[p]] WordSeries ι ℤ_[p]}
    (hF : Continuous F) {I : Ideal (WordSeries ι ℤ_[p])}
    (hI : IsClosed (I : Set (WordSeries ι ℤ_[p]))) :
    IsClosed (((I.restrictScalars ℤ_[p]).comap (F - LinearMap.id)) :
      Set (WordSeries ι ℤ_[p])) :=
  hI.preimage (hF.sub continuous_id)

variable (q : Γ →ₜ* Q) {n : ℕ}
  (hker : ∀ k, q k = 1 → (ρ k : WordSeries ι ℤ_[p]) - 1 ∈ filtration n)

omit [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ] [T2Space Q] in
include hker in
/-- If `ρ` sends the kernel of `q` into `1 + filtration n` (`hker`), elements of `Γ` with the same
image under `q` have images under `ρ` congruent modulo `filtration n`. -/
theorem sub_mem_filtration_of_apply_eq {γ γ' : Γ} (h : q γ = q γ') :
    (ρ γ : WordSeries ι ℤ_[p]) - ρ γ' ∈ filtration n := by
  have hk := hker (γ'⁻¹ * γ) (by rw [map_mul, map_inv, h, inv_mul_cancel])
  have e : (ρ γ : WordSeries ι ℤ_[p]) - ρ γ' =
      ρ γ' * ((ρ (γ'⁻¹ * γ) : WordSeries ι ℤ_[p]) - 1) := by
    rw [mul_sub, mul_one, ← Units.val_mul, ← map_mul, mul_inv_cancel_left]
  rw [e]
  exact Ideal.mul_mem_left _ _ hk

variable (hρ : IsMagnusEmbedding ρ) (hΓ : IsProP p Γ) (hq : Function.Surjective q)

include hker hρ hΓ hq in
/-- Let `ρ` be an abstract Magnus embedding of a pro-`p` group `Γ`, `q : Γ →ₜ* Q` a continuous
surjection onto a Hausdorff group whose kernel `ρ` sends into `1 + filtration n` (`hker`), and `g` a
continuous endomorphism of `Q`. Then a continuous homomorphism of `ℤ_[p]`-algebras `F` of the word
series realizes `g` modulo `filtration n`: `F (ρ γ) - ρ γ' ∈ filtration n` whenever
`q γ' = g (q γ)`. -/
theorem exists_algHom_sub_mem_filtration (g : Q →ₜ* Q) :
    ∃ F : WordSeries ι ℤ_[p] →ₐ[ℤ_[p]] WordSeries ι ℤ_[p], Continuous F ∧
      ∀ γ γ' : Γ, q γ' = g (q γ) → F (ρ γ) - ρ γ' ∈ filtration n := by
  classical
  obtain ⟨τ, hτ, hτl⟩ := hρ.exists_generators
  obtain ⟨s, hs, hsq, hs1⟩ :=
    (q : Γ →* Q).exists_continuous_section_of_surjective q.continuous hq
  have hsq' : ∀ y, q (s y) = y := hsq
  -- the lifts of the images of the generators
  have hc : Continuous fun γ ↦ s (g (q γ)) := hs.comp (g.continuous.comp q.continuous)
  have hτ' : Tendsto (fun x ↦ s (g (q (τ x)))) cofinite (𝓝 1) := by
    have h := (hc.tendsto 1).comp hτ
    rwa [Function.comp_def, map_one, map_one, hs1] at h
  -- the automorphism `S` sending `X x` to `ρ (τ x) - 1`, and its inverse
  set S := (completedGroupAlgebraHom hρ).comp (magnusSubst hΓ hτ)
  have hSc : Continuous S :=
    (continuous_completedGroupAlgebraHom hρ).comp (continuous_magnusSubst hΓ hτ)
  set Se := AlgEquiv.ofBijective S (bijective_comp_magnusSubst hρ hΓ hτ hτl)
  have hSe : Continuous Se.symm :=
    hSc.continuous_symm_of_equiv_compact_to_t2 (f := Se.toEquiv)
  have hS1 : ∀ x, Se.symm (ρ (τ x)) = 1 + X x := fun x ↦ by
    rw [AlgEquiv.symm_apply_eq]
    change ((ρ (τ x) : (WordSeries ι ℤ_[p])ˣ) : WordSeries ι ℤ_[p]) =
      completedGroupAlgebraHom hρ (magnusSubst hΓ hτ (1 + X x))
    rw [magnusSubst_one_add_X, completedGroupAlgebraHom_of]
  -- the homomorphism `T` sending `X x` to `ρ (s (g (q (τ x)))) - 1`
  set T := (completedGroupAlgebraHom hρ).comp (magnusSubst hΓ hτ')
  have hTc : Continuous T :=
    (continuous_completedGroupAlgebraHom hρ).comp (continuous_magnusSubst hΓ hτ')
  set F := T.comp (Se.symm : WordSeries ι ℤ_[p] →ₐ[ℤ_[p]] WordSeries ι ℤ_[p])
  have hFc : Continuous F := hTc.comp hSe
  have hFτ : ∀ x, F (ρ (τ x)) = ρ (s (g (q (τ x)))) := fun x ↦ by
    change T (Se.symm (ρ (τ x))) = _
    rw [hS1, AlgHom.comp_apply, magnusSubst_one_add_X, completedGroupAlgebraHom_of]
  -- the closed subgroup of the elements realized by `F`
  have hcong : ∀ {γ γ' : Γ}, q γ = q γ' → (ρ γ : WordSeries ι ℤ_[p]) - ρ γ' ∈ filtration n :=
    fun h ↦ sub_mem_filtration_of_apply_eq q hker h
  let E : Subgroup Γ :=
    { carrier := {γ | F (ρ γ) - ρ (s (g (q γ))) ∈ filtration n}
      one_mem' := by
        change F ((ρ 1 : (WordSeries ι ℤ_[p])ˣ) : WordSeries ι ℤ_[p]) -
          ((ρ (s (g (q 1))) : (WordSeries ι ℤ_[p])ˣ) : WordSeries ι ℤ_[p]) ∈ filtration n
        simp only [map_one, hs1, Units.val_one, sub_self]
        exact zero_mem _
      mul_mem' := by
        intro a b ha hb
        change F (ρ (a * b) : WordSeries ι ℤ_[p]) - ρ (s (g (q (a * b)))) ∈ filtration n
        have h₁ := mul_sub_mul_mem_of_sub_mem ha hb
        have h₂ := hcong (γ := s (g (q a)) * s (g (q b))) (γ' := s (g (q (a * b))))
          (by rw [map_mul, hsq', hsq', hsq', map_mul, map_mul])
        rw [map_mul, Units.val_mul, map_mul]
        rw [map_mul, Units.val_mul] at h₂
        have := add_mem h₁ h₂
        rwa [sub_add_sub_cancel] at this
      inv_mem' := by
        intro a ha
        change F (ρ a⁻¹ : WordSeries ι ℤ_[p]) - ρ (s (g (q a⁻¹))) ∈ filtration n
        have hu : ((Units.map (F : WordSeries ι ℤ_[p] →* WordSeries ι ℤ_[p]) (ρ a) :
            (WordSeries ι ℤ_[p])ˣ) : WordSeries ι ℤ_[p]) - ρ (s (g (q a))) ∈ filtration n := ha
        have h₁ := units_inv_sub_mem_of_sub_mem hu
        have h₂ := hcong (γ := (s (g (q a)))⁻¹) (γ' := s (g (q a⁻¹)))
          (by rw [map_inv, hsq', hsq', map_inv, map_inv])
        have e₁ : (Units.map (F : WordSeries ι ℤ_[p] →* WordSeries ι ℤ_[p]) (ρ a))⁻¹ =
            Units.map (F : WordSeries ι ℤ_[p] →* WordSeries ι ℤ_[p]) (ρ a⁻¹) := by
          rw [map_inv, map_inv]
        rw [e₁, ← map_inv ρ] at h₁
        have := add_mem h₁ h₂
        rwa [sub_add_sub_cancel] at this }
  have hEc : IsClosed (E : Set Γ) :=
    (TauCeti.WordSeries.WithPiTopology.isClosed_filtration n).preimage
      ((hFc.comp hρ.continuous).sub (hρ.continuous.comp hc))
  have hτE : Set.range τ ⊆ E := by
    rintro _ ⟨x, rfl⟩
    change F (ρ (τ x)) - ρ (s (g (q (τ x)))) ∈ filtration n
    rw [hFτ, sub_self]
    exact zero_mem _
  have htop := hρ.topologicalClosure_closure_eq_top hΓ fun x ↦
    magnusLinearModP_eq_single_of_magnusLinear_eq hρ.constantCoeff_eq_one (hτl x)
  have hE : ∀ γ, γ ∈ E := fun γ ↦
    Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le E).2 hτE) hEc
      (htop ▸ Subgroup.mem_top γ)
  refine ⟨F, hFc, fun γ γ' hγ ↦ ?_⟩
  have h₁ : F (ρ γ) - ρ (s (g (q γ))) ∈ filtration n := hE γ
  have h := add_mem h₁ (hcong (γ := s (g (q γ))) (γ' := γ') (by rw [hsq', hγ]))
  rwa [sub_add_sub_cancel] at h

omit [T2Space Q] in
include hρ hΓ in
/-- Let `ρ` be an abstract Magnus embedding of a pro-`p` group `Γ`, `1 ≤ n`, and `F` a continuous
homomorphism of `ℤ_[p]`-algebras of the word series that sends each `ρ γ` to an element congruent
modulo `filtration n` to some `ρ γ'` (`hF`). Then `F` keeps every `filtration m`: it moves each
element by an element of `filtration 1`, so it sends the letters into `filtration 1`. -/
theorem apply_mem_filtration_of_forall_sub_mem (hn : 1 ≤ n)
    {F : WordSeries ι ℤ_[p] →ₐ[ℤ_[p]] WordSeries ι ℤ_[p]} (hFc : Continuous F)
    (hF : ∀ γ, ∃ γ', F (ρ γ) - ρ γ' ∈ filtration n) {m : ℕ} {f : WordSeries ι ℤ_[p]}
    (hf : f ∈ filtration m) : F f ∈ filtration m := by
  have hsub : ∀ a, F a - a ∈ filtration 1 := mem_of_isClosed_of_forall_magnusEmbedding hρ hΓ
    ((Submodule.restrictScalars ℤ_[p] (filtration 1)).comap (F.toLinearMap - LinearMap.id))
    (isClosed_setOf_sub_mem hFc (TauCeti.WordSeries.WithPiTopology.isClosed_filtration 1))
    fun γ ↦ by
      obtain ⟨γ', hγ'⟩ := hF γ
      change F (ρ γ) - ρ γ ∈ filtration 1
      have h₁ : (ρ γ' : WordSeries ι ℤ_[p]) - 1 ∈ filtration 1 := by
        rw [TauCeti.WordSeries.mem_filtration_one_iff, map_sub, hρ.constantCoeff_eq_one,
          map_one, sub_self]
      have h₂ : (ρ γ : WordSeries ι ℤ_[p]) - 1 ∈ filtration 1 := by
        rw [TauCeti.WordSeries.mem_filtration_one_iff, map_sub, hρ.constantCoeff_eq_one,
          map_one, sub_self]
      have e : F (ρ γ) - ρ γ = (F (ρ γ) - ρ γ') + ((ρ γ' : WordSeries ι ℤ_[p]) - 1) -
          ((ρ γ : WordSeries ι ℤ_[p]) - 1) := by abel
      rw [e]
      exact sub_mem (add_mem (TauCeti.WordSeries.filtration_antitone hn hγ') h₁) h₂
  refine TauCeti.WordSeries.WithPiTopology.apply_mem_filtration_of_continuous
    (φ := F.toRingHom) hFc
    (fun r ↦ by rw [← TauCeti.WordSeries.algebraMap_eq_C]; exact F.commutes r) (fun x ↦ ?_) hf
  have h := add_mem (hsub (X x)) (show (X x : WordSeries ι ℤ_[p]) ∈ filtration 1 by
    rw [TauCeti.WordSeries.mem_filtration_one_iff, TauCeti.WordSeries.constantCoeff_X])
  rwa [sub_add_cancel] at h

include hker hρ hΓ hq in
/-- Under the hypotheses of `LocalFieldReconstruction.exists_algHom_sub_mem_filtration`, with
`2 ≤ n`, an automorphism `g` of `Q` is realized modulo `filtration n` by a continuous automorphism
of `ℤ_[p]`-algebras `F` of the word series: `F (ρ γ) - ρ γ' ∈ filtration n` whenever
`q γ' = g (q γ)`. The realizations `F` of `g` and `F'` of `g⁻¹` compose to endomorphisms moving
each `ρ γ`, hence each element, by an element of `filtration n`, so they are bijective by the
automorphism criterion. -/
theorem exists_algEquiv_sub_mem_filtration (hn : 2 ≤ n) (g : Q ≃ₜ* Q) :
    ∃ F : WordSeries ι ℤ_[p] ≃ₐ[ℤ_[p]] WordSeries ι ℤ_[p], Continuous F ∧
      ∀ γ γ' : Γ, q γ' = g (q γ) → F (ρ γ) - ρ γ' ∈ filtration n := by
  obtain ⟨F, hFc, hF⟩ := exists_algHom_sub_mem_filtration q hker hρ hΓ hq g.toContinuousMonoidHom
  obtain ⟨F', hF'c, hF'⟩ :=
    exists_algHom_sub_mem_filtration q hker hρ hΓ hq g.symm.toContinuousMonoidHom
  have hcong : ∀ {γ γ' : Γ}, q γ = q γ' → (ρ γ : WordSeries ι ℤ_[p]) - ρ γ' ∈ filtration n :=
    fun h ↦ sub_mem_filtration_of_apply_eq q hker h
  -- each realization moves `ρ γ` to an element congruent to some `ρ γ'`
  have hex : ∀ (G : Q →ₜ* Q) (Φ : WordSeries ι ℤ_[p] →ₐ[ℤ_[p]] WordSeries ι ℤ_[p]),
      (∀ γ γ' : Γ, q γ' = G (q γ) → Φ (ρ γ) - ρ γ' ∈ filtration n) →
        ∀ γ, ∃ γ', Φ (ρ γ) - ρ γ' ∈ filtration n := fun G Φ hΦ γ ↦ by
    obtain ⟨γ', hγ'⟩ := hq (G (q γ))
    exact ⟨γ', hΦ γ γ' hγ'⟩
  have hmem : ∀ (Φ : WordSeries ι ℤ_[p] →ₐ[ℤ_[p]] WordSeries ι ℤ_[p]), Continuous Φ →
      (∀ γ, ∃ γ', Φ (ρ γ) - ρ γ' ∈ filtration n) → ∀ {f}, f ∈ filtration n →
        Φ f ∈ filtration n := fun Φ hΦc hΦ _ hf ↦
    apply_mem_filtration_of_forall_sub_mem hρ hΓ (by omega) hΦc hΦ hf
  -- the composite of two realizations of mutually inverse automorphisms is bijective
  have hbij : ∀ (G₁ G₂ : Q →ₜ* Q) (Φ₁ Φ₂ : WordSeries ι ℤ_[p] →ₐ[ℤ_[p]] WordSeries ι ℤ_[p]),
      (∀ y, G₁ (G₂ y) = y) → Continuous Φ₁ → Continuous Φ₂ →
      (∀ γ γ' : Γ, q γ' = G₁ (q γ) → Φ₁ (ρ γ) - ρ γ' ∈ filtration n) →
      (∀ γ γ' : Γ, q γ' = G₂ (q γ) → Φ₂ (ρ γ) - ρ γ' ∈ filtration n) →
        Function.Bijective (Φ₁.comp Φ₂) := by
    intro G₁ G₂ Φ₁ Φ₂ hG hΦ₁c hΦ₂c hΦ₁ hΦ₂
    have hsub : ∀ a, (Φ₁.comp Φ₂) a - a ∈ filtration n :=
      mem_of_isClosed_of_forall_magnusEmbedding hρ hΓ
        ((Submodule.restrictScalars ℤ_[p] (filtration n)).comap
          ((Φ₁.comp Φ₂).toLinearMap - LinearMap.id))
        (isClosed_setOf_sub_mem (hΦ₁c.comp hΦ₂c)
          (TauCeti.WordSeries.WithPiTopology.isClosed_filtration n))
        fun γ ↦ by
          change Φ₁ (Φ₂ (ρ γ)) - ρ γ ∈ filtration n
          obtain ⟨γ₁, hγ₁⟩ := hq (G₂ (q γ))
          have h₁ : Φ₁ (Φ₂ (ρ γ) - ρ γ₁) ∈ filtration n :=
            hmem Φ₁ hΦ₁c (hex G₁ Φ₁ hΦ₁) (hΦ₂ γ γ₁ hγ₁)
          have h₂ := hΦ₁ γ₁ γ (by rw [hγ₁, hG])
          rw [map_sub] at h₁
          have := add_mem h₁ h₂
          rwa [sub_add_sub_cancel] at this
    exact TauCeti.WordSeries.WithPiTopology.bijective_of_sub_mem_filtration_two
      (φ := (Φ₁.comp Φ₂).toRingHom) (hΦ₁c.comp hΦ₂c)
      (fun r ↦ by rw [← TauCeti.WordSeries.algebraMap_eq_C]; exact (Φ₁.comp Φ₂).commutes r)
      fun x ↦ TauCeti.WordSeries.filtration_antitone hn (hsub (X x))
  have h₁ := hbij g.toContinuousMonoidHom g.symm.toContinuousMonoidHom F F'
    (fun y ↦ g.apply_symm_apply y) hFc hF'c hF hF'
  have h₂ := hbij g.symm.toContinuousMonoidHom g.toContinuousMonoidHom F' F
    (fun y ↦ g.symm_apply_apply y) hF'c hFc hF' hF
  refine ⟨AlgEquiv.ofBijective F ⟨fun a b hab ↦ h₂.1 (by
    change F' (F a) = F' (F b)
    rw [hab]), fun y ↦ ?_⟩, hFc, hF⟩
  obtain ⟨a, ha⟩ := h₁.2 y
  exact ⟨F' a, ha⟩

end Realization

end LocalFieldReconstruction
