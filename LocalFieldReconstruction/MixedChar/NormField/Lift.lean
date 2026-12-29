module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.Reduction.MaximalPExtensionTransport
public import LocalFieldReconstruction.LocalField.FieldIsomorphism
public import LocalFieldReconstruction.MixedChar.NormField.AlgClosure
public import LocalFieldReconstruction.MixedChar.NormField.Filtration
public import LocalFieldReconstruction.MixedChar.RigidityCharP
public import LocalFieldReconstruction.MixedChar.Tilt.Extend

/-!
# Lifting an isomorphism of the fields of norms to the absolute Galois groups

Let `D₀`, `D₁` be upper towers of `p`-adic fields `K₀`, `K₁`, and `g` an isomorphism of the
maximal pro-`p` quotients of `K₀` and `K₁` matching the images of the groups `⨅ n, D₀.H n` and
`⨅ n, D₁.H n` of the towers, which induces an isomorphism `g'` of the maximal pro-`p` quotients
of the fields of norms. Suppose `g'` is conjugation by an isomorphism `θ` of the algebraic
closures of the fields of norms, extending an isomorphism `f` of the fields of norms, as the
pro-`p` theorem in characteristic `p` provides. This file lifts `g` to an isomorphism
`α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁` with
`θ ∘ D₀.algClosureAct τ = D₁.algClosureAct (α τ) ∘ θ`, and transports `θ` to an isomorphism
`algClosureRingEquiv D₀ D₁ θ` of the algebraic closures of the fields of norms inside the tilt
field, which preserves the closed unit ball and intertwines the Galois actions of `τ` and `α τ`:
the input of `LocalFieldReconstruction.MixedChar.extendPreTilt`.

The lift `α τ` of `τ` is unique by faithfulness of the actions; it exists by rigidity in
characteristic `p`
(`LocalFieldReconstruction.MixedChar.eq_of_forall_commute_maximalPExtension_of_charP`): for a
lift `τ'` of `g τ`, the composite of `θ.symm`, `D₀.algClosureAct τ`, `θ` and
`D₁.algClosureAct τ'⁻¹` commutes with the Galois group of the field of norms of `D₁` on its maximal
`p`-extension, so is trivial there.

## Main definitions

* `LocalFieldReconstruction.MixedChar.NormFieldData.algClosureRingEquiv`: the isomorphism of the
  algebraic closures of the fields of norms inside the tilt field induced by `θ`.

## Main statements

* `LocalFieldReconstruction.MixedChar.exists_apply_eq_of_conj`: the lift of one element, in an
  abstract setting.
* `LocalFieldReconstruction.MixedChar.exists_mulEquiv_apply_eq_of_conj`: the isomorphism `α` of
  the groups, in an abstract setting.
* `LocalFieldReconstruction.MixedChar.NormFieldData.norm_algClosureRingEquiv_le_one_iff`,
  `LocalFieldReconstruction.MixedChar.NormFieldData.coe_algClosureRingEquiv_tiltGalois`: the
  isomorphism of the algebraic closures preserves the closed unit ball and is equivariant.
* `LocalFieldReconstruction.MixedChar.NormFieldData.exists_continuousMulEquiv_algClosureAct`: the
  lift `α`, an isomorphism of topological groups, with all of the above.

## Implementation notes

* The group theory and the rigidity are done for abstract groups acting on algebraic closures of
  abstract fields, and specialised: instance search on the subfield `D.normField ⊤` of the tilt
  field is slow.
* The isomorphism `algClosureRingEquiv D₀ D₁ θ` is stated between the subfields
  `D₀.algClosure.toSubfield` and `D₁.algClosure.toSubfield` of the tilt field, as
  `LocalFieldReconstruction.MixedChar.extendPreTilt` takes them.
* Continuity of `α` is read through the closed embeddings
  `LocalFieldReconstruction.MixedChar.NormFieldData.isClosedEmbedding_tiltGalois_algClosure`,
  `algClosureRingEquiv D₀ D₁ θ` being uniformly continuous as it preserves the closed unit ball.
-/

@[expose] public section

open TauCeti TauCeti.Perfectoid IntermediateField

namespace LocalFieldReconstruction.MixedChar

section Abstract

/-- An action by ring automorphisms composes as the group multiplies. -/
theorem monoidHom_apply_apply {G R : Type*} [Group G] [Field R] (ρ : G →* (R ≃+* R)) (a b : G)
    (x : R) : ρ a (ρ b x) = ρ (a * b) x := by
  rw [map_mul, RingAut.mul_apply]

variable {E Ω : Type*} [Field E] [Field Ω] [Algebra E Ω]

/-- A ring automorphism `ν` of an `E`-algebra `Ω` which, as does its inverse, maps the image of
`E` into itself, restricts to a ring automorphism of `E`. -/
theorem exists_ringEquiv_apply_algebraMap (ν : Ω ≃+* Ω)
    (h : ∀ e, ∃ e', ν (algebraMap E Ω e) = algebraMap E Ω e')
    (h' : ∀ e, ∃ e', ν.symm (algebraMap E Ω e) = algebraMap E Ω e') :
    ∃ φ : E ≃+* E, ∀ e, ν (algebraMap E Ω e) = algebraMap E Ω (φ e) := by
  choose φ hφ using h
  choose ψ hψ using h'
  have hinj := (algebraMap E Ω).injective
  refine ⟨{ toFun := φ
            invFun := ψ
            left_inv := fun e ↦ hinj ?_
            right_inv := fun e ↦ hinj ?_
            map_mul' := fun a b ↦ hinj ?_
            map_add' := fun a b ↦ hinj ?_ }, hφ⟩
  · rw [← hψ, ← hφ, RingEquiv.symm_apply_apply]
  · rw [← hφ, ← hψ, RingEquiv.apply_symm_apply]
  · rw [map_mul, ← hφ, ← hφ, ← hφ, map_mul, map_mul]
  · rw [map_add, ← hφ, ← hφ, ← hφ, map_add, map_add]

/-- For an action `ρ` of a group `G` on an `E`-algebra `Ω` by ring automorphisms mapping the image
of `E` into itself, each `ρ σ` restricts to a ring automorphism of `E`. -/
theorem exists_ringEquiv_apply_algebraMap_of_monoidHom {G : Type*} [Group G] (ρ : G →* (Ω ≃+* Ω))
    (hρ : ∀ σ e, ∃ e', ρ σ (algebraMap E Ω e) = algebraMap E Ω e') (σ : G) :
    ∃ φ : E ≃+* E, ∀ e, ρ σ (algebraMap E Ω e) = algebraMap E Ω (φ e) :=
  exists_ringEquiv_apply_algebraMap _ (hρ σ) fun e ↦ by
    obtain ⟨e', h⟩ := hρ σ⁻¹ e
    exact ⟨e', by rw [← h, map_inv]; rfl⟩

end Abstract

section Core

variable {G₀ G₁ : Type*} [Group G₀] [Group G₁] {E₀ E₁ : Type*} [Field E₀] [Field E₁]
  {L₀ P₀ : Subgroup G₀} {L₁ P₁ : Subgroup G₁} [P₀.Normal] [P₁.Normal]
  {ρ₀ : G₀ →* (AlgebraicClosure E₀ ≃+* AlgebraicClosure E₀)}
  {ρ₁ : G₁ →* (AlgebraicClosure E₁ ≃+* AlgebraicClosure E₁)}
  {f : E₀ ≃+* E₁} {θ : AlgebraicClosure E₀ ≃+* AlgebraicClosure E₁}

/-- **Lifting along conjugation.** Let `ρ₀`, `ρ₁` be actions of groups `G₀`, `G₁` on algebraic
closures of fields `E₀`, `E₁` (with `E₁` a local field of characteristic `p`) by ring
automorphisms preserving the images of `E₀`, `E₁`, and `θ` an isomorphism of the algebraic
closures extending an isomorphism `f` of the fields. Let `L₀`, `P₀` be subgroups of `G₀` and
`L₁`, `P₁` of `G₁`, with `L₀`, `P₀`, `P₁` normal and `P₁ ≤ L₁`, `β : L₀ ≃* L₁` with
`θ ∘ ρ₀ σ = ρ₁ (β σ) ∘ θ`, `g : G₀ ⧸ P₀ →* G₁ ⧸ P₁` compatible with `β`, and
`γ₁ : L₁ ≃* Field.absoluteGaloisGroup E₁` through which `ρ₁` is the Galois action on `L₁`,
matching `P₁` with `proPKernel E₁ p`. Then for every `τ : G₀` some `τ'' : G₁` acts as
`θ ∘ ρ₀ τ ∘ θ.symm`, with class `g τ` modulo `P₁`.

For `τ'` a lift of `g τ`, the automorphism `μ := ρ₁ τ'⁻¹ ∘ θ ∘ ρ₀ τ ∘ θ.symm` preserves
`maximalPExtension E₁ p` and commutes there with every `galoisAut γ` (conjugating `ρ₁ σ'` into
`ρ₁ σ'` up to an element of `P₁`), so is the identity on it
(`LocalFieldReconstruction.MixedChar.eq_of_forall_commute_maximalPExtension_of_charP`): it is the
Galois action of an element of `proPKernel E₁ p`, that is of `ρ₁ h` with `h ∈ P₁`, and
`τ'' := τ' * h`. -/
theorem exists_apply_eq_of_conj [ValuativeRel E₁] [TopologicalSpace E₁]
    [IsNonarchimedeanLocalField E₁] (p : ℕ) [Fact p.Prime] [CharP E₁ p] (hL₀ : L₀.Normal)
    (hPL₁ : P₁ ≤ L₁)
    (hρ₀ : ∀ σ e, ∃ e', ρ₀ σ (algebraMap E₀ _ e) = algebraMap E₀ _ e')
    (hρ₁ : ∀ σ e, ∃ e', ρ₁ σ (algebraMap E₁ _ e) = algebraMap E₁ _ e')
    (hθ : ∀ a, θ (algebraMap E₀ _ a) = algebraMap E₁ _ (f a))
    (β : L₀ ≃* L₁) (hβ : ∀ (σ : L₀) x, θ (ρ₀ σ x) = ρ₁ (β σ) (θ x))
    (g : G₀ ⧸ P₀ →* G₁ ⧸ P₁)
    (hβg : ∀ σ : L₀, (QuotientGroup.mk (β σ : G₁) : G₁ ⧸ P₁) = g (σ : G₀))
    (γ₁ : L₁ ≃* Field.absoluteGaloisGroup E₁) (hγ₁ : ∀ (σ : L₁) x, ρ₁ σ x = galoisAut (γ₁ σ) x)
    (hγ₁P : ∀ σ, γ₁ σ ∈ proPKernel E₁ p ↔ (σ : G₁) ∈ P₁) (τ : G₀) :
    ∃ τ'' : G₁, (∀ x, ρ₁ τ'' (θ x) = θ (ρ₀ τ x)) ∧ (QuotientGroup.mk τ'' : G₁ ⧸ P₁) = g τ := by
  obtain ⟨τ', hτ'⟩ := QuotientGroup.mk_surjective (g τ)
  set μ : AlgebraicClosure E₁ ≃+* AlgebraicClosure E₁ :=
    (θ.symm.trans (ρ₀ τ)).trans (θ.trans (ρ₁ τ'⁻¹))
  have hμ (y) : μ y = ρ₁ τ'⁻¹ (θ (ρ₀ τ (θ.symm y))) := rfl
  -- step 1: `μ` is semilinear over a ring automorphism of `E₁`, so preserves the maximal
  -- `p`-extension
  obtain ⟨φ₀, hφ₀⟩ := exists_ringEquiv_apply_algebraMap_of_monoidHom ρ₀ hρ₀ τ
  obtain ⟨φ₁, hφ₁⟩ := exists_ringEquiv_apply_algebraMap_of_monoidHom ρ₁ hρ₁ τ'⁻¹
  have hμf (a : E₁) : μ (algebraMap E₁ _ a) =
      algebraMap E₁ _ ((((f.symm.trans φ₀).trans f).trans φ₁) a) := by
    rw [hμ, symm_apply_algebraMap hθ, hφ₀, hθ, hφ₁]
    rfl
  have hM (x : AlgebraicClosure E₁) :
      x ∈ maximalPExtension E₁ p ↔ μ x ∈ maximalPExtension E₁ p :=
    (apply_mem_maximalPExtension_iff hμf).symm
  -- step 2: `μ` conjugates `ρ₁ σ'` into `ρ₁ (σ' * h)` with `h ∈ P₁`
  have hβ' (σ' : L₁) (y) : θ.symm (ρ₁ σ' y) = ρ₀ (β.symm σ') (θ.symm y) := by
    rw [θ.symm_apply_eq, hβ, MulEquiv.apply_symm_apply, θ.apply_symm_apply]
  have hconj (σ' : L₁) (x : AlgebraicClosure E₁) (hx : x ∈ maximalPExtension E₁ p) :
      μ (ρ₁ σ' x) = ρ₁ σ' (μ x) := by
    set s := β.symm σ'
    set t : L₀ := ⟨τ * s * τ⁻¹, hL₀.conj_mem _ s.property τ⟩
    set u : G₁ := τ'⁻¹ * (β t : G₁) * τ'
    have hu : (QuotientGroup.mk (σ' : G₁) : G₁ ⧸ P₁) = QuotientGroup.mk u := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hτ', hβg t]
      rw [show ((t : G₀) : G₀ ⧸ P₀) = (τ : G₀ ⧸ P₀) * (s : G₀) * (τ : G₀ ⧸ P₀)⁻¹ from rfl,
        map_mul, map_mul, map_inv, ← hβg s, MulEquiv.apply_symm_apply]
      group
    have hh : (σ' : G₁)⁻¹ * u ∈ P₁ := QuotientGroup.eq.1 hu
    have hfix : ρ₁ ((σ' : G₁)⁻¹ * u) (μ x) = μ x := by
      rw [show ρ₁ ((σ' : G₁)⁻¹ * u) = ρ₁ ((⟨_, hPL₁ hh⟩ : L₁) : G₁) from rfl, hγ₁]
      exact (mem_maximalPExtension_iff.1 ((hM x).1 hx)).2 _ ((hγ₁P _).2 hh)
    calc μ (ρ₁ σ' x) = ρ₁ τ'⁻¹ (θ (ρ₀ τ (ρ₀ s (θ.symm x)))) := by rw [hμ, hβ']
      _ = ρ₁ τ'⁻¹ (θ (ρ₀ t (ρ₀ τ (θ.symm x)))) := by
        rw [monoidHom_apply_apply, monoidHom_apply_apply]
        congr 3
        simp [t]
      _ = ρ₁ u (μ x) := by
        rw [hβ, monoidHom_apply_apply, hμ, monoidHom_apply_apply]
        congr 2
        simp [u]
      _ = ρ₁ σ' (μ x) := by
        conv_rhs => rw [← hfix]
        rw [monoidHom_apply_apply, mul_inv_cancel_left]
  have hcomm (γ : Field.absoluteGaloisGroup E₁) (x) (hx : x ∈ maximalPExtension E₁ p) :
      μ (galoisAut γ x) = galoisAut γ (μ x) := by
    rw [← γ₁.apply_symm_apply γ, ← hγ₁, ← hγ₁, hconj _ x hx]
  -- step 3: by rigidity, `μ` is the identity on the maximal `p`-extension, hence an element of
  -- the pro-`p` kernel of `E₁`
  have hid := eq_of_forall_commute_maximalPExtension_of_charP E₁ p μ hM hcomm
  let γ : Field.absoluteGaloisGroup E₁ :=
    AlgEquiv.ofCommutes (e := μ) fun a ↦ hid _ (IntermediateField.algebraMap_mem _ a)
  have hγ (y) : galoisAut γ y = μ y := rfl
  have hγP : γ ∈ proPKernel E₁ p := by
    rw [← fixingSubgroup_maximalPExtension E₁ p]
    exact (mem_fixingSubgroup_iff _ _).2 fun x hx ↦ hid x hx
  set h := γ₁.symm γ
  have hhP : (h : G₁) ∈ P₁ := (hγ₁P h).1 (by rwa [MulEquiv.apply_symm_apply])
  refine ⟨τ' * h, fun x ↦ ?_, ?_⟩
  · rw [← monoidHom_apply_apply, hγ₁, MulEquiv.apply_symm_apply, hγ, hμ, θ.symm_apply_apply,
      monoidHom_apply_apply, mul_inv_cancel, map_one, RingAut.one_apply]
  · rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 hhP, mul_one, hτ']

end Core

section Equiv

variable {G₀ G₁ Ω₀ Ω₁ : Type*} [Group G₀] [Group G₁] [Field Ω₀] [Field Ω₁]
  {ρ₀ : G₀ →* (Ω₀ ≃+* Ω₀)} {ρ₁ : G₁ →* (Ω₁ ≃+* Ω₁)} {θ : Ω₀ ≃+* Ω₁}

/-- For a faithful action `ρ₁`, at most one element `τ'` acts as `θ ∘ ρ₀ τ ∘ θ.symm`. -/
theorem eq_of_forall_apply_eq (hρ₁ : Function.Injective ρ₁) {τ : G₀} {a b : G₁}
    (ha : ∀ x, ρ₁ a (θ x) = θ (ρ₀ τ x)) (hb : ∀ x, ρ₁ b (θ x) = θ (ρ₀ τ x)) : a = b :=
  hρ₁ <| RingEquiv.ext fun y ↦ by rw [← θ.apply_symm_apply y, ha, hb]

/-- Let `ρ₀`, `ρ₁` be faithful actions of groups `G₀`, `G₁` on fields `Ω₀`, `Ω₁`, and `θ` an
isomorphism of the fields such that each `θ ∘ ρ₀ τ ∘ θ.symm` is some `ρ₁ τ'`, and each
`θ.symm ∘ ρ₁ τ' ∘ θ` some `ρ₀ τ`. Then `τ ↦ τ'` is an isomorphism `α : G₀ ≃* G₁`. -/
theorem exists_mulEquiv_of_forall_exists (hρ₀ : Function.Injective ρ₀)
    (hρ₁ : Function.Injective ρ₁) (h₀₁ : ∀ τ, ∃ τ', ∀ x, ρ₁ τ' (θ x) = θ (ρ₀ τ x))
    (h₁₀ : ∀ τ', ∃ τ, ∀ y, ρ₀ τ (θ.symm y) = θ.symm (ρ₁ τ' y)) :
    ∃ α : G₀ ≃* G₁, ∀ τ x, ρ₁ (α τ) (θ x) = θ (ρ₀ τ x) := by
  choose a ha using h₀₁
  let α : G₀ →* G₁ :=
    { toFun := a
      map_one' := eq_of_forall_apply_eq hρ₁ (ha 1) fun x ↦ by
        rw [map_one, map_one, RingAut.one_apply, RingAut.one_apply]
      map_mul' := fun σ τ ↦ eq_of_forall_apply_eq hρ₁ (ha (σ * τ)) fun x ↦ by
        rw [← monoidHom_apply_apply ρ₁, ha, ha, monoidHom_apply_apply ρ₀] }
  have hinj : Function.Injective α := fun σ τ h ↦ hρ₀ <| RingEquiv.ext fun x ↦
    θ.injective <| by
      change a σ = a τ at h
      rw [← ha, ← ha, h]
  have hsurj : Function.Surjective α := fun τ' ↦ by
    obtain ⟨τ, hτ⟩ := h₁₀ τ'
    refine ⟨τ, eq_of_forall_apply_eq hρ₁ (ha τ) fun x ↦ ?_⟩
    have h := hτ (θ x)
    rw [θ.symm_apply_apply, θ.eq_symm_apply] at h
    exact h.symm
  exact ⟨MulEquiv.ofBijective α ⟨hinj, hsurj⟩, ha⟩

end Equiv

section Lift

variable {G₀ G₁ : Type*} [Group G₀] [Group G₁] {E₀ E₁ : Type*} [Field E₀] [Field E₁]
  [ValuativeRel E₀] [TopologicalSpace E₀] [IsNonarchimedeanLocalField E₀]
  [ValuativeRel E₁] [TopologicalSpace E₁] [IsNonarchimedeanLocalField E₁]
  {p : ℕ} [Fact p.Prime] [CharP E₀ p] [CharP E₁ p]
  {L₀ P₀ : Subgroup G₀} {L₁ P₁ : Subgroup G₁} [P₀.Normal] [P₁.Normal]
  {ρ₀ : G₀ →* (AlgebraicClosure E₀ ≃+* AlgebraicClosure E₀)}
  {ρ₁ : G₁ →* (AlgebraicClosure E₁ ≃+* AlgebraicClosure E₁)}
  {γ₀ : L₀ ≃* Field.absoluteGaloisGroup E₀} {γ₁ : L₁ ≃* Field.absoluteGaloisGroup E₁}
  {f : E₀ ≃+* E₁} {θ : AlgebraicClosure E₀ ≃+* AlgebraicClosure E₁}
  {g : G₀ ⧸ P₀ ≃* G₁ ⧸ P₁}
  {g' : Field.absoluteGaloisGroup E₀ ⧸ proPKernel E₀ p →*
    Field.absoluteGaloisGroup E₁ ⧸ proPKernel E₁ p}

/-- **The isomorphism of the groups, abstractly.** In the setting of
`LocalFieldReconstruction.MixedChar.exists_apply_eq_of_conj`, symmetric in the indices `0` and
`1`, with faithful actions `ρ₀`, `ρ₁`, an isomorphism `g : G₀ ⧸ P₀ ≃* G₁ ⧸ P₁` lifting
`L₀` into `L₁`, and `g'` an isomorphism of the maximal pro-`p` quotients of `E₀` and `E₁` which
is conjugation by `θ` and compatible with `g` through `γ₀` and `γ₁`: there is an isomorphism
`α : G₀ ≃* G₁` with `θ ∘ ρ₀ τ = ρ₁ (α τ) ∘ θ`, lifting `g`. The isomorphism `β : L₀ ≃* L₁` is
conjugation by `θ` through `γ₀` and `γ₁`. -/
theorem exists_mulEquiv_apply_eq_of_conj (hL₀ : L₀.Normal) (hL₁ : L₁.Normal) (hPL₀ : P₀ ≤ L₀)
    (hPL₁ : P₁ ≤ L₁) (hρ₀i : Function.Injective ρ₀) (hρ₁i : Function.Injective ρ₁)
    (hρ₀ : ∀ σ e, ∃ e', ρ₀ σ (algebraMap E₀ _ e) = algebraMap E₀ _ e')
    (hρ₁ : ∀ σ e, ∃ e', ρ₁ σ (algebraMap E₁ _ e) = algebraMap E₁ _ e')
    (hγ₀ : ∀ (σ : L₀) x, ρ₀ σ x = galoisAut (γ₀ σ) x)
    (hγ₁ : ∀ (σ : L₁) x, ρ₁ σ x = galoisAut (γ₁ σ) x)
    (hγ₀P : ∀ σ, γ₀ σ ∈ proPKernel E₀ p ↔ (σ : G₀) ∈ P₀)
    (hγ₁P : ∀ σ, γ₁ σ ∈ proPKernel E₁ p ↔ (σ : G₁) ∈ P₁)
    (hθ : ∀ a, θ (algebraMap E₀ _ a) = algebraMap E₁ _ (f a))
    (hA : ∀ σ₀ : L₀, ∃ σ₁ : L₁,
      g (QuotientGroup.mk (σ₀ : G₀)) = (QuotientGroup.mk (σ₁ : G₁) : G₁ ⧸ P₁))
    (hconj : ∀ γ, g' (QuotientGroup.mk γ) = QuotientGroup.mk (conjugate hθ γ))
    (hmk : ∀ (σ₀ : L₀) (σ₁ : L₁),
      g (QuotientGroup.mk (σ₀ : G₀)) = (QuotientGroup.mk (σ₁ : G₁) : G₁ ⧸ P₁) →
        g' (QuotientGroup.mk (γ₀ σ₀)) = QuotientGroup.mk (γ₁ σ₁)) :
    ∃ α : G₀ ≃* G₁, (∀ τ x, ρ₁ (α τ) (θ x) = θ (ρ₀ τ x)) ∧
      ∀ τ, g (QuotientGroup.mk τ) = (QuotientGroup.mk (α τ) : G₁ ⧸ P₁) := by
  -- step 1: the isomorphism `β` of `L₀` with `L₁` given by conjugation by `θ`
  set β : L₀ ≃* L₁ := (γ₀.trans (conjugateEquiv hθ).toMulEquiv).trans γ₁.symm
  have hβ (σ : L₀) : γ₁ (β σ) = conjugate hθ (γ₀ σ) := γ₁.apply_symm_apply _
  have hβρ (σ : L₀) (x) : θ (ρ₀ σ x) = ρ₁ (β σ) (θ x) := by
    rw [hγ₁, hβ, galoisAut_conjugate_apply, θ.symm_apply_apply, hγ₀]
  have hβρ' (σ' : L₁) (y) : θ.symm (ρ₁ σ' y) = ρ₀ (β.symm σ') (θ.symm y) := by
    rw [θ.symm_apply_eq, hβρ, MulEquiv.apply_symm_apply, θ.apply_symm_apply]
  have hβg (σ : L₀) : (QuotientGroup.mk (β σ : G₁) : G₁ ⧸ P₁) = g (σ : G₀) := by
    obtain ⟨σ₁, hσ₁⟩ := hA σ
    have h := hmk σ σ₁ hσ₁
    rw [hconj, ← hβ, QuotientGroup.eq, ← map_inv, ← map_mul, hγ₁P] at h
    rw [hσ₁]
    exact QuotientGroup.eq.2 h
  have hβg' (σ' : L₁) : (QuotientGroup.mk (β.symm σ' : G₀) : G₀ ⧸ P₀) = g.symm (σ' : G₁) := by
    rw [MulEquiv.eq_symm_apply, ← hβg, MulEquiv.apply_symm_apply]
  -- step 2: the lifts in both directions
  have h₀₁ := exists_apply_eq_of_conj p hL₀ hPL₁ hρ₀ hρ₁ hθ β hβρ g.toMonoidHom hβg γ₁ hγ₁ hγ₁P
  have h₁₀ := exists_apply_eq_of_conj p hL₁ hPL₀ hρ₁ hρ₀ (symm_apply_algebraMap hθ) β.symm hβρ'
    g.symm.toMonoidHom hβg' γ₀ hγ₀ hγ₀P
  obtain ⟨α, hα⟩ := exists_mulEquiv_of_forall_exists hρ₀i hρ₁i (fun τ ↦ (h₀₁ τ).imp fun _ h ↦ h.1)
    fun τ' ↦ (h₁₀ τ').imp fun _ h ↦ h.1
  refine ⟨α, hα, fun τ ↦ ?_⟩
  obtain ⟨τ'', h₁, h₂⟩ := h₀₁ τ
  rw [eq_of_forall_apply_eq hρ₁i (hα τ) h₁]
  exact h₂.symm

end Lift

section UnitBall

open Polynomial

variable {E₀ E₁ L₀ L₁ : Type*} [Field E₀] [Field E₁] [NormedField L₀] [NormedField L₁]
  [IsUltrametricDist L₀] [IsUltrametricDist L₁] [Algebra E₀ L₀] [Algebra E₁ L₁] {f : E₀ ≃+* E₁}
  {θ : AlgebraicClosure E₀ ≃+* AlgebraicClosure E₁}

/-- An isomorphism `θ` of algebraic closures extending an isomorphism `f` of fields, where `f`
maps elements of norm at most `1` to elements of norm at most `1`, maps an element `x` with
`‖ι₀ x‖ ≤ 1` to one with `‖ι₁ (θ x)‖ ≤ 1`: it maps a monic polynomial over `E₀` with coefficients
of norm at most `1` killing `x` to one over `E₁` killing `θ x`. -/
theorem norm_apply_le_one_of_norm_le_one (ι₀ : AlgebraicClosure E₀ →ₐ[E₀] L₀)
    (ι₁ : AlgebraicClosure E₁ →ₐ[E₁] L₁) (hι₀ : ∀ γ x, ‖ι₀ (galoisAut γ x)‖ = ‖ι₀ x‖)
    (hθ : ∀ a, θ (algebraMap E₀ _ a) = algebraMap E₁ _ (f a))
    (hf : ∀ e, ‖algebraMap E₀ L₀ e‖ ≤ 1 → ‖algebraMap E₁ L₁ (f e)‖ ≤ 1)
    {x : AlgebraicClosure E₀} (hx : ‖ι₀ x‖ ≤ 1) : ‖ι₁ (θ x)‖ ≤ 1 := by
  obtain ⟨P, hP, hc, hPx⟩ := (norm_le_one_iff_exists_monic ι₀ hι₀ x).1 hx
  have h : (algebraMap E₁ (AlgebraicClosure E₁)).comp (f : E₀ →+* E₁) =
      (θ : AlgebraicClosure E₀ →+* AlgebraicClosure E₁).comp (algebraMap E₀ _) :=
    RingHom.ext fun a ↦ (hθ a).symm
  refine norm_le_one_of_aeval_eq_zero (P := P.map (f : E₀ →+* E₁)) (hP.map _) (fun i ↦ ?_) ?_
  · rw [coeff_map]
    exact hf _ (hc i)
  · have h2 : aeval (θ x) (P.map (f : E₀ →+* E₁)) = θ (aeval x P) :=
      (Polynomial.map_aeval_eq_aeval_map h P x).symm
    rw [aeval_algHom_apply, h2, hPx, map_zero, map_zero]

/-- An isomorphism `θ` of algebraic closures extending an isomorphism `f` of fields preserving the
closed unit balls, along embeddings `ι₀`, `ι₁` along which the absolute Galois groups act
isometrically, preserves the closed unit balls: `‖ι₁ (θ x)‖ ≤ 1 ↔ ‖ι₀ x‖ ≤ 1`. -/
theorem norm_apply_le_one_iff (ι₀ : AlgebraicClosure E₀ →ₐ[E₀] L₀)
    (ι₁ : AlgebraicClosure E₁ →ₐ[E₁] L₁) (hι₀ : ∀ γ x, ‖ι₀ (galoisAut γ x)‖ = ‖ι₀ x‖)
    (hι₁ : ∀ γ x, ‖ι₁ (galoisAut γ x)‖ = ‖ι₁ x‖)
    (hθ : ∀ a, θ (algebraMap E₀ _ a) = algebraMap E₁ _ (f a))
    (hf : ∀ e, ‖algebraMap E₁ L₁ (f e)‖ ≤ 1 ↔ ‖algebraMap E₀ L₀ e‖ ≤ 1)
    (x : AlgebraicClosure E₀) : ‖ι₁ (θ x)‖ ≤ 1 ↔ ‖ι₀ x‖ ≤ 1 := by
  refine ⟨fun hx ↦ ?_, norm_apply_le_one_of_norm_le_one ι₀ ι₁ hι₀ hθ fun e ↦ (hf e).2⟩
  have h := norm_apply_le_one_of_norm_le_one ι₁ ι₀ hι₁ (symm_apply_algebraMap hθ)
    (fun e he ↦ by rwa [← hf, RingEquiv.apply_symm_apply]) hx
  rwa [θ.symm_apply_apply] at h

/-- On a normed field whose valuative relation is the one of its norm, the valuation is at most
`1` exactly when the norm is. -/
theorem valuation_le_one_iff_norm_le_one {E : Type*} [NormedField E] [IsUltrametricDist E]
    [ValuativeRel E] [(NormedField.valuation (K := E)).Compatible] (x : E) :
    ValuativeRel.valuation E x ≤ 1 ↔ ‖x‖ ≤ 1 := by
  rw [← map_one (ValuativeRel.valuation E), ← Valuation.Compatible.vle_iff_le,
    Valuation.Compatible.vle_iff_le (v := NormedField.valuation (K := E)), map_one,
    NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]

end UnitBall

namespace NormFieldData

section Single

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {p : ℕ} [Fact p.Prime] [FinitePadicExtension K p]
  (D : NormFieldData K p)

/-- The Galois action of `K` preserves `D.algClosure`, as a subfield of the tilt field, in the
form `LocalFieldReconstruction.MixedChar.extendPreTilt_smul` asks for. -/
theorem tiltGalois_mem_algClosure_toSubfield (σ : Field.absoluteGaloisGroup K)
    {z : tiltField p ℂ_[p]} (hz : z ∈ D.algClosure.toSubfield) :
    tiltGalois K p (padicGaloisEquiv K p σ) z ∈ D.algClosure.toSubfield :=
  (D.tiltGalois_mem_algClosure_iff _).2 hz

omit [Fact p.Prime] [FinitePadicExtension K p] in
/-- The group `⨅ n, D.H n` of the tower is normal. -/
theorem iInf_H_normal : (⨅ n, D.H n).Normal :=
  Subgroup.normal_iInf_normal fun n ↦ D.isUpperTower.normal n

end Single

section Pair

variable {K₀ K₁ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
  [IsNonarchimedeanLocalField K₀] [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
  [IsNonarchimedeanLocalField K₁] {p : ℕ} [Fact p.Prime] [FinitePadicExtension K₀ p]
  [FinitePadicExtension K₁ p] (D₀ : NormFieldData K₀ p) (D₁ : NormFieldData K₁ p)

/-- The isomorphism of the algebraic closures of the fields of norms inside the tilt field induced
by an isomorphism `θ` of their abstract algebraic closures, through `D₀.algClosureEquiv` and
`D₁.algClosureEquiv`. -/
noncomputable def algClosureRingEquiv
    (θ : AlgebraicClosure (D₀.normField ⊤) ≃+* AlgebraicClosure (D₁.normField ⊤)) :
    D₀.algClosure.toSubfield ≃+* D₁.algClosure.toSubfield :=
  (D₀.algClosureEquiv.symm.toRingEquiv.trans θ).trans D₁.algClosureEquiv.toRingEquiv

variable {D₀ D₁}

/-- `algClosureRingEquiv D₀ D₁ θ` acts as `θ` through `D₀.algClosureEquiv` and
`D₁.algClosureEquiv`. -/
theorem coe_algClosureRingEquiv_algClosureEquiv
    (θ : AlgebraicClosure (D₀.normField ⊤) ≃+* AlgebraicClosure (D₁.normField ⊤))
    (x : AlgebraicClosure (D₀.normField ⊤)) :
    (algClosureRingEquiv D₀ D₁ θ (D₀.algClosureEquiv x) : tiltField p ℂ_[p]) =
      ((D₁.algClosureEquiv (θ x) : D₁.algClosure) : tiltField p ℂ_[p]) := by
  simp [algClosureRingEquiv]

/-- If `θ` intertwines the actions `D₀.algClosureAct σ` and `D₁.algClosureAct σ'`, then
`algClosureRingEquiv D₀ D₁ θ` intertwines the Galois actions of `σ` and `σ'` on the tilt field, in
the form `LocalFieldReconstruction.MixedChar.extendPreTilt_smul` asks for. -/
theorem coe_algClosureRingEquiv_tiltGalois
    {θ : AlgebraicClosure (D₀.normField ⊤) ≃+* AlgebraicClosure (D₁.normField ⊤)}
    {σ : Field.absoluteGaloisGroup K₀} {σ' : Field.absoluteGaloisGroup K₁}
    (h : ∀ x, D₁.algClosureAct σ' (θ x) = θ (D₀.algClosureAct σ x))
    (z : D₀.algClosure.toSubfield) :
    (algClosureRingEquiv D₀ D₁ θ ⟨tiltGalois K₀ p (padicGaloisEquiv K₀ p σ) z,
        D₀.tiltGalois_mem_algClosure_toSubfield σ z.property⟩ : tiltField p ℂ_[p]) =
      tiltGalois K₁ p (padicGaloisEquiv K₁ p σ') (algClosureRingEquiv D₀ D₁ θ z) := by
  obtain ⟨x, rfl⟩ := D₀.algClosureEquiv.surjective z
  have hz : (⟨tiltGalois K₀ p (padicGaloisEquiv K₀ p σ) (D₀.algClosureEquiv x),
      D₀.tiltGalois_mem_algClosure_toSubfield σ (D₀.algClosureEquiv x).property⟩ :
        D₀.algClosure.toSubfield) = D₀.algClosureEquiv (D₀.algClosureAct σ x) :=
    Subtype.ext (D₀.coe_algClosureEquiv_algClosureAct σ x).symm
  rw [hz, coe_algClosureRingEquiv_algClosureEquiv, ← h, coe_algClosureEquiv_algClosureAct,
    coe_algClosureRingEquiv_algClosureEquiv]

variable [IsNonarchimedeanLocalField (D₀.normField ⊤)]
  [IsNonarchimedeanLocalField (D₁.normField ⊤)]

/-- A ring isomorphism of the fields of norms preserves their closed unit balls in the tilt field
(`LocalFieldReconstruction.valuation_map_le_one_iff`). -/
theorem norm_ringEquiv_le_one_iff (f : D₀.normField ⊤ ≃+* D₁.normField ⊤) (e : D₀.normField ⊤) :
    ‖((f e : D₁.normField ⊤) : tiltField p ℂ_[p])‖ ≤ 1 ↔ ‖(e : tiltField p ℂ_[p])‖ ≤ 1 := by
  have h := valuation_map_le_one_iff f e
  rwa [valuation_le_one_iff_norm_le_one, valuation_le_one_iff_norm_le_one] at h

/-- `algClosureRingEquiv D₀ D₁ θ` preserves the closed unit ball of the tilt field when `θ` extends
an isomorphism of the fields of norms: the closed unit balls are described by integrality
(`LocalFieldReconstruction.MixedChar.NormFieldData.norm_algClosureEquiv_le_one_iff`). -/
theorem norm_algClosureRingEquiv_le_one_iff {f : D₀.normField ⊤ ≃+* D₁.normField ⊤}
    {θ : AlgebraicClosure (D₀.normField ⊤) ≃+* AlgebraicClosure (D₁.normField ⊤)}
    (hθ : ∀ a, θ (algebraMap _ _ a) = algebraMap _ _ (f a)) (z : D₀.algClosure.toSubfield) :
    ‖(algClosureRingEquiv D₀ D₁ θ z : tiltField p ℂ_[p])‖ ≤ 1 ↔
      ‖(z : tiltField p ℂ_[p])‖ ≤ 1 := by
  obtain ⟨x, rfl⟩ := D₀.algClosureEquiv.surjective z
  rw [coe_algClosureRingEquiv_algClosureEquiv]
  exact norm_apply_le_one_iff (D₀.algClosure.val.comp D₀.algClosureEquiv.toAlgHom)
    (D₁.algClosure.val.comp D₁.algClosureEquiv.toAlgHom) D₀.norm_algClosureEquiv_galoisAut
    D₁.norm_algClosureEquiv_galoisAut hθ (norm_ringEquiv_le_one_iff f) x

/-- `algClosureRingEquiv D₀ D₁ θ` is continuous, as a map to the tilt field, when `θ` extends an
isomorphism of the fields of norms: it preserves the closed unit ball
(`LocalFieldReconstruction.MixedChar.uniformContinuous_of_norm_le_one_iff`). -/
theorem continuous_algClosureRingEquiv {f : D₀.normField ⊤ ≃+* D₁.normField ⊤}
    {θ : AlgebraicClosure (D₀.normField ⊤) ≃+* AlgebraicClosure (D₁.normField ⊤)}
    (hθ : ∀ a, θ (algebraMap _ _ a) = algebraMap _ _ (f a)) :
    Continuous fun z : D₀.algClosure.toSubfield ↦
      (algClosureRingEquiv D₀ D₁ θ z : tiltField p ℂ_[p]) := by
  obtain ⟨ϖ, hϖ, hϖ0, hϖ1⟩ := D₀.exists_mem_algClosure_ne_zero_norm_lt_one
  exact continuous_subtypeVal.comp (uniformContinuous_of_norm_le_one_iff
    (algClosureRingEquiv D₀ D₁ θ : D₀.algClosure.toSubfield →+* D₁.algClosure.toSubfield)
    (norm_algClosureRingEquiv_le_one_iff hθ) (ϖ := ⟨ϖ, hϖ⟩)
    (fun h ↦ hϖ0 (congrArg Subtype.val h)) hϖ1).continuous

/-- **The lift to the absolute Galois groups.** Let `g` be an isomorphism of the maximal pro-`p`
quotients of `K₀` and `K₁` mapping the image of `⨅ n, D₀.H n` onto that of `⨅ n, D₁.H n`, and
`g'` an isomorphism of the maximal pro-`p` quotients of the fields of norms, compatible with `g`
through `D₀.galoisNormEquiv` and `D₁.galoisNormEquiv`, which is conjugation by an isomorphism `θ`
of the algebraic closures of the fields of norms extending a ring isomorphism `f` of the fields of
norms. Then there is an isomorphism `α` of topological groups of the absolute Galois groups of
`K₀` and `K₁` lifting `g`, with `θ ∘ D₀.algClosureAct τ = D₁.algClosureAct (α τ) ∘ θ`; and
`algClosureRingEquiv D₀ D₁ θ` preserves the closed unit ball of the tilt field and intertwines
the Galois actions of `σ` and `α σ`, in the form
`LocalFieldReconstruction.MixedChar.extendPreTilt_smul` asks for. -/
theorem exists_continuousMulEquiv_algClosureAct {g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p}
    (hA : ((⨅ n, D₀.H n).map (QuotientGroup.mk' (proPKernel K₀ p))).map
        (g : ProPQuotient K₀ p →* ProPQuotient K₁ p) =
      (⨅ n, D₁.H n).map (QuotientGroup.mk' (proPKernel K₁ p)))
    {g' : ProPQuotient (D₀.normField ⊤) p ≃ₜ* ProPQuotient (D₁.normField ⊤) p}
    {f : D₀.normField ⊤ ≃+* D₁.normField ⊤}
    {θ : AlgebraicClosure (D₀.normField ⊤) ≃+* AlgebraicClosure (D₁.normField ⊤)}
    (hθ : ∀ a, θ (algebraMap _ _ a) = algebraMap _ _ (f a))
    (hconj : ∀ γ, g' (QuotientGroup.mk γ) = QuotientGroup.mk (conjugate hθ γ))
    (hmk : ∀ (σ₀ : ↥(⨅ n, D₀.H n)) (σ₁ : ↥(⨅ n, D₁.H n)),
      g (QuotientGroup.mk (σ₀ : Field.absoluteGaloisGroup K₀) : ProPQuotient K₀ p) =
          (QuotientGroup.mk (σ₁ : Field.absoluteGaloisGroup K₁) : ProPQuotient K₁ p) →
        g' (QuotientGroup.mk (D₀.galoisNormEquiv σ₀)) =
          QuotientGroup.mk (D₁.galoisNormEquiv σ₁)) :
    ∃ α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁,
      (∀ τ, g (QuotientGroup.mk τ) = QuotientGroup.mk (α τ)) ∧
      (∀ τ x, D₁.algClosureAct (α τ) (θ x) = θ (D₀.algClosureAct τ x)) ∧
      (∀ z : D₀.algClosure.toSubfield,
        ‖(algClosureRingEquiv D₀ D₁ θ z : tiltField p ℂ_[p])‖ ≤ 1 ↔
          ‖(z : tiltField p ℂ_[p])‖ ≤ 1) ∧
      ∀ (σ : Field.absoluteGaloisGroup K₀) (z : D₀.algClosure.toSubfield),
        (algClosureRingEquiv D₀ D₁ θ ⟨tiltGalois K₀ p (padicGaloisEquiv K₀ p σ) z,
            D₀.tiltGalois_mem_algClosure_toSubfield σ z.property⟩ : tiltField p ℂ_[p]) =
          tiltGalois K₁ p (padicGaloisEquiv K₁ p (α σ)) (algClosureRingEquiv D₀ D₁ θ z) := by
  -- step 1: `g` lifts elements of `⨅ n, D₀.H n` into `⨅ n, D₁.H n`
  have hA' (σ₀ : ↥(⨅ n, D₀.H n)) : ∃ σ₁ : ↥(⨅ n, D₁.H n),
      g (QuotientGroup.mk (σ₀ : Field.absoluteGaloisGroup K₀) : ProPQuotient K₀ p) =
        (QuotientGroup.mk (σ₁ : Field.absoluteGaloisGroup K₁) : ProPQuotient K₁ p) := by
    have h : g (QuotientGroup.mk (σ₀ : Field.absoluteGaloisGroup K₀) : ProPQuotient K₀ p) ∈
        (⨅ n, D₁.H n).map (QuotientGroup.mk' (proPKernel K₁ p)) :=
      hA ▸ ⟨_, ⟨σ₀, σ₀.property, rfl⟩, rfl⟩
    obtain ⟨σ₁, hσ₁, he⟩ := h
    exact ⟨⟨σ₁, hσ₁⟩, he.symm⟩
  -- step 2: the isomorphism `α` of the absolute Galois groups, by rigidity
  obtain ⟨α, hα, hgα⟩ := exists_mulEquiv_apply_eq_of_conj (p := p)
    (γ₀ := D₀.galoisNormEquiv.toMulEquiv) (γ₁ := D₁.galoisNormEquiv.toMulEquiv)
    (g := g.toMulEquiv) (g' := (g' : ProPQuotient (D₀.normField ⊤) p →*
      ProPQuotient (D₁.normField ⊤) p))
    D₀.iInf_H_normal D₁.iInf_H_normal D₀.proPKernel_le_iInf_H D₁.proPKernel_le_iInf_H
    D₀.algClosureAct_injective D₁.algClosureAct_injective
    (fun σ e ↦ ⟨_, D₀.algClosureAct_algebraMap σ e⟩)
    (fun σ e ↦ ⟨_, D₁.algClosureAct_algebraMap σ e⟩)
    D₀.algClosureAct_apply_eq_galoisAut D₁.algClosureAct_apply_eq_galoisAut
    D₀.galoisNormEquiv_mem_proPKernel_iff D₁.galoisNormEquiv_mem_proPKernel_iff hθ hA' hconj hmk
  have hequiv (σ) (z : D₀.algClosure.toSubfield) := coe_algClosureRingEquiv_tiltGalois (hα σ) z
  -- step 3: `α` is continuous, through the closed embeddings by the actions on the algebraic
  -- closures of the fields of norms
  have hc : Continuous α := by
    rw [D₁.isClosedEmbedding_tiltGalois_algClosure.isInducing.continuous_iff]
    refine continuous_pi fun w ↦ ?_
    set z := (algClosureRingEquiv D₀ D₁ θ).symm w
    refine ((continuous_algClosureRingEquiv hθ).comp
      ((D₀.continuous_tiltGalois_apply z).subtype_mk
        fun σ ↦ D₀.tiltGalois_mem_algClosure_toSubfield σ z.property)).congr fun σ ↦ ?_
    simp only [Function.comp_apply]
    rw [hequiv, RingEquiv.apply_symm_apply]
  refine ⟨{ α with
    continuous_toFun := hc
    continuous_invFun := (hc.homeoOfEquivCompactToT2 (f := α.toEquiv)).symm.continuous },
    hgα, hα, norm_algClosureRingEquiv_le_one_iff hθ, hequiv⟩

end Pair

end NormFieldData

end LocalFieldReconstruction.MixedChar
