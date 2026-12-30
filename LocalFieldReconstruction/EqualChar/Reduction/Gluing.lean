module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.Reduction.Compatibility

/-!
# Gluing isomorphisms of finite Galois subextensions into one of algebraic closures

Let `K₀`, `K₁` be fields of characteristic `p`, and
`α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁`. Suppose given a directed family
`𝓕` of finite Galois subextensions `N` of `AlgebraicClosure K₀` over `K₀`, covering the separable
closure of `K₀`, whose corresponding fields `correspondingField α N` cover that of `K₁`, and for
each `N` in `𝓕` an isomorphism `Θ N : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁` mapping `N` onto
`correspondingField α N` and Artin–Schreier compatible with `α` from `N` to `correspondingField α N`
(`LocalFieldReconstruction.IsASCompatible`), as the theorem for maximal pro-`p` quotients provides.
This file shows that `α` is then conjugation by an isomorphism of algebraic closures extending one
of `K₀` onto `K₁`, which is the conclusion of the theorem for absolute Galois groups in
characteristic `p` stated in `LocalFieldReconstruction/Main.lean`.

By compatibility (`LocalFieldReconstruction.eq_of_isASCompatible_of_le_of_le`), the isomorphisms for
`N ≤ M` agree on `N`, so, through a common upper bound in `𝓕`, those for any two members agree on
their intersection. They glue into a map `LocalFieldReconstruction.gluedMap 𝓕 Θ`, an isomorphism of
the separable closures (`LocalFieldReconstruction.gluedEquiv`), which carries each `galoisAut σ` to
`galoisAut (α σ)` by equivariance (`LocalFieldReconstruction.apply_galoisAut_of_isASCompatible`). An
isomorphism of separable closures with this property maps `K₀` onto `K₁`, the elements fixed by
every automorphism, and extends to the algebraic closures, which are purely inseparable over the
separable closures; conjugation by the extension and `α` agree on the separable closure of `K₁`, so
everywhere. This is the gluing of the field isomorphisms along an inductive system in the deduction
of the mixed-characteristic case from the characteristic `p` one
([Abrashkin 2010, §7.4][Abrashkin2010]), with the field-of-norms functor replaced by the
correspondence `LocalFieldReconstruction.correspondingField`. The file closes with a family to which
it applies: the finite Galois subextensions containing a fixed separable element `ρ`.

## Main definitions

* `LocalFieldReconstruction.restrictBase θ h`: the isomorphism `K₀ ≃+* K₁` that an isomorphism `θ`
  of algebraic closures mapping `K₀` onto `K₁` restricts to.
* `LocalFieldReconstruction.gluedMap 𝓕 Θ`: the map of algebraic closures given at `x` by `Θ N x` for
  a member `N` of `𝓕` containing `x`.
* `LocalFieldReconstruction.gluedEquiv`: `LocalFieldReconstruction.gluedMap 𝓕 Θ` as an isomorphism
  of the separable closures.

## Main statements

* `LocalFieldReconstruction.exists_ringEquiv_eq_conjugate_of_separableClosure`: an isomorphism of
  separable closures carrying each `galoisAut σ` to `galoisAut (α σ)` makes `α` conjugation by an
  isomorphism of algebraic closures extending one of `K₀` onto `K₁`.
* `LocalFieldReconstruction.gluedMap_eq`: `LocalFieldReconstruction.gluedMap 𝓕 Θ` agrees with `Θ N`
  on each member `N` of `𝓕`.
* `LocalFieldReconstruction.galoisAut_gluedEquiv_apply`: the glued isomorphism carries each
  `galoisAut σ` to `galoisAut (α σ)`.
* `LocalFieldReconstruction.exists_ringEquiv_eq_conjugate_of_forall_exists_isASCompatible`: the
  gluing, for isomorphisms Artin–Schreier compatible with `α`.
* `LocalFieldReconstruction.exists_finiteDimensional_isGalois_mem`,
  `LocalFieldReconstruction.directedOn_setOf_finiteDimensional_isGalois_mem`,
  `LocalFieldReconstruction.exists_mem_setOf_finiteDimensional_isGalois_mem`,
  `LocalFieldReconstruction.exists_mem_setOf_finiteDimensional_isGalois_mem_correspondingField`: the
  finite Galois subextensions containing a separable `ρ` form a family as the gluing asks.
* `LocalFieldReconstruction.exists_ringEquiv_eq_conjugate_of_forall_isGalois_exists_isASCompatible`:
  the gluing for that family.

## Implementation notes

* The isomorphisms are a family `Θ` indexed by all intermediate fields, of which only the values on
  members of `𝓕` are used; the theorem chooses them from the existence statements.
* The gluing (`LocalFieldReconstruction.gluedMap_eq`, `LocalFieldReconstruction.gluedEquiv`,
  `LocalFieldReconstruction.galoisAut_gluedEquiv_apply`) takes as hypotheses that `Θ M` and `Θ N`
  agree on `N` for `N ≤ M` in `𝓕`, and that each `Θ N` carries `galoisAut τ` to `galoisAut (α τ)` on
  `N`. Artin–Schreier compatibility enters only in
  `LocalFieldReconstruction.exists_ringEquiv_eq_conjugate_of_forall_exists_isASCompatible`, which
  derives both from it.
* `LocalFieldReconstruction.gluedMap 𝓕 Θ` is defined on the whole algebraic closure, with value `0`
  outside the members of `𝓕`, by a choice of member for each element. No direct limit is built: the
  isomorphism of separable closures is assembled from this map, whose ring and bijectivity
  properties are checked in a common member of `𝓕`.
* The extension to the algebraic closures is `IsAlgClosure.equivOfEquiv`, as `AlgebraicClosure K₀`
  is an algebraic closure of the separable closure
  (`LocalFieldReconstruction.isAlgClosure_intermediateField`). It is a choice, unique on the
  separable closure only.
* The directedness of `𝓕` is asked in the unfolded form of `DirectedOn (· ≤ ·) 𝓕`, so that
  `LocalFieldReconstruction.directedOn_setOf_finiteDimensional_isGalois_mem` can be passed for it.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux 22 (2010), no. 1, 1–50.
-/

@[expose] public section

open IntermediateField

namespace LocalFieldReconstruction

section Base

variable {K₀ K₁ : Type*} [Field K₀] [Field K₁]

/-- An element `z` of the bottom intermediate field is the image under `algebraMap K Ω` of
`IntermediateField.botEquiv K Ω z`. -/
theorem algebraMap_botEquiv {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    (z : (⊥ : IntermediateField K Ω)) : algebraMap K Ω (botEquiv K Ω z) = z := by
  conv_rhs => rw [← (botEquiv K Ω).symm_apply_apply z, botEquiv_symm]
  rfl

/-- The isomorphism `K₀ ≃+* K₁` that an isomorphism `θ` of algebraic closures mapping `K₀` onto `K₁`
restricts to: `θ` on the bottom intermediate fields, read through `IntermediateField.botEquiv`. -/
noncomputable def restrictBase (θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁)
    (h : ∀ x, x ∈ Set.range (algebraMap K₀ (AlgebraicClosure K₀)) ↔
      θ x ∈ Set.range (algebraMap K₁ (AlgebraicClosure K₁))) : K₀ ≃+* K₁ :=
  (botEquiv K₀ (AlgebraicClosure K₀)).symm.toRingEquiv.trans
    ((θ.restrict (⊥ : IntermediateField K₀ (AlgebraicClosure K₀))
      (⊥ : IntermediateField K₁ (AlgebraicClosure K₁)) fun x ↦ by
        rw [mem_bot, mem_bot]
        exact h x).trans
      (botEquiv K₁ (AlgebraicClosure K₁)).toRingEquiv)

/-- `LocalFieldReconstruction.restrictBase θ h` is `θ` on `K₀`. -/
theorem algebraMap_restrictBase (θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁)
    (h : ∀ x, x ∈ Set.range (algebraMap K₀ (AlgebraicClosure K₀)) ↔
      θ x ∈ Set.range (algebraMap K₁ (AlgebraicClosure K₁))) (a : K₀) :
    algebraMap K₁ (AlgebraicClosure K₁) (restrictBase θ h a) =
      θ (algebraMap K₀ (AlgebraicClosure K₀) a) := by
  rw [restrictBase, RingEquiv.trans_apply, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv,
    algebraMap_botEquiv, RingEquiv.restrict_apply_coe]
  rfl

end Base

section Extension

variable {K₀ K₁ : Type*} [Field K₀] [Field K₁]
  (α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁)

/-- An isomorphism `F` of separable closures carrying each `galoisAut σ` to `galoisAut (α σ)` makes
`α` conjugation by an isomorphism `θ` of algebraic closures extending one of `K₀` onto `K₁`. The
extension `θ` of `F` (`IsAlgClosure.equivOfEquiv`) maps `K₀` onto `K₁`, the elements of the
separable closures fixed by every automorphism, so restricts to an isomorphism of `K₀` onto `K₁`
(`LocalFieldReconstruction.restrictBase`). And `α σ` and the conjugate of `σ` by `θ` agree on the
separable closure of `K₁`, hence everywhere, an automorphism of `AlgebraicClosure K₁` over `K₁`
being determined there (`AlgEquiv.restrictNormalHom_separableClosure_injective`). -/
theorem exists_ringEquiv_eq_conjugate_of_separableClosure
    (F : separableClosure K₀ (AlgebraicClosure K₀) ≃+* separableClosure K₁ (AlgebraicClosure K₁))
    (hF : ∀ (σ : Field.absoluteGaloisGroup K₀) (x y : separableClosure K₀ (AlgebraicClosure K₀)),
      galoisAut σ (x : AlgebraicClosure K₀) = y →
        galoisAut (α σ) (F x : AlgebraicClosure K₁) = F y) :
    ∃ f : K₀ ≃+* K₁, ∃ θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
      ∃ hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a),
        ∀ σ, α σ = conjugate hθ σ := by
  -- step 1: the extension of `F` to the algebraic closures
  let θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁ :=
    IsAlgClosure.equivOfEquiv (AlgebraicClosure K₀) (AlgebraicClosure K₁) F
  have hθF (x : separableClosure K₀ (AlgebraicClosure K₀)) :
      θ (x : AlgebraicClosure K₀) = F x :=
    IsAlgClosure.equivOfEquiv_algebraMap _ _ F x
  have hθF' (y : separableClosure K₁ (AlgebraicClosure K₁)) :
      θ.symm (y : AlgebraicClosure K₁) = F.symm y :=
    IsAlgClosure.equivOfEquiv_symm_algebraMap _ _ F y
  have hσ (σ : Field.absoluteGaloisGroup K₀) (x : separableClosure K₀ (AlgebraicClosure K₀)) :
      galoisAut σ (x : AlgebraicClosure K₀) ∈ separableClosure K₀ (AlgebraicClosure K₀) :=
    (map_mem_separableClosure_iff
      (galoisAut σ : AlgebraicClosure K₀ →ₐ[K₀] AlgebraicClosure K₀)).mpr x.property
  -- step 2: `θ` maps `K₀` onto `K₁`
  have hbase : ∀ x, x ∈ Set.range (algebraMap K₀ (AlgebraicClosure K₀)) ↔
      θ x ∈ Set.range (algebraMap K₁ (AlgebraicClosure K₁)) := by
    intro x
    constructor
    · rintro ⟨a, rfl⟩
      let x' : separableClosure K₀ (AlgebraicClosure K₀) :=
        ⟨_, IntermediateField.algebraMap_mem _ a⟩
      change θ (x' : AlgebraicClosure K₀) ∈ _
      rw [hθF]
      refine mem_range_of_forall_galoisAut_apply_eq (F x').property fun ρ ↦ ?_
      obtain ⟨σ, rfl⟩ := α.surjective ρ
      exact hF σ x' x' ((galoisAut σ).commutes a)
    · rintro ⟨b, hb⟩
      let y : separableClosure K₁ (AlgebraicClosure K₁) := ⟨_, IntermediateField.algebraMap_mem _ b⟩
      have hx : x = F.symm y := by
        rw [← hθF', ← θ.symm_apply_apply x, ← hb]
      rw [hx]
      refine mem_range_of_forall_galoisAut_apply_eq (F.symm y).property fun σ ↦ ?_
      have h := hF σ (F.symm y) ⟨_, hσ σ (F.symm y)⟩ rfl
      rw [F.apply_symm_apply] at h
      have h' : (⟨_, hσ σ (F.symm y)⟩ : separableClosure K₀ (AlgebraicClosure K₀)) = F.symm y := by
        refine F.injective (Subtype.ext ?_)
        rw [F.apply_symm_apply, ← h]
        exact (galoisAut (α σ)).commutes b
      exact congrArg Subtype.val h'
  -- step 3: `α σ` is the conjugate of `σ` by `θ` on the separable closure, so everywhere
  refine ⟨restrictBase θ hbase, θ, fun a ↦ (algebraMap_restrictBase θ hbase a).symm, fun σ ↦ ?_⟩
  refine AlgEquiv.restrictNormalHom_separableClosure_injective K₁ (AlgebraicClosure K₁) ?_
  have hres (τ : Field.absoluteGaloisGroup K₁) (y : separableClosure K₁ (AlgebraicClosure K₁)) :
      (AlgEquiv.restrictNormalHom (separableClosure K₁ (AlgebraicClosure K₁)) τ y :
        AlgebraicClosure K₁) = galoisAut τ y :=
    AlgEquiv.restrictNormalHom_apply _ τ y
  refine AlgEquiv.ext fun y ↦ Subtype.ext ((hres _ y).trans (Eq.trans ?_ (hres _ y).symm))
  obtain ⟨x, rfl⟩ := F.surjective y
  change galoisAut (α σ) (F x : AlgebraicClosure K₁) =
    θ (galoisAut σ (θ.symm (F x : AlgebraicClosure K₁)))
  rw [hθF', F.symm_apply_apply]
  exact (hF σ x ⟨_, hσ σ x⟩ rfl).trans (hθF ⟨_, hσ σ x⟩).symm

end Extension

section Gluing

variable {K₀ K₁ : Type*} [Field K₀] [Field K₁]

open Classical in
/-- The map of algebraic closures glued from the isomorphisms `Θ N`, for `N` in `𝓕`: at `x`, the
value of `Θ N` for a member `N` of `𝓕` containing `x`, chosen once and for all, and `0` when there
is none. When the isomorphisms agree on the smaller of two members, and `𝓕` is directed, the value
does not depend on the member (`LocalFieldReconstruction.gluedMap_eq`). -/
noncomputable def gluedMap (𝓕 : Set (IntermediateField K₀ (AlgebraicClosure K₀)))
    (Θ : IntermediateField K₀ (AlgebraicClosure K₀) → AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁)
    (x : AlgebraicClosure K₀) : AlgebraicClosure K₁ :=
  if h : ∃ N ∈ 𝓕, x ∈ N then Θ h.choose x else 0

/-- `LocalFieldReconstruction.gluedMap 𝓕 Θ` agrees with `Θ N` on each member `N` of `𝓕`, when `𝓕` is
directed and the isomorphisms for `N ≤ M` agree on `N`: the chosen member and `N` have a common
upper bound in `𝓕`. -/
theorem gluedMap_eq {𝓕 : Set (IntermediateField K₀ (AlgebraicClosure K₀))}
    {Θ : IntermediateField K₀ (AlgebraicClosure K₀) → AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁}
    (hdir : ∀ N ∈ 𝓕, ∀ M ∈ 𝓕, ∃ L ∈ 𝓕, N ≤ L ∧ M ≤ L)
    (hcompat : ∀ N ∈ 𝓕, ∀ M ∈ 𝓕, N ≤ M → ∀ x ∈ N, Θ M x = Θ N x)
    {N : IntermediateField K₀ (AlgebraicClosure K₀)} (hN : N ∈ 𝓕) {x : AlgebraicClosure K₀}
    (hx : x ∈ N) : gluedMap 𝓕 Θ x = Θ N x := by
  have h : ∃ N ∈ 𝓕, x ∈ N := ⟨N, hN, hx⟩
  rw [gluedMap, dite_eq_left h]
  obtain ⟨hM, hxM⟩ := h.choose_spec
  obtain ⟨L, hL, hNL, hML⟩ := hdir N hN _ hM
  rw [← hcompat _ hM L hL hML x hxM, hcompat N hN L hL hNL x hx]

variable (α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁)

/-- `LocalFieldReconstruction.gluedMap 𝓕 Θ` as an isomorphism of separable closures, for a directed
family `𝓕` of Galois subextensions covering the separable closure of `K₀`, whose corresponding
fields cover that of `K₁`, and isomorphisms `Θ N` mapping each `N` onto `correspondingField α N`
that agree on the smaller of two members. Two elements of the separable closure lie in a common
member `L` of `𝓕`, where the map is the isomorphism `Θ L`; an element `y` of the separable closure
of `K₁` lies in some `correspondingField α N`, and is the image of `(Θ N).symm y`, which lies in
`N`. -/
noncomputable def gluedEquiv {𝓕 : Set (IntermediateField K₀ (AlgebraicClosure K₀))}
    {Θ : IntermediateField K₀ (AlgebraicClosure K₀) → AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁}
    (hdir : ∀ N ∈ 𝓕, ∀ M ∈ 𝓕, ∃ L ∈ 𝓕, N ≤ L ∧ M ≤ L)
    (hcompat : ∀ N ∈ 𝓕, ∀ M ∈ 𝓕, N ≤ M → ∀ x ∈ N, Θ M x = Θ N x)
    (hgal : ∀ N ∈ 𝓕, IsGalois K₀ N)
    (hcov : ∀ x ∈ separableClosure K₀ (AlgebraicClosure K₀), ∃ N ∈ 𝓕, x ∈ N)
    (hcov' : ∀ y ∈ separableClosure K₁ (AlgebraicClosure K₁), ∃ N ∈ 𝓕,
      y ∈ correspondingField α N)
    (hmem : ∀ N ∈ 𝓕, ∀ x, x ∈ N ↔ Θ N x ∈ correspondingField α N) :
    separableClosure K₀ (AlgebraicClosure K₀) ≃+* separableClosure K₁ (AlgebraicClosure K₁) :=
  have hpair (x y : separableClosure K₀ (AlgebraicClosure K₀)) :
      ∃ L ∈ 𝓕, (x : AlgebraicClosure K₀) ∈ L ∧ (y : AlgebraicClosure K₀) ∈ L := by
    obtain ⟨N, hN, hx⟩ := hcov x x.property
    obtain ⟨M, hM, hy⟩ := hcov y y.property
    obtain ⟨L, hL, hNL, hML⟩ := hdir N hN M hM
    exact ⟨L, hL, hNL hx, hML hy⟩
  let φ : separableClosure K₀ (AlgebraicClosure K₀) →+* separableClosure K₁ (AlgebraicClosure K₁) :=
    { toFun x := ⟨gluedMap 𝓕 Θ x, by
        obtain ⟨N, hN, hx⟩ := hcov x x.property
        rw [gluedMap_eq hdir hcompat hN hx]
        exact correspondingField_le_separableClosure α N ((hmem N hN x).mp hx)⟩
      map_one' := Subtype.ext <| by
        obtain ⟨N, hN, -⟩ := hcov 1 (one_mem _)
        exact (gluedMap_eq hdir hcompat hN (one_mem N)).trans (map_one _)
      map_mul' x y := Subtype.ext <| by
        obtain ⟨L, hL, hx, hy⟩ := hpair x y
        change gluedMap 𝓕 Θ (x * y) = gluedMap 𝓕 Θ x * gluedMap 𝓕 Θ y
        rw [gluedMap_eq hdir hcompat hL (mul_mem hx hy), gluedMap_eq hdir hcompat hL hx,
          gluedMap_eq hdir hcompat hL hy, map_mul]
      map_zero' := Subtype.ext <| by
        obtain ⟨N, hN, -⟩ := hcov 0 (zero_mem _)
        exact (gluedMap_eq hdir hcompat hN (zero_mem N)).trans (map_zero _)
      map_add' x y := Subtype.ext <| by
        obtain ⟨L, hL, hx, hy⟩ := hpair x y
        change gluedMap 𝓕 Θ (x + y) = gluedMap 𝓕 Θ x + gluedMap 𝓕 Θ y
        rw [gluedMap_eq hdir hcompat hL (add_mem hx hy), gluedMap_eq hdir hcompat hL hx,
          gluedMap_eq hdir hcompat hL hy, map_add] }
  RingEquiv.ofBijective φ
    ⟨fun x y h ↦ by
      obtain ⟨L, hL, hx, hy⟩ := hpair x y
      have h' : gluedMap 𝓕 Θ x = gluedMap 𝓕 Θ y := congrArg Subtype.val h
      rw [gluedMap_eq hdir hcompat hL hx, gluedMap_eq hdir hcompat hL hy] at h'
      exact Subtype.ext ((Θ L).injective h'),
    fun y ↦ by
      obtain ⟨N, hN, hy⟩ := hcov' y y.property
      have := hgal N hN
      have hx : (Θ N).symm y ∈ N := (hmem N hN _).mpr (by rwa [RingEquiv.apply_symm_apply])
      refine ⟨⟨_, le_separableClosure K₀ _ N hx⟩, Subtype.ext ?_⟩
      exact (gluedMap_eq hdir hcompat hN hx).trans ((Θ N).apply_symm_apply y)⟩

/-- `LocalFieldReconstruction.gluedEquiv` is `LocalFieldReconstruction.gluedMap 𝓕 Θ`. -/
theorem coe_gluedEquiv_apply {𝓕 : Set (IntermediateField K₀ (AlgebraicClosure K₀))}
    {Θ : IntermediateField K₀ (AlgebraicClosure K₀) → AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁}
    (hdir : ∀ N ∈ 𝓕, ∀ M ∈ 𝓕, ∃ L ∈ 𝓕, N ≤ L ∧ M ≤ L)
    (hcompat : ∀ N ∈ 𝓕, ∀ M ∈ 𝓕, N ≤ M → ∀ x ∈ N, Θ M x = Θ N x)
    (hgal : ∀ N ∈ 𝓕, IsGalois K₀ N)
    (hcov : ∀ x ∈ separableClosure K₀ (AlgebraicClosure K₀), ∃ N ∈ 𝓕, x ∈ N)
    (hcov' : ∀ y ∈ separableClosure K₁ (AlgebraicClosure K₁), ∃ N ∈ 𝓕,
      y ∈ correspondingField α N)
    (hmem : ∀ N ∈ 𝓕, ∀ x, x ∈ N ↔ Θ N x ∈ correspondingField α N)
    (x : separableClosure K₀ (AlgebraicClosure K₀)) :
    (gluedEquiv α hdir hcompat hgal hcov hcov' hmem x : AlgebraicClosure K₁) =
      gluedMap 𝓕 Θ x :=
  rfl

/-- **Equivariance** of the glued isomorphism: it carries each `galoisAut σ` to `galoisAut (α σ)`,
when each `Θ N` does on `N`. An element `x` of the separable closure lies in a member `N` of `𝓕`,
normal, so `galoisAut σ x` lies in `N` too, and the glued isomorphism is `Θ N` at both. -/
theorem galoisAut_gluedEquiv_apply {𝓕 : Set (IntermediateField K₀ (AlgebraicClosure K₀))}
    {Θ : IntermediateField K₀ (AlgebraicClosure K₀) → AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁}
    (hdir : ∀ N ∈ 𝓕, ∀ M ∈ 𝓕, ∃ L ∈ 𝓕, N ≤ L ∧ M ≤ L)
    (hcompat : ∀ N ∈ 𝓕, ∀ M ∈ 𝓕, N ≤ M → ∀ x ∈ N, Θ M x = Θ N x)
    (hgal : ∀ N ∈ 𝓕, IsGalois K₀ N)
    (hcov : ∀ x ∈ separableClosure K₀ (AlgebraicClosure K₀), ∃ N ∈ 𝓕, x ∈ N)
    (hcov' : ∀ y ∈ separableClosure K₁ (AlgebraicClosure K₁), ∃ N ∈ 𝓕,
      y ∈ correspondingField α N)
    (hmem : ∀ N ∈ 𝓕, ∀ x, x ∈ N ↔ Θ N x ∈ correspondingField α N)
    (hequiv : ∀ N ∈ 𝓕, ∀ τ : Field.absoluteGaloisGroup K₀, ∀ x ∈ N,
      Θ N (galoisAut τ x) = galoisAut (α τ) (Θ N x))
    (σ : Field.absoluteGaloisGroup K₀) (x y : separableClosure K₀ (AlgebraicClosure K₀))
    (hxy : galoisAut σ (x : AlgebraicClosure K₀) = y) :
    galoisAut (α σ) (gluedEquiv α hdir hcompat hgal hcov hcov' hmem x : AlgebraicClosure K₁) =
      gluedEquiv α hdir hcompat hgal hcov hcov' hmem y := by
  obtain ⟨N, hN, hx⟩ := hcov x x.property
  have := hgal N hN
  have hy : (y : AlgebraicClosure K₀) ∈ N := by
    rw [← hxy]
    exact (apply_mem_iff_of_normal (galoisAut σ)).mpr hx
  rw [coe_gluedEquiv_apply, coe_gluedEquiv_apply, gluedMap_eq hdir hcompat hN hx,
    gluedMap_eq hdir hcompat hN hy, ← hxy, hequiv N hN σ _ hx]

end Gluing

section Family

/-- An element `x` of the separable closure of `K` lies in a finite Galois subextension of
`AlgebraicClosure K`: the normal closure of `K⟮x⟯`, finite as `K⟮x⟯` is, and separable as it lies in
the separable closure, which is normal. -/
theorem exists_finiteDimensional_isGalois_mem {K : Type*} [Field K] {x : AlgebraicClosure K}
    (hx : x ∈ separableClosure K (AlgebraicClosure K)) :
    ∃ N : IntermediateField K (AlgebraicClosure K), FiniteDimensional K N ∧ IsGalois K N ∧
      x ∈ N := by
  have : FiniteDimensional K K⟮x⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have hle : normalClosure K K⟮x⟯ (AlgebraicClosure K) ≤
      separableClosure K (AlgebraicClosure K) :=
    normalClosure_le_iff_of_normal.mpr (adjoin_simple_le_iff.mpr hx)
  have := (le_separableClosure_iff K _ _).mp hle
  exact ⟨normalClosure K K⟮x⟯ (AlgebraicClosure K), inferInstance, ⟨⟩,
    le_normalClosure K⟮x⟯ (mem_adjoin_simple_self K x)⟩

variable {K₀ K₁ : Type*} [Field K₀] [Field K₁]

/-- The finite Galois subextensions of `AlgebraicClosure K₀` containing `ρ` form a directed family:
the compositum of two of them is one. -/
theorem directedOn_setOf_finiteDimensional_isGalois_mem (ρ : AlgebraicClosure K₀) :
    DirectedOn (· ≤ ·) {N : IntermediateField K₀ (AlgebraicClosure K₀) |
      FiniteDimensional K₀ N ∧ IsGalois K₀ N ∧ ρ ∈ N} := by
  rintro N ⟨hNf, hNg, hNρ⟩ M ⟨hMf, hMg, -⟩
  exact ⟨N ⊔ M, ⟨inferInstance, inferInstance, le_sup_left (a := N) hNρ⟩, le_sup_left,
    le_sup_right⟩

/-- For `ρ` separable over `K₀`, the finite Galois subextensions of `AlgebraicClosure K₀` containing
`ρ` cover the separable closure: the compositum of one containing `ρ` and one containing `x`
contains both. -/
theorem exists_mem_setOf_finiteDimensional_isGalois_mem {ρ : AlgebraicClosure K₀}
    (hρ : ρ ∈ separableClosure K₀ (AlgebraicClosure K₀)) {x : AlgebraicClosure K₀}
    (hx : x ∈ separableClosure K₀ (AlgebraicClosure K₀)) :
    ∃ N ∈ {N : IntermediateField K₀ (AlgebraicClosure K₀) |
      FiniteDimensional K₀ N ∧ IsGalois K₀ N ∧ ρ ∈ N}, x ∈ N := by
  obtain ⟨N, hNf, hNg, hxN⟩ := exists_finiteDimensional_isGalois_mem hx
  obtain ⟨M, hMf, hMg, hρM⟩ := exists_finiteDimensional_isGalois_mem hρ
  exact ⟨N ⊔ M, ⟨inferInstance, inferInstance, le_sup_right (a := N) hρM⟩,
    le_sup_left (a := N) hxN⟩

/-- For `ρ` separable over `K₀`, the fields corresponding under `α` to the finite Galois
subextensions of `AlgebraicClosure K₀` containing `ρ` cover the separable closure of `K₁`. An
element `y` of it lies in a finite Galois subextension over `K₁`, the field corresponding under `α`
to the one corresponding to it under `α.symm`, which is finite Galois over `K₀`
(`LocalFieldReconstruction.correspondingField_symm_correspondingField`); and the compositum of the
latter with a finite Galois subextension containing `ρ` corresponds to a field containing `y`. -/
theorem exists_mem_setOf_finiteDimensional_isGalois_mem_correspondingField
    (α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁) {ρ : AlgebraicClosure K₀}
    (hρ : ρ ∈ separableClosure K₀ (AlgebraicClosure K₀)) {y : AlgebraicClosure K₁}
    (hy : y ∈ separableClosure K₁ (AlgebraicClosure K₁)) :
    ∃ N ∈ {N : IntermediateField K₀ (AlgebraicClosure K₀) |
      FiniteDimensional K₀ N ∧ IsGalois K₀ N ∧ ρ ∈ N}, y ∈ correspondingField α N := by
  obtain ⟨N₁, hN₁f, hN₁g, hyN₁⟩ := exists_finiteDimensional_isGalois_mem hy
  obtain ⟨M, hMf, hMg, hρM⟩ := exists_finiteDimensional_isGalois_mem hρ
  have h : correspondingField α (correspondingField α.symm N₁) = N₁ :=
    correspondingField_symm_correspondingField α.symm N₁
  refine ⟨correspondingField α.symm N₁ ⊔ M,
    ⟨inferInstance, inferInstance, le_sup_right (a := correspondingField α.symm N₁) hρM⟩, ?_⟩
  exact correspondingField_mono α le_sup_left (h.symm ▸ hyN₁)

end Family

section Compatible

/-- `α` is conjugation by an isomorphism of algebraic closures extending one of `K₀` onto `K₁`,
given a directed family `𝓕` of finite Galois subextensions covering the separable closure of `K₀`,
whose corresponding fields cover that of `K₁` and satisfy Artin–Schreier rigidity with a finite
error set, and for each `N` in `𝓕` an isomorphism of algebraic closures mapping `N` onto
`correspondingField α N` and Artin–Schreier compatible with `α` from `N` to
`correspondingField α N`. By compatibility
(`LocalFieldReconstruction.eq_of_isASCompatible_of_le_of_le`) the isomorphisms glue into one of the
separable closures, `LocalFieldReconstruction.gluedEquiv`, which carries `galoisAut σ` to
`galoisAut (α σ)` by equivariance (`LocalFieldReconstruction.apply_galoisAut_of_isASCompatible`), so
`LocalFieldReconstruction.exists_ringEquiv_eq_conjugate_of_separableClosure` applies. The gluing
follows that of the field isomorphisms in the deduction of the mixed-characteristic case
([Abrashkin 2010, §7.4][Abrashkin2010]); here it completes the deduction of the theorem for absolute
Galois groups from the one for maximal pro-`p` quotients ([Abrashkin 2010, p.2][Abrashkin2010]). -/
theorem exists_ringEquiv_eq_conjugate_of_forall_exists_isASCompatible
    {K₀ K₁ : Type*} [Field K₀] [Field K₁] (p : ℕ) [Fact p.Prime] [CharP K₀ p] [CharP K₁ p]
    (α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁)
    (𝓕 : Set (IntermediateField K₀ (AlgebraicClosure K₀)))
    (hfin : ∀ N ∈ 𝓕, FiniteDimensional K₀ N) (hgal : ∀ N ∈ 𝓕, IsGalois K₀ N)
    (hdir : ∀ N ∈ 𝓕, ∀ M ∈ 𝓕, ∃ L ∈ 𝓕, N ≤ L ∧ M ≤ L)
    (hcov : ∀ x ∈ separableClosure K₀ (AlgebraicClosure K₀), ∃ N ∈ 𝓕, x ∈ N)
    (hcov' : ∀ y ∈ separableClosure K₁ (AlgebraicClosure K₁), ∃ N ∈ 𝓕,
      y ∈ correspondingField α N)
    (hrig : ∀ N ∈ 𝓕, ∀ ε : correspondingField α N ≃+* correspondingField α N,
      ∀ S : Set (correspondingField α N), S.Finite →
        (∀ x, ∃ s ∈ S, ∃ y, ε x - x = s + (y ^ p - y)) → ε = RingEquiv.refl _)
    (hΘ : ∀ N ∈ 𝓕, ∃ Θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
      (∀ x, x ∈ N ↔ Θ x ∈ correspondingField α N) ∧
        IsASCompatible p α N (correspondingField α N) Θ) :
    ∃ f : K₀ ≃+* K₁, ∃ θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
      ∃ hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a),
        ∀ σ, α σ = conjugate hθ σ := by
  -- step 1: one isomorphism `Θ N` for each `N`, as `hΘ` provides for the members of `𝓕`
  obtain ⟨N₀, hN₀, -⟩ := hcov 0 (zero_mem _)
  have hΘ' : ∀ N, ∃ Θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁, N ∈ 𝓕 →
      (∀ x, x ∈ N ↔ Θ x ∈ correspondingField α N) ∧
        IsASCompatible p α N (correspondingField α N) Θ := by
    intro N
    by_cases hN : N ∈ 𝓕
    · obtain ⟨Θ, h⟩ := hΘ N hN
      exact ⟨Θ, fun _ ↦ h⟩
    · exact ⟨(hΘ N₀ hN₀).choose, fun h ↦ absurd h hN⟩
  choose Θ hΘN using hΘ'
  -- step 2: the isomorphisms for `N ≤ M` agree on `N`
  have hcompat : ∀ N ∈ 𝓕, ∀ M ∈ 𝓕, N ≤ M → ∀ x ∈ N, Θ M x = Θ N x := by
    intro N hN M hM hNM
    have := hfin M hM
    have := hgal M hM
    exact eq_of_isASCompatible_of_le_of_le p α hNM (correspondingField_mono α hNM)
      (fixingSubgroup_correspondingField α N).symm (fixingSubgroup_correspondingField α M).symm
      (hrig N hN) (hrig M hM) (hΘN N hN).1 (hΘN N hN).2 (hΘN M hM).1 (hΘN M hM).2
  -- step 3: each `Θ N` carries `galoisAut τ` to `galoisAut (α τ)` on `N`
  have hequiv : ∀ N ∈ 𝓕, ∀ τ : Field.absoluteGaloisGroup K₀, ∀ x ∈ N,
      Θ N (galoisAut τ x) = galoisAut (α τ) (Θ N x) := by
    intro N hN τ x hx
    have := hfin N hN
    have := hgal N hN
    exact apply_galoisAut_of_isASCompatible p α (fixingSubgroup_correspondingField α N).symm
      (hrig N hN) (hΘN N hN).1 (hΘN N hN).2 τ hx
  -- step 4: glue, and extend to the algebraic closures
  have hmem : ∀ N ∈ 𝓕, ∀ x, x ∈ N ↔ Θ N x ∈ correspondingField α N := fun N hN ↦ (hΘN N hN).1
  exact exists_ringEquiv_eq_conjugate_of_separableClosure α
    (gluedEquiv α hdir hcompat hgal hcov hcov' hmem)
    (galoisAut_gluedEquiv_apply α hdir hcompat hgal hcov hcov' hmem hequiv)

/-- The gluing for the family of the finite Galois subextensions of `AlgebraicClosure K₀` containing
a separable element `ρ`: `α` is conjugation by an isomorphism of algebraic closures extending one of
`K₀` onto `K₁` when, for each such `N`, Artin–Schreier rigidity with a finite error set holds on
`correspondingField α N` and some isomorphism of algebraic closures mapping `N` onto
`correspondingField α N` is Artin–Schreier compatible with `α` from `N` to `correspondingField α N`.
The family is directed and covers both separable closures
(`LocalFieldReconstruction.directedOn_setOf_finiteDimensional_isGalois_mem`,
`LocalFieldReconstruction.exists_mem_setOf_finiteDimensional_isGalois_mem`,
`LocalFieldReconstruction.exists_mem_setOf_finiteDimensional_isGalois_mem_correspondingField`), so
`LocalFieldReconstruction.exists_ringEquiv_eq_conjugate_of_forall_exists_isASCompatible` applies. -/
theorem exists_ringEquiv_eq_conjugate_of_forall_isGalois_exists_isASCompatible
    {K₀ K₁ : Type*} [Field K₀] [Field K₁] (p : ℕ) [Fact p.Prime] [CharP K₀ p] [CharP K₁ p]
    (α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁) {ρ : AlgebraicClosure K₀}
    (hρ : ρ ∈ separableClosure K₀ (AlgebraicClosure K₀))
    (hrig : ∀ (N : IntermediateField K₀ (AlgebraicClosure K₀)) [FiniteDimensional K₀ N]
      [IsGalois K₀ N], ρ ∈ N → ∀ ε : correspondingField α N ≃+* correspondingField α N,
        ∀ S : Set (correspondingField α N), S.Finite →
          (∀ x, ∃ s ∈ S, ∃ y, ε x - x = s + (y ^ p - y)) → ε = RingEquiv.refl _)
    (hΘ : ∀ (N : IntermediateField K₀ (AlgebraicClosure K₀)) [FiniteDimensional K₀ N]
      [IsGalois K₀ N], ρ ∈ N → ∃ Θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
        (∀ x, x ∈ N ↔ Θ x ∈ correspondingField α N) ∧
          IsASCompatible p α N (correspondingField α N) Θ) :
    ∃ f : K₀ ≃+* K₁, ∃ θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
      ∃ hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a),
        ∀ σ, α σ = conjugate hθ σ :=
  exists_ringEquiv_eq_conjugate_of_forall_exists_isASCompatible p α
    {N | FiniteDimensional K₀ N ∧ IsGalois K₀ N ∧ ρ ∈ N} (fun _ hN ↦ hN.1) (fun _ hN ↦ hN.2.1)
    (directedOn_setOf_finiteDimensional_isGalois_mem ρ)
    (fun _ hx ↦ exists_mem_setOf_finiteDimensional_isGalois_mem hρ hx)
    (fun _ hy ↦ exists_mem_setOf_finiteDimensional_isGalois_mem_correspondingField α hρ hy)
    (fun N hN ↦ @hrig N hN.1 hN.2.1 hN.2.2) (fun N hN ↦ @hΘ N hN.1 hN.2.1 hN.2.2)

end Compatible

end LocalFieldReconstruction
