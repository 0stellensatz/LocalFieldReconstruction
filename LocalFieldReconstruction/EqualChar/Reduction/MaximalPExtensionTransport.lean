module

public import Mathlib
public import TauCeti.Topology.Algebra.Group.ClosedSubgroup
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.KernelSubgroup
public import LocalFieldReconstruction.AbsoluteGaloisGroup.MaximalPExtension
public import LocalFieldReconstruction.EqualChar.Reduction.Gluing

/-!
# Transport of the maximal `p`-extension along an isomorphism of algebraic closures

Let `f : K₀ ≃+* K₁` be an isomorphism of fields, and
`θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁` an isomorphism extending it, as `hθ` says.
Conjugation by `θ`, the map `conjugate hθ`, is an isomorphism `conjugateEquiv hθ` of topological
groups between the absolute Galois groups. It carries `proPKernel K₀ p` onto `proPKernel K₁ p`, so
induces an isomorphism `proPQuotientCongr hθ p` of the maximal pro-`p` quotients. And `θ` maps the
maximal `p`-extension `maximalPExtension K₀ p` onto `maximalPExtension K₁ p`, which the field alone
determines, so restricts to an isomorphism `maximalPExtensionEquiv hθ p` of maximal `p`-extensions,
through which `proPQuotientCongr hθ p` acts.

Conversely, the image of an element of `Field.absoluteGaloisGroup K` in `ProPQuotient K p` is
determined by its action on `maximalPExtension K p`, and an isomorphism `μ` of maximal
`p`-extensions through which an isomorphism `g` of maximal pro-`p` quotients acts extends to an
isomorphism `θ` of algebraic closures, which maps `K₀` onto `K₁`; `g` is then induced by conjugation
by `θ`. This is how the identification of the maximal `p`-extensions in the reconstruction of a
local field of characteristic `p` from its Galois group ([Abrashkin 2010, §6, p.44][Abrashkin2010])
yields an isomorphism of algebraic closures.

Finally, an intermediate field `N` of `AlgebraicClosure K` inside `maximalPExtension K p` has the
same maximal `p`-extension as `K` ([Abrashkin 2010, §6, p.44][Abrashkin2010]). In the group,
`proPKernel N p` is the preimage of `proPKernel K p` under the embedding
`absoluteGaloisGroupIncl N`; in the field, `algebraicClosureEquiv N` maps `maximalPExtension N p`
onto `maximalPExtension K p`.

## Main definitions

* `LocalFieldReconstruction.conjugateEquiv hθ`: conjugation by `θ`, as an isomorphism
  `Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁`.
* `LocalFieldReconstruction.proPQuotientCongr hθ p`: the isomorphism
  `ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p` it induces.
* `LocalFieldReconstruction.maximalPExtensionEquiv hθ p`: the restriction of `θ`, an isomorphism
  `maximalPExtension K₀ p ≃+* maximalPExtension K₁ p`.
* `LocalFieldReconstruction.maximalPExtensionEquivOfLE hN`: for `N` inside `maximalPExtension K p`,
  the isomorphism over `N` of `maximalPExtension N p` onto `maximalPExtension K p`.

## Main statements

* `LocalFieldReconstruction.apply_mem_maximalPExtension_iff`: `θ` maps `maximalPExtension K₀ p` onto
  `maximalPExtension K₁ p`.
* `LocalFieldReconstruction.galoisAut_maximalPExtensionEquiv`: `proPQuotientCongr hθ p` acts through
  `maximalPExtensionEquiv hθ p`.
* `LocalFieldReconstruction.mk_eq_mk_iff_forall_maximalPExtension`: two elements of
  `Field.absoluteGaloisGroup K` have the same image in `ProPQuotient K p` exactly when they agree on
  `maximalPExtension K p`.
* `LocalFieldReconstruction.exists_ringEquiv_eq_conjugate_of_maximalPExtension`: an isomorphism `μ`
  of maximal `p`-extensions through which an isomorphism `g` of maximal pro-`p` quotients acts
  extends to an isomorphism `θ` of algebraic closures mapping `K₀` onto `K₁`, and `g` maps the image
  of `σ` to that of `conjugate hθ σ`.
* `LocalFieldReconstruction.proPKernel_eq_comap_absoluteGaloisGroupIncl`: for `N` inside
  `maximalPExtension K p`, `proPKernel N p` is the preimage of `proPKernel K p`.
* `LocalFieldReconstruction.algebraicClosureEquiv_mem_maximalPExtension_iff`,
  `LocalFieldReconstruction.map_algebraicClosureEquiv_maximalPExtension`: for `N` inside
  `maximalPExtension K p`, `algebraicClosureEquiv N` maps `maximalPExtension N p` onto
  `maximalPExtension K p`.

## Implementation notes

* `conjugate hθ σ` acts as `θ.symm`, then `σ`, then `θ`, maps being composed in the standard order,
  in which `LocalFieldReconstruction.conjugate_trans` reads
  `conjugate (trans_apply_algebraMap hθ₁ hθ₂) σ = conjugate hθ₂ (conjugate hθ₁ σ)`. The source
  composes maps from left to right, so its products of maps read in the opposite order.
* `conjugate hθ` is continuous as it is `Field.absoluteGaloisGroup.mapOfAlgebra K₁ K₀`, once `K₀` is
  made an algebra over `K₁` through `f.symm`, and `AlgebraicClosure K₀` one over
  `AlgebraicClosure K₁` through `θ.symm`. These algebra structures are set up inside the proof only:
  as instances they would make `K₀` an algebra over `K₁` in every later declaration.
* The extension `θ` of `μ` in `exists_ringEquiv_eq_conjugate_of_maximalPExtension` is a choice, made
  by `IsAlgClosure.equivOfEquiv`. Two extensions of `μ` differ by an automorphism of
  `AlgebraicClosure K₁` fixing `maximalPExtension K₁ p`, that is, by an element of
  `proPKernel K₁ p`. They restrict to the same isomorphism of `K₀` onto `K₁`, as `K₀` lies in
  `maximalPExtension K₀ p`, and conjugation by them induces the same isomorphism of maximal pro-`p`
  quotients, as `proPKernel K₁ p` is normal. So `θ` is determined by `μ` only up to
  `proPKernel K₁ p`, which the conclusion does not see.
* The field form of the statement for `N` inside `maximalPExtension K p` is stated through
  `algebraicClosureEquiv N`, a choice. Another isomorphism of `AlgebraicClosure N` onto
  `AlgebraicClosure K` over `N` differs from it by an element of `Field.absoluteGaloisGroup N`,
  which maps `maximalPExtension N p` onto itself.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
* [MilneFT] J. S. Milne, *Fields and Galois Theory*, version 5.10, course notes (2022),
  <https://www.jmilne.org/math/CourseNotes/FT.pdf>.
-/

@[expose] public section

namespace LocalFieldReconstruction

open IntermediateField

/-! ## Conjugation by an isomorphism of algebraic closures -/

section Conjugation

variable {K₀ K₁ K₂ : Type*} [Field K₀] [Field K₁] [Field K₂]

/-- Every field isomorphism `f : K₀ ≃+* K₁` extends to an isomorphism of algebraic closures
(`IsAlgClosure.equivOfEquiv`). -/
theorem exists_algebraicClosure_ringEquiv (f : K₀ ≃+* K₁) :
    ∃ θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
      ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a) :=
  ⟨IsAlgClosure.equivOfEquiv (AlgebraicClosure K₀) (AlgebraicClosure K₁) f,
    IsAlgClosure.equivOfEquiv_algebraMap _ _ f⟩

/-- If `θ₁` extends `f₁` and `θ₂` extends `f₂`, then `θ₁.trans θ₂` extends `f₁.trans f₂`. -/
theorem trans_apply_algebraMap {f₁ : K₀ ≃+* K₁} {θ₁ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁}
    (hθ₁ : ∀ a : K₀, θ₁ (algebraMap K₀ _ a) = algebraMap K₁ _ (f₁ a)) {f₂ : K₁ ≃+* K₂}
    {θ₂ : AlgebraicClosure K₁ ≃+* AlgebraicClosure K₂}
    (hθ₂ : ∀ a : K₁, θ₂ (algebraMap K₁ _ a) = algebraMap K₂ _ (f₂ a)) (a : K₀) :
    (θ₁.trans θ₂) (algebraMap K₀ _ a) = algebraMap K₂ _ ((f₁.trans f₂) a) := by
  rw [RingEquiv.trans_apply, hθ₁, hθ₂, RingEquiv.trans_apply]

/-- Conjugation by `θ₁.trans θ₂` is conjugation by `θ₁`, then by `θ₂`. -/
theorem conjugate_trans {f₁ : K₀ ≃+* K₁} {θ₁ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁}
    (hθ₁ : ∀ a : K₀, θ₁ (algebraMap K₀ _ a) = algebraMap K₁ _ (f₁ a)) {f₂ : K₁ ≃+* K₂}
    {θ₂ : AlgebraicClosure K₁ ≃+* AlgebraicClosure K₂}
    (hθ₂ : ∀ a : K₁, θ₂ (algebraMap K₁ _ a) = algebraMap K₂ _ (f₂ a))
    (σ : Field.absoluteGaloisGroup K₀) :
    conjugate (trans_apply_algebraMap hθ₁ hθ₂) σ = conjugate hθ₂ (conjugate hθ₁ σ) :=
  AlgEquiv.ext fun _ ↦ rfl

variable {f : K₀ ≃+* K₁} {θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁}
  (hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a))

include hθ in
/-- If `θ` extends `f`, then `θ.symm` extends `f.symm`. -/
theorem symm_apply_algebraMap (b : K₁) :
    θ.symm (algebraMap K₁ _ b) = algebraMap K₀ _ (f.symm b) := by
  rw [RingEquiv.symm_apply_eq, hθ, RingEquiv.apply_symm_apply]

/-- Conjugation by `θ` is multiplicative. -/
theorem conjugate_mul (σ τ : Field.absoluteGaloisGroup K₀) :
    conjugate hθ (σ * τ) = conjugate hθ σ * conjugate hθ τ :=
  AlgEquiv.ext fun _ ↦ congrArg θ (congrArg (galoisAut σ) (θ.symm_apply_apply _).symm)

/-- Conjugation by `θ` maps `1` to `1`. -/
theorem conjugate_one : conjugate hθ 1 = 1 :=
  AlgEquiv.ext fun y ↦ θ.apply_symm_apply y

/-- Conjugation by `θ.symm` undoes conjugation by `θ`. -/
theorem conjugate_symm_conjugate (σ : Field.absoluteGaloisGroup K₀) :
    conjugate (symm_apply_algebraMap hθ) (conjugate hθ σ) = σ :=
  AlgEquiv.ext fun x ↦
    (θ.symm_apply_apply _).trans (congrArg (galoisAut σ) (θ.symm_apply_apply x))

/-- Conjugation by `θ` undoes conjugation by `θ.symm`. -/
theorem conjugate_conjugate_symm (τ : Field.absoluteGaloisGroup K₁) :
    conjugate hθ (conjugate (symm_apply_algebraMap hθ) τ) = τ :=
  AlgEquiv.ext fun y ↦
    (θ.apply_symm_apply _).trans (congrArg (galoisAut τ) (θ.apply_symm_apply y))

/-- Conjugation by `θ` is continuous: it is `Field.absoluteGaloisGroup.mapOfAlgebra K₁ K₀`, once
`K₀` is made an algebra over `K₁` through `f.symm`, and `AlgebraicClosure K₀` one over
`AlgebraicClosure K₁` through `θ.symm`. -/
theorem continuous_conjugate : Continuous (conjugate hθ) := by
  -- The algebra structures are local: what is needed of them is stated as soon as they exist.
  let : Algebra K₁ K₀ := f.symm.toRingHom.toAlgebra
  have hK (c : K₁) : algebraMap K₁ (AlgebraicClosure K₀) c = θ.symm (algebraMap K₁ _ c) :=
    (IsScalarTower.algebraMap_apply K₁ K₀ (AlgebraicClosure K₀) c).trans
      (symm_apply_algebraMap hθ c).symm
  let : Algebra (AlgebraicClosure K₁) (AlgebraicClosure K₀) := θ.symm.toRingHom.toAlgebra
  have : IsScalarTower K₁ (AlgebraicClosure K₁) (AlgebraicClosure K₀) :=
    IsScalarTower.of_algebraMap_eq hK
  refine (Field.absoluteGaloisGroup.mapOfAlgebra K₁ K₀).continuous.congr fun σ ↦
    AlgEquiv.ext fun x ↦ θ.symm.injective ?_
  exact (TauCeti.absoluteGaloisGroup_mapOfAlgebra_commutes K₁ K₀ σ x).trans
    (θ.symm_apply_apply _).symm

/-- Conjugation by `θ`, as an isomorphism of topological groups
`Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁`, with inverse conjugation by
`θ.symm`. -/
noncomputable def conjugateEquiv :
    Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁ where
  toFun := conjugate hθ
  invFun := conjugate (symm_apply_algebraMap hθ)
  left_inv := conjugate_symm_conjugate hθ
  right_inv := conjugate_conjugate_symm hθ
  map_mul' := conjugate_mul hθ
  continuous_toFun := continuous_conjugate hθ
  continuous_invFun := continuous_conjugate (symm_apply_algebraMap hθ)

/-- `conjugateEquiv hθ σ` is `conjugate hθ σ`. -/
@[simp]
theorem conjugateEquiv_apply (σ : Field.absoluteGaloisGroup K₀) :
    conjugateEquiv hθ σ = conjugate hθ σ :=
  rfl

/-- The inverse of `conjugateEquiv hθ` is conjugation by `θ.symm`. -/
@[simp]
theorem conjugateEquiv_symm_apply (τ : Field.absoluteGaloisGroup K₁) :
    (conjugateEquiv hθ).symm τ = conjugate (symm_apply_algebraMap hθ) τ :=
  rfl

end Conjugation

/-! ## The maximal pro-`p` quotients -/

section ProPQuotient

variable {K₀ K₁ K₂ : Type*} [Field K₀] [Field K₁] [Field K₂] {f : K₀ ≃+* K₁}
  {θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁}
  (hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a)) (p : ℕ)

/-- Tau Ceti's pro-`p` kernel of `Field.absoluteGaloisGroup K` is `proPKernel K p`: both are the
intersection of the open normal subgroups with quotient a `p`-group. -/
private theorem tauCeti_proPKernel_eq (K : Type*) [Field K] :
    TauCeti.proPKernel p (Field.absoluteGaloisGroup K) = proPKernel K p := by
  ext σ
  rw [TauCeti.mem_proPKernel_iff, proPKernel]
  simp only [Subgroup.mem_iInf]

/-- Conjugation by `θ` maps `proPKernel K₀ p` onto `proPKernel K₁ p`, as every isomorphism of
topological groups maps the pro-`p` kernel of its source onto that of its target. -/
theorem map_proPKernel_conjugateEquiv :
    (proPKernel K₀ p).map
        ((conjugateEquiv hθ : Field.absoluteGaloisGroup K₀ ≃* Field.absoluteGaloisGroup K₁) :
          Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) =
      proPKernel K₁ p := by
  rw [← tauCeti_proPKernel_eq, ← tauCeti_proPKernel_eq]
  exact TauCeti.map_proPKernel_eq (conjugateEquiv hθ)

variable {p} in
/-- `conjugate hθ σ` lies in `proPKernel K₁ p` exactly when `σ` lies in `proPKernel K₀ p`. -/
theorem conjugate_mem_proPKernel_iff {σ : Field.absoluteGaloisGroup K₀} :
    conjugate hθ σ ∈ proPKernel K₁ p ↔ σ ∈ proPKernel K₀ p := by
  rw [← map_proPKernel_conjugateEquiv hθ p]
  exact Subgroup.mem_map_iff_mem (conjugateEquiv hθ).injective

/-- The isomorphism of maximal pro-`p` quotients `ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p` induced
by conjugation by `θ`: it maps the image of `σ` to that of `conjugate hθ σ`. -/
noncomputable def proPQuotientCongr : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p :=
  (conjugateEquiv hθ).quotientCongr (proPKernel K₀ p) (proPKernel K₁ p)
    (map_proPKernel_conjugateEquiv hθ p)

/-- `proPQuotientCongr hθ p` maps the image of `σ` to that of `conjugate hθ σ`. -/
@[simp]
theorem proPQuotientCongr_mk (σ : Field.absoluteGaloisGroup K₀) :
    proPQuotientCongr hθ p (QuotientGroup.mk σ) = QuotientGroup.mk (conjugate hθ σ) :=
  ContinuousMulEquiv.quotientCongr_mk _ _ _ _ σ

/-- The inverse of `proPQuotientCongr hθ p` maps the image of `τ` to that of its conjugate by
`θ.symm`. -/
@[simp]
theorem proPQuotientCongr_symm_mk (τ : Field.absoluteGaloisGroup K₁) :
    (proPQuotientCongr hθ p).symm (QuotientGroup.mk τ) =
      QuotientGroup.mk (conjugate (symm_apply_algebraMap hθ) τ) :=
  ContinuousMulEquiv.quotientCongr_symm_mk _ _ _ _ τ

/-- The isomorphism of maximal pro-`p` quotients induced by `θ₁.trans θ₂` is that induced by `θ₁`,
then that induced by `θ₂`. -/
theorem proPQuotientCongr_trans {f₁ : K₀ ≃+* K₁}
    {θ₁ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁}
    (hθ₁ : ∀ a : K₀, θ₁ (algebraMap K₀ _ a) = algebraMap K₁ _ (f₁ a)) {f₂ : K₁ ≃+* K₂}
    {θ₂ : AlgebraicClosure K₁ ≃+* AlgebraicClosure K₂}
    (hθ₂ : ∀ a : K₁, θ₂ (algebraMap K₁ _ a) = algebraMap K₂ _ (f₂ a)) :
    proPQuotientCongr (trans_apply_algebraMap hθ₁ hθ₂) p =
      (proPQuotientCongr hθ₁ p).trans (proPQuotientCongr hθ₂ p) := by
  refine ContinuousMulEquiv.ext fun q ↦ ?_
  induction q using QuotientGroup.induction_on with
  | H σ =>
    rw [ContinuousMulEquiv.trans_apply, proPQuotientCongr_mk, proPQuotientCongr_mk,
      proPQuotientCongr_mk, conjugate_trans]

variable {p} in
/-- Two elements of `Field.absoluteGaloisGroup K` have the same image in `ProPQuotient K p` exactly
when they agree on `maximalPExtension K p`, whose fixing subgroup is `proPKernel K p`
([Milne 2022, Thm. 7.13, p.98][MilneFT]). -/
theorem mk_eq_mk_iff_forall_maximalPExtension {K : Type*} [Field K]
    {σ τ : Field.absoluteGaloisGroup K} :
    (QuotientGroup.mk σ : ProPQuotient K p) = QuotientGroup.mk τ ↔
      ∀ x ∈ maximalPExtension K p, galoisAut σ x = galoisAut τ x := by
  rw [QuotientGroup.eq]
  refine ⟨fun h x hx ↦ ?_, fun h ↦ (fixingSubgroup_maximalPExtension K p).le
    ((mem_fixingSubgroup_iff _ _).mpr fun x hx ↦ ?_)⟩
  · have hσ := (mem_fixingSubgroup_iff _ _).mp ((fixingSubgroup_maximalPExtension K p).ge h) x hx
    change (galoisAut σ).symm (galoisAut τ x) = x at hσ
    exact ((AlgEquiv.symm_apply_eq _).mp hσ).symm
  · change (galoisAut σ).symm (galoisAut τ x) = x
    exact (AlgEquiv.symm_apply_eq _).mpr (h x hx).symm

end ProPQuotient

/-! ## The image of the maximal `p`-extension -/

section Image

variable {K₀ K₁ : Type*} [Field K₀] [Field K₁] {f : K₀ ≃+* K₁}
  {θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁}
  (hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a)) {p : ℕ}

include hθ

/-- If `x` is separable over `K₀`, then `θ x` is separable over `K₁`: it is a root of the image
under `f` of the minimal polynomial of `x`, which is separable. -/
private theorem apply_mem_separableClosure {x : AlgebraicClosure K₀}
    (hx : x ∈ separableClosure K₀ (AlgebraicClosure K₀)) :
    θ x ∈ separableClosure K₁ (AlgebraicClosure K₁) := by
  have h : (algebraMap K₁ (AlgebraicClosure K₁)).comp (f : K₀ →+* K₁) =
      (θ : AlgebraicClosure K₀ →+* AlgebraicClosure K₁).comp (algebraMap K₀ _) :=
    RingHom.ext fun a ↦ (hθ a).symm
  have hroot : Polynomial.aeval (θ x) ((minpoly K₀ x).map (f : K₀ →+* K₁)) = 0 :=
    (Polynomial.map_aeval_eq_aeval_map h _ x).symm.trans (by rw [minpoly.aeval, map_zero])
  exact mem_separableClosure_iff.mpr
    ((Polynomial.Separable.map (mem_separableClosure_iff.mp hx)).of_dvd (minpoly.dvd K₁ _ hroot))

/-- `θ x` is separable over `K₁` exactly when `x` is separable over `K₀`. -/
theorem apply_mem_separableClosure_iff {x : AlgebraicClosure K₀} :
    θ x ∈ separableClosure K₁ (AlgebraicClosure K₁) ↔
      x ∈ separableClosure K₀ (AlgebraicClosure K₀) := by
  refine ⟨fun h ↦ ?_, apply_mem_separableClosure hθ⟩
  simpa using apply_mem_separableClosure (symm_apply_algebraMap hθ) h

/-- If `x` lies in `maximalPExtension K₀ p`, then `θ x` lies in `maximalPExtension K₁ p`: it is
separable, and an element of `proPKernel K₁ p` is the conjugate by `θ` of one of `proPKernel K₀ p`,
which fixes `x`. -/
private theorem apply_mem_maximalPExtension {x : AlgebraicClosure K₀}
    (hx : x ∈ maximalPExtension K₀ p) : θ x ∈ maximalPExtension K₁ p := by
  obtain ⟨hxs, hxf⟩ := mem_maximalPExtension_iff.mp hx
  refine mem_maximalPExtension_iff.mpr
    ⟨(apply_mem_separableClosure_iff hθ).mpr hxs, fun τ hτ ↦ ?_⟩
  obtain ⟨σ, rfl⟩ := exists_conjugate_eq hθ τ
  rw [galoisAut_conjugate_apply, RingEquiv.symm_apply_apply,
    hxf σ ((conjugate_mem_proPKernel_iff hθ).mp hτ)]

/-- `θ` maps `maximalPExtension K₀ p` onto `maximalPExtension K₁ p`: the maximal `p`-extension is
determined by the field. -/
theorem apply_mem_maximalPExtension_iff {x : AlgebraicClosure K₀} :
    θ x ∈ maximalPExtension K₁ p ↔ x ∈ maximalPExtension K₀ p := by
  refine ⟨fun h ↦ ?_, apply_mem_maximalPExtension hθ⟩
  simpa using apply_mem_maximalPExtension (symm_apply_algebraMap hθ) h

variable (p) in
/-- The isomorphism of maximal `p`-extensions `maximalPExtension K₀ p ≃+* maximalPExtension K₁ p`
that `θ` restricts to. -/
noncomputable def maximalPExtensionEquiv : maximalPExtension K₀ p ≃+* maximalPExtension K₁ p :=
  θ.restrict (maximalPExtension K₀ p) (maximalPExtension K₁ p) fun _ ↦
    (apply_mem_maximalPExtension_iff hθ).symm

/-- `maximalPExtensionEquiv hθ p x` is `θ x`. -/
@[simp]
theorem coe_maximalPExtensionEquiv (x : maximalPExtension K₀ p) :
    (maximalPExtensionEquiv hθ p x : AlgebraicClosure K₁) = θ x :=
  rfl

/-- `maximalPExtensionEquiv hθ p` carries the action of `σ` to that of `conjugate hθ σ`. -/
theorem galoisAut_conjugate_maximalPExtensionEquiv (σ : Field.absoluteGaloisGroup K₀)
    (x : maximalPExtension K₀ p) :
    galoisAut (conjugate hθ σ) (maximalPExtensionEquiv hθ p x : AlgebraicClosure K₁) =
      θ (galoisAut σ (x : AlgebraicClosure K₀)) := by
  rw [coe_maximalPExtensionEquiv, galoisAut_conjugate_apply, RingEquiv.symm_apply_apply]

/-- `proPQuotientCongr hθ p` acts through `maximalPExtensionEquiv hθ p`: whenever it maps the image
of `σ` to that of `τ`, `galoisAut τ` acts on `maximalPExtension K₁ p` as `galoisAut σ` does on
`maximalPExtension K₀ p`, carried over by `maximalPExtensionEquiv hθ p`. -/
theorem galoisAut_maximalPExtensionEquiv (σ : Field.absoluteGaloisGroup K₀)
    (τ : Field.absoluteGaloisGroup K₁)
    (hστ : proPQuotientCongr hθ p (QuotientGroup.mk σ) = QuotientGroup.mk τ)
    (x y : maximalPExtension K₀ p) (hxy : galoisAut σ (x : AlgebraicClosure K₀) = y) :
    galoisAut τ (maximalPExtensionEquiv hθ p x : AlgebraicClosure K₁) =
      maximalPExtensionEquiv hθ p y := by
  rw [proPQuotientCongr_mk, mk_eq_mk_iff_forall_maximalPExtension] at hστ
  rw [← hστ _ (maximalPExtensionEquiv hθ p x).property,
    galoisAut_conjugate_maximalPExtensionEquiv, hxy, coe_maximalPExtensionEquiv]

end Image

/-! ## Extending an isomorphism of maximal `p`-extensions -/

section Extension

variable {K₀ K₁ : Type*} [Field K₀] [Field K₁]

/-- An isomorphism `μ` of maximal `p`-extensions through which an isomorphism `g` of maximal pro-`p`
quotients acts extends to an isomorphism `θ` of algebraic closures, which maps `K₀` onto `K₁`, and
`g` maps the image of each `σ` to that of `conjugate hθ σ`
([Abrashkin 2010, §6, p.44][Abrashkin2010]). The extension `θ` of `μ` is
`IsAlgClosure.equivOfEquiv`'s. It maps `K₀` onto `K₁`, the elements of the maximal `p`-extensions
fixed by every automorphism, so restricts to an isomorphism of `K₀` onto `K₁`
(`LocalFieldReconstruction.restrictBase`). And if `g` maps the image of `σ` to that of `τ`, then `τ`
and the conjugate of `σ` by `θ` agree on `maximalPExtension K₁ p`, hence have the same image in
`ProPQuotient K₁ p` (`LocalFieldReconstruction.mk_eq_mk_iff_forall_maximalPExtension`). -/
theorem exists_ringEquiv_eq_conjugate_of_maximalPExtension (p : ℕ)
    (g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p)
    (μ : maximalPExtension K₀ p ≃+* maximalPExtension K₁ p)
    (hμ : ∀ (σ : Field.absoluteGaloisGroup K₀) (τ : Field.absoluteGaloisGroup K₁),
      g (QuotientGroup.mk σ) = QuotientGroup.mk τ → ∀ x y : maximalPExtension K₀ p,
        galoisAut σ (x : AlgebraicClosure K₀) = y →
          galoisAut τ (μ x : AlgebraicClosure K₁) = μ y) :
    ∃ f : K₀ ≃+* K₁, ∃ θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
      ∃ hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a),
        ∀ σ, g (QuotientGroup.mk σ) = QuotientGroup.mk (conjugate hθ σ) := by
  -- step 1: the extension of `μ` to the algebraic closures
  let θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁ :=
    IsAlgClosure.equivOfEquiv (AlgebraicClosure K₀) (AlgebraicClosure K₁) μ
  have hθμ (x : maximalPExtension K₀ p) : θ (x : AlgebraicClosure K₀) = μ x :=
    IsAlgClosure.equivOfEquiv_algebraMap _ _ μ x
  have hθμ' (y : maximalPExtension K₁ p) : θ.symm (y : AlgebraicClosure K₁) = μ.symm y :=
    IsAlgClosure.equivOfEquiv_symm_algebraMap _ _ μ y
  have hσ (σ : Field.absoluteGaloisGroup K₀) (x : maximalPExtension K₀ p) :
      galoisAut σ (x : AlgebraicClosure K₀) ∈ maximalPExtension K₀ p :=
    galoisAut_mem_maximalPExtension σ x.property
  -- step 2: `θ` maps `K₀` onto `K₁`
  have hbase : ∀ x, x ∈ Set.range (algebraMap K₀ (AlgebraicClosure K₀)) ↔
      θ x ∈ Set.range (algebraMap K₁ (AlgebraicClosure K₁)) := by
    intro x
    constructor
    · rintro ⟨a, rfl⟩
      let x' : maximalPExtension K₀ p := ⟨_, IntermediateField.algebraMap_mem _ a⟩
      change θ (x' : AlgebraicClosure K₀) ∈ _
      rw [hθμ]
      refine mem_range_of_forall_galoisAut_apply_eq
        (maximalPExtension_le_separableClosure K₁ p (μ x').property) fun τ ↦ ?_
      obtain ⟨σ, hστ⟩ := QuotientGroup.mk_surjective (g.symm (QuotientGroup.mk τ))
      refine hμ σ τ ?_ x' x' ((galoisAut σ).commutes a)
      rw [hστ, ContinuousMulEquiv.apply_symm_apply]
    · rintro ⟨b, hb⟩
      let y : maximalPExtension K₁ p := ⟨_, IntermediateField.algebraMap_mem _ b⟩
      have hx : x = μ.symm y := by
        rw [← hθμ', ← θ.symm_apply_apply x, ← hb]
      rw [hx]
      refine mem_range_of_forall_galoisAut_apply_eq
        (maximalPExtension_le_separableClosure K₀ p (μ.symm y).property) fun σ ↦ ?_
      obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective (g (QuotientGroup.mk σ))
      have h := hμ σ τ hτ.symm (μ.symm y) ⟨_, hσ σ (μ.symm y)⟩ rfl
      rw [μ.apply_symm_apply] at h
      have h' : (⟨_, hσ σ (μ.symm y)⟩ : maximalPExtension K₀ p) = μ.symm y := by
        refine μ.injective (Subtype.ext ?_)
        rw [μ.apply_symm_apply, ← h]
        exact (galoisAut τ).commutes b
      exact congrArg Subtype.val h'
  -- step 3: `g` maps the image of `σ` to that of its conjugate by `θ`, as both act alike on
  -- `maximalPExtension K₁ p`
  refine ⟨restrictBase θ hbase, θ, fun a ↦ (algebraMap_restrictBase θ hbase a).symm, fun σ ↦ ?_⟩
  obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective (g (QuotientGroup.mk σ))
  rw [← hτ, mk_eq_mk_iff_forall_maximalPExtension]
  intro y hy
  have h := hμ σ τ hτ.symm (μ.symm ⟨y, hy⟩) ⟨_, hσ σ (μ.symm ⟨y, hy⟩)⟩ rfl
  rw [μ.apply_symm_apply, ← hθμ] at h
  exact h.trans (congrArg (fun z ↦ θ (galoisAut σ z)) (hθμ' ⟨y, hy⟩).symm)

end Extension

/-! ## Subextensions of the maximal `p`-extension -/

section Subextension

variable {K : Type*} [Field K] {p : ℕ} {N : IntermediateField K (AlgebraicClosure K)}

/-- For `N` inside `maximalPExtension K p`, `proPKernel K p` fixes `N`. -/
theorem proPKernel_le_fixingSubgroup (hN : N ≤ maximalPExtension K p) :
    proPKernel K p ≤ N.fixingSubgroup :=
  (le_maximalPExtension_iff_proPKernel_le p
    (hN.trans (maximalPExtension_le_separableClosure K p))).mp hN

variable (N) in
/-- `absoluteGaloisGroupIncl N` is a topological embedding, as a continuous injective map from a
compact space to a Hausdorff one. -/
theorem isEmbedding_absoluteGaloisGroupIncl : Topology.IsEmbedding (absoluteGaloisGroupIncl N) :=
  ((absoluteGaloisGroupIncl N).continuous.isClosedEmbedding
    (absoluteGaloisGroupIncl_injective N)).isEmbedding

/-- For `N` inside `maximalPExtension K p`, `proPKernel N p` is the preimage of `proPKernel K p`
under `absoluteGaloisGroupIncl N`: the image of `absoluteGaloisGroupIncl N`, the fixing subgroup of
`N`, contains `proPKernel K p` (`TauCeti.proPKernel_eq_comap_of_le_range`). -/
theorem proPKernel_eq_comap_absoluteGaloisGroupIncl (hN : N ≤ maximalPExtension K p) :
    proPKernel N p = (proPKernel K p).comap
      (absoluteGaloisGroupIncl N : Field.absoluteGaloisGroup N →* Field.absoluteGaloisGroup K) := by
  rw [← tauCeti_proPKernel_eq, ← tauCeti_proPKernel_eq]
  refine TauCeti.proPKernel_eq_comap_of_le_range _ (isEmbedding_absoluteGaloisGroupIncl N) ?_
  rw [tauCeti_proPKernel_eq]
  exact (proPKernel_le_fixingSubgroup hN).trans (range_absoluteGaloisGroupIncl N).ge

/-- For `N` inside `maximalPExtension K p`, `algebraicClosureEquiv N` maps `maximalPExtension N p`
onto `maximalPExtension K p`: the maximal `p`-extension of `N` is that of `K`
([Abrashkin 2010, §6, p.44][Abrashkin2010]). An element is separable over `N` exactly when it is
over `K`, `N` being separable over `K`; and `algebraicClosureEquiv N` carries the action of `σ` to
that of `absoluteGaloisGroupIncl N σ`, which lies in `proPKernel K p` exactly when `σ` lies in
`proPKernel N p`, every element of `proPKernel K p` being of this form. -/
theorem algebraicClosureEquiv_mem_maximalPExtension_iff (hN : N ≤ maximalPExtension K p)
    {y : AlgebraicClosure N} :
    algebraicClosureEquiv N y ∈ maximalPExtension K p ↔ y ∈ maximalPExtension N p := by
  have : Algebra.IsSeparable K N := (le_separableClosure_iff K (AlgebraicClosure K) N).mp
    (hN.trans (maximalPExtension_le_separableClosure K p))
  have hker := proPKernel_eq_comap_absoluteGaloisGroupIncl hN
  have hact (σ : Field.absoluteGaloisGroup N) :
      galoisAut (absoluteGaloisGroupIncl N σ) (algebraicClosureEquiv N y) =
        algebraicClosureEquiv N (galoisAut σ y) := by
    rw [galoisAut_absoluteGaloisGroupIncl_apply, AlgEquiv.symm_apply_apply]
  rw [mem_maximalPExtension_iff, mem_maximalPExtension_iff]
  refine and_congr ?_ ⟨fun h σ hσ ↦ (algebraicClosureEquiv N).injective ?_, fun h τ hτ ↦ ?_⟩
  · rw [← map_mem_separableClosure_iff
      (algebraicClosureEquiv N : AlgebraicClosure N →ₐ[N] AlgebraicClosure K),
      mem_separableClosure_iff, mem_separableClosure_iff]
    exact ⟨fun h ↦ h.tower_top (L := N), fun h ↦ h.of_algebra_isSeparable_of_isSeparable K⟩
  · rw [← hact]
    exact h _ (hker.le hσ)
  · obtain ⟨σ, rfl⟩ := (range_absoluteGaloisGroupIncl N).ge (proPKernel_le_fixingSubgroup hN hτ)
    exact (hact σ).trans (congrArg (algebraicClosureEquiv N) (h σ (hker.ge hτ)))

/-- For `N` inside `maximalPExtension K p`, the image of `maximalPExtension N p` under
`algebraicClosureEquiv N` is `maximalPExtension K p`, as an intermediate field over `N`. -/
theorem map_algebraicClosureEquiv_maximalPExtension (hN : N ≤ maximalPExtension K p) :
    (maximalPExtension N p).map
        (algebraicClosureEquiv N : AlgebraicClosure N →ₐ[N] AlgebraicClosure K) =
      extendScalars hN := by
  ext z
  rw [mem_map, mem_extendScalars]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (algebraicClosureEquiv_mem_maximalPExtension_iff hN).mpr hy
  · intro hz
    refine ⟨(algebraicClosureEquiv N).symm z,
      (algebraicClosureEquiv_mem_maximalPExtension_iff hN).mp ?_,
      (algebraicClosureEquiv N).apply_symm_apply z⟩
    rwa [AlgEquiv.apply_symm_apply]

/-- For `N` inside `maximalPExtension K p`, the isomorphism over `N` of `maximalPExtension N p` onto
`maximalPExtension K p` that `algebraicClosureEquiv N` restricts to. -/
noncomputable def maximalPExtensionEquivOfLE (hN : N ≤ maximalPExtension K p) :
    maximalPExtension N p ≃ₐ[N] extendScalars hN :=
  ((maximalPExtension N p).equivMap
    (algebraicClosureEquiv N : AlgebraicClosure N →ₐ[N] AlgebraicClosure K)).trans
      (equivOfEq (map_algebraicClosureEquiv_maximalPExtension hN))

/-- `maximalPExtensionEquivOfLE hN x` is `algebraicClosureEquiv N x`. -/
@[simp]
theorem coe_maximalPExtensionEquivOfLE_apply (hN : N ≤ maximalPExtension K p)
    (x : maximalPExtension N p) :
    (maximalPExtensionEquivOfLE hN x : AlgebraicClosure K) = algebraicClosureEquiv N x :=
  rfl

end Subextension

end LocalFieldReconstruction
