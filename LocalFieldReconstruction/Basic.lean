import Mathlib
import TauCeti.NumberTheory.LocalField.Herbrand.AbsoluteFiltration

/-!
# Quotients of the absolute Galois group of a local field, and their isomorphisms

The objects the statements of this repository are made over: the maximal `m`-step solvable quotient
`SolvableQuotient K m` of the absolute Galois group `Field.absoluteGaloisGroup K` of a
nonarchimedean local field `K`, with the image `filtration K m v` of the upper ramification
filtration; the isomorphisms between two of them that preserve it; the map ηᵐ from field
isomorphisms to their classes; what it means for a field isomorphism to realize a group
isomorphism; and the maximal pro-`p` quotient `ProPQuotient K p`, with its filtration
`proPFiltration K p v` and its field `pExtension K p`.

## Main definitions

* `closedDerived K m`, `SolvableQuotient K m`: the closure of the `m`th derived subgroup of the
  absolute Galois group, and the quotient by it.
* `filtration K m v`: the image in `SolvableQuotient K m` of
  `TauCeti.localAbsoluteUpperRamificationGroup K v`, in Serre's normalization.
* `IsFiltered α`: a continuous isomorphism `α : SolvableQuotient K₀ m ≃ₜ* SolvableQuotient K₁ m`
  mapping `filtration K₀ m v` onto `filtration K₁ m v` for every `v` with `0 ≤ (v : ℝ)`; for `K₀`
  and `K₁` the same field, a filtration-preserving automorphism.
* `IsInner α`: an automorphism of `SolvableQuotient K m` that is conjugation by an element.
* `InducesIdentityAt α r`: the automorphism `α` of `SolvableQuotient K n` induces the identity on
  `SolvableQuotient K r`.
* `conjugate hθ σ` and `IsGeometric α`: the conjugate of `σ` by an isomorphism `θ` of algebraic
  closures extending a field isomorphism `f`, as `hθ` says, and the statement that `α` is induced by
  these conjugates for some `f`; that is, that the class of `α` is geometric.
* `EtaSurjective K₀ K₁ m` and `EtaInjective K₀ K₁ m`: the two halves of the bijectivity of ηᵐ.
* `solvableField K m` and `Realizes α θ`: the field of the elements of
  `separableClosure K (AlgebraicClosure K)` fixed by `closedDerived K m`, and the statement that an
  isomorphism `θ : solvableField K₀ r ≃+* solvableField K₁ r` maps `K₀` onto `K₁` and induces at
  level `r` the isomorphism that `α` induces there.
* `proPKernel K p`, `ProPQuotient K p`, `proPFiltration K p v`, `pExtension K p`: the kernel of the
  maximal pro-`p` quotient of the absolute Galois group, the quotient, the image of the upper
  ramification filtration in it, and the maximal `p`-extension of `K`, of which it is the Galois
  group.

## Implementation notes

* A nonarchimedean local field is a field `K` with `[ValuativeRel K]`, `[TopologicalSpace K]` and
  `[IsNonarchimedeanLocalField K]`: equicharacteristic when `ringChar K ≠ 0`, mixed characteristic
  when `ringChar K = 0`. Mathlib's class says that the topology is the valuation's and is locally
  compact and not discrete, which for a field is being complete for a discrete valuation with finite
  residue field. The fields of the statements range over `Type`: every local field is isomorphic to
  one there, and every notion here is carried across a field isomorphism.
* The absolute Galois group is `Field.absoluteGaloisGroup K`, the automorphisms of
  `AlgebraicClosure K` over `K` with the Krull topology, not the Galois group of
  `separableClosure K (AlgebraicClosure K)` over `K`. Restriction to the separable closure is an
  isomorphism of topological groups, since a purely inseparable extension has no automorphism over
  its base, and every finite Galois subextension, through which the filtration is read, lies in the
  separable closure.
* `closedDerived K m` is the closure of `Subgroup.derivedSeries (Field.absoluteGaloisGroup K) m`. It
  is the question's closed derived series, whose `(m + 1)`st term is the closure of the commutator
  subgroup of the `m`th: by induction on `m`, since the commutator of two elements of a closure is a
  limit of commutators, so lies in the closure of the commutator subgroup.
* The filtration is `TauCeti.localAbsoluteUpperRamificationGroup K v`, in Serre's normalization,
  indexed by real `v ≥ -1`, the index `0` giving the inertia group: `σ` lies in it exactly when the
  restriction of `σ` to every finite Galois subextension `M` lies in the upper ramification group of
  index `v` of the Galois group of `M` over `K` ([Serre 1979, Chap. IV, §3][Serre1979]). The
  statements ask for `0 ≤ (v : ℝ)`, as the question does.
* A continuous group isomorphism of the profinite groups `SolvableQuotient K m` is a
  `ContinuousMulEquiv`: a continuous bijection between compact Hausdorff spaces has a continuous
  inverse.
* `InducesIdentityAt` does not form the induced automorphism: a continuous automorphism of
  `SolvableQuotient K n` preserves each closed derived subgroup, and the induced map is the identity
  exactly when `σ` and `τ` have the same image whenever `α` maps the image of `σ` to that of `τ`.
* The filtered outer isomorphisms and ηᵐ are not formed as quotients. The class ηᵐ (f) consists
  exactly of the isomorphisms of the quotients at level `m` induced by `conjugate hθ`, for the
  isomorphisms `θ` of algebraic closures extending `f`: two extensions differ by an element of
  `Field.absoluteGaloisGroup K₁`, which acts on `SolvableQuotient K₁ m` as an inner automorphism,
  and every inner automorphism arises so. An isomorphism `solvableField K₀ m ≃+* solvableField K₁ m`
  extending `f` extends in turn to the algebraic closures, and such an extension restricts to one,
  so the question's extensions to the fields `solvableField K m` give the same class. Hence the
  class of `α` is geometric exactly when `IsGeometric α` holds, and ηᵐ (f) = ηᵐ (f′) exactly when
  some extensions of `f` and `f'` induce the same isomorphism of the quotients, which is how
  `EtaInjective` reads it.
* `solvableField K m` is taken inside `separableClosure K (AlgebraicClosure K)`, as the question
  takes it, and not as the whole fixed field of `closedDerived K m` in `AlgebraicClosure K`. Every
  automorphism over `K` fixes every purely inseparable element (when `x ^ p ^ n` lies in `K`,
  `galoisAut σ x ^ p ^ n = x ^ p ^ n`), so in characteristic `p` that fixed field is the perfect
  closure of `solvableField K m`; `solvableField K 0` would be the perfect closure of `K`, not `K`.
* `Realizes` does not form the isomorphism `α` induces at level `r`. That it sends `σ` to the
  conjugate of `σ` by `θ` is asked of every `σ` in `Field.absoluteGaloisGroup K₀` and every `τ` in
  `Field.absoluteGaloisGroup K₁` whose images correspond under `α`, since the image of `τ` at level
  `r` is then the induced image of that of `σ`, and it is read on `solvableField K₀ r`, where both
  act: `galoisAut τ (θ x) = θ y` whenever `galoisAut σ x = y`.
* That `θ` maps `K₀` onto `K₁` is stated as the existence of `f : K₀ ≃+* K₁` with
  `θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a)` for every `a`.
* No field isomorphism `f : K₀ ≃+* K₁` is asked to be continuous, though some of the sources ask
  it: every one is. A field that is not separably closed is henselian for at most one rank-one
  valuation up to equivalence, by F. K. Schmidt's theorem
  ([Engler–Prestel 2005, Thm. 4.4.1][EnglerPrestel2005]), so `f` carries the valuation ring of `K₀`
  onto that of `K₁`.
* `proPKernel K p` is the intersection of the open normal subgroups `N` with `IsPGroup p` on the
  quotient by `N`, so that the quotient by it is the inverse limit of the finite `p`-group
  quotients, the Galois group of the maximal `p`-extension `pExtension K p`. Like
  `solvableField K m`, `pExtension K p` is taken inside `separableClosure K (AlgebraicClosure K)`.
* `proPFiltration K p v` is the image of the upper ramification filtration, as `filtration K m v`
  is. It is the upper ramification filtration of the Galois group of `pExtension K p` over `K`,
  since the upper numbering passes to quotients [Serre 1979, Chap. IV, §3, Prop. 14][Serre1979].

## References

* [EnglerPrestel2005] A. J. Engler, A. Prestel, *Valued Fields*, Springer Monographs in
  Mathematics, Springer, Berlin (2005).
* [Serre1979] J.-P. Serre, *Local Fields*, translated by M. J. Greenberg, Graduate Texts in
  Mathematics **67**, Springer, New York (1979).
-/

namespace LocalFieldReconstruction

/-- The closed `m`th derived subgroup of the absolute Galois group `Field.absoluteGaloisGroup K`:
the closure of its `m`th derived subgroup. -/
noncomputable abbrev closedDerived (K : Type*) [Field K] (m : ℕ) :
    Subgroup (Field.absoluteGaloisGroup K) :=
  (Subgroup.derivedSeries (Field.absoluteGaloisGroup K) m).topologicalClosure

/-- `closedDerived K m` is normal, as the closure of a normal subgroup. -/
instance closedDerived_normal (K : Type*) [Field K] (m : ℕ) : (closedDerived K m).Normal :=
  haveI := Subgroup.derivedSeries_normal (Field.absoluteGaloisGroup K) m
  Subgroup.is_normal_topologicalClosure _

/-- The maximal `m`-step solvable quotient of `Field.absoluteGaloisGroup K`, by `closedDerived K m`,
with the quotient topology. -/
abbrev SolvableQuotient (K : Type*) [Field K] (m : ℕ) : Type _ :=
  Field.absoluteGaloisGroup K ⧸ closedDerived K m

/-- The image filtration: `filtration K m v` is the image in `SolvableQuotient K m` of the upper
ramification group `TauCeti.localAbsoluteUpperRamificationGroup K v`. -/
noncomputable def filtration (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (m : ℕ)
    (v : TauCeti.LocalFieldsRamification.RamificationIndexDomain) :
    Subgroup (SolvableQuotient K m) :=
  (TauCeti.localAbsoluteUpperRamificationGroup K v).map (QuotientGroup.mk' (closedDerived K m))

/-- A continuous isomorphism `α : SolvableQuotient K₀ m ≃ₜ* SolvableQuotient K₁ m` is filtered when
it maps `filtration K₀ m v` onto `filtration K₁ m v` for every `v` with `0 ≤ (v : ℝ)`, the same `v`
on both sides; for `K₀` and `K₁` the same field, a filtration-preserving automorphism. -/
def IsFiltered {K₀ K₁ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
    [IsNonarchimedeanLocalField K₁] {m : ℕ}
    (α : SolvableQuotient K₀ m ≃ₜ* SolvableQuotient K₁ m) : Prop :=
  ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 ≤ (v : ℝ) →
    (filtration K₀ m v).map (α : SolvableQuotient K₀ m →* SolvableQuotient K₁ m) =
      filtration K₁ m v

/-- `α` is inner: conjugation by an element `g` of `SolvableQuotient K m`. -/
def IsInner {K : Type*} [Field K] {m : ℕ}
    (α : SolvableQuotient K m ≃ₜ* SolvableQuotient K m) : Prop :=
  ∃ g : SolvableQuotient K m, ∀ x, α x = g * x * g⁻¹

/-- The automorphism that `α` of `SolvableQuotient K n` induces on `SolvableQuotient K r` is the
identity: whenever `α` maps the image of `σ` to that of `τ`, `σ` and `τ` have the same image in
`SolvableQuotient K r`. -/
def InducesIdentityAt {K : Type*} [Field K] {n : ℕ}
    (α : SolvableQuotient K n ≃ₜ* SolvableQuotient K n) (r : ℕ) : Prop :=
  ∀ σ τ : Field.absoluteGaloisGroup K, α (QuotientGroup.mk σ) = QuotientGroup.mk τ →
    (QuotientGroup.mk σ : SolvableQuotient K r) = QuotientGroup.mk τ

/-- An element `σ` of `Field.absoluteGaloisGroup K`, as the automorphism of `AlgebraicClosure K`
over `K` that it is. -/
def galoisAut {K : Type*} [Field K] (σ : Field.absoluteGaloisGroup K) :
    AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K :=
  σ

/-- The conjugate of `σ` by an isomorphism `θ` of algebraic closures extending the field isomorphism
`f`, as `hθ` says: the element of `Field.absoluteGaloisGroup K₁` that acts as `θ.symm`, then `σ`,
then `θ`. -/
noncomputable def conjugate {K₀ K₁ : Type*} [Field K₀] [Field K₁] {f : K₀ ≃+* K₁}
    {θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁}
    (hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a))
    (σ : Field.absoluteGaloisGroup K₀) : Field.absoluteGaloisGroup K₁ :=
  AlgEquiv.ofRingEquiv (f := (θ.symm.trans (galoisAut σ).toRingEquiv).trans θ) fun b => by
    have h := hθ (f.symm b)
    rw [RingEquiv.apply_symm_apply] at h
    simp only [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv]
    rw [← h, RingEquiv.symm_apply_apply, AlgEquiv.commutes]

/-- The class of `α : SolvableQuotient K₀ m ≃ₜ* SolvableQuotient K₁ m` is geometric: `α` maps the
image of each `σ` to that of `conjugate hθ σ`, for an isomorphism `θ` of algebraic closures
extending a field isomorphism `f : K₀ ≃+* K₁`, so that its class is ηᵐ (f). -/
def IsGeometric {K₀ K₁ : Type*} [Field K₀] [Field K₁] {m : ℕ}
    (α : SolvableQuotient K₀ m ≃ₜ* SolvableQuotient K₁ m) : Prop :=
  ∃ f : K₀ ≃+* K₁, ∃ θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
    ∃ hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a),
      ∀ σ : Field.absoluteGaloisGroup K₀,
        α (QuotientGroup.mk σ) = QuotientGroup.mk (conjugate hθ σ)

/-- ηᵐ, from field isomorphisms `K₀ ≃+* K₁` to filtered isomorphisms
`SolvableQuotient K₀ m ≃ₜ* SolvableQuotient K₁ m` modulo inner ones, is surjective: every filtered
isomorphism has a geometric class. -/
def EtaSurjective (K₀ K₁ : Type*) [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
    [IsNonarchimedeanLocalField K₁] (m : ℕ) : Prop :=
  ∀ α : SolvableQuotient K₀ m ≃ₜ* SolvableQuotient K₁ m, IsFiltered α → IsGeometric α

/-- ηᵐ is injective: field isomorphisms `f f' : K₀ ≃+* K₁` with the same class, that is, with
extensions `θ`, `θ'` inducing the same isomorphism of the quotients at level `m`, are equal. -/
def EtaInjective (K₀ K₁ : Type*) [Field K₀] [Field K₁] (m : ℕ) : Prop :=
  ∀ f f' : K₀ ≃+* K₁,
    ∀ (θ θ' : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁)
      (hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a))
      (hθ' : ∀ a : K₀, θ' (algebraMap K₀ _ a) = algebraMap K₁ _ (f' a)),
      (∀ σ : Field.absoluteGaloisGroup K₀,
        (QuotientGroup.mk (conjugate hθ σ) : SolvableQuotient K₁ m) =
          QuotientGroup.mk (conjugate hθ' σ)) →
        f = f'

/-- The field of the elements of the separable closure `separableClosure K (AlgebraicClosure K)`
fixed by `closedDerived K m`, so that `SolvableQuotient K m` is its Galois group over `K`. -/
noncomputable abbrev solvableField (K : Type*) [Field K] (m : ℕ) :
    IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.fixedField (closedDerived K m) ⊓ separableClosure K (AlgebraicClosure K)

/-- An isomorphism `θ : solvableField K₀ r ≃+* solvableField K₁ r` realizes `α` at level `r`: `θ`
maps `K₀` onto `K₁`, and the isomorphism that `α` induces at level `r` is conjugation by `θ`, read
on `solvableField K₀ r`: `galoisAut τ (θ x) = θ y` whenever `galoisAut σ x = y` and `α` maps the
image of `σ` to that of `τ`. -/
def Realizes {K₀ K₁ : Type*} [Field K₀] [Field K₁] {n r : ℕ}
    (α : SolvableQuotient K₀ n ≃ₜ* SolvableQuotient K₁ n)
    (θ : solvableField K₀ r ≃+* solvableField K₁ r) : Prop :=
  (∃ f : K₀ ≃+* K₁, ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a)) ∧
    ∀ (σ : Field.absoluteGaloisGroup K₀) (τ : Field.absoluteGaloisGroup K₁),
      α (QuotientGroup.mk σ) = QuotientGroup.mk τ →
        ∀ x y : solvableField K₀ r,
          galoisAut σ x = y → galoisAut τ (θ x) = θ y

/-- The kernel of the maximal pro-`p` quotient of `Field.absoluteGaloisGroup K`: the intersection
of its open normal subgroups with quotient a `p`-group. -/
noncomputable def proPKernel (K : Type*) [Field K] (p : ℕ) :
    Subgroup (Field.absoluteGaloisGroup K) :=
  ⨅ (N : OpenNormalSubgroup (Field.absoluteGaloisGroup K))
    (_ : IsPGroup p (Field.absoluteGaloisGroup K ⧸ N.toSubgroup)), N.toSubgroup

/-- `proPKernel K p` is normal, as an intersection of normal subgroups. -/
instance proPKernel_normal (K : Type*) [Field K] (p : ℕ) : (proPKernel K p).Normal :=
  Subgroup.normal_iInf_normal fun N => Subgroup.normal_iInf_normal fun _ => N.isNormal'

/-- The maximal pro-`p` quotient of `Field.absoluteGaloisGroup K`, by `proPKernel K p`, with the
quotient topology: the Galois group of the maximal `p`-extension `pExtension K p` of `K`. -/
abbrev ProPQuotient (K : Type*) [Field K] (p : ℕ) : Type _ :=
  Field.absoluteGaloisGroup K ⧸ proPKernel K p

/-- The image filtration: `proPFiltration K p v` is the image in `ProPQuotient K p` of the upper
ramification group `TauCeti.localAbsoluteUpperRamificationGroup K v`. -/
noncomputable def proPFiltration (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (p : ℕ)
    (v : TauCeti.LocalFieldsRamification.RamificationIndexDomain) :
    Subgroup (ProPQuotient K p) :=
  (TauCeti.localAbsoluteUpperRamificationGroup K v).map (QuotientGroup.mk' (proPKernel K p))

/-- The maximal `p`-extension of `K`: the field of the elements of
`separableClosure K (AlgebraicClosure K)` fixed by `proPKernel K p`. -/
noncomputable abbrev pExtension (K : Type*) [Field K] (p : ℕ) :
    IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.fixedField (proPKernel K p) ⊓ separableClosure K (AlgebraicClosure K)

end LocalFieldReconstruction
