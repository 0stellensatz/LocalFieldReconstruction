module

public import Mathlib
public import TauCeti.Topology.Algebra.Group.Profinite.Frattini
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.MaximalSubgroup
public import TauCeti.Topology.Algebra.Group.Profinite.Section
public import LocalFieldReconstruction.EqualChar.Magnus.Continuity

/-!
# Generators of a profinite group with a Magnus embedding

Let `p` be a prime, `ι` a type of letters and `Γ` a profinite group. A homomorphism `ρ` from `Γ` to
the units of the word series over `ℤ_[p]` in the letters `ι` is an *abstract Magnus embedding*,
`hρ : LocalFieldReconstruction.IsMagnusEmbedding ρ`, if it is continuous into the word series, its
images have constant coefficient `1` (`hρ.constantCoeff_eq_one`), and the reductions modulo `p` of
their coefficients at the letters,
`magnusLinearModP ρ hρ.constantCoeff_eq_one : Γ →* Multiplicative (ι → ZMod p)`, satisfy two
conditions: on every finite set of letters they take every value, and every continuous homomorphism
from `Γ` to `Multiplicative (ZMod p)` is trivial on the elements whose reductions vanish at the
letters of some finite set. For the embedding attached to a local field of characteristic `p` these
are the independence and the spanning of the Artin–Schreier classes of the letters, and together
they say that the reductions identify the largest elementary abelian quotient of `Γ` with
`ι → ZMod p` ([Abrashkin 2010, §1.3][Abrashkin2010]).

From these conditions alone this file derives the part of [Abrashkin 2010, Prop. 1.2][Abrashkin2010]
that does not involve the completed group algebra.

* The coefficients at the letters,
  `magnusLinear ρ hρ.constantCoeff_eq_one : Γ →* Multiplicative (ι → ℤ_[p])`, are surjective. This
  is the Nakayama argument: an element that is correct modulo `p ^ M` on finitely many letters is
  corrected modulo `p ^ (M + 1)` by a `p ^ M`-th power, so that the image is dense, and it is
  compact, hence everything.
* There are elements `τ x`, for `x : ι`, tending to `1` along the cofinite filter, whose
  coefficients at the letters are `Pi.single x 1`: they are the images of the basis vectors under a
  continuous section of the quotient map by the kernel of the coefficients at the letters.
* The kernel of `magnusLinearModP ρ hρ.constantCoeff_eq_one` lies in the pro-`p` Frattini subgroup
  of `Γ`, so that for a pro-`p` group `Γ` any family whose reductions modulo `p` are the basis
  vectors topologically generates `Γ`.
* The Magnus embedding of a group `G` acting on a field `Ω`, descended to a quotient of `G`, is an
  abstract Magnus embedding as soon as the roots `hf.root x` of the Artin–Schreier equations of the
  letters are linearly independent modulo the elements fixed by `G`, and every continuous
  homomorphism from `G` to `Multiplicative (ZMod p)` is trivial on the elements fixing the roots of
  the letters of some finite set.

## Main definitions

* `LocalFieldReconstruction.IsMagnusEmbedding ρ`: `ρ` is an abstract Magnus embedding.

## Main statements

* `LocalFieldReconstruction.surjective_of_forall_exists_toZMod_eq`: a continuous homomorphism from a
  compact group to `Multiplicative (ι → ℤ_[p])` whose reduction modulo `p` takes every value on
  every finite set of coordinates is surjective.
* `LocalFieldReconstruction.IsMagnusEmbedding.surjective_magnusLinear`: the coefficients at the
  letters of an abstract Magnus embedding are surjective
  ([Abrashkin 2010, Prop. 1.2(b)][Abrashkin2010]).
* `LocalFieldReconstruction.IsMagnusEmbedding.exists_generators`: a family `τ` tending to `1` with
  coefficients at the letters `Pi.single x 1`.
* `LocalFieldReconstruction.IsMagnusEmbedding.ker_magnusLinearModP_le_proPFrattini` and
  `LocalFieldReconstruction.IsMagnusEmbedding.topologicalClosure_closure_eq_top`: the Frattini step,
  and the topological generation of a pro-`p` group `Γ` by such a family.
* `LocalFieldReconstruction.isMagnusEmbedding_magnusEmbeddingQuot`: the Magnus embedding of a
  quotient of a group acting on a field is an abstract Magnus embedding, given the independence and
  the generation property of the roots of the letters.

## Implementation notes

* The proof of the surjectivity is not the paper's, which appeals to the Witt–Artin–Schreier theory
  of the field at every level `p ^ M`: it uses only the condition modulo `p`, through the Nakayama
  argument above, and the compactness of `Γ`.
* The generators are not obtained by lifting through the abelianization of `Γ`, which would need the
  injectivity of the coefficients at the letters on it, but from a continuous section of the
  quotient map `Γ → Γ ⧸ (magnusLinear ρ hρ.constantCoeff_eq_one).ker`, given by Tau Ceti's
  `TauCeti.exists_continuous_section`. Their coefficients are exactly the basis vectors, with no
  sign to correct.
* The generation statement goes through Tau Ceti's
  `TauCeti.topologicalClosure_closure_range_eq_top_of_ker_le_profiniteFrattini`, with the pro-`p`
  Frattini subgroup identified with the Frattini subgroup by
  `TauCeti.IsProP.proPFrattini_eq_profiniteFrattini`.
* The conditions on the reductions modulo `p` in `IsMagnusEmbedding` are stated on finite sets of
  letters, so that they make sense for any type `ι` of letters.
* The topology on word series is the coefficientwise one of `TauCeti.WordSeries.WithPiTopology`,
  opened as a scoped instance.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

namespace LocalFieldReconstruction

open Filter Topology
open TauCeti (WordSeries)
open scoped TauCeti.WordSeries.WithPiTopology

variable {p : ℕ} [Fact p.Prime] {ι : Type*}

/-! ## Two topological facts -/

section Topology

/-- The reduction modulo `p` of the `p`-adic integers is continuous, `ZMod p` being discrete. -/
private theorem continuous_toZMod : Continuous (PadicInt.toZMod (p := p)) := by
  refine continuous_of_continuousAt_zero (PadicInt.toZMod (p := p)) ?_
  rw [ContinuousAt, map_zero, nhds_discrete (ZMod p), tendsto_pure]
  filter_upwards [(TauCeti.WordSeries.WithPiTopology.padicInt_hasBasis_nhds_zero p).mem_of_mem
    (i := 1) trivial] with z hz
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]
  simpa using hz

/-- A family `y` lies in the closure of a set of families if, on every finite set of indices, it
agrees with a member of the set. -/
private theorem mem_closure_of_forall_finset {X : Type*} [TopologicalSpace X]
    {s : Set (Multiplicative (ι → X))} {y : Multiplicative (ι → X)}
    (h : ∀ S : Finset ι, ∃ z ∈ s, ∀ x ∈ S, z.toAdd x = y.toAdd x) : y ∈ closure s := by
  classical
  choose z hz hzy using h
  have hlim : Tendsto (fun S ↦ (z S).toAdd) atTop (𝓝 y.toAdd) := by
    refine tendsto_pi_nhds.2 fun x ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop {x}] with S hS
    exact (hzy S x (Finset.singleton_subset_iff.1 hS)).symm
  exact mem_closure_of_tendsto ((continuous_ofAdd.tendsto _).comp hlim) (Eventually.of_forall hz)

end Topology

/-! ## Surjectivity by the Nakayama argument -/

section Nakayama

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]

/-- A continuous homomorphism `L` from a compact group to the families `ι → ℤ_[p]`, written
multiplicatively, is surjective if its reduction modulo `p` takes every value on every finite set of
coordinates. An element that agrees with a family `v` modulo `p ^ M` on a finite set of coordinates
is corrected modulo `p ^ (M + 1)` by the `p ^ M`-th power of an element given by the hypothesis, so
that the image of `L` is dense, and it is compact, hence closed. For an abstract Magnus embedding
this Nakayama argument gives `IsMagnusEmbedding.surjective_magnusLinear`, where
[Abrashkin 2010, Prop. 1.2(b)][Abrashkin2010] uses the Witt–Artin–Schreier theory of the field. -/
theorem surjective_of_forall_exists_toZMod_eq [CompactSpace Γ]
    (L : Γ →* Multiplicative (ι → ℤ_[p])) (hL : Continuous L)
    (h : ∀ (S : Finset ι) (v : ι → ZMod p), ∃ γ, ∀ x ∈ S,
      PadicInt.toZMod ((L γ).toAdd x) = v x) :
    Function.Surjective L := by
  classical
  -- step 1: approximation modulo `p ^ M` on a finite set of coordinates
  have happrox : ∀ (S : Finset ι) (M : ℕ) (v : ι → ℤ_[p]), ∃ γ, ∀ x ∈ S,
      (p : ℤ_[p]) ^ M ∣ (L γ).toAdd x - v x := by
    intro S M v
    induction M with
    | zero => exact ⟨1, fun x _ ↦ by rw [pow_zero]; exact one_dvd _⟩
    | succ M ih =>
      obtain ⟨γ, hγ⟩ := ih
      choose! u hu using hγ
      obtain ⟨σ, hσ⟩ := h S fun x ↦ -PadicInt.toZMod (u x)
      refine ⟨γ * σ ^ p ^ M, fun x hx ↦ ?_⟩
      have h₁ : (p : ℤ_[p]) ∣ u x + (L σ).toAdd x := by
        rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
          ← PadicInt.ker_toZMod, RingHom.mem_ker, map_add, hσ x hx, add_neg_cancel]
      have h₂ : (L (γ * σ ^ p ^ M)).toAdd x - v x =
          (p : ℤ_[p]) ^ M * (u x + (L σ).toAdd x) := by
        rw [map_mul, map_pow, toAdd_mul, toAdd_pow, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul,
          Nat.cast_pow, mul_add, ← hu x hx]
        ring
      rw [h₂, pow_succ]
      exact mul_dvd_mul_left _ h₁
  -- step 2: the image is dense and closed
  have hclosed : IsClosed (Set.range fun γ ↦ (L γ).toAdd) :=
    (isCompact_range (continuous_toAdd.comp hL)).isClosed
  intro y
  have hy : y.toAdd ∈ closure (Set.range fun γ ↦ (L γ).toAdd) := by
    choose γ hγ using fun SM : Finset ι × ℕ ↦ happrox SM.1 SM.2 y.toAdd
    refine mem_closure_of_tendsto (f := fun SM ↦ (L (γ SM)).toAdd) (b := atTop) ?_
      (Eventually.of_forall fun SM ↦ ⟨γ SM, rfl⟩)
    refine tendsto_pi_nhds.2 fun x ↦ tendsto_sub_nhds_zero_iff.1 ?_
    refine (TauCeti.WordSeries.WithPiTopology.padicInt_hasBasis_nhds_zero
      p).tendsto_right_iff.2 fun M _ ↦ ?_
    filter_upwards [eventually_ge_atTop (({x}, M) : Finset ι × ℕ)] with SM hSM
    obtain ⟨hS, hM⟩ := hSM
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    exact (pow_dvd_pow _ hM).trans (hγ SM x (Finset.singleton_subset_iff.1 hS))
  rw [hclosed.closure_eq] at hy
  obtain ⟨γ, hγ⟩ := hy
  exact ⟨γ, Multiplicative.toAdd.injective hγ⟩

end Nakayama

/-! ## Linear algebra over `ZMod p` -/

section LinearAlgebra

variable {Γ : Type*} [Group Γ]

/-- A homomorphism `φ` to `Multiplicative (ι → ZMod p)` takes every value on a finite set `S` of
coordinates if no nonzero linear form in the coordinates in `S` vanishes on its image. -/
private theorem exists_forall_toAdd_eq_of_forall_sum (φ : Γ →* Multiplicative (ι → ZMod p))
    (S : Finset ι)
    (h : ∀ c : ι → ZMod p, (∀ γ, ∑ x ∈ S, c x * (φ γ).toAdd x = 0) → ∀ x ∈ S, c x = 0)
    (v : ι → ZMod p) : ∃ γ, ∀ x ∈ S, (φ γ).toAdd x = v x := by
  classical
  by_contra hcon
  let ψ : Additive Γ →+ (S → ZMod p) :=
    { toFun := fun γ x ↦ (φ γ.toMul).toAdd x
      map_zero' := by funext x; simp
      map_add' := fun a b ↦ by funext x; simp }
  have hv : (fun x : S ↦ v x) ∉ AddSubgroup.toZModSubmodule p ψ.range := by
    rintro ⟨γ, hγ⟩
    exact hcon ⟨γ.toMul, fun x hx ↦ congrFun hγ ⟨x, hx⟩⟩
  obtain ⟨g, hgv, hg⟩ := Submodule.exists_le_ker_of_notMem hv
  let c : ι → ZMod p := fun x ↦
    if hx : x ∈ S then g fun j ↦ if (⟨x, hx⟩ : S) = j then 1 else 0 else 0
  have hg' : ∀ w : S → ZMod p, g w = ∑ i : S, w i * c i := fun w ↦ by
    rw [LinearMap.pi_apply_eq_sum_univ g w]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [smul_eq_mul, show c i = _ from dite_eq_left i.property]
  have hc := h c fun γ ↦ by
    have h₁ : g (ψ (Additive.ofMul γ)) = 0 := LinearMap.mem_ker.1 (hg ⟨Additive.ofMul γ, rfl⟩)
    rw [hg'] at h₁
    rw [← Finset.sum_coe_sort S]
    exact (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _).trans h₁
  exact hgv ((hg' _).trans (Finset.sum_eq_zero fun i _ ↦ by rw [hc i i.property, mul_zero]))

/-- If the coefficients at the letters of `ρ γ` are the basis vector `Pi.single x 1`, then so are
their reductions modulo `p`. -/
theorem magnusLinearModP_eq_single_of_magnusLinear_eq [DecidableEq ι]
    {ρ : Γ →* (WordSeries ι ℤ_[p])ˣ}
    (hρ : ∀ γ, WordSeries.constantCoeff (ρ γ : WordSeries ι ℤ_[p]) = 1) {γ : Γ} {x : ι}
    (h : magnusLinear ρ hρ γ = Multiplicative.ofAdd (Pi.single x 1)) :
    magnusLinearModP ρ hρ γ = Multiplicative.ofAdd (Pi.single x 1) := by
  apply Multiplicative.toAdd.injective
  funext y
  rw [toAdd_magnusLinearModP_apply, ← toAdd_magnusLinear_apply ρ hρ, h, toAdd_ofAdd,
    toAdd_ofAdd]
  by_cases hy : y = x
  · subst hy
    rw [Pi.single_eq_same, Pi.single_eq_same, map_one]
  · rw [Pi.single_eq_of_ne hy, Pi.single_eq_of_ne hy, map_zero]

end LinearAlgebra

/-! ## Abstract Magnus embeddings -/

section Abstract

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]

/-- A homomorphism `ρ` from a topological group `Γ` to the units of the word series over `ℤ_[p]` in
the letters `ι` is an *abstract Magnus embedding* if it is continuous into the word series, its
images have constant coefficient `1`, and the reductions modulo `p` of their coefficients at the
letters, `magnusLinearModP ρ _`, take every value on every finite set of letters, while every
continuous homomorphism from `Γ` to `Multiplicative (ZMod p)` is trivial on the elements whose
reductions vanish at the letters of some finite set. For the Magnus embedding of a local field these
two conditions are the independence and the spanning of the Artin–Schreier classes of the letters
([Abrashkin 2010, §1.3][Abrashkin2010]). -/
structure IsMagnusEmbedding (ρ : Γ →* (WordSeries ι ℤ_[p])ˣ) : Prop where
  /-- `ρ` is continuous into the word series. -/
  continuous : Continuous fun γ ↦ (ρ γ : WordSeries ι ℤ_[p])
  /-- The images of `ρ` have constant coefficient `1`. -/
  constantCoeff_eq_one : ∀ γ, WordSeries.constantCoeff (ρ γ : WordSeries ι ℤ_[p]) = 1
  /-- On every finite set of letters, the reductions modulo `p` of the coefficients take every
  value. -/
  exists_magnusLinearModP_eq : ∀ (S : Finset ι) (v : ι → ZMod p), ∃ γ, ∀ x ∈ S,
    (magnusLinearModP ρ constantCoeff_eq_one γ).toAdd x = v x
  /-- Every continuous homomorphism to `Multiplicative (ZMod p)` is trivial on the elements whose
  reductions modulo `p` vanish at the letters of some finite set. -/
  exists_finset_of_continuous : ∀ χ : Γ →* Multiplicative (ZMod p), Continuous χ →
    ∃ S : Finset ι, ∀ γ, (∀ x ∈ S, (magnusLinearModP ρ constantCoeff_eq_one γ).toAdd x = 0) →
      χ γ = 1

namespace IsMagnusEmbedding

variable {ρ : Γ →* (WordSeries ι ℤ_[p])ˣ}

/-- An abstract Magnus embedding is continuous into the units of the word series. -/
theorem continuous_units [IsTopologicalGroup Γ] (hρ : IsMagnusEmbedding ρ) : Continuous ρ :=
  Units.continuous_iff.2 ⟨hρ.continuous, (hρ.continuous.comp continuous_inv).congr fun γ ↦ by
    simp only [Function.comp_apply, map_inv]⟩

/-- The coefficients at the letters of an abstract Magnus embedding are continuous. -/
theorem continuous_magnusLinear (hρ : IsMagnusEmbedding ρ) :
    Continuous (magnusLinear ρ hρ.constantCoeff_eq_one) :=
  LocalFieldReconstruction.continuous_magnusLinear hρ.constantCoeff_eq_one hρ.continuous

/-- The reductions modulo `p` of the coefficients at the letters of an abstract Magnus embedding are
continuous. -/
theorem continuous_magnusLinearModP (hρ : IsMagnusEmbedding ρ) :
    Continuous (magnusLinearModP ρ hρ.constantCoeff_eq_one) :=
  (continuous_ofAdd.comp (continuous_pi fun x ↦ continuous_toZMod.comp
    ((TauCeti.WordSeries.WithPiTopology.continuous_linearCoeff x).comp hρ.continuous))).congr
      fun _ ↦ rfl

/-- The coefficients at the letters of an abstract Magnus embedding of a compact group are
surjective onto `Multiplicative (ι → ℤ_[p])` ([Abrashkin 2010, Prop. 1.2(b)][Abrashkin2010]). The
proof is the Nakayama argument of `surjective_of_forall_exists_toZMod_eq`, not the paper's appeal to
the Witt–Artin–Schreier theory of the field. -/
theorem surjective_magnusLinear [CompactSpace Γ] (hρ : IsMagnusEmbedding ρ) :
    Function.Surjective (magnusLinear ρ hρ.constantCoeff_eq_one) :=
  surjective_of_forall_exists_toZMod_eq _ hρ.continuous_magnusLinear hρ.exists_magnusLinearModP_eq

/-- A profinite group with an abstract Magnus embedding has elements `τ x`, for the letters `x`,
tending to `1` along the cofinite filter, whose coefficients at the letters are the basis vectors
`Pi.single x 1`. They are the images of the basis vectors under a continuous section of the quotient
map by the kernel of the coefficients at the letters, which induce a homeomorphism from the quotient
onto `Multiplicative (ι → ℤ_[p])` by `surjective_magnusLinear` and the compactness of `Γ`. -/
theorem exists_generators [DecidableEq ι] [IsTopologicalGroup Γ] [CompactSpace Γ]
    [TotallyDisconnectedSpace Γ] (hρ : IsMagnusEmbedding ρ) :
    ∃ τ : ι → Γ, Tendsto τ cofinite (𝓝 1) ∧
      ∀ x, magnusLinear ρ hρ.constantCoeff_eq_one (τ x) = Multiplicative.ofAdd (Pi.single x 1) := by
  set L := magnusLinear ρ hρ.constantCoeff_eq_one
  have : T2Space (Multiplicative (ι → ℤ_[p])) := inferInstanceAs (T2Space (ι → ℤ_[p]))
  have hL : Continuous L := hρ.continuous_magnusLinear
  have hN : IsClosed (L.ker : Set Γ) := by
    rw [MonoidHom.coe_ker]
    exact isClosed_singleton.preimage hL
  obtain ⟨s, hs, hsmk, hs1⟩ := TauCeti.exists_continuous_section L.ker hN
  let e := QuotientGroup.quotientKerEquivOfSurjective L hρ.surjective_magnusLinear
  have he : Continuous e := (QuotientGroup.isQuotientMap_mk L.ker).continuous_iff.2 hL
  let h := he.homeoOfEquivCompactToT2 (f := e.toEquiv)
  refine ⟨fun x ↦ s (e.symm (Multiplicative.ofAdd (Pi.single x 1))), ?_, fun x ↦ ?_⟩
  · have hcont : Continuous fun z : ι → ℤ_[p] ↦ s (e.symm (Multiplicative.ofAdd z)) :=
      hs.comp (h.symm.continuous.comp continuous_ofAdd)
    have h₀ : s (e.symm (Multiplicative.ofAdd 0)) = 1 := by
      rw [ofAdd_zero, map_one, ← QuotientGroup.mk_one]
      exact hs1
    have hsingle : Tendsto (fun x : ι ↦ (Pi.single x 1 : ι → ℤ_[p])) cofinite (𝓝 0) := by
      refine tendsto_pi_nhds.2 fun y ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_cofinite_ne y] with x hx
      rw [Pi.single_eq_of_ne' hx, Pi.zero_apply]
    have hlim := (hcont.tendsto 0).comp hsingle
    rwa [h₀] at hlim
  · have key : ∀ γ : Γ, e (γ : Γ ⧸ L.ker) = L γ := fun γ ↦ rfl
    rw [← key, hsmk, MulEquiv.apply_symm_apply]

/-- The kernel of the reductions modulo `p` of the coefficients at the letters of an abstract Magnus
embedding lies in the pro-`p` Frattini subgroup, the intersection of the open normal subgroups of
index `p`: such a subgroup is the kernel of a continuous homomorphism to `Multiplicative (ZMod p)`,
which is determined by finitely many letters. -/
theorem ker_magnusLinearModP_le_proPFrattini [IsTopologicalGroup Γ] (hρ : IsMagnusEmbedding ρ) :
    (magnusLinearModP ρ hρ.constantCoeff_eq_one).ker ≤ TauCeti.proPFrattini p Γ := by
  intro γ hγ
  refine TauCeti.mem_proPFrattini_iff.2 fun U hU ↦ ?_
  have hQ : Nat.card (Γ ⧸ U.toSubgroup) = p := hU
  have hZ : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let χ : Γ →* Multiplicative (ZMod p) :=
    (mulEquivOfPrimeCardEq hQ hZ).toMonoidHom.comp (QuotientGroup.mk' U.toSubgroup)
  have hχ : Continuous χ :=
    (continuous_of_discreteTopology (f := ⇑(mulEquivOfPrimeCardEq hQ hZ))).comp
      QuotientGroup.continuous_mk
  obtain ⟨S, hS⟩ := hρ.exists_finset_of_continuous χ hχ
  have h₁ : χ γ = 1 := hS γ fun x _ ↦ by
    rw [(MonoidHom.mem_ker).1 hγ, toAdd_one, Pi.zero_apply]
  rw [← QuotientGroup.eq_one_iff]
  exact (mulEquivOfPrimeCardEq hQ hZ).map_eq_one_iff.1 h₁

/-- A family `τ` whose reductions modulo `p` of the coefficients at the letters are the basis
vectors topologically generates a pro-`p` group `Γ` with an abstract Magnus embedding. The image of
the subgroup it generates is dense in `Multiplicative (ι → ZMod p)`, and the kernel of the
reductions lies in the Frattini subgroup (`ker_magnusLinearModP_le_proPFrattini`), whose elements
are not needed to generate `Γ`. -/
theorem topologicalClosure_closure_eq_top [DecidableEq ι] [IsTopologicalGroup Γ] [CompactSpace Γ]
    [TotallyDisconnectedSpace Γ] (hρ : IsMagnusEmbedding ρ) (hΓ : TauCeti.IsProP p Γ)
    {τ : ι → Γ} (hτ : ∀ x, magnusLinearModP ρ hρ.constantCoeff_eq_one (τ x) =
      Multiplicative.ofAdd (Pi.single x 1)) :
    (Subgroup.closure (Set.range τ)).topologicalClosure = ⊤ := by
  have : T2Space (Multiplicative (ι → ZMod p)) := inferInstanceAs (T2Space (ι → ZMod p))
  refine TauCeti.topologicalClosure_closure_range_eq_top_of_ker_le_profiniteFrattini
    hρ.continuous_magnusLinearModP
    (hΓ.proPFrattini_eq_profiniteFrattini ▸ hρ.ker_magnusLinearModP_le_proPFrattini) ?_
  refine eq_top_iff.2 fun y _ ↦ ?_
  rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe]
  refine mem_closure_of_forall_finset fun S ↦
    ⟨∏ x ∈ S, Multiplicative.ofAdd (Pi.single x (y.toAdd x)), ?_, fun x hx ↦ ?_⟩
  · refine Subgroup.prod_mem _ fun x _ ↦ ?_
    have h : Multiplicative.ofAdd (Pi.single x (y.toAdd x)) =
        magnusLinearModP ρ hρ.constantCoeff_eq_one (τ x) ^ (y.toAdd x).val := by
      rw [hτ x, ← ofAdd_nsmul, ← Pi.single_smul, nsmul_one, ZMod.natCast_zmod_val]
    rw [h]
    apply Subgroup.pow_mem
    apply Subgroup.subset_closure
    exact ⟨x, rfl⟩
  · rw [toAdd_prod, Finset.sum_apply]
    simp only [toAdd_ofAdd, Finset.sum_pi_single, hx, reduceIte]

end IsMagnusEmbedding

end Abstract

/-! ## The Magnus embedding of a group acting on a field -/

section Bridge

variable {G Ω : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Field Ω] [CharP Ω p]
  [MulSemiringAction G Ω] {e : ι → WittVector p Ω} {f : WordSeries ι (WittVector p Ω)}
  (he : ∀ (τ : G) (x : ι), WittVector.map (MulSemiringAction.toRingHom G Ω τ) (e x) = e x)
  (hf : IsMagnusSolution e f)

/-- The Magnus embedding of a topological group `G` acting on a field `Ω`, descended to the quotient
by a normal subgroup `N` fixing the coordinates of the coefficients of `f`, is an abstract Magnus
embedding if the stabilizers of these coordinates are open, the roots `hf.root x` of the
Artin–Schreier equations of the letters are linearly independent over `ZMod p` modulo the elements
fixed by `G` (`hind`), and every continuous homomorphism from `G` to `Multiplicative (ZMod p)` is
trivial on the elements fixing the roots of the letters of some finite set (`hgen`). The image in
`Ω` of the reduction modulo `p` of the coefficient of the image of `τ` at the letter `x` is
`τ⁻¹ • hf.root x - hf.root x` (`castHom_toZMod_linearCoeff_magnusEmbeddingQuot`), so that a linear
form vanishing on the reductions gives a combination of the roots fixed by `G`
([Abrashkin 2010, §1.3][Abrashkin2010]). -/
theorem isMagnusEmbedding_magnusEmbeddingQuot
    (hopen : ∀ w n, IsOpen (MulAction.stabilizer G ((WordSeries.coeff w f).coeff n) : Set G))
    (N : Subgroup G) [N.Normal]
    (hN : ∀ τ ∈ N, ∀ w n, τ • (WordSeries.coeff w f).coeff n = (WordSeries.coeff w f).coeff n)
    (hind : ∀ (S : Finset ι) (c : ι → ZMod p),
      (∀ τ : G, τ • ∑ x ∈ S, (ZMod.cast (c x) : Ω) * hf.root x =
        ∑ x ∈ S, (ZMod.cast (c x) : Ω) * hf.root x) → ∀ x ∈ S, c x = 0)
    (hgen : ∀ χ : G →* Multiplicative (ZMod p), Continuous χ →
      ∃ S : Finset ι, ∀ τ : G, (∀ x ∈ S, τ • hf.root x = hf.root x) → χ τ = 1) :
    IsMagnusEmbedding (magnusEmbeddingQuot he hf N hN) := by
  have h₁ : ∀ γ : G ⧸ N,
      WordSeries.constantCoeff (magnusEmbeddingQuot he hf N hN γ : WordSeries ι ℤ_[p]) = 1 := by
    intro γ
    obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective γ
    rw [magnusEmbeddingQuot_mk]
    exact constantCoeff_magnusEmbedding he hf τ
  have hcast : ∀ (τ : G) (x : ι), ZMod.castHom (dvd_refl p) Ω
      ((magnusLinearModP (magnusEmbeddingQuot he hf N hN) h₁ (τ : G ⧸ N)).toAdd x) =
        τ⁻¹ • hf.root x - hf.root x := fun τ x ↦ by
    rw [toAdd_magnusLinearModP_apply]
    exact castHom_toZMod_linearCoeff_magnusEmbeddingQuot he hf N hN τ x
  refine ⟨continuous_coe_magnusEmbeddingQuot he hf hopen N hN, h₁, fun S v ↦ ?_, fun χ hχ ↦ ?_⟩
  · refine exists_forall_toAdd_eq_of_forall_sum _ S (fun c hc ↦ hind S c fun τ ↦ ?_) v
    have h := congrArg (ZMod.castHom (dvd_refl p) Ω) (hc ((τ⁻¹ : G) : G ⧸ N))
    simp only [map_sum, map_mul, map_zero, hcast, inv_inv, ZMod.castHom_apply] at h
    have hfix : ∀ x, τ • (ZMod.cast (c x) : Ω) = ZMod.cast (c x) := fun x ↦ by
      rw [ZMod.cast_eq_val]
      exact map_natCast (MulSemiringAction.toRingHom G Ω τ) _
    rw [Finset.smul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← h]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [smul_mul', hfix, mul_sub]
  · obtain ⟨S, hS⟩ := hgen (χ.comp (QuotientGroup.mk' N)) (hχ.comp QuotientGroup.continuous_mk)
    refine ⟨S, fun γ hγ ↦ ?_⟩
    obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective γ
    refine hS τ fun x hx ↦ ?_
    have h := hcast τ x
    rw [hγ x hx, map_zero, eq_comm, sub_eq_zero] at h
    exact (inv_smul_eq_iff.1 h).symm

end Bridge

end LocalFieldReconstruction
