module

public import Mathlib
public import TauCeti.Topology.Algebra.Nonarchimedean.LinearTopology
public import TauCeti.Topology.Algebra.Module.Compact
public import LocalFieldReconstruction.WordSeries.Level

/-!
# Word series: evaluation in complete linearly topologized rings

A word series in the letters `ι` can be evaluated at a family `y : ι → S` of elements of a ring `S`,
the letter `X x` going to `y x`, as soon as the products of the `y x` along the words become small:
the series `f` goes to the sum over all words `w` of `coeff w f • FreeMonoid.lift y w`, where
`FreeMonoid.lift y w` is the product of the images of the letters of `w`, in order. This file makes
this precise for a complete Hausdorff ring `S` whose neighbourhoods of `0` have a basis of left
ideals, an algebra over a commutative ring `R`; the ring `S` need not be commutative. The evaluation
is a homomorphism of `R`-algebras, continuous for the coefficientwise topology of word series, and
the only continuous one that sends each `X x` to `y x`. The case of interest is the completed group
algebra of a pro-`p` group over the `p`-adic integers, each `y x` being an element of the group
minus `1`, for elements of the group tending to `1`: this is the substitution used in the proof of
Prop. 1.2 ([Abrashkin 2010, §1.3][Abrashkin2010]).

## Main definitions

* `TauCeti.WordSeries.HasEval y`: the products of the `y x` along the words tend to `0` along the
  cofinite filter on words.
* `TauCeti.WordSeries.aeval hy`: the evaluation at `y`, a homomorphism of `R`-algebras sending `X x`
  to `y x`.

## Main statements

* `TauCeti.WordSeries.HasEval.of_hasBasis`: for a basis of neighbourhoods of `0` made of two-sided
  ideals, `HasEval y` holds as soon as, for each ideal of the basis, all but finitely many `y x` lie
  in it and all products of at least `n` of the `y x` lie in it, for some `n`.
* `TauCeti.WordSeries.summable_coeff_smul_lift`, `TauCeti.WordSeries.hasSum_aeval`: the series
  defining the evaluation converges, to `aeval hy f`.
* `TauCeti.WordSeries.aeval_C`, `TauCeti.WordSeries.aeval_X`, `TauCeti.WordSeries.aeval_monomial`:
  the evaluation of constants, letters and monomials.
* `TauCeti.WordSeries.HasEval.map`, `TauCeti.WordSeries.comp_aeval`: the evaluation is natural with
  respect to continuous homomorphisms of the target.
* `TauCeti.WordSeries.WithPiTopology.continuous_aeval`,
  `TauCeti.WordSeries.WithPiTopology.aeval_unique`: the evaluation is continuous, and it is the only
  continuous homomorphism of `R`-algebras sending each `X x` to `y x`.
* `TauCeti.WordSeries.isLinearTopology_of_compact`,
  `TauCeti.WordSeries.isLinearTopology_mulOpposite_of_compact`,
  `TauCeti.WordSeries.nonarchimedeanRing_of_compact`: a compact Hausdorff totally disconnected
  topological ring has a basis of neighbourhoods of `0` made of left ideals, one made of right
  ideals, and is a nonarchimedean ring.

## Implementation notes

* As in `LocalFieldReconstruction.WordSeries.Level`, the declarations extend Tau Ceti's API for word
  series and live in its namespace `TauCeti.WordSeries`; those involving the coefficientwise
  topology live in `TauCeti.WordSeries.WithPiTopology`, where that scoped topology is in force.
* `HasEval y` takes its name from Mathlib's `MvPowerSeries.HasEval`, but it is a condition on the
  words, not on the letters: it is the convergence the evaluation needs. In a noncommutative ring it
  is not enough that the `y x` tend to `0` and that each of them be topologically nilpotent, even
  with two letters: a product of two nilpotent matrices can be a nonzero idempotent. Over a basis of
  two-sided ideals, `HasEval.of_hasBasis` recovers `HasEval y` from two conditions on the letters,
  the second one bounding the length of the products uniformly in the letters.
* The value of a word is `FreeMonoid.lift y w`, a monoid homomorphism in the word, so that the
  values of the two factors of a factorization `w = u * v` multiply to the value of `w`.
* Multiplicativity is the Cauchy product of the two series: by `HasSum.mul_of_nonarchimedean`, the
  products of their terms, indexed by pairs of words, sum to the product of the sums. Regrouping the
  pairs `(u, v)` by the word `u * v`, whose fibres are the finite sets of factorizations
  `Finset.HasMulAntidiagonal.mulAntidiagonal w` through which `TauCeti.WordSeries.coeff_mul`
  computes the coefficients of a product, gives the series of the product.
* Only left ideals are used, `[IsLinearTopology S S]`, and not `[IsLinearTopology Sᵐᵒᵖ S]`: a term
  `r • s = algebraMap R S r * s` lies in every left ideal containing `s`, and this is all that the
  summability, the multiplicativity and the continuity need. Two-sided ideals appear only in
  `HasEval.of_hasBasis`, where a letter in the middle of a word must be absorbed from both sides. A
  left linearly topologized ring is a nonarchimedean ring by Tau Ceti's
  `IsLinearTopology.nonarchimedeanRing`, a theorem rather than an instance, used inside the proofs.
* Mathlib's `Mathlib/Topology/Algebra/Ring/Compact.lean` lists the linear topology of compact
  Hausdorff rings as a future project. Over a compact Hausdorff totally disconnected ring, instance
  search finds both linear topologies, through Tau Ceti's instance of van Dantzig's theorem and its
  instance making a nonarchimedean module over a compact ring linearly topologized
  (`TauCeti/Topology/Algebra/Module/Compact.lean`). The theorems `isLinearTopology_of_compact`,
  `isLinearTopology_mulOpposite_of_compact` and `nonarchimedeanRing_of_compact` record this under a
  name. They are theorems and not instances: instance search finds the first two already, and the
  third is kept out of it, as Tau Ceti keeps `IsLinearTopology.nonarchimedeanRing`, to avoid
  instance loops.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

namespace TauCeti.WordSeries

open Filter Topology

variable {ι R S : Type*}

/-! ## The convergence condition -/

section HasEval

variable [Ring S] [TopologicalSpace S]

/-- The family `y : ι → S` can be substituted for the letters of word series: the product
`FreeMonoid.lift y w` of the images of the letters of a word `w` tends to `0` along the cofinite
filter on words, that is, for each neighbourhood `U` of `0`, all but finitely many words `w` have
`FreeMonoid.lift y w ∈ U`. Over a basis of neighbourhoods of `0` made of two-sided ideals, this
follows from conditions on the letters, by `TauCeti.WordSeries.HasEval.of_hasBasis`. -/
def HasEval (y : ι → S) : Prop :=
  Tendsto (fun w : FreeMonoid ι ↦ FreeMonoid.lift y w) cofinite (𝓝 0)

variable {y : ι → S}

/-- If `y` satisfies `HasEval`, only finitely many words have their product outside a given
neighbourhood of `0`. -/
theorem HasEval.finite_setOf_notMem (hy : HasEval y) {U : Set S} (hU : U ∈ 𝓝 0) :
    {w | FreeMonoid.lift y w ∉ U}.Finite :=
  eventually_cofinite.1 (hy.eventually_mem hU)

/-- If `y` satisfies `HasEval`, the family `y` tends to `0` along the cofinite filter on letters. -/
theorem HasEval.tendsto_zero (hy : HasEval y) : Tendsto y cofinite (𝓝 0) :=
  hy.comp FreeMonoid.of_injective.tendsto_cofinite

/-- The zero family satisfies `HasEval`: the product along every word but the empty one is `0`. -/
theorem HasEval.zero : HasEval (0 : ι → S) := by
  refine tendsto_nhds_of_eventually_eq (eventually_cofinite.2 ((Set.finite_singleton 1).subset
    fun w hw ↦ ?_))
  cases w with
  | one => exact Set.mem_singleton 1
  | of_mul x w => simp at hw

/-- Let `𝔦` be a basis of neighbourhoods of `0` made of two-sided ideals. If for each ideal `𝔦 i` of
the basis all but finitely many `y x` lie in `𝔦 i`, and the products of the `y x` along all words of
length at least some `n` lie in `𝔦 i`, then `y` satisfies `HasEval`: the words outside `𝔦 i` are
among the finitely many words of length less than `n` in the letters `x` with `y x ∉ 𝔦 i`. -/
theorem HasEval.of_hasBasis {κ : Type*} {q : κ → Prop} {𝔦 : κ → TwoSidedIdeal S}
    (h : (𝓝 (0 : S)).HasBasis q (fun i ↦ (𝔦 i : Set S)))
    (hfin : ∀ i, q i → {x | y x ∉ 𝔦 i}.Finite)
    (hnil : ∀ i, q i → ∃ n, ∀ w : FreeMonoid ι, n ≤ w.toList.length →
      FreeMonoid.lift y w ∈ 𝔦 i) :
    HasEval y := by
  refine h.tendsto_right_iff.2 fun i hi ↦ ?_
  obtain ⟨n, hn⟩ := hnil i hi
  refine eventually_cofinite.2 ((finite_levelWords (hfin i hi) n).subset fun w hw ↦ ?_)
  refine ⟨lt_of_not_ge fun hle ↦ hw (hn w hle), fun x hx hyx ↦ hw ?_⟩
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hx
  rw [SetLike.mem_coe, FreeMonoid.lift_apply, hl, List.map_append, List.map_cons, List.prod_append,
    List.prod_cons]
  exact (𝔦 i).mul_mem_left _ _ ((𝔦 i).mul_mem_right _ _ hyx)

/-- The image of a family satisfying `HasEval` under a continuous homomorphism of monoids with zero,
such as a continuous ring homomorphism, satisfies `HasEval`: the products along words are mapped to
the products of the images. -/
theorem HasEval.map {S' F : Type*} [Ring S'] [TopologicalSpace S'] [FunLike F S S']
    [MonoidWithZeroHomClass F S S'] (hy : HasEval y) (ψ : F) (hψ : Continuous ψ) :
    HasEval (ψ ∘ y) := by
  have h := (hψ.tendsto 0).comp hy
  rw [map_zero] at h
  refine h.congr fun w ↦ ?_
  rw [Function.comp_apply, FreeMonoid.lift_apply, FreeMonoid.lift_apply, map_list_prod,
    List.map_map]

end HasEval

/-! ## The evaluation -/

section Eval

variable [CommRing R] [Ring S] [Algebra R S] [UniformSpace S] {y : ι → S}

/-- The sum of the series defining the evaluation of a constant. -/
theorem tsum_coeff_algebraMap_smul_lift (r : R) :
    ∑' w, coeff w (algebraMap R (WordSeries ι R) r) • FreeMonoid.lift y w = algebraMap R S r := by
  rw [tsum_eq_single 1 fun w hw ↦ by simp [coeff_algebraMap, hw]]
  simp [Algebra.algebraMap_eq_smul_one]

variable [IsUniformAddGroup S] [CompleteSpace S] [IsTopologicalRing S] [IsLinearTopology S S]

/-- If `y` satisfies `HasEval`, the series of the `coeff w f • FreeMonoid.lift y w` over all words
`w` is summable: its terms tend to `0`, since the open left ideals absorb the scalars. -/
theorem summable_coeff_smul_lift (hy : HasEval y) (f : WordSeries ι R) :
    Summable fun w ↦ coeff w f • FreeMonoid.lift y w := by
  have := IsLinearTopology.nonarchimedeanRing S
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  simp_rw [Algebra.smul_def]
  exact IsLinearTopology.tendsto_mul_zero_of_right _ _ hy

variable [T2Space S]

/-- The series defining the evaluation is multiplicative: the Cauchy product of the series of `f`
and `g`, regrouped along the factorizations of each word, is the series of `f * g`. -/
theorem tsum_coeff_mul_smul_lift (hy : HasEval y) (f g : WordSeries ι R) :
    ∑' w, coeff w (f * g) • FreeMonoid.lift y w =
      (∑' w, coeff w f • FreeMonoid.lift y w) * ∑' w, coeff w g • FreeMonoid.lift y w := by
  have := IsLinearTopology.nonarchimedeanRing S
  have h := (summable_coeff_smul_lift hy f).hasSum.mul_of_nonarchimedean
    (summable_coeff_smul_lift hy g).hasSum
  rw [← Finset.HasMulAntidiagonal.sigmaMulAntidiagonalEquivProd.hasSum_iff] at h
  have key : HasSum (fun w ↦ coeff w (f * g) • FreeMonoid.lift y w)
      ((∑' w, coeff w f • FreeMonoid.lift y w) * ∑' w, coeff w g • FreeMonoid.lift y w) := by
    refine h.sigma fun w ↦ ?_
    convert hasSum_fintype (β := Finset.HasMulAntidiagonal.mulAntidiagonal w) _ using 1
    rw [coeff_mul, Finset.sum_smul,
      ← Finset.sum_coe_sort (Finset.HasMulAntidiagonal.mulAntidiagonal w)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Function.comp_apply, Finset.HasMulAntidiagonal.sigmaMulAntidiagonalEquivProd_apply,
      smul_mul_smul_comm, ← map_mul, Finset.HasMulAntidiagonal.mem_mulAntidiagonal.mp c.property]
  exact key.tsum_eq

/-- The evaluation of word series at a family `y` satisfying `HasEval`: the homomorphism of
`R`-algebras sending `f` to the sum over all words `w` of `coeff w f • FreeMonoid.lift y w`, and the
letter `X x` to `y x`. It is the substitution used in the proof of Prop. 1.2
([Abrashkin 2010, §1.3][Abrashkin2010]). -/
noncomputable def aeval (hy : HasEval y) : WordSeries ι R →ₐ[R] S where
  toFun f := ∑' w, coeff w f • FreeMonoid.lift y w
  map_one' := by
    rw [← map_one (algebraMap R (WordSeries ι R)), tsum_coeff_algebraMap_smul_lift, map_one]
  map_mul' := tsum_coeff_mul_smul_lift hy
  map_zero' := by simp
  map_add' f g := by
    simp only [coeff_add, add_smul]
    exact (summable_coeff_smul_lift hy f).tsum_add (summable_coeff_smul_lift hy g)
  commutes' := tsum_coeff_algebraMap_smul_lift

/-- The evaluation of `f` is the sum over all words `w` of `coeff w f • FreeMonoid.lift y w`. -/
theorem aeval_apply (hy : HasEval y) (f : WordSeries ι R) :
    aeval hy f = ∑' w, coeff w f • FreeMonoid.lift y w :=
  rfl

/-- The series of the `coeff w f • FreeMonoid.lift y w` over all words `w` sums to the evaluation of
`f`. -/
theorem hasSum_aeval (hy : HasEval y) (f : WordSeries ι R) :
    HasSum (fun w ↦ coeff w f • FreeMonoid.lift y w) (aeval hy f) :=
  (summable_coeff_smul_lift hy f).hasSum

/-- The evaluation of the monomial `monomial w r` is `r • FreeMonoid.lift y w`. -/
@[simp] theorem aeval_monomial (hy : HasEval y) (w : FreeMonoid ι) (r : R) :
    aeval hy (monomial w r) = r • FreeMonoid.lift y w := by
  rw [aeval_apply, tsum_eq_single w fun v hv ↦ by simp [coeff_monomial, hv]]
  simp [coeff_monomial]

/-- The evaluation of the constant `C r` is `algebraMap R S r`. -/
@[simp] theorem aeval_C (hy : HasEval y) (r : R) :
    aeval hy (C r : WordSeries ι R) = algebraMap R S r := by
  rw [← algebraMap_eq_C, AlgHom.commutes]

/-- The evaluation sends the letter `X x` to `y x`. -/
@[simp] theorem aeval_X (hy : HasEval y) (x : ι) : aeval (R := R) hy (X x) = y x := by
  rw [show (X x : WordSeries ι R) = monomial (.of x) 1 from
      ext fun w ↦ by rw [coeff_X, coeff_monomial],
    aeval_monomial, one_smul, FreeMonoid.lift_eval_of]

/-- The evaluation is natural in the target: composed with a continuous homomorphism of `R`-algebras
`ψ`, the evaluation at `y` is the evaluation at the family of the images `ψ (y x)`. -/
theorem comp_aeval {S' : Type*} [Ring S'] [Algebra R S'] [UniformSpace S'] [IsUniformAddGroup S']
    [CompleteSpace S'] [IsTopologicalRing S'] [IsLinearTopology S' S'] [T2Space S']
    (hy : HasEval y) (ψ : S →ₐ[R] S') (hψ : Continuous ψ) :
    ψ.comp (aeval hy) = aeval (hy.map ψ hψ) := by
  ext f
  rw [AlgHom.comp_apply]
  refine ((hasSum_aeval hy f).map ψ hψ).unique ?_
  convert hasSum_aeval (hy.map ψ hψ) f using 1
  ext w
  rw [Function.comp_apply, map_smul, FreeMonoid.lift_apply, FreeMonoid.lift_apply, map_list_prod,
    List.map_map]

end Eval

/-! ## Continuity and uniqueness -/

namespace WithPiTopology

open scoped TauCeti.WordSeries.WithPiTopology

section Topology

variable [CommRing R] [Ring S] [Algebra R S] [UniformSpace S] [IsUniformAddGroup S]
  [CompleteSpace S] [T2Space S] [IsTopologicalRing S] [IsLinearTopology S S] {y : ι → S}
  [TopologicalSpace R]

/-- The evaluation is the only continuous homomorphism of `R`-algebras from word series to `S`
sending each letter `X x` to `y x`: such a homomorphism sends the sum of the monomials of a series
to the sum of their images, the `coeff w f • FreeMonoid.lift y w`. -/
theorem aeval_unique (hy : HasEval y) {φ : WordSeries ι R →ₐ[R] S} (hφ : Continuous φ)
    (hX : ∀ x, φ (X x) = y x) : φ = aeval hy := by
  ext f
  refine ((hasSum_monomial_self f).map φ hφ).unique ?_
  convert hasSum_aeval hy f using 1
  ext w
  rw [Function.comp_apply, monomial_eq_C_mul_prod_X, map_mul, ← algebraMap_eq_C, AlgHom.commutes,
    map_list_prod, List.map_map, Algebra.smul_def, FreeMonoid.lift_apply]
  simp only [Function.comp_def, hX]

variable [IsTopologicalRing R] [ContinuousSMul R S]

/-- The evaluation is continuous for the coefficientwise topology of word series. Given an open left
ideal `I` of `S`, the evaluation maps into `I` the neighbourhood of `0` of the series whose terms
`coeff w f • FreeMonoid.lift y w` lie in `I` at the finitely many words `w` with
`FreeMonoid.lift y w ∉ I`: all the other terms lie in `I` anyway, and `I` is closed. -/
theorem continuous_aeval (hy : HasEval y) : Continuous (aeval (R := R) hy) := by
  refine continuous_of_continuousAt_zero (aeval hy) ?_
  rw [ContinuousAt, map_zero]
  refine (IsLinearTopology.hasBasis_open_ideal (R := S)).tendsto_right_iff.2 fun I hI ↦ ?_
  have hV : ∀ᶠ f in 𝓝 (0 : WordSeries ι R), ∀ w ∈ {w | FreeMonoid.lift y w ∉ (I : Set S)},
      coeff w f • FreeMonoid.lift y w ∈ I :=
    (eventually_all_finite (hy.finite_setOf_notMem (hI.mem_nhds I.zero_mem))).2 fun w _ ↦ by
      have hc : Continuous fun f : WordSeries ι R ↦ coeff w f • FreeMonoid.lift y w :=
        (continuous_coeff R w).smul continuous_const
      exact (hc.tendsto' 0 0 (by simp)).eventually_mem (hI.mem_nhds I.zero_mem)
  filter_upwards [hV] with f hf
  refine (hasSum_aeval hy f).mem (s := I)
    (AddSubgroup.isClosed_of_isOpen I.toAddSubgroup hI) fun w ↦ ?_
  by_cases hw : FreeMonoid.lift y w ∈ I
  · rw [Algebra.smul_def]
    exact I.mul_mem_left _ hw
  · exact hf w hw

end Topology

end WithPiTopology

/-! ## Compact rings are linearly topologized -/

section Compact

variable [Ring S] [TopologicalSpace S] [IsTopologicalRing S] [CompactSpace S] [T2Space S]
  [TotallyDisconnectedSpace S]

/-- A compact Hausdorff totally disconnected topological ring has a basis of neighbourhoods of `0`
made of left ideals. -/
theorem isLinearTopology_of_compact : IsLinearTopology S S :=
  inferInstance

/-- A compact Hausdorff totally disconnected topological ring has a basis of neighbourhoods of `0`
made of right ideals. -/
theorem isLinearTopology_mulOpposite_of_compact : IsLinearTopology Sᵐᵒᵖ S :=
  inferInstance

/-- A compact Hausdorff totally disconnected topological ring is a nonarchimedean ring: every
neighbourhood of `0` contains an open additive subgroup. -/
theorem nonarchimedeanRing_of_compact : NonarchimedeanRing S :=
  IsLinearTopology.nonarchimedeanRing S

end Compact

end TauCeti.WordSeries
