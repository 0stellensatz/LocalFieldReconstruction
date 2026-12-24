module

public import Mathlib
public import TauCeti.RingTheory.WordSeries.Basic
public import TauCeti.RingTheory.WordSeries.Filtration

/-!
# Word series: coefficient maps, the coefficientwise topology, and units

The ring `TauCeti.WordSeries ι R` of formal series in noncommuting letters `ι` with coefficients in
`R` models the algebra A of [Abrashkin 2010, §1.2][Abrashkin2010], the profinite algebra over the
`p`-adic integers with the letters as pro-free generators, whose elements are the arbitrary
coefficient functions on words; its extensions of scalars there, to the Witt vectors of the residue
field and to the integers of a local field, are word series over those rings. This file adds to Tau
Ceti's API for word series the first facts the paper uses of them.

* Coefficientwise maps: a ring homomorphism `φ : R →+* S` induces
  `TauCeti.WordSeries.map φ : TauCeti.WordSeries ι R →+* TauCeti.WordSeries ι S`, which keeps each
  filtration ideal, and is injective or surjective when `φ` is.
* The filtration ideals `TauCeti.WordSeries.filtration n`, of the series with no terms of degree
  below `n`, are two-sided, so that the quotients by them are rings, and contain the monomials of
  degree at least `n`, which lie in the `n`-th power of the augmentation ideal.
* The topology of coefficientwise convergence, the product topology on `FreeMonoid ι → R`, as a
  scoped instance, as `MvPowerSeries.WithPiTopology` does for power series. For it word series form
  a topological ring, compact, Hausdorff, or totally disconnected when `R` is, every series is the
  sum of its monomials, and `filtration n` is the closure of the `n`-th power of the augmentation
  ideal.
* Units: a series is a unit if and only if its constant coefficient is, the inverse of `1 - g`, for
  `g` without constant term, being the geometric series in `g`, given by its coefficients. The units
  congruent to `1` modulo `filtration n` form normal subgroups, separated, whose commutators add the
  levels.

## Main definitions

* `TauCeti.WordSeries.map φ`: the ring homomorphism of word series applying `φ` to coefficients.
* `TauCeti.WordSeries.WithPiTopology.coeffEquiv`,
  `TauCeti.WordSeries.WithPiTopology.coeffHomeomorph`: a word series as the family of its
  coefficients.
* `TauCeti.WordSeries.WithPiTopology.instTopologicalSpace`: the product topology, scoped.
* `TauCeti.WordSeries.geomSeries g`: the geometric series in `g`, by its coefficients.
* `TauCeti.WordSeries.oneAddFiltration n`: the subgroup of the units congruent to `1` modulo
  `filtration n`.
* `TauCeti.WordSeries.unitOfConstantCoeffEqOne f h`: a series with constant coefficient `1`, as a
  unit.

## Main statements

* `TauCeti.WordSeries.monomial_mem_pow_ker_constantCoeff`,
  `TauCeti.WordSeries.pow_ker_constantCoeff_le_filtration`: a monomial of degree at least `n` lies
  in the `n`-th power of the augmentation ideal, which lies in `filtration n`.
* `TauCeti.WordSeries.WithPiTopology.closure_pow_ker_constantCoeff`: `filtration n` is the closure
  of the `n`-th power of the augmentation ideal.
* `TauCeti.WordSeries.WithPiTopology.hasSum_monomial_self`,
  `TauCeti.WordSeries.WithPiTopology.coeff_tsum_of_mem_filtration`: a series is the sum of its
  monomials, and a sequence of series with `f k ∈ filtration k` is summable, coefficient by
  coefficient a finite sum.
* `TauCeti.WordSeries.isUnit_iff_isUnit_constantCoeff`: a series is a unit if and only if its
  constant coefficient is.
* `TauCeti.WordSeries.commutator_mem_oneAddFiltration`,
  `TauCeti.WordSeries.commutator_oneAddFiltration_le`: the commutator of units in
  `oneAddFiltration m` and `oneAddFiltration n` lies in `oneAddFiltration (m + n)`, and so does the
  commutator subgroup of the two.

## Implementation notes

* The declarations extend Tau Ceti's API for word series, and live in its namespace
  `TauCeti.WordSeries`, as a Mathlib file extending a namespace would, rather than under
  `LocalFieldReconstruction`: they are algebra over an arbitrary coefficient ring, and the namespace
  makes dot notation work, as in `f.map φ`.
* The topology is a scoped instance, enabled by `open scoped TauCeti.WordSeries.WithPiTopology`, so
  that no topology is imposed on word series globally, where another one, such as an adic topology,
  may be wanted.
* The topology is carried over from `FreeMonoid ι → R` along `coeffEquiv`, not taken to be that of
  the underlying function type: Tau Ceti does not expose the body of `TauCeti.WordSeries.coeff`, so
  a module importing it cannot see that `coeff w f` is `f w`, and every statement about the
  topology goes through `coeffHomeomorph`.
* What the paper writes as the `n`-th power of its augmentation ideal J is to be read as
  `filtration n`, the closure of the ideal power `RingHom.ker constantCoeff ^ n`
  (`closure_pow_ker_constantCoeff`). With infinitely many letters the ideal power is in general
  smaller: the quadratic part of an element of the ideal square, a finite sum of products, has
  finite rank, while that of the sum of the squares of all the letters, an element of
  `filtration 2`, is the identity.
* The inverse of a unit is given by its coefficients, with no topology: the coefficient of
  `geomSeries g` at a word is the finite sum of those of the powers of `g` of exponent at most the
  length of the word, the higher powers having no term of that length.
* In `commutator_mem_oneAddFiltration` the commutator of two units is written out as
  `u * v * u⁻¹ * v⁻¹`: Mathlib's bracket notation for it, `commutatorElement`, is a scoped instance,
  available after `open scoped commutatorElement`, and is that product by definition.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

namespace TauCeti.WordSeries

open Filter Topology

variable {ι R : Type*}

/-- The coefficient of a finite sum of word series is the sum of their coefficients. -/
theorem coeff_sum [AddCommMonoid R] {α : Type*} (s : Finset α) (f : α → WordSeries ι R)
    (w : FreeMonoid ι) : coeff w (∑ a ∈ s, f a) = ∑ a ∈ s, coeff w (f a) :=
  map_sum (⟨⟨coeff w, coeff_zero w⟩, coeff_add w⟩ : WordSeries ι R →+ R) f s

/-- The coefficient of a difference of word series is the difference of their coefficients. -/
@[simp] theorem coeff_sub [AddCommGroup R] (w : FreeMonoid ι) (f g : WordSeries ι R) :
    coeff w (f - g) = coeff w f - coeff w g := by
  rw [sub_eq_add_neg, coeff_add, coeff_neg, ← sub_eq_add_neg]

/-! ## Coefficientwise maps -/

section Map

variable {S T : Type*} [Semiring R] [Semiring S] [Semiring T]

/-- The ring homomorphism of word series applying a ring homomorphism `φ : R →+* S` to every
coefficient. It is multiplicative since a coefficient of a product is a sum of products of
coefficients. -/
def map (φ : R →+* S) : WordSeries ι R →+* WordSeries ι S where
  toFun f := mk fun w ↦ φ (coeff w f)
  map_zero' := by
    ext
    simp
  map_one' := by
    classical
    ext w
    by_cases hw : w = 1 <;> simp [hw]
  map_add' f g := by
    ext
    simp
  map_mul' f g := by
    ext w
    simp [coeff_mul]

/-- The coefficients of `map φ f` are the images under `φ` of those of `f`. -/
@[simp] theorem coeff_map (φ : R →+* S) (w : FreeMonoid ι) (f : WordSeries ι R) :
    coeff w (map φ f) = φ (coeff w f) :=
  coeff_mk _ w

/-- The constant coefficient of `map φ f` is the image under `φ` of that of `f`. -/
@[simp] theorem constantCoeff_map (φ : R →+* S) (f : WordSeries ι R) :
    constantCoeff (map φ f) = φ (constantCoeff f) := by
  rw [constantCoeff_apply, constantCoeff_apply, coeff_map]

/-- The coefficientwise map by the identity is the identity. -/
@[simp] theorem map_id : map (RingHom.id R) = RingHom.id (WordSeries ι R) := by
  ext
  simp

/-- The coefficientwise map by a composite is the composite of the coefficientwise maps. -/
theorem map_comp (φ : R →+* S) (ψ : S →+* T) :
    map (ι := ι) (ψ.comp φ) = (map ψ).comp (map φ) := by
  ext
  simp

/-- A coefficientwise map sends a monomial to the monomial of the same word, with the image of its
coefficient. -/
@[simp] theorem map_monomial (φ : R →+* S) (w : FreeMonoid ι) (r : R) :
    map φ (monomial w r) = monomial w (φ r) := by
  classical
  ext v
  by_cases hv : v = w <;> simp [hv]

/-- A coefficientwise map sends the constant series `C r` to `C (φ r)`. -/
@[simp] theorem map_C (φ : R →+* S) (r : R) : map φ (C r : WordSeries ι R) = C (φ r) := by
  classical
  ext w
  by_cases hw : w = 1 <;> simp [hw]

/-- A coefficientwise map sends each letter to itself. -/
@[simp] theorem map_X (φ : R →+* S) (i : ι) : map φ (X i : WordSeries ι R) = X i := by
  classical
  ext w
  by_cases hw : w = FreeMonoid.of i <;> simp [hw]

/-- Coefficientwise maps keep the filtration ideals. -/
theorem map_mem_filtration (φ : R →+* S) {f : WordSeries ι R} {n : ℕ}
    (hf : f ∈ filtration n) : map φ f ∈ filtration n := by
  rw [mem_filtration] at hf ⊢
  intro w hw
  rw [coeff_map, hf w hw, map_zero]

/-- The coefficientwise map by an injective ring homomorphism is injective. -/
theorem map_injective (φ : R →+* S) (hφ : Function.Injective φ) :
    Function.Injective (map (ι := ι) φ) := fun f g h ↦
  ext fun w ↦ hφ (by simpa using congrArg (coeff w) h)

/-- The coefficientwise map by a surjective ring homomorphism is surjective. -/
theorem map_surjective (φ : R →+* S) (hφ : Function.Surjective φ) :
    Function.Surjective (map (ι := ι) φ) := fun g ↦
  ⟨mk fun w ↦ (hφ (coeff w g)).choose, ext fun w ↦ by simpa using (hφ (coeff w g)).choose_spec⟩

end Map

/-! ## The filtration ideals and the powers of the augmentation ideal -/

section Filtration

variable [Semiring R]

/-- The filtration ideals are two-sided: multiplying on the right by any series, an element of
`filtration 0`, does not lower the degree. -/
instance instIsTwoSidedFiltration (n : ℕ) : (filtration (ι := ι) (R := R) n).IsTwoSided where
  mul_mem_of_left b ha := by
    have h := mul_mem_filtration ha (by simp : b ∈ filtration 0)
    rwa [add_zero] at h

/-- `filtration 1` is the augmentation ideal: its elements are the series without constant term. -/
theorem mem_filtration_one_iff {f : WordSeries ι R} : f ∈ filtration 1 ↔ constantCoeff f = 0 := by
  rw [filtration_one, RingHom.mem_ker]

/-- A monomial of degree at least `n` lies in `filtration n`. -/
theorem monomial_mem_filtration {n : ℕ} (w : FreeMonoid ι) (r : R) (h : n ≤ w.toList.length) :
    monomial w r ∈ filtration n := by
  classical
  rw [mem_filtration]
  intro v hv
  rw [coeff_monomial, ite_eq_right_iff]
  rintro rfl
  omega

/-- Each letter lies in the augmentation ideal `filtration 1`. -/
theorem X_mem_filtration_one (i : ι) : (X i : WordSeries ι R) ∈ filtration 1 := by
  classical
  rw [mem_filtration]
  intro v hv
  rw [coeff_X, ite_eq_right_iff]
  rintro rfl
  simp at hv

/-- A monomial is its coefficient times the product of the letters of its word, in order. -/
theorem monomial_eq_C_mul_prod_X (w : FreeMonoid ι) (r : R) :
    monomial w r = C r * (w.toList.map (X (R := R))).prod := by
  classical
  rw [list_prod_X, FreeMonoid.ofList_toList]
  ext v
  rw [coeff_C_mul, coeff_monomial, coeff_monomial]
  split_ifs <;> simp

/-- A product of `l.length` letters lies in the `l.length`-th power of the augmentation ideal. -/
private theorem list_prod_X_mem_pow (l : List ι) :
    (l.map (X (R := R))).prod ∈ RingHom.ker (constantCoeff (ι := ι) (R := R)) ^ l.length := by
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil, List.length_nil, Submodule.pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, Ideal.IsTwoSided.pow_succ]
    exact Ideal.mul_mem_mul (RingHom.mem_ker.2 (constantCoeff_X i)) ih

/-- A monomial of degree at least `n` lies in the `n`-th power of the augmentation ideal. -/
theorem monomial_mem_pow_ker_constantCoeff {n : ℕ} (w : FreeMonoid ι) (r : R)
    (h : n ≤ w.toList.length) :
    monomial w r ∈ RingHom.ker (constantCoeff (ι := ι) (R := R)) ^ n := by
  rw [monomial_eq_C_mul_prod_X]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right h (list_prod_X_mem_pow _))

/-- The `n`-th power of the augmentation ideal lies in `filtration n`. -/
theorem pow_ker_constantCoeff_le_filtration (n : ℕ) :
    RingHom.ker (constantCoeff (ι := ι) (R := R)) ^ n ≤ filtration n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Submodule.pow_succ, Ideal.mul_le]
    intro r hr s hs
    exact mul_mem_filtration (ih hr) (mem_filtration_one_iff.2 (RingHom.mem_ker.1 hs))

/-- If `f k ∈ filtration (g k)` for all `k`, with `g` tending to infinity, then each coefficient of
`f k` is eventually zero. -/
theorem eventually_coeff_eq_zero_of_mem_filtration {f : ℕ → WordSeries ι R} {g : ℕ → ℕ}
    (hg : Tendsto g atTop atTop) (hf : ∀ k, f k ∈ filtration (g k)) (w : FreeMonoid ι) :
    ∀ᶠ k in atTop, coeff w (f k) = 0 :=
  (hg.eventually_gt_atTop w.toList.length).mono fun k hk ↦ (mem_filtration _ _).1 (hf k) w hk

end Filtration

/-! ## The topology of coefficientwise convergence -/

namespace WithPiTopology

section Topology

variable [TopologicalSpace R]

variable (ι R) in
/-- A word series is the family of its coefficients: the bijection from `WordSeries ι R` onto
`FreeMonoid ι → R`, with inverse `TauCeti.WordSeries.mk`. -/
def coeffEquiv : WordSeries ι R ≃ (FreeMonoid ι → R) where
  toFun f w := coeff w f
  invFun := mk
  left_inv := mk_coeff
  right_inv f := funext (coeff_mk f)

/-- The topology of coefficientwise convergence on word series, the product topology on
`FreeMonoid ι → R` carried over by `TauCeti.WordSeries.WithPiTopology.coeffEquiv`. -/
scoped instance instTopologicalSpace : TopologicalSpace (WordSeries ι R) :=
  .induced (coeffEquiv ι R) inferInstance

variable (ι R) in
/-- `TauCeti.WordSeries.WithPiTopology.coeffEquiv` as a homeomorphism. -/
def coeffHomeomorph : WordSeries ι R ≃ₜ (FreeMonoid ι → R) :=
  (coeffEquiv ι R).toHomeomorphOfIsInducing ⟨rfl⟩

/-- Word series with coefficients in a `T0Space` form a `T0Space`. -/
@[scoped instance]
theorem instT0Space [T0Space R] : T0Space (WordSeries ι R) :=
  (coeffHomeomorph ι R).isEmbedding.t0Space

/-- Word series with coefficients in a `T2Space` form a `T2Space`. -/
@[scoped instance]
theorem instT2Space [T2Space R] : T2Space (WordSeries ι R) :=
  (coeffHomeomorph ι R).isEmbedding.t2Space

/-- Word series with compact coefficients form a compact space, by Tychonoff's theorem. -/
@[scoped instance]
theorem instCompactSpace [CompactSpace R] : CompactSpace (WordSeries ι R) :=
  (coeffHomeomorph ι R).symm.compactSpace

/-- Word series with totally disconnected coefficients form a totally disconnected space. -/
@[scoped instance]
theorem instTotallyDisconnectedSpace [TotallyDisconnectedSpace R] :
    TotallyDisconnectedSpace (WordSeries ι R) :=
  (coeffHomeomorph ι R).symm.totallyDisconnectedSpace

variable (R) in
/-- Each coefficient `TauCeti.WordSeries.coeff w` is continuous. -/
@[fun_prop]
theorem continuous_coeff (w : FreeMonoid ι) : Continuous (coeff (R := R) w) :=
  (continuous_apply w).comp (coeffHomeomorph ι R).continuous

variable (R) in
/-- The constant coefficient `TauCeti.WordSeries.constantCoeff` is continuous. -/
theorem continuous_constantCoeff [Semiring R] :
    Continuous (constantCoeff (ι := ι) (R := R)) :=
  (continuous_coeff R 1).congr fun f ↦ (constantCoeff_apply f).symm

/-- A family of word series converges if and only if each coefficient does. -/
theorem tendsto_iff_coeff_tendsto {α : Type*} (f : α → WordSeries ι R) (u : Filter α)
    (g : WordSeries ι R) :
    Tendsto f u (𝓝 g) ↔ ∀ w, Tendsto (fun a ↦ coeff w (f a)) u (𝓝 (coeff w g)) :=
  (coeffHomeomorph ι R).isInducing.tendsto_nhds_iff.trans tendsto_pi_nhds

/-- A map into word series is continuous if and only if each coefficient of it is. -/
theorem continuous_iff_continuous_coeff {Y : Type*} [TopologicalSpace Y]
    {g : Y → WordSeries ι R} : Continuous g ↔ ∀ w, Continuous fun x ↦ coeff w (g x) :=
  (coeffHomeomorph ι R).isInducing.continuous_iff.trans continuous_pi_iff

variable (ι R) in
/-- Word series over a topological semiring form a topological semiring: each coefficient of a
product is a finite sum of products of coefficients. -/
@[scoped instance]
theorem instIsTopologicalSemiring [Semiring R] [IsTopologicalSemiring R] :
    IsTopologicalSemiring (WordSeries ι R) where
  continuous_add := continuous_iff_continuous_coeff.2 fun w ↦ by
    simp only [coeff_add]
    exact ((continuous_coeff R w).comp continuous_fst).add
      ((continuous_coeff R w).comp continuous_snd)
  continuous_mul := continuous_iff_continuous_coeff.2 fun w ↦ by
    simp only [coeff_mul]
    exact continuous_finsetSum _ fun p _ ↦ ((continuous_coeff R p.1).comp continuous_fst).mul
      ((continuous_coeff R p.2).comp continuous_snd)

variable (ι R) in
/-- Word series over a topological ring form a topological ring. -/
@[scoped instance]
theorem instIsTopologicalRing [Ring R] [IsTopologicalRing R] :
    IsTopologicalRing (WordSeries ι R) :=
  { instIsTopologicalSemiring ι R with
    continuous_neg := continuous_iff_continuous_coeff.2 fun w ↦ by
      simp only [coeff_neg]
      exact (continuous_coeff R w).neg }

/-- The embedding `TauCeti.WordSeries.C` of the coefficients as constant series is continuous. -/
@[fun_prop]
theorem continuous_C [Semiring R] : Continuous (C (ι := ι) (R := R)) := by
  classical
  refine continuous_iff_continuous_coeff.2 fun w ↦ ?_
  simp only [coeff_C]
  split_ifs
  · exact continuous_id
  · exact continuous_const

/-- A coefficientwise map by a continuous ring homomorphism is continuous. -/
theorem continuous_map {S : Type*} [Semiring R] [Semiring S] [TopologicalSpace S]
    {φ : R →+* S} (hφ : Continuous φ) : Continuous (map (ι := ι) φ) :=
  continuous_iff_continuous_coeff.2 fun w ↦ by
    simp only [coeff_map]
    exact hφ.comp (continuous_coeff R w)

/-- The filtration ideals are closed, as the vanishing loci of coefficients. -/
theorem isClosed_filtration [Semiring R] [T1Space R] (n : ℕ) :
    IsClosed (filtration (ι := ι) (R := R) n : Set (WordSeries ι R)) := by
  have : (filtration (ι := ι) (R := R) n : Set (WordSeries ι R)) =
      ⋂ w ∈ {w : FreeMonoid ι | w.toList.length < n}, coeff w ⁻¹' {0} := by
    ext f
    simp
  rw [this]
  exact isClosed_biInter fun w _ ↦ isClosed_singleton.preimage (continuous_coeff R w)

/-! ### Summation -/

section Sum

variable [AddCommMonoid R]

/-- A family of word series has a sum if and only if each coefficient does. -/
theorem hasSum_iff_hasSum_coeff {α : Type*} {f : α → WordSeries ι R} {g : WordSeries ι R} :
    HasSum f g ↔ ∀ w, HasSum (fun a ↦ coeff w (f a)) (coeff w g) := by
  simp only [HasSum, tendsto_iff_coeff_tendsto, coeff_sum]

/-- A family of word series is summable if and only if each coefficient is. -/
theorem summable_iff_summable_coeff {α : Type*} {f : α → WordSeries ι R} :
    Summable f ↔ ∀ w, Summable fun a ↦ coeff w (f a) := by
  simp only [Summable, hasSum_iff_hasSum_coeff]
  refine ⟨fun ⟨g, hg⟩ w ↦ ⟨coeff w g, hg w⟩, fun h ↦ ?_⟩
  choose a ha using h
  exact ⟨mk a, fun w ↦ by simpa using ha w⟩

/-- A word series is the sum of its monomials. -/
theorem hasSum_monomial_self (f : WordSeries ι R) :
    HasSum (fun w ↦ monomial w (coeff w f)) f := by
  classical
  refine hasSum_iff_hasSum_coeff.2 fun v ↦ ?_
  have := hasSum_single (f := fun w ↦ coeff v (monomial w (coeff w f))) v
    fun w hw ↦ by simp [Ne.symm hw]
  simpa using this

/-- With Hausdorff coefficients, a word series is the `tsum` of its monomials. -/
theorem as_tsum [T2Space R] (f : WordSeries ι R) : f = ∑' w, monomial w (coeff w f) :=
  (hasSum_monomial_self f).tsum_eq.symm

end Sum

/-! ### Sequences in the filtration -/

section Filtration

variable [Semiring R]

/-- A sequence of series with `f k ∈ filtration (g k)` for all `k`, with `g` tending to infinity,
tends to zero. -/
theorem tendsto_zero_of_mem_filtration_of_tendsto {f : ℕ → WordSeries ι R} {g : ℕ → ℕ}
    (hg : Tendsto g atTop atTop) (hf : ∀ k, f k ∈ filtration (g k)) :
    Tendsto f atTop (𝓝 0) :=
  (tendsto_iff_coeff_tendsto _ _ _).2 fun w ↦ tendsto_nhds_of_eventually_eq <|
    (eventually_coeff_eq_zero_of_mem_filtration hg hf w).mono fun k hk ↦ by simpa using hk

/-- A sequence of series with `f k ∈ filtration (g k)` for all `k`, with `g` tending to infinity, is
summable: each coefficient of `f k` is eventually zero. -/
theorem summable_of_mem_filtration_of_tendsto {f : ℕ → WordSeries ι R} {g : ℕ → ℕ}
    (hg : Tendsto g atTop atTop) (hf : ∀ k, f k ∈ filtration (g k)) : Summable f := by
  refine summable_iff_summable_coeff.2 fun w ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_coeff_eq_zero_of_mem_filtration hg hf w)
  exact summable_of_ne_finset_zero (s := Finset.range N) fun k hk ↦ hN k (by simpa using hk)

/-- A sequence of series with `f k ∈ filtration k` for all `k` tends to zero. -/
theorem tendsto_zero_of_mem_filtration {f : ℕ → WordSeries ι R}
    (hf : ∀ k, f k ∈ filtration k) : Tendsto f atTop (𝓝 0) :=
  tendsto_zero_of_mem_filtration_of_tendsto tendsto_id hf

/-- A sequence of series with `f k ∈ filtration k` for all `k` is summable. -/
theorem summable_of_mem_filtration {f : ℕ → WordSeries ι R} (hf : ∀ k, f k ∈ filtration k) :
    Summable f :=
  summable_of_mem_filtration_of_tendsto tendsto_id hf

/-- The sum of a sequence of series with `f k ∈ filtration k` for all `k`: its coefficient at a word
is the finite sum of those of the terms of index at most the length of the word. -/
theorem hasSum_of_mem_filtration {f : ℕ → WordSeries ι R} (hf : ∀ k, f k ∈ filtration k) :
    HasSum f (mk fun w ↦ ∑ k ∈ Finset.range (w.toList.length + 1), coeff w (f k)) := by
  refine hasSum_iff_hasSum_coeff.2 fun w ↦ ?_
  rw [coeff_mk]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ (mem_filtration _ _).1 (hf k) w ?_
  simp only [Finset.mem_range, not_lt] at hk
  omega

/-- With Hausdorff coefficients, the coefficient at a word `w` of the sum of a sequence of series
with `f k ∈ filtration k` for all `k` is the finite sum of those of the terms of index at most the
length of `w`. -/
theorem coeff_tsum_of_mem_filtration [T2Space R] {f : ℕ → WordSeries ι R}
    (hf : ∀ k, f k ∈ filtration k) (w : FreeMonoid ι) :
    coeff w (∑' k, f k) = ∑ k ∈ Finset.range (w.toList.length + 1), coeff w (f k) := by
  rw [(hasSum_of_mem_filtration hf).tsum_eq, coeff_mk]

/-- `filtration n` is the closure of the `n`-th power of the augmentation ideal: it is closed and
contains that power, and every series in it is the sum of its monomials, of degree at least `n`.
With infinitely many letters the power itself is in general not closed, and `filtration n` is what
[Abrashkin 2010, §1.2][Abrashkin2010] means by the `n`-th power of its augmentation ideal J. -/
theorem closure_pow_ker_constantCoeff [T1Space R] (n : ℕ) :
    closure ((RingHom.ker constantCoeff ^ n : Ideal (WordSeries ι R)) : Set (WordSeries ι R)) =
      (filtration (ι := ι) (R := R) n : Set (WordSeries ι R)) := by
  refine (closure_minimal (pow_ker_constantCoeff_le_filtration n)
    (isClosed_filtration n)).antisymm fun f hf ↦ ?_
  refine mem_closure_of_tendsto (hasSum_monomial_self f) (Eventually.of_forall fun s ↦ ?_)
  refine sum_mem fun w _ ↦ ?_
  by_cases hw : w.toList.length < n
  · rw [(mem_filtration _ _).1 hf w hw, monomial_zero]
    exact zero_mem _
  · exact monomial_mem_pow_ker_constantCoeff w _ (not_lt.1 hw)

end Filtration

end Topology

end WithPiTopology

/-! ## Units -/

section Units

/-- The geometric series in `g`, the sum of its powers, given by its coefficients: the coefficient
at a word is the sum of those of the powers of `g` of exponent at most the length of the word. When
`g` has no constant term the higher powers have no term of that length, and `geomSeries g` is the
inverse of `1 - g`. -/
noncomputable def geomSeries [Semiring R] (g : WordSeries ι R) : WordSeries ι R :=
  mk fun w ↦ ∑ k ∈ Finset.range (w.toList.length + 1), coeff w (g ^ k)

/-- The coefficient of `geomSeries g` at a word `w` is the sum of those of the powers of `g` of
exponent at most the length of `w`. -/
theorem coeff_geomSeries [Semiring R] (g : WordSeries ι R) (w : FreeMonoid ι) :
    coeff w (geomSeries g) = ∑ k ∈ Finset.range (w.toList.length + 1), coeff w (g ^ k) :=
  coeff_mk _ w

/-- Below degree `N`, the geometric series in a series without constant term agrees with its partial
sum up to `g ^ (N - 1)`. -/
theorem coeff_geomSeries_of_length_lt [Semiring R] {g : WordSeries ι R}
    (hg : constantCoeff g = 0) {w : FreeMonoid ι} {N : ℕ} (hw : w.toList.length < N) :
    coeff w (geomSeries g) = coeff w (∑ k ∈ Finset.range N, g ^ k) := by
  rw [coeff_geomSeries, coeff_sum]
  refine Finset.sum_subset (fun k hk ↦ ?_) fun k _ hk ↦ coeff_pow_eq_zero_of_length_lt hg ?_
  · simp only [Finset.mem_range] at hk ⊢
    omega
  · simp only [Finset.mem_range, not_lt] at hk
    omega

variable [Ring R]

/-- The difference of the geometric series and its partial sum up to `g ^ (N - 1)` lies in
`filtration N`. -/
private theorem geomSeries_sub_mem_filtration {g : WordSeries ι R} (hg : constantCoeff g = 0)
    (N : ℕ) : geomSeries g - ∑ k ∈ Finset.range N, g ^ k ∈ filtration N := by
  rw [mem_filtration]
  intro w hw
  rw [coeff_sub, coeff_geomSeries_of_length_lt hg hw, sub_self]

/-- `geomSeries g` is a right inverse of `1 - g` when `g` has no constant term. -/
theorem one_sub_mul_geomSeries {g : WordSeries ι R} (hg : constantCoeff g = 0) :
    (1 - g) * geomSeries g = 1 := by
  refine eq_of_sub_eq_zero (eq_zero_of_mem_filtration fun N ↦ ?_)
  have e : (1 - g) * geomSeries g - 1 =
      (1 - g) * (geomSeries g - ∑ k ∈ Finset.range N, g ^ k) - g ^ N := by
    rw [mul_sub, mul_neg_geom_sum]
    abel
  rw [e]
  refine sub_mem (Ideal.mul_mem_left _ _ (geomSeries_sub_mem_filtration hg N)) ?_
  simpa using pow_mem_filtration (mem_filtration_one_iff.2 hg) N

/-- `geomSeries g` is a left inverse of `1 - g` when `g` has no constant term. -/
theorem geomSeries_mul_one_sub {g : WordSeries ι R} (hg : constantCoeff g = 0) :
    geomSeries g * (1 - g) = 1 := by
  refine eq_of_sub_eq_zero (eq_zero_of_mem_filtration fun N ↦ ?_)
  have e : geomSeries g * (1 - g) - 1 =
      (geomSeries g - ∑ k ∈ Finset.range N, g ^ k) * (1 - g) - g ^ N := by
    rw [sub_mul, geom_sum_mul_neg]
    abel
  rw [e]
  refine sub_mem (Ideal.mul_mem_right _ _ (geomSeries_sub_mem_filtration hg N)) ?_
  simpa using pow_mem_filtration (mem_filtration_one_iff.2 hg) N

/-- `1 - g` is a unit when `g` has no constant term, with inverse `geomSeries g`. -/
theorem isUnit_one_sub {g : WordSeries ι R} (hg : constantCoeff g = 0) : IsUnit (1 - g) :=
  ⟨⟨1 - g, geomSeries g, one_sub_mul_geomSeries hg, geomSeries_mul_one_sub hg⟩, rfl⟩

/-- A word series is a unit if and only if its constant coefficient is: if `constantCoeff f` is a
unit, then `f` is `C (constantCoeff f)` times one minus a series without constant term, a unit by
`TauCeti.WordSeries.isUnit_one_sub`. -/
theorem isUnit_iff_isUnit_constantCoeff {f : WordSeries ι R} :
    IsUnit f ↔ IsUnit (constantCoeff f) := by
  refine ⟨fun h ↦ h.map constantCoeff, fun ⟨u, hu⟩ ↦ ?_⟩
  have hg : constantCoeff (1 - C (↑u⁻¹ : R) * f) = 0 := by
    rw [map_sub, map_one, map_mul, constantCoeff_C, ← hu, Units.inv_mul, sub_self]
  have hf : f = C (u : R) * (1 - (1 - C (↑u⁻¹ : R) * f)) := by
    rw [sub_sub_cancel, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
  rw [hf]
  exact (u.isUnit.map C).mul (isUnit_one_sub hg)

/-- The units congruent to `1` modulo `filtration n`, a subgroup of the units of word series. -/
def oneAddFiltration (n : ℕ) : Subgroup (WordSeries ι R)ˣ where
  carrier := {u | (u : WordSeries ι R) - 1 ∈ filtration n}
  one_mem' := by simp
  mul_mem' {u v} hu hv := by
    have hu' : (u : WordSeries ι R) - 1 ∈ filtration n := hu
    have hv' : (v : WordSeries ι R) - 1 ∈ filtration n := hv
    have e : ((u * v : (WordSeries ι R)ˣ) : WordSeries ι R) - 1 =
        ((u : WordSeries ι R) - 1) * v + (v - 1) := by
      rw [Units.val_mul, sub_mul, one_mul, sub_add_sub_cancel]
    change ((u * v : (WordSeries ι R)ˣ) : WordSeries ι R) - 1 ∈ filtration n
    rw [e]
    exact add_mem (Ideal.mul_mem_right _ _ hu') hv'
  inv_mem' {u} hu := by
    have hu' : (u : WordSeries ι R) - 1 ∈ filtration n := hu
    have e : ((u⁻¹ : (WordSeries ι R)ˣ) : WordSeries ι R) - 1 =
        -((u⁻¹ : (WordSeries ι R)ˣ) * ((u : WordSeries ι R) - 1)) := by
      rw [mul_sub, Units.inv_mul, mul_one, neg_sub]
    change ((u⁻¹ : (WordSeries ι R)ˣ) : WordSeries ι R) - 1 ∈ filtration n
    rw [e]
    exact neg_mem (Ideal.mul_mem_left _ _ hu')

/-- A unit lies in `oneAddFiltration n` if and only if it is congruent to `1` modulo
`filtration n`. -/
theorem mem_oneAddFiltration {n : ℕ} {u : (WordSeries ι R)ˣ} :
    u ∈ oneAddFiltration n ↔ (u : WordSeries ι R) - 1 ∈ filtration n :=
  Iff.rfl

/-- The subgroups `oneAddFiltration n` decrease as `n` grows. -/
theorem oneAddFiltration_antitone : Antitone (oneAddFiltration (ι := ι) (R := R)) :=
  fun _ _ h _ hu ↦ filtration_antitone h hu

/-- `oneAddFiltration n` is normal, as the kernel of the units of word series modulo
`filtration n`. -/
instance instNormalOneAddFiltration (n : ℕ) : (oneAddFiltration (ι := ι) (R := R) n).Normal where
  conj_mem u hu v := by
    rw [mem_oneAddFiltration] at hu ⊢
    have e : ((v * u * v⁻¹ : (WordSeries ι R)ˣ) : WordSeries ι R) - 1 =
        (v : WordSeries ι R) * (u - 1) * (v⁻¹ : (WordSeries ι R)ˣ) := by
      rw [mul_sub, sub_mul, mul_one, Units.mul_inv, Units.val_mul, Units.val_mul]
    rw [e]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hu)

/-- Every unit lies in `oneAddFiltration 0`. -/
@[simp] theorem oneAddFiltration_zero : oneAddFiltration (ι := ι) (R := R) 0 = ⊤ := by
  ext u
  simp [mem_oneAddFiltration]

/-- The subgroups `oneAddFiltration n` are separated, as the filtration ideals are. -/
@[simp] theorem iInf_oneAddFiltration : ⨅ n, oneAddFiltration (ι := ι) (R := R) n = ⊥ := by
  refine eq_bot_iff.2 fun u hu ↦ ?_
  rw [Subgroup.mem_bot, ← Units.val_eq_one, ← sub_eq_zero]
  exact eq_zero_of_mem_filtration fun n ↦ Subgroup.mem_iInf.1 hu n

/-- The commutator of a unit congruent to `1` modulo `filtration m` and one congruent to `1` modulo
`filtration n` is congruent to `1` modulo `filtration (m + n)`: writing `u` and `v` as `1` plus
elements of `filtration m` and `filtration n`, the commutator is `1` plus the difference of the
products of these elements in the two orders, times the inverses of `u` and `v`. -/
theorem commutator_mem_oneAddFiltration {m n : ℕ} {u v : (WordSeries ι R)ˣ}
    (hu : u ∈ oneAddFiltration m) (hv : v ∈ oneAddFiltration n) :
    u * v * u⁻¹ * v⁻¹ ∈ oneAddFiltration (m + n) := by
  rw [mem_oneAddFiltration] at hu hv ⊢
  have e₁ : (((u : WordSeries ι R) - 1) * (v - 1) - (v - 1) * (u - 1)) =
      (u : WordSeries ι R) * v - v * u := by
    noncomm_ring
  have e : ((u * v * u⁻¹ * v⁻¹ : (WordSeries ι R)ˣ) : WordSeries ι R) - 1 =
      (((u : WordSeries ι R) - 1) * (v - 1) - (v - 1) * (u - 1)) *
        (u⁻¹ : (WordSeries ι R)ˣ) * (v⁻¹ : (WordSeries ι R)ˣ) := by
    simp only [Units.val_mul]
    rw [e₁, sub_mul, sub_mul, mul_assoc (v : WordSeries ι R) u, Units.mul_inv, mul_one,
      Units.mul_inv]
  rw [e]
  refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (sub_mem (mul_mem_filtration hu hv) ?_))
  rw [add_comm]
  exact mul_mem_filtration hv hu

/-- The commutator subgroup of `oneAddFiltration m` and `oneAddFiltration n` lies in
`oneAddFiltration (m + n)`. -/
theorem commutator_oneAddFiltration_le (m n : ℕ) :
    ⁅oneAddFiltration (ι := ι) (R := R) m, oneAddFiltration (ι := ι) (R := R) n⁆ ≤
      oneAddFiltration (m + n) :=
  Subgroup.commutator_le.2 fun _ hu _ hv ↦ commutator_mem_oneAddFiltration hu hv

/-- A word series with constant coefficient `1`, as a unit, its inverse being the geometric series
in `1 - f`. -/
noncomputable def unitOfConstantCoeffEqOne (f : WordSeries ι R) (h : constantCoeff f = 1) :
    (WordSeries ι R)ˣ where
  val := f
  inv := geomSeries (1 - f)
  val_inv := by
    have := one_sub_mul_geomSeries (g := 1 - f) (by rw [map_sub, map_one, h, sub_self])
    rwa [sub_sub_cancel] at this
  inv_val := by
    have := geomSeries_mul_one_sub (g := 1 - f) (by rw [map_sub, map_one, h, sub_self])
    rwa [sub_sub_cancel] at this

/-- The unit `unitOfConstantCoeffEqOne f h` is `f`. -/
@[simp] theorem val_unitOfConstantCoeffEqOne (f : WordSeries ι R) (h : constantCoeff f = 1) :
    (unitOfConstantCoeffEqOne f h : WordSeries ι R) = f :=
  rfl

/-- The inverse of the unit `unitOfConstantCoeffEqOne f h` is the geometric series in `1 - f`. -/
@[simp] theorem val_inv_unitOfConstantCoeffEqOne (f : WordSeries ι R)
    (h : constantCoeff f = 1) :
    (((unitOfConstantCoeffEqOne f h)⁻¹ : (WordSeries ι R)ˣ) : WordSeries ι R) =
      geomSeries (1 - f) :=
  rfl

/-- A unit with constant coefficient `1` is the unit that `unitOfConstantCoeffEqOne` makes of it. -/
theorem unitOfConstantCoeffEqOne_val (u : (WordSeries ι R)ˣ)
    (h : constantCoeff (u : WordSeries ι R) = 1) : unitOfConstantCoeffEqOne (u : _) h = u :=
  Units.ext rfl

/-- `oneAddFiltration 1` consists of the units with constant coefficient `1`, those built by
`TauCeti.WordSeries.unitOfConstantCoeffEqOne`. -/
theorem mem_oneAddFiltration_one_iff {u : (WordSeries ι R)ˣ} :
    u ∈ oneAddFiltration 1 ↔ constantCoeff (u : WordSeries ι R) = 1 := by
  rw [mem_oneAddFiltration, mem_filtration_one_iff, map_sub, map_one, sub_eq_zero]

/-- The unit `unitOfConstantCoeffEqOne f h` lies in `oneAddFiltration 1`. -/
theorem unitOfConstantCoeffEqOne_mem_oneAddFiltration (f : WordSeries ι R)
    (h : constantCoeff f = 1) : unitOfConstantCoeffEqOne f h ∈ oneAddFiltration 1 :=
  mem_oneAddFiltration_one_iff.2 h

end Units

end TauCeti.WordSeries
