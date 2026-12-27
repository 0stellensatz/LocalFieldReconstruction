module

public import Mathlib
public import TauCeti.Topology.Algebra.Module.Compact
public import LocalFieldReconstruction.WordSeries.Level

/-!
# Word series: coefficient rings, letters, finite levels, and linear substitutions

The generic algebra of the word series `TauCeti.WordSeries ι R` that the algebra A of
[Abrashkin 2010, §1.2][Abrashkin2010] needs beyond `LocalFieldReconstruction.WordSeries.Topology`
and `LocalFieldReconstruction.WordSeries.Level`: changing the coefficient ring, the coefficients of
a product at the words of one and two letters, renaming and restricting the letters, the finite
levels of the level ideals, complements on linear substitutions, and the extensionality of
continuous homomorphisms out of word series.

## Main definitions

* `TauCeti.WordSeries.mapEquiv e`: the coefficientwise isomorphism by a ring isomorphism `e`.
* `TauCeti.WordSeries.linearCoeff u x`: the coefficient of `u` at the one-letter word `x`.
* `TauCeti.WordSeries.rename e`: the ring isomorphism renaming the letters along an equivalence `e`.
* `TauCeti.WordSeries.restrictLetters S`, `TauCeti.WordSeries.includeLetters S`: restricting the
  letters to a set `S`, which kills the letters outside `S`, and its right inverse including the
  letters of `S` among all the letters.
* `TauCeti.WordSeries.toLevelQuotient S I n`, `TauCeti.WordSeries.levelQuotientEquiv S I n`: the
  projection onto the word series in the letters of `S`, with coefficients in `R ⧸ I`, modulo
  `filtration n`, and the isomorphism it induces on the quotient by `levelIdeal S I n`.
* `TauCeti.WordSeries.quotCoeff n w hw`: the coefficient at a word of length less than `n`, on the
  quotient by `filtration n`.
* `TauCeti.WordSeries.linearSubstEquiv m m' hm hm' h₁ h₂`: the ring isomorphism given by the linear
  substitution by a matrix `m` with an inverse `m'`.

## Main statements

* `TauCeti.WordSeries.mem_range_map_iff`, `TauCeti.WordSeries.map_eq_self_iff`: the range and the
  fixed points of a coefficientwise map, read off coefficient by coefficient;
  `TauCeti.WordSeries.comap_map_levelIdeal`: level ideals under a coefficientwise map.
* `TauCeti.WordSeries.coeff_of_mul`, `TauCeti.WordSeries.coeff_of_mul_of_mul`: the coefficients of a
  product at the words of one and two letters; `TauCeti.WordSeries.linearCoeff_mul`,
  `TauCeti.WordSeries.linearCoeff_inv`: the linear coefficients add up on products of series with
  constant coefficient `1`.
* `TauCeti.WordSeries.coeff_rename`, `TauCeti.WordSeries.coeff_restrictLetters`,
  `TauCeti.WordSeries.coeff_includeLetters`: the coefficients after renaming, restricting and
  including letters; `TauCeti.WordSeries.comap_rename_levelIdeal`,
  `TauCeti.WordSeries.levelIdeal_eq_comap_restrictLetters`: level ideals under them.
* `TauCeti.WordSeries.ker_toLevelQuotient`: the kernel of the projection onto a finite level is the
  level ideal; `TauCeti.WordSeries.quot_ext`: an element of the quotient by `filtration n` is
  determined by its coefficients at the words of length less than `n`.
* `TauCeti.WordSeries.coeff_linearSubst_of`, `TauCeti.WordSeries.coeff_linearSubst_of_mul_of`: the
  coefficients of a linear substitution at the words of one and two letters;
  `TauCeti.WordSeries.mem_levelIdeal_succ_iff`, `TauCeti.WordSeries.linearSubst_mem_levelIdeal`: the
  level ideals through left derivatives, and under linear substitutions;
  `TauCeti.WordSeries.map_linearSubst`, `TauCeti.WordSeries.rename_linearSubst`,
  `TauCeti.WordSeries.linearSubst_rename`: the naturality of linear substitutions in the
  coefficients and the letters.
* `TauCeti.WordSeries.WithPiTopology.ringHom_ext`, `TauCeti.WordSeries.WithPiTopology.algHom_ext`:
  continuous homomorphisms out of word series into a Hausdorff ring that agree on the constants and
  the letters are equal; `TauCeti.WordSeries.WithPiTopology.isCompactModule`: word series over a
  compact, totally disconnected ring form a compact module.

## Implementation notes

* As in `LocalFieldReconstruction.WordSeries.Level`, the declarations extend Tau Ceti's API for word
  series and live in its namespace `TauCeti.WordSeries`; those involving the coefficientwise
  topology live in `TauCeti.WordSeries.WithPiTopology`, where that scoped topology is in force.
* Renaming, restricting and including letters are linear substitutions, by matrices with entries `0`
  and `1` and at most one nonzero entry in each row: `restrictLetters S` substitutes `X s` for the
  letters of `S` and `0` for the others. Multiplicativity then comes with `linearSubst`, and the
  coefficients follow by induction on words through left derivatives, with no bijection between the
  factorizations of a word and those of its image under `FreeMonoid.map`.
* The finite level of `levelIdeal S I n` is taken in the restricted letters: it is the quotient of
  `WordSeries S (R ⧸ I)`, the word series in the letters of the subtype `S`, by its ideal
  `filtration n`, finite when `S` and `R ⧸ I` are, and the finite algebra of the paper. The
  truncated algebra computing products at words of length at most `2` is the quotient by
  `filtration 3`, with `quotCoeff` and `coeff_of_mul_of_mul`; it is not a separate structure.
* The naturality of linear substitutions in the coefficients and the letters is proved
  algebraically, by induction on words through left derivatives or from `linearSubst_comp`, and not
  from `WithPiTopology.ringHom_ext`: the coefficient rings of the main application, the Witt vectors
  of the residue field, carry no topology.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

namespace TauCeti.WordSeries

variable {ι κ ν R : Type*}

/-! ## Changing the coefficient ring -/

section MapEquiv

variable {S T : Type*} [Semiring R] [Semiring S] [Semiring T]

/-- The ring isomorphism of word series applying a ring isomorphism `e : R ≃+* S` to every
coefficient, with inverse the coefficientwise map by `e.symm`. -/
noncomputable def mapEquiv (e : R ≃+* S) : WordSeries ι R ≃+* WordSeries ι S :=
  .ofRingHom (map (e : R →+* S)) (map (e.symm : S →+* R))
    (by rw [← map_comp, RingEquiv.comp_symm, map_id])
    (by rw [← map_comp, RingEquiv.symm_comp, map_id])

/-- `mapEquiv e` is the coefficientwise map by `e`. -/
@[simp] theorem mapEquiv_apply (e : R ≃+* S) (f : WordSeries ι R) :
    mapEquiv e f = map (e : R →+* S) f :=
  rfl

/-- The coefficients of `mapEquiv e f` are the images under `e` of those of `f`. -/
theorem coeff_mapEquiv (e : R ≃+* S) (w : FreeMonoid ι) (f : WordSeries ι R) :
    coeff w (mapEquiv e f) = e (coeff w f) := by
  rw [mapEquiv_apply, coeff_map]; rfl

/-- The inverse of `mapEquiv e` is the coefficientwise isomorphism by `e.symm`. -/
@[simp] theorem mapEquiv_symm (e : R ≃+* S) : (mapEquiv e).symm = mapEquiv (ι := ι) e.symm :=
  RingEquiv.ext fun _ ↦ rfl

/-- The composite of the coefficientwise isomorphisms by `e` and `e'` is that by `e.trans e'`. -/
@[simp] theorem mapEquiv_trans (e : R ≃+* S) (e' : S ≃+* T) :
    (mapEquiv e).trans (mapEquiv e') = mapEquiv (ι := ι) (e.trans e') :=
  RingEquiv.ext fun _ ↦ ext fun _ ↦ by simp

/-- The coefficientwise isomorphism by the identity is the identity. -/
@[simp] theorem mapEquiv_refl : mapEquiv (RingEquiv.refl R) = RingEquiv.refl (WordSeries ι R) :=
  RingEquiv.ext fun _ ↦ ext fun _ ↦ by simp

end MapEquiv

section Range

variable {R₀ S : Type*} [Ring R₀] [Ring R] [Ring S]

/-- A series lies in the range of the coefficientwise map by `φ` if and only if each of its
coefficients lies in the range of `φ`. -/
theorem mem_range_map_iff {φ : R →+* S} {g : WordSeries ι S} :
    g ∈ (map φ).range ↔ ∀ w, coeff w g ∈ φ.range := by
  simp only [RingHom.mem_range]
  exact ⟨fun ⟨f, hf⟩ w ↦ ⟨coeff w f, by rw [← hf, coeff_map]⟩,
    fun h ↦ ⟨mk fun w ↦ (h w).choose, ext fun w ↦ by rw [coeff_map, coeff_mk, (h w).choose_spec]⟩⟩

/-- If the fixed points of `φ` are the range of `ψ`, then the series fixed by the coefficientwise
map by `φ` are those in the range of the coefficientwise map by `ψ`. -/
theorem map_eq_self_iff {φ : R →+* R} {ψ : R₀ →+* R} (h : ∀ x, φ x = x ↔ x ∈ ψ.range)
    {g : WordSeries ι R} : map φ g = g ↔ g ∈ (map ψ).range := by
  rw [mem_range_map_iff]
  exact ⟨fun hg w ↦ (h _).1 (by rw [← coeff_map, hg]),
    fun hg ↦ ext fun w ↦ by rw [coeff_map]; exact (h _).2 (hg w)⟩

end Range

section LevelIdeal

variable {S : Type*} [CommRing R] [CommRing S]

/-- The preimage of a level ideal under a coefficientwise map is the level ideal of the preimage of
the ideal of coefficients. -/
theorem comap_map_levelIdeal (φ : R →+* S) (S' : Set ι) (I : Ideal S) (n : ℕ) :
    (levelIdeal S' I n).comap (map φ) = levelIdeal S' (I.comap φ) n :=
  Ideal.ext fun _ ↦ by simp only [Ideal.mem_comap, mem_levelIdeal, coeff_map]

/-- A coefficientwise map sends a level ideal into the level ideal of the image of the ideal of
coefficients. -/
theorem map_mem_levelIdeal (φ : R →+* S) {S' : Set ι} {I : Ideal R} {n : ℕ} {f : WordSeries ι R}
    (hf : f ∈ levelIdeal S' I n) : map φ f ∈ levelIdeal S' (I.map φ) n :=
  fun w hw hS ↦ by rw [coeff_map]; exact Ideal.mem_map_of_mem φ (hf w hw hS)

end LevelIdeal

/-! ## Coefficients at short words -/

/-- The linear coefficient of a series at a letter `x`, its coefficient at the one-letter word
`x`. -/
def linearCoeff (u : WordSeries ι R) (x : ι) : R :=
  coeff (FreeMonoid.of x) u

/-- The linear coefficient at `x` is the coefficient at the one-letter word `x`. -/
theorem linearCoeff_eq_coeff (u : WordSeries ι R) (x : ι) :
    linearCoeff u x = coeff (FreeMonoid.of x) u :=
  rfl

section ShortWords

variable [Semiring R]

/-- The coefficient of a product at a one-letter word `x`: only the factorizations of `x` with an
empty factor contribute. -/
theorem coeff_of_mul (f g : WordSeries ι R) (x : ι) :
    coeff (.of x) (f * g) =
      constantCoeff f * coeff (.of x) g + coeff (.of x) f * constantCoeff g := by
  rw [coeff_mul, FreeMonoid.sum_mulAntidiagonal]
  simp only [FreeMonoid.toList_of, List.length_singleton, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, List.take_zero, List.drop_zero, List.take_succ_cons,
    List.drop_succ_cons, List.take_nil, List.drop_nil, FreeMonoid.ofList_nil,
    FreeMonoid.ofList_singleton, constantCoeff_apply]

/-- The coefficient of a product at a two-letter word `x y`, through its three factorizations. -/
theorem coeff_of_mul_of_mul (f g : WordSeries ι R) (x y : ι) :
    coeff (FreeMonoid.of x * FreeMonoid.of y) (f * g) =
      constantCoeff f * coeff (FreeMonoid.of x * FreeMonoid.of y) g +
        coeff (FreeMonoid.of x) f * coeff (FreeMonoid.of y) g +
          coeff (FreeMonoid.of x * FreeMonoid.of y) f * constantCoeff g := by
  rw [coeff_mul, FreeMonoid.sum_mulAntidiagonal]
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
    List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    List.take_zero, List.drop_zero, List.take_succ_cons, List.drop_succ_cons, List.take_nil,
    List.drop_nil, FreeMonoid.ofList_nil, FreeMonoid.ofList_cons, constantCoeff_apply, mul_one]

/-- The linear coefficients of a product of two series with constant coefficient `1` add up. -/
theorem linearCoeff_mul {u v : WordSeries ι R} (hu : constantCoeff u = 1)
    (hv : constantCoeff v = 1) (x : ι) :
    linearCoeff (u * v) x = linearCoeff u x + linearCoeff v x := by
  unfold linearCoeff
  rw [coeff_of_mul, hu, hv, one_mul, mul_one, add_comm]

end ShortWords

/-- The linear coefficients of the inverse of a unit with constant coefficient `1` are the opposites
of its own. -/
theorem linearCoeff_inv [Ring R] (u : (WordSeries ι R)ˣ)
    (hu : constantCoeff (u : WordSeries ι R) = 1) (x : ι) :
    linearCoeff (↑u⁻¹ : WordSeries ι R) x = -linearCoeff (u : WordSeries ι R) x := by
  have hu' : constantCoeff (↑u⁻¹ : WordSeries ι R) = 1 := by
    have := congrArg constantCoeff u.mul_inv
    rwa [map_mul, map_one, hu, one_mul] at this
  have h := linearCoeff_mul hu hu' x
  rw [Units.mul_inv, linearCoeff_eq_coeff, coeff_one, ite_eq_right (FreeMonoid.of_ne_one x)] at h
  exact eq_neg_iff_add_eq_zero.2 (by rw [add_comm]; exact h.symm)

/-! ## Linear substitutions: coefficients -/

section LinearSubst

variable [CommRing R]

/-- The coefficient of a linear substitution at a letter `x` followed by a word `w`: the sum, over a
finite set of letters `y` containing those with `m x y ≠ 0`, of `m x y` times the coefficient at `w`
of the substitution of the left derivative by `y`. -/
theorem coeff_of_mul_linearSubst (m : ι → κ → R) (hm : ∀ x, {y | m x y ≠ 0}.Finite) (x : ι)
    (s : Finset κ) (hs : ∀ y ∉ s, m x y = 0) (w : FreeMonoid ι) (f : WordSeries κ R) :
    coeff (.of x * w) (linearSubst m hm f) =
      ∑ y ∈ s, m x y * coeff w (linearSubst m hm (leftDeriv y f)) := by
  rw [← coeff_leftDeriv, leftDeriv_linearSubst, coeff_sum]
  simp only [coeff_C_mul]
  refine Finset.sum_subset (fun y hy ↦ ?_) fun y _ hy ↦ ?_
  · by_contra h
    exact ((hm x).mem_toFinset.1 hy) (hs y h)
  · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hy
    rw [hy, zero_mul]

/-- A family of series satisfying the recursion of the linear substitution by `m` is given by it: if
`Φ a` has the constant coefficient of `Ψ a`, and its coefficient at `x` followed by `w` is the sum
of the `m x y` times the coefficients at `w` of the `Φ (D y a)`, where `Ψ (D y a)` is the left
derivative of `Ψ a` by `y`, then `Φ a` is the substitution of `Ψ a`. -/
private theorem eq_linearSubst {α : Type*} (m : ι → κ → R) (hm : ∀ x, {y | m x y ≠ 0}.Finite)
    (s : ι → Finset κ) (hs : ∀ x, ∀ y ∉ s x, m x y = 0) (Φ : α → WordSeries ι R)
    (Ψ : α → WordSeries κ R) (D : κ → α → α) (hD : ∀ y a, Ψ (D y a) = leftDeriv y (Ψ a))
    (h₀ : ∀ a, constantCoeff (Φ a) = constantCoeff (Ψ a))
    (h₁ : ∀ x w a, coeff (.of x * w) (Φ a) = ∑ y ∈ s x, m x y * coeff w (Φ (D y a)))
    (a : α) : Φ a = linearSubst m hm (Ψ a) := by
  ext w
  induction w using FreeMonoid.inductionOn' generalizing a with
  | one =>
    rw [← constantCoeff_apply, ← constantCoeff_apply, constantCoeff_linearSubst]
    exact h₀ a
  | of_mul x w ih =>
    rw [h₁, coeff_of_mul_linearSubst m hm x (s x) (hs x)]
    simp only [ih, hD]

/-- An entry outside the finite set of the nonzero entries of a row is zero. -/
private theorem eq_zero_of_notMem_toFinset {m : ι → κ → R} (hm : ∀ x, {y | m x y ≠ 0}.Finite)
    {x : ι} {y : κ} (hy : y ∉ (hm x).toFinset) : m x y = 0 := by
  simpa using hy

end LinearSubst

/-! ## Renaming and restricting letters -/

section Letters

variable [CommRing R]

open Classical in
/-- The matrix of the substitution of letters along `σ`, with entry `1` at `(k, σ k)` and `0`
elsewhere. -/
noncomputable def letterMatrix (σ : κ → ι) (k : κ) (i : ι) : R :=
  if σ k = i then 1 else 0

private theorem letterMatrix_of_eq {σ : κ → ι} {k : κ} {i : ι} (h : σ k = i) :
    letterMatrix (R := R) σ k i = 1 :=
  ite_eq_left h

private theorem letterMatrix_of_ne {σ : κ → ι} {k : κ} {i : ι} (h : σ k ≠ i) :
    letterMatrix (R := R) σ k i = 0 :=
  ite_eq_right h

theorem finite_letterMatrix (σ : κ → ι) (k : κ) :
    {i | letterMatrix (R := R) σ k i ≠ 0}.Finite :=
  (Set.finite_singleton (σ k)).subset fun i hi ↦ by
    by_contra h
    exact hi (letterMatrix_of_ne fun h' ↦ h h'.symm)

/-- The substitution of letters along `σ : κ → ι`: the coefficient of the image at a word is that of
the series at the image of the word under `σ`. -/
noncomputable def comapLetters (σ : κ → ι) : WordSeries ι R →+* WordSeries κ R :=
  linearSubst (letterMatrix σ) (finite_letterMatrix σ)

private theorem coeff_comapLetters (σ : κ → ι) (w : FreeMonoid κ) (f : WordSeries ι R) :
    coeff w (comapLetters σ f) = coeff (FreeMonoid.map σ w) f := by
  have h := eq_linearSubst (letterMatrix σ) (finite_letterMatrix σ) (fun k ↦ {σ k})
    (fun k i hi ↦ letterMatrix_of_ne fun h ↦ hi (Finset.mem_singleton.2 h.symm))
    (fun f : WordSeries ι R ↦ mk fun w ↦ coeff (FreeMonoid.map σ w) f) id leftDeriv
    (fun _ _ ↦ rfl)
    (fun _ ↦ by rw [constantCoeff_apply, constantCoeff_apply, coeff_mk, map_one, id_eq])
    (fun k w f ↦ by
      rw [Finset.sum_singleton, letterMatrix_of_eq rfl, one_mul]
      simp only [coeff_mk, coeff_leftDeriv, map_mul, FreeMonoid.map_of]) f
  have hw := congrArg (coeff w) h
  rw [coeff_mk] at hw
  exact hw.symm

private theorem comapLetters_X (σ : κ → ι) (i : ι) (s : Finset κ) (hs : ∀ k ∉ s, σ k ≠ i)
    (hs' : ∀ k ∈ s, σ k = i) : comapLetters σ (X i : WordSeries ι R) = ∑ k ∈ s, X k := by
  rw [comapLetters, linearSubst_X _ _ i s fun k hk ↦ letterMatrix_of_ne (hs k hk)]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [letterMatrix_of_eq (hs' k hk), map_one, one_mul]

/-- The ring isomorphism of word series renaming the letters along `e : ι ≃ κ`, sending `X i` to
`X (e i)`. -/
noncomputable def rename (e : ι ≃ κ) : WordSeries ι R ≃+* WordSeries κ R where
  toFun := comapLetters e.symm
  invFun := comapLetters e
  left_inv f := ext fun w ↦ by
    rw [coeff_comapLetters, coeff_comapLetters, FreeMonoid.map_symm_apply_map_eq]
  right_inv g := ext fun w ↦ by
    rw [coeff_comapLetters, coeff_comapLetters, FreeMonoid.map_apply_map_symm_eq]
  map_mul' := map_mul _
  map_add' := map_add _

private theorem rename_apply (e : ι ≃ κ) (f : WordSeries ι R) :
    rename e f = linearSubst (letterMatrix e.symm) (finite_letterMatrix e.symm) f :=
  rfl

/-- The coefficient of `rename e f` at a word is that of `f` at the word renamed by `e.symm`. -/
theorem coeff_rename (e : ι ≃ κ) (w : FreeMonoid κ) (f : WordSeries ι R) :
    coeff w (rename e f) = coeff (FreeMonoid.map e.symm w) f :=
  coeff_comapLetters _ w f

/-- Renaming the letters fixes the constants. -/
@[simp] theorem rename_C (e : ι ≃ κ) (r : R) : rename e (C r : WordSeries ι R) = C r :=
  linearSubst_C _ _ r

/-- Renaming the letters along `e` sends `X i` to `X (e i)`. -/
@[simp] theorem rename_X (e : ι ≃ κ) (i : ι) : rename e (X i : WordSeries ι R) = X (e i) := by
  refine (comapLetters_X _ i {e i} (fun k hk h ↦ hk ?_) fun k hk ↦ ?_).trans
    (Finset.sum_singleton _ _)
  · rw [← h, e.apply_symm_apply, Finset.mem_singleton]
  · rw [Finset.mem_singleton.1 hk, e.symm_apply_apply]

/-- The inverse of renaming the letters along `e` is renaming them along `e.symm`. -/
@[simp] theorem rename_symm (e : ι ≃ κ) : (rename e).symm = rename (R := R) e.symm :=
  RingEquiv.ext fun _ ↦ rfl

/-- Renaming the letters along `e` and then along `e'` is renaming them along `e.trans e'`. -/
@[simp] theorem rename_trans (e : ι ≃ κ) (e' : κ ≃ ν) :
    (rename e).trans (rename e') = rename (R := R) (e.trans e') :=
  RingEquiv.ext fun f ↦ ext fun w ↦ by
    rw [RingEquiv.trans_apply, coeff_rename, coeff_rename, coeff_rename, FreeMonoid.map_map]
    rfl

/-- Renaming the letters along the identity is the identity. -/
@[simp] theorem rename_refl : rename (Equiv.refl ι) = RingEquiv.refl (WordSeries ι R) :=
  RingEquiv.ext fun f ↦ ext fun w ↦ by
    rw [coeff_rename, Equiv.refl_symm, Equiv.coe_refl, FreeMonoid.map_id]
    rfl

/-- Renaming the letters commutes with coefficientwise maps. -/
theorem map_rename {S : Type*} [CommRing S] (φ : R →+* S) (e : ι ≃ κ) (f : WordSeries ι R) :
    map φ (rename e f) = rename e (map φ f) :=
  ext fun w ↦ by rw [coeff_map, coeff_rename, coeff_rename, coeff_map]

/-- The left derivative of a renamed series by `k` is the renamed left derivative by `e.symm k`. -/
theorem leftDeriv_rename (e : ι ≃ κ) (k : κ) (f : WordSeries ι R) :
    leftDeriv k (rename e f) = rename e (leftDeriv (e.symm k) f) :=
  ext fun w ↦ by
    rw [coeff_leftDeriv, coeff_rename, coeff_rename, coeff_leftDeriv, map_mul, FreeMonoid.map_of]

/-- The preimage under renaming along `e` of the level ideal in the letters `e '' S` is the level
ideal in the letters `S`. -/
theorem comap_rename_levelIdeal (e : ι ≃ κ) (S : Set ι) (I : Ideal R) (n : ℕ) :
    (levelIdeal (e '' S) I n).comap (rename e).toRingHom = levelIdeal S I n := by
  ext f
  rw [Ideal.mem_comap, RingEquiv.coe_toRingHom]
  constructor
  · intro h w hw hS
    have := h (FreeMonoid.map e w) (by simpa using hw) fun x hx ↦ by
      rw [FreeMonoid.toList_map, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact Set.mem_image_of_mem e (hS y hy)
    rwa [coeff_rename, FreeMonoid.map_symm_apply_map_eq] at this
  · intro h w hw hS
    rw [coeff_rename]
    refine h _ (by simpa using hw) fun y hy ↦ ?_
    rw [FreeMonoid.toList_map, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨z, hz, rfl⟩ := hS x hx
    simpa using hz

/-- A renamed series lies in `filtration n` if and only if the series does. -/
@[simp] theorem rename_mem_filtration_iff (e : ι ≃ κ) {f : WordSeries ι R} {n : ℕ} :
    rename e f ∈ filtration n ↔ f ∈ filtration n := by
  rw [← levelIdeal_univ_bot, ← levelIdeal_univ_bot, ← RingEquiv.coe_toRingHom, ← Ideal.mem_comap,
    ← Set.image_univ_of_surjective e.surjective, comap_rename_levelIdeal]

/-- The ring homomorphism of word series restricting the letters to a set `S`: the coefficient of
the image at a word in the letters of `S` is that of the series at the same word, so that it sends
the letters outside `S` to `0`. -/
noncomputable def restrictLetters (S : Set ι) : WordSeries ι R →+* WordSeries S R :=
  comapLetters Subtype.val

/-- The coefficient of `restrictLetters S f` at a word in the letters of `S` is that of `f` at the
same word. -/
theorem coeff_restrictLetters (S : Set ι) (w : FreeMonoid S) (f : WordSeries ι R) :
    coeff w (restrictLetters S f) = coeff (FreeMonoid.map Subtype.val w) f :=
  coeff_comapLetters _ w f

/-- Restricting the letters to `S` keeps a letter of `S`. -/
theorem restrictLetters_X_of_mem {S : Set ι} {x : ι} (hx : x ∈ S) :
    restrictLetters S (X x : WordSeries ι R) = X ⟨x, hx⟩ :=
  (comapLetters_X _ x {⟨x, hx⟩}
    (fun k hk h ↦ hk (Finset.mem_singleton.2 (Subtype.ext h)))
    fun k hk ↦ by rw [Finset.mem_singleton.1 hk]).trans (Finset.sum_singleton _ _)

/-- Restricting the letters to `S` kills a letter outside `S`. -/
theorem restrictLetters_X_of_notMem {S : Set ι} {x : ι} (hx : x ∉ S) :
    restrictLetters S (X x : WordSeries ι R) = 0 :=
  (comapLetters_X _ x ∅ (fun k _ h ↦ hx (h ▸ k.property))
    fun k hk ↦ absurd hk (Finset.notMem_empty k)).trans Finset.sum_empty

theorem finite_includeMatrix (S : Set ι) (x : ι) :
    {s : S | letterMatrix (R := R) Subtype.val s x ≠ 0}.Finite :=
  Set.Subsingleton.finite fun _ hs _ ht ↦ Subtype.ext <|
    (of_not_not fun h ↦ hs (letterMatrix_of_ne h)).trans
      (of_not_not fun h ↦ ht (letterMatrix_of_ne h)).symm

/-- The ring homomorphism of word series including the letters of a set `S` among all the letters,
sending `X s` to `X s`: a right inverse of `restrictLetters S`. -/
noncomputable def includeLetters (S : Set ι) : WordSeries S R →+* WordSeries ι R :=
  linearSubst (fun x s ↦ letterMatrix Subtype.val s x) (finite_includeMatrix S)

/-- Including the letters of `S` sends `X s` to `X s`. -/
@[simp] theorem includeLetters_X (S : Set ι) (s : S) :
    includeLetters S (X s : WordSeries S R) = X (s : ι) := by
  rw [includeLetters, linearSubst_X (fun x s ↦ letterMatrix Subtype.val s x) _ s {(s : ι)}
    fun x hx ↦ letterMatrix_of_ne fun h ↦ hx (Finset.mem_singleton.2 h.symm),
    Finset.sum_singleton, letterMatrix_of_eq rfl, map_one, one_mul]

/-- The coefficient of `includeLetters S g` at a word in the letters of `S` is that of `g`. -/
theorem coeff_includeLetters (S : Set ι) (w : FreeMonoid S) (g : WordSeries S R) :
    coeff (FreeMonoid.map Subtype.val w) (includeLetters S g) = coeff w g := by
  induction w using FreeMonoid.inductionOn' generalizing g with
  | one =>
    rw [map_one, ← constantCoeff_apply, ← constantCoeff_apply, includeLetters,
      constantCoeff_linearSubst]
  | of_mul s w ih =>
    rw [map_mul, FreeMonoid.map_of, includeLetters,
      coeff_of_mul_linearSubst (fun x s ↦ letterMatrix Subtype.val s x) _ (s : ι) {s}
        fun t ht ↦ letterMatrix_of_ne fun h ↦ ht (Finset.mem_singleton.2 (Subtype.ext h)),
      Finset.sum_singleton, letterMatrix_of_eq rfl, one_mul, ← coeff_leftDeriv]
    exact ih (leftDeriv s g)

/-- Restricting the letters to `S` after including them is the identity. -/
@[simp] theorem restrictLetters_includeLetters (S : Set ι) (g : WordSeries S R) :
    restrictLetters S (includeLetters S g) = g :=
  ext fun w ↦ by rw [coeff_restrictLetters, coeff_includeLetters]

/-- `includeLetters S` is a right inverse of `restrictLetters S`. -/
theorem restrictLetters_comp_includeLetters (S : Set ι) :
    (restrictLetters S).comp (includeLetters S) = RingHom.id (WordSeries S R) :=
  RingHom.ext (restrictLetters_includeLetters S)

/-- Restricting the letters is surjective. -/
theorem restrictLetters_surjective (S : Set ι) :
    Function.Surjective (restrictLetters (R := R) S) :=
  fun g ↦ ⟨includeLetters S g, restrictLetters_includeLetters S g⟩

/-- The level ideal in the letters of `S` is the preimage, under the restriction of the letters to
`S`, of the level ideal of the word series in the letters of `S` in all their letters. -/
theorem levelIdeal_eq_comap_restrictLetters (S : Set ι) (I : Ideal R) (n : ℕ) :
    levelIdeal S I n = (levelIdeal Set.univ I n).comap (restrictLetters S) := by
  ext f
  rw [Ideal.mem_comap]
  constructor
  · intro h w hw _
    rw [coeff_restrictLetters]
    refine h _ (by simpa using hw) fun x hx ↦ ?_
    rw [FreeMonoid.toList_map, List.mem_map] at hx
    obtain ⟨s, _, rfl⟩ := hx
    exact s.property
  · intro h w hw hS
    obtain ⟨l, hl⟩ : ∃ l : List S, l.map Subtype.val = w.toList := CanLift.prf _ hS
    have := h (FreeMonoid.ofList l) (by simpa [← hl] using hw) fun _ _ ↦ Set.mem_univ _
    rwa [coeff_restrictLetters, ← FreeMonoid.ofList_map, hl, FreeMonoid.ofList_toList] at this

end Letters

/-! ## Linear substitutions: coefficients, levels, naturality and inverses -/

section LinearSubstLevel

variable {μ : Type*} [CommRing R] (m : ι → κ → R) (hm : ∀ x, {y | m x y ≠ 0}.Finite)

/-- The coefficient of a linear substitution at a letter `x` is the sum of the `m x y` times the
coefficients at the letters `y`. -/
theorem coeff_linearSubst_of (x : ι) (f : WordSeries κ R) :
    coeff (.of x) (linearSubst m hm f) = ∑ y ∈ (hm x).toFinset, m x y * coeff (.of y) f := by
  rw [← mul_one (FreeMonoid.of x), coeff_of_mul_linearSubst m hm x (hm x).toFinset
    fun y ↦ eq_zero_of_notMem_toFinset hm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← constantCoeff_apply, constantCoeff_linearSubst, constantCoeff_apply, coeff_leftDeriv,
    mul_one]

/-- The coefficient of a linear substitution at a two-letter word `x x'` is the sum of the
`m x y * m x' y'` times the coefficients at the words `y y'`. -/
theorem coeff_linearSubst_of_mul_of (x x' : ι) (f : WordSeries κ R) :
    coeff (FreeMonoid.of x * FreeMonoid.of x') (linearSubst m hm f) =
      ∑ y ∈ (hm x).toFinset, ∑ y' ∈ (hm x').toFinset,
        m x y * m x' y' * coeff (FreeMonoid.of y * FreeMonoid.of y') f := by
  rw [coeff_of_mul_linearSubst m hm x (hm x).toFinset fun y ↦ eq_zero_of_notMem_toFinset hm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [coeff_linearSubst_of, Finset.mul_sum]
  simp only [coeff_leftDeriv, mul_assoc]

/-- A series lies in the level ideal of level `n + 1` if and only if its constant coefficient lies
in the ideal of coefficients and its left derivatives by the letters of `S` lie in the level ideal
of level `n`. -/
theorem mem_levelIdeal_succ_iff {S : Set κ} {I : Ideal R} {n : ℕ} {f : WordSeries κ R} :
    f ∈ levelIdeal S I (n + 1) ↔
      constantCoeff f ∈ I ∧ ∀ y ∈ S, leftDeriv y f ∈ levelIdeal S I n := by
  refine ⟨fun hf ↦ ⟨?_, fun y hy w hw hS ↦ ?_⟩, fun ⟨h₀, h₁⟩ w hw hS ↦ ?_⟩
  · rw [constantCoeff_apply]
    exact hf 1 (by simp) (by simp)
  · rw [coeff_leftDeriv]
    refine hf _ (by simpa using hw) fun z hz ↦ ?_
    rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append, List.mem_cons] at hz
    exact hz.elim (fun h ↦ h ▸ hy) (hS z)
  · induction w using FreeMonoid.inductionOn' with
    | one => rwa [← constantCoeff_apply]
    | of_mul y w _ =>
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
        List.length_cons, List.mem_cons, forall_eq_or_imp] at hw hS
      rw [← coeff_leftDeriv]
      exact h₁ y hS.1 w (Nat.lt_of_succ_lt_succ hw) hS.2

/-- A linear substitution sends the level ideal in the letters `T` into the level ideal in the
letters `S` when the rows of the letters of `S` are supported in `T`. -/
theorem linearSubst_mem_levelIdeal {S : Set ι} {T : Set κ} {I : Ideal R} {n : ℕ}
    (hST : ∀ x ∈ S, ∀ y, m x y ≠ 0 → y ∈ T) {f : WordSeries κ R} (hf : f ∈ levelIdeal T I n) :
    linearSubst m hm f ∈ levelIdeal S I n := by
  induction n generalizing f with
  | zero => exact fun w hw ↦ absurd hw (Nat.not_lt_zero _)
  | succ n ih =>
    rw [mem_levelIdeal_succ_iff] at hf ⊢
    refine ⟨by rw [constantCoeff_linearSubst]; exact hf.1, fun x hx ↦ ?_⟩
    rw [leftDeriv_linearSubst]
    exact sum_mem fun y hy ↦ Ideal.mul_mem_left _ _
      (ih (f := leftDeriv y f) (hf.2 y (hST x hx y ((hm x).mem_toFinset.1 hy))))

/-- A linear substitution keeps the filtration ideals. -/
theorem linearSubst_mem_filtration {f : WordSeries κ R} {n : ℕ} (hf : f ∈ filtration n) :
    linearSubst m hm f ∈ filtration n := by
  rw [← levelIdeal_univ_bot] at hf ⊢
  exact linearSubst_mem_levelIdeal m hm (fun _ _ _ _ ↦ Set.mem_univ _) hf

/-- Linear substitutions by equal matrices are equal. -/
theorem linearSubst_congr {m m' : ι → κ → R} (hm : ∀ x, {y | m x y ≠ 0}.Finite)
    (hm' : ∀ x, {y | m' x y ≠ 0}.Finite) (h : ∀ x y, m x y = m' x y) :
    linearSubst m hm = linearSubst m' hm' := by
  obtain rfl : m = m' := funext fun x ↦ funext (h x)
  rfl

/-- A coefficientwise map commutes with a linear substitution, applied to the matrix as well. -/
theorem map_linearSubst {S : Type*} [CommRing S] (φ : R →+* S) (f : WordSeries κ R) :
    map φ (linearSubst m hm f) = linearSubst (fun x y ↦ φ (m x y))
      (fun x ↦ (hm x).subset fun y hy h ↦ hy (by rw [h, map_zero])) (map φ f) :=
  eq_linearSubst _ _ (fun x ↦ (hm x).toFinset)
    (fun x y hy ↦ by rw [eq_zero_of_notMem_toFinset hm hy, map_zero])
    (fun f ↦ map φ (linearSubst m hm f)) (map φ) leftDeriv
    (fun _ _ ↦ ext fun _ ↦ by simp only [coeff_map, coeff_leftDeriv])
    (fun _ ↦ by simp only [constantCoeff_map, constantCoeff_linearSubst])
    (fun x w f ↦ by
      rw [coeff_map, coeff_of_mul_linearSubst m hm x (hm x).toFinset
        fun y ↦ eq_zero_of_notMem_toFinset hm, map_sum]
      simp only [map_mul, coeff_map]) f

/-- Renaming the letters after a linear substitution renames the rows of its matrix. -/
theorem rename_linearSubst (e : ι ≃ μ) (f : WordSeries κ R) :
    rename e (linearSubst m hm f) =
      linearSubst (fun u y ↦ m (e.symm u) y) (fun u ↦ hm (e.symm u)) f := by
  rw [rename_apply, ← RingHom.comp_apply, linearSubst_comp _ _ m hm
    (finite_setOf_finsum_mul_ne_zero _ (finite_letterMatrix e.symm) m hm)]
  refine RingHom.congr_fun (linearSubst_congr _ _ fun u y ↦ ?_) f
  rw [finsum_eq_single (fun x ↦ letterMatrix e.symm u x * m x y) (e.symm u) fun x hx ↦ by
      rw [letterMatrix_of_ne (Ne.symm hx), zero_mul],
    letterMatrix_of_eq rfl, one_mul]

/-- A linear substitution after renaming the letters along `e` is the linear substitution whose
matrix has its columns renamed along `e`. -/
theorem linearSubst_rename (e : ν ≃ κ) (f : WordSeries ν R) :
    linearSubst m hm (rename e f) =
      linearSubst (fun x z ↦ m x (e z)) (fun x ↦ (hm x).preimage e.injective.injOn) f := by
  rw [rename_apply, ← RingHom.comp_apply, linearSubst_comp m hm _ (finite_letterMatrix e.symm)
    (finite_setOf_finsum_mul_ne_zero m hm _ (finite_letterMatrix e.symm))]
  refine RingHom.congr_fun (linearSubst_congr _ _ fun x z ↦ ?_) f
  rw [finsum_eq_single (fun y ↦ m x y * letterMatrix e.symm y z) (e z) fun y hy ↦ by
      rw [letterMatrix_of_ne fun h ↦ hy (by rw [← h, e.apply_symm_apply]), mul_zero],
    letterMatrix_of_eq (e.symm_apply_apply z), mul_one]

end LinearSubstLevel

section LinearSubstEquiv

variable [CommRing R] [DecidableEq ι] [DecidableEq κ]

private theorem finite_ite_ne_zero (x : ι) :
    {y | (if x = y then 1 else 0 : R) ≠ 0}.Finite :=
  (Set.finite_singleton x).subset fun y hy ↦ by
    by_contra h
    exact hy (ite_eq_right fun h' ↦ h (Set.mem_singleton_iff.2 h'.symm))

/-- The ring isomorphism of word series given by the linear substitution by a matrix `m` with an
inverse `m'`, both with finite rows: a change of the pro-free generators
([Abrashkin 2010, §1.2][Abrashkin2010]). -/
noncomputable def linearSubstEquiv (m : ι → κ → R) (m' : κ → ι → R)
    (hm : ∀ x, {y | m x y ≠ 0}.Finite) (hm' : ∀ y, {x | m' y x ≠ 0}.Finite)
    (h₁ : ∀ x z, ∑ᶠ y, m x y * m' y z = if x = z then 1 else 0)
    (h₂ : ∀ y w, ∑ᶠ x, m' y x * m x w = if y = w then 1 else 0) :
    WordSeries κ R ≃+* WordSeries ι R :=
  .ofRingHom (linearSubst m hm) (linearSubst m' hm')
    (by rw [linearSubst_comp m hm m' hm' (finite_setOf_finsum_mul_ne_zero m hm m' hm'),
      linearSubst_congr _ finite_ite_ne_zero h₁, linearSubst_id])
    (by rw [linearSubst_comp m' hm' m hm (finite_setOf_finsum_mul_ne_zero m' hm' m hm),
      linearSubst_congr _ finite_ite_ne_zero h₂, linearSubst_id])

variable (m : ι → κ → R) (m' : κ → ι → R) (hm : ∀ x, {y | m x y ≠ 0}.Finite)
  (hm' : ∀ y, {x | m' y x ≠ 0}.Finite)
  (h₁ : ∀ x z, ∑ᶠ y, m x y * m' y z = if x = z then 1 else 0)
  (h₂ : ∀ y w, ∑ᶠ x, m' y x * m x w = if y = w then 1 else 0)

/-- `linearSubstEquiv` is the linear substitution by `m`. -/
@[simp] theorem linearSubstEquiv_apply (f : WordSeries κ R) :
    linearSubstEquiv m m' hm hm' h₁ h₂ f = linearSubst m hm f :=
  rfl

/-- The inverse of `linearSubstEquiv` is the linear substitution by `m'`. -/
@[simp] theorem linearSubstEquiv_symm_apply (g : WordSeries ι R) :
    (linearSubstEquiv m m' hm hm' h₁ h₂).symm g = linearSubst m' hm' g :=
  rfl

end LinearSubstEquiv

/-! ## Finite levels -/

section LevelQuotient

variable [CommRing R]

/-- The projection of word series onto the word series in the letters of `S`, with coefficients
modulo `I`, modulo `filtration n`. -/
noncomputable def toLevelQuotient (S : Set ι) (I : Ideal R) (n : ℕ) :
    WordSeries ι R →+* WordSeries S (R ⧸ I) ⧸ filtration (ι := S) (R := R ⧸ I) n :=
  (Ideal.Quotient.mk _).comp ((map (Ideal.Quotient.mk I)).comp (restrictLetters S))

/-- `toLevelQuotient S I n` restricts the letters to `S`, reduces the coefficients modulo `I`, and
reduces modulo `filtration n`. -/
theorem toLevelQuotient_apply (S : Set ι) (I : Ideal R) (n : ℕ) (f : WordSeries ι R) :
    toLevelQuotient S I n f =
      Ideal.Quotient.mk _ (map (Ideal.Quotient.mk I) (restrictLetters S f)) :=
  rfl

/-- The projection onto a finite level is surjective. -/
theorem toLevelQuotient_surjective (S : Set ι) (I : Ideal R) (n : ℕ) :
    Function.Surjective (toLevelQuotient S I n) :=
  Ideal.Quotient.mk_surjective.comp
    ((map_surjective _ Ideal.Quotient.mk_surjective).comp (restrictLetters_surjective S))

/-- The kernel of the projection onto a finite level is the level ideal. -/
theorem ker_toLevelQuotient (S : Set ι) (I : Ideal R) (n : ℕ) :
    RingHom.ker (toLevelQuotient S I n) = levelIdeal S I n := by
  rw [toLevelQuotient, ← RingHom.comap_ker, Ideal.mk_ker, ← Ideal.comap_comap,
    ← levelIdeal_univ_bot, comap_map_levelIdeal, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
    levelIdeal_eq_comap_restrictLetters S I n]

/-- The quotient of word series by a level ideal is the ring of word series in the letters of `S`,
with coefficients modulo `I`, modulo `filtration n`: the finite algebras of
([Abrashkin 2010, §1.2][Abrashkin2010]) when `S` is finite and `I` has finite index. -/
noncomputable def levelQuotientEquiv (S : Set ι) (I : Ideal R) (n : ℕ) :
    WordSeries ι R ⧸ levelIdeal S I n ≃+*
      WordSeries S (R ⧸ I) ⧸ filtration (ι := S) (R := R ⧸ I) n :=
  (Ideal.quotEquivOfEq (ker_toLevelQuotient S I n).symm).trans
    (RingHom.quotientKerEquivOfSurjective (toLevelQuotient_surjective S I n))

/-- `levelQuotientEquiv` sends the class of a series to its projection. -/
@[simp] theorem levelQuotientEquiv_mk (S : Set ι) (I : Ideal R) (n : ℕ) (f : WordSeries ι R) :
    levelQuotientEquiv S I n (Ideal.Quotient.mk _ f) = toLevelQuotient S I n f :=
  rfl

end LevelQuotient

section QuotCoeff

variable [Ring R]

/-- The coefficient at a word of length less than `n`, on the quotient by `filtration n`. -/
noncomputable def quotCoeff (n : ℕ) (w : FreeMonoid ι) (hw : w.toList.length < n) :
    WordSeries ι R ⧸ filtration (ι := ι) (R := R) n →+ R :=
  (Ideal.Quotient.mk _).toAddMonoidHom.liftOfSurjective Ideal.Quotient.mk_surjective
    ⟨{ toFun := coeff w, map_zero' := coeff_zero w, map_add' := coeff_add w }, fun f hf ↦
      AddMonoidHom.mem_ker.2 <| (mem_filtration f n).1
        (Ideal.Quotient.eq_zero_iff_mem.1 (AddMonoidHom.mem_ker.1 hf)) w hw⟩

/-- `quotCoeff n w hw` sends the class of a series to its coefficient at `w`. -/
@[simp] theorem quotCoeff_mk {n : ℕ} {w : FreeMonoid ι} (hw : w.toList.length < n)
    (f : WordSeries ι R) : quotCoeff n w hw (Ideal.Quotient.mk _ f) = coeff w f :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ f

/-- Two elements of the quotient by `filtration n` with the same coefficients at the words of length
less than `n` are equal. -/
theorem quot_ext {n : ℕ} {a b : WordSeries ι R ⧸ filtration (ι := ι) (R := R) n}
    (h : ∀ w hw, quotCoeff n w hw a = quotCoeff n w hw b) : a = b := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine Ideal.Quotient.eq.2 ((mem_filtration _ n).2 fun w hw ↦ ?_)
  rw [coeff_sub, sub_eq_zero]
  simpa only [quotCoeff_mk] using h w hw

end QuotCoeff

/-! ## The coefficientwise topology -/

namespace WithPiTopology

section Topology

variable [TopologicalSpace R]

/-- Each linear coefficient is continuous. -/
theorem continuous_linearCoeff (x : ι) : Continuous fun u : WordSeries ι R ↦ linearCoeff u x :=
  continuous_coeff R (FreeMonoid.of x)

/-- Coefficientwise scalar multiplication is continuous. -/
@[scoped instance]
theorem instContinuousSMul {S : Type*} [Semiring S] [TopologicalSpace S] [AddCommMonoid R]
    [Module S R] [ContinuousSMul S R] : ContinuousSMul S (WordSeries ι R) :=
  ⟨continuous_iff_continuous_coeff.2 fun w ↦ by
    simp only [coeff_smul]
    exact continuous_fst.smul ((continuous_coeff R w).comp continuous_snd)⟩

/-- Word series over a compact, totally disconnected topological ring form a compact module. -/
theorem isCompactModule [CommRing R] [IsTopologicalRing R] [CompactSpace R]
    [TotallyDisconnectedSpace R] : TauCeti.IsCompactModule R (WordSeries ι R) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Two continuous ring homomorphisms out of word series into a Hausdorff semiring that agree on the
constants and on the letters are equal: a word series is the sum of its monomials. -/
theorem ringHom_ext [Semiring R] {S : Type*} [Semiring S] [TopologicalSpace S] [T2Space S]
    {φ ψ : WordSeries ι R →+* S} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hC : ∀ r, φ (C r) = ψ (C r)) (hX : ∀ x, φ (X x) = ψ (X x)) : φ = ψ := by
  have h (w : FreeMonoid ι) (r : R) : φ (monomial w r) = ψ (monomial w r) := by
    rw [monomial_eq_C_mul_prod_X, map_mul, map_mul, map_list_prod, map_list_prod, List.map_map,
      List.map_map, hC]
    exact congrArg (ψ (C r) * ·) (congrArg List.prod (List.map_congr_left fun x _ ↦ hX x))
  refine RingHom.ext fun f ↦ ((hasSum_monomial_self f).map φ hφ).unique ?_
  simpa only [Function.comp_def, h] using (hasSum_monomial_self f).map ψ hψ

/-- Two continuous algebra homomorphisms out of word series into a Hausdorff algebra that agree on
the letters are equal. -/
theorem algHom_ext [CommSemiring R] {S : Type*} [Semiring S] [Algebra R S] [TopologicalSpace S]
    [T2Space S] {φ ψ : WordSeries ι R →ₐ[R] S} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hX : ∀ x, φ (X x) = ψ (X x)) : φ = ψ :=
  AlgHom.toRingHom_injective <| ringHom_ext hφ hψ
    (fun r ↦ by rw [← algebraMap_eq_C]; exact (φ.commutes r).trans (ψ.commutes r).symm) hX

variable [CommRing R]

/-- Renaming the letters is continuous. -/
theorem continuous_rename (e : ι ≃ κ) : Continuous (rename (R := R) e) :=
  continuous_iff_continuous_coeff.2 fun w ↦ by
    simp only [coeff_rename]
    exact continuous_coeff R _

/-- Restricting the letters is continuous. -/
theorem continuous_restrictLetters (S : Set ι) : Continuous (restrictLetters (R := R) S) :=
  continuous_iff_continuous_coeff.2 fun w ↦ by
    simp only [coeff_restrictLetters]
    exact continuous_coeff R _

/-- Including the letters is continuous. -/
theorem continuous_includeLetters [IsTopologicalRing R] (S : Set ι) :
    Continuous (includeLetters (R := R) S) :=
  continuous_linearSubst _ _

end Topology

end WithPiTopology

end TauCeti.WordSeries
