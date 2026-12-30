module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.Magnus.Continuity
public import LocalFieldReconstruction.EqualChar.Lifting.Flat
public import LocalFieldReconstruction.EqualChar.Lifting.WittArtinSchreier

/-!
# Solutions of the Frobenius equation in the absolute lifting

Let `p` be a prime, `Ω` a field of characteristic `p`, and `t` a `p`-basis of a subfield `L` of `Ω`
(`IsPBasis p L t`) such that every element of `L` is `z ^ p - z` for some `z ∈ L`, as for the
maximal `p`-extension of a local field of characteristic `p`. For a family `e : ι → 𝕎 Ω` of elements
of the absolute lifting `absLifting p L t`, this file constructs a solution
`magnusSolution hPB hAS he` of the Frobenius equation `coeffFrobenius ι Ω f = f * magnusElement e`
(`LocalFieldReconstruction.IsMagnusSolution`) with coefficients in `absLifting p L t`
([Abrashkin 2010, Prop. 1.1][Abrashkin2010]).

By `LocalFieldReconstruction.isMagnusSolution_iff`, a solution is a word series with constant
coefficient `1` such that, for every word `w` and letter `x`, the Frobenius moves its coefficient at
`w * FreeMonoid.of x` by its coefficient at `w` times `e x`. The coefficient at a nonempty word is
therefore determined, up to an element fixed by the Frobenius, by the coefficient at the word with
its last letter removed, and the map `fun i : 𝕎 Ω ↦ WittVector.frobenius i - i` sends
`absLifting p L t` onto itself (`LocalFieldReconstruction.exists_frobenius_sub_self_eq`). So the
coefficients can be chosen one word at a time, by recursion on the length of the words. This
recursion replaces the proof of [Abrashkin 2010, Prop. 1.1][Abrashkin2010], which solves the
equation modulo the powers of the augmentation ideal and passes to the limit by compactness, using
the finiteness of the sets of solutions at each step; neither is needed here.

When `t ∈ L`, the coordinates of the coefficients of a word series with coefficients in
`absLifting p L t` lie in `L` (`coeff_coeff_mem`), and for a solution `f`, so do the roots
`hf.root x` of the Artin–Schreier equations at the letters (`IsMagnusSolution.root_mem`). This gives
the hypotheses under which `LocalFieldReconstruction.EqualChar.Magnus.Embedding` and
`LocalFieldReconstruction.EqualChar.Magnus.Continuity` attach to `f` an embedding of a group `G`
acting on `Ω` and prove it continuous. The group `G` fixes `e` when it fixes pointwise a subfield
containing the coordinates of the `e x` (`he_of_mem_wittSubring`). An element of `G` fixing `L`
pointwise fixes the coordinates of the coefficients of `f` (`smul_coeff_coeff_eq_of_forall`), so
that the embedding descends to the quotient of `G` by a normal subgroup fixing `L`. The stabilizers
of these coordinates are open when those of the elements of `L` are
(`isOpen_stabilizer_coeff_coeff`).

## Main definitions

* `LocalFieldReconstruction.magnusSolution hPB hAS he`: a solution of the Frobenius equation with
  coefficients in `absLifting p L t`.

## Main statements

* `LocalFieldReconstruction.exists_isMagnusSolution`,
  `LocalFieldReconstruction.isMagnusSolution_magnusSolution`,
  `LocalFieldReconstruction.coeff_magnusSolution_mem`: the Frobenius equation has a solution with
  coefficients in `absLifting p L t` ([Abrashkin 2010, Prop. 1.1][Abrashkin2010]).
* `LocalFieldReconstruction.coeff_coeff_mem`, `LocalFieldReconstruction.IsMagnusSolution.root_mem`:
  the coordinates of its coefficients, and the roots `hf.root x`, lie in `L`.
* `LocalFieldReconstruction.he_of_mem_wittSubring`,
  `LocalFieldReconstruction.smul_coeff_coeff_eq_of_forall`,
  `LocalFieldReconstruction.isOpen_stabilizer_coeff_coeff`: the invariance of `e`, the descent
  hypothesis of `LocalFieldReconstruction.magnusEmbeddingQuot` and the open stabilizers of
  `LocalFieldReconstruction.continuous_magnusEmbedding`.

## Notation

* `𝕎 R`: the Witt vectors `WittVector p R`, as a local notation.

## Implementation notes

* The coefficients are indexed, during the recursion, by the list of letters of a word read from
  right to left, so that appending a letter on the right of a word puts it at the head of the list
  and the recursion is structural on lists.
* The solutions of the Witt–Artin–Schreier equation are chosen with `Classical.choose`, so that
  `magnusSolution hPB hAS he` is one fixed solution, as the users of this file need. Any other
  solution differs from it on the left by a series over `ℤ_[p]`
  (`LocalFieldReconstruction.IsMagnusSolution.exists_eq_extendCoeff_mul`).
* The hypotheses bear on `L`, `t` and `e` only, so that the construction applies to every field with
  such a `p`-basis: to the maximal `p`-extension of a local field, of which
  `LocalFieldReconstruction.IsPBasis.of_isSeparable` gives a `p`-basis, and to its images under
  field isomorphisms.
* No topology on `Ω` is used: the open stabilizers are a hypothesis on the elements of `L`.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

namespace LocalFieldReconstruction

open TauCeti (WordSeries)
open LocalFieldReconstruction.WittVector (wittSubring mem_wittSubring_iff)

variable {p : ℕ} [Fact p.Prime]

local notation "𝕎" => _root_.WittVector p

/-! ## Existence of a solution -/

section Existence

variable {ι Ω : Type*} [Field Ω] [CharP Ω p] {L : Subfield Ω} {t : Ω} {e : ι → WittVector p Ω}

/-- A chosen element of `absLifting p L t` sent to `j` by
`fun i : 𝕎 Ω ↦ WittVector.frobenius i - i`. -/
def frobeniusSubSelfSolution (hPB : IsPBasis p L t)
    (hAS : ∀ y ∈ L, ∃ z ∈ L, z ^ p - z = y) {j : 𝕎 Ω} (hj : j ∈ absLifting p L t) :
    absLifting p L t :=
  ⟨(exists_frobenius_sub_self_eq hPB hAS hj).choose,
    (exists_frobenius_sub_self_eq hPB hAS hj).choose_spec.1⟩

/-- The chosen element is sent to `j` by `fun i : 𝕎 Ω ↦ WittVector.frobenius i - i`. -/
private theorem frobenius_frobeniusSubSelfSolution_sub (hPB : IsPBasis p L t)
    (hAS : ∀ y ∈ L, ∃ z ∈ L, z ^ p - z = y) {j : 𝕎 Ω} (hj : j ∈ absLifting p L t) :
    WittVector.frobenius (frobeniusSubSelfSolution hPB hAS hj : 𝕎 Ω) -
      (frobeniusSubSelfSolution hPB hAS hj : 𝕎 Ω) = j :=
  (exists_frobenius_sub_self_eq hPB hAS hj).choose_spec.2

/-- The coefficients of `magnusSolution hPB hAS he`, indexed by the lists of letters of the words
read from right to left: `1` at the empty list, and at a nonempty list the chosen preimage under
`fun i : 𝕎 Ω ↦ WittVector.frobenius i - i` of the coefficient at its tail times `e` at its head. -/
def magnusSolutionCoeff (hPB : IsPBasis p L t) (hAS : ∀ y ∈ L, ∃ z ∈ L, z ^ p - z = y)
    (he : ∀ x, e x ∈ absLifting p L t) : List ι → absLifting p L t
  | [] => 1
  | x :: l =>
    frobeniusSubSelfSolution hPB hAS (mul_mem (magnusSolutionCoeff hPB hAS he l).property (he x))

/-- A solution `f` of the Frobenius equation `coeffFrobenius ι Ω f = f * magnusElement e` with
coefficients in the absolute lifting `absLifting p L t`, for a family `e` in `absLifting p L t`,
when `t` is a `p`-basis of `L` and every element of `L` is `z ^ p - z` for some `z ∈ L`. Its
coefficients are chosen by recursion on the length of the words, each as a preimage under
`fun i : 𝕎 Ω ↦ WittVector.frobenius i - i` in `absLifting p L t`
([Abrashkin 2010, Prop. 1.1][Abrashkin2010]). -/
def magnusSolution (hPB : IsPBasis p L t) (hAS : ∀ y ∈ L, ∃ z ∈ L, z ^ p - z = y)
    (he : ∀ x, e x ∈ absLifting p L t) : WordSeries ι (𝕎 Ω) :=
  WordSeries.mk fun w ↦ (magnusSolutionCoeff hPB hAS he w.toList.reverse : 𝕎 Ω)

variable (hPB : IsPBasis p L t) (hAS : ∀ y ∈ L, ∃ z ∈ L, z ^ p - z = y)
  (he : ∀ x, e x ∈ absLifting p L t)

/-- The coefficient of `magnusSolution hPB hAS he` at `w` is the chosen coefficient at the list of
letters of `w` read from right to left. -/
private theorem coeff_magnusSolution (w : FreeMonoid ι) :
    WordSeries.coeff w (magnusSolution hPB hAS he) =
      (magnusSolutionCoeff hPB hAS he w.toList.reverse : 𝕎 Ω) := by
  rw [magnusSolution, WordSeries.coeff_mk]

/-- The coefficients of `magnusSolution hPB hAS he` lie in `absLifting p L t`. -/
theorem coeff_magnusSolution_mem (w : FreeMonoid ι) :
    WordSeries.coeff w (magnusSolution hPB hAS he) ∈ absLifting p L t := by
  rw [coeff_magnusSolution]
  exact (magnusSolutionCoeff hPB hAS he _).property

/-- `magnusSolution hPB hAS he` is a solution `f` of the Frobenius equation
`coeffFrobenius ι Ω f = f * magnusElement e` ([Abrashkin 2010, Prop. 1.1][Abrashkin2010]). -/
theorem isMagnusSolution_magnusSolution : IsMagnusSolution e (magnusSolution hPB hAS he) := by
  refine isMagnusSolution_iff.2 ⟨?_, fun w x ↦ ?_⟩
  · rw [WordSeries.constantCoeff_apply, coeff_magnusSolution, FreeMonoid.toList_one,
      List.reverse_nil, magnusSolutionCoeff, OneMemClass.coe_one]
  · rw [coeff_magnusSolution, coeff_magnusSolution, FreeMonoid.toList_mul, FreeMonoid.toList_of,
      List.reverse_append, List.reverse_singleton, List.singleton_append, magnusSolutionCoeff]
    exact frobenius_frobeniusSubSelfSolution_sub hPB hAS _

include hPB hAS he in
/-- If `t` is a `p`-basis of `L`, every element of `L` is `z ^ p - z` for some `z ∈ L`, and the
family `e` lies in `absLifting p L t`, then the Frobenius equation
`coeffFrobenius ι Ω f = f * magnusElement e` has a solution `f` with coefficients in
`absLifting p L t` ([Abrashkin 2010, Prop. 1.1][Abrashkin2010]). -/
theorem exists_isMagnusSolution :
    ∃ f : WordSeries ι (𝕎 Ω), IsMagnusSolution e f ∧
      ∀ w, WordSeries.coeff w f ∈ absLifting p L t :=
  ⟨magnusSolution hPB hAS he, isMagnusSolution_magnusSolution hPB hAS he,
    coeff_magnusSolution_mem hPB hAS he⟩

end Existence

/-! ## The coordinates of the coefficients -/

section Coordinates

variable {ι Ω : Type*} [Field Ω] [CharP Ω p] {L : Subfield Ω} {t : Ω} {e : ι → WittVector p Ω}
  {f : WordSeries ι (WittVector p Ω)}

/-- For `t ∈ L`, the coordinates of the coefficients of a word series with coefficients in
`absLifting p L t` lie in `L` ([Abrashkin 2010, §1.1][Abrashkin2010]). -/
theorem coeff_coeff_mem (ht : t ∈ L) (hfL : ∀ w, WordSeries.coeff w f ∈ absLifting p L t)
    (w : FreeMonoid ι) (n : ℕ) : (WordSeries.coeff w f).coeff n ∈ L :=
  coeff_mem_of_mem_absLifting ht (hfL w) n

/-- For `t ∈ L` and a solution `f` with coefficients in `absLifting p L t`, the root `hf.root x` of
the Artin–Schreier equation at the letter `x` lies in `L`. -/
theorem IsMagnusSolution.root_mem (hf : IsMagnusSolution e f) (ht : t ∈ L)
    (hfL : ∀ w, WordSeries.coeff w f ∈ absLifting p L t) (x : ι) : hf.root x ∈ L :=
  coeff_coeff_mem ht hfL (FreeMonoid.of x) 0

end Coordinates

/-! ## The group action -/

section Action

variable {Ω : Type*} [Field Ω]

/-- A ring endomorphism of `Ω` fixing a subfield `E` pointwise fixes the Witt vectors with
coordinates in `E`. -/
theorem map_eq_self_of_mem_wittSubring {E : Subfield Ω} {φ : Ω →+* Ω} (hφ : ∀ y ∈ E, φ y = y)
    {x : 𝕎 Ω} (hx : x ∈ wittSubring p E) : WittVector.map φ x = x :=
  WittVector.ext fun n ↦ by
    rw [WittVector.map_coeff]
    exact hφ _ (mem_wittSubring_iff.1 hx n)

variable {G ι : Type*} [Group G] [MulSemiringAction G Ω]

/-- If `G` fixes a subfield `E` pointwise and the coordinates of the Witt vectors `e x` lie in `E`,
then `G` fixes every `e x`: the invariance of `e` under which
`LocalFieldReconstruction.magnusEmbedding` is defined. -/
theorem he_of_mem_wittSubring {e : ι → 𝕎 Ω} {E : Subfield Ω} (hE : ∀ (τ : G), ∀ y ∈ E, τ • y = y)
    (hmem : ∀ x, e x ∈ wittSubring p E) :
    ∀ (τ : G) (x : ι), WittVector.map (MulSemiringAction.toRingHom G Ω τ) (e x) = e x :=
  fun τ x ↦ map_eq_self_of_mem_wittSubring (fun y hy ↦ hE τ y hy) (hmem x)

variable [CharP Ω p] {L : Subfield Ω} {t : Ω} {f : WordSeries ι (WittVector p Ω)}

/-- For `t ∈ L`, an element of `G` fixing `L` pointwise fixes the coordinates of the coefficients of
a word series with coefficients in `absLifting p L t`: for a solution `f`, the hypothesis under
which `LocalFieldReconstruction.magnusEmbeddingQuot` descends the embedding to the quotient by a
normal subgroup fixing `L`. -/
theorem smul_coeff_coeff_eq_of_forall (ht : t ∈ L)
    (hfL : ∀ w, WordSeries.coeff w f ∈ absLifting p L t) {τ : G} (hτ : ∀ y ∈ L, τ • y = y)
    (w : FreeMonoid ι) (n : ℕ) :
    τ • (WordSeries.coeff w f).coeff n = (WordSeries.coeff w f).coeff n :=
  hτ _ (coeff_coeff_mem ht hfL w n)

/-- For `t ∈ L`, if the stabilizers in `G` of the elements of `L` are open, then so are those of the
coordinates of the coefficients of a word series with coefficients in `absLifting p L t`: for a
solution `f`, the hypothesis under which `LocalFieldReconstruction.continuous_magnusEmbedding`
proves the embedding continuous. -/
theorem isOpen_stabilizer_coeff_coeff [TopologicalSpace G] (ht : t ∈ L)
    (hfL : ∀ w, WordSeries.coeff w f ∈ absLifting p L t)
    (hL : ∀ y ∈ L, IsOpen (MulAction.stabilizer G y : Set G)) (w : FreeMonoid ι) (n : ℕ) :
    IsOpen (MulAction.stabilizer G ((WordSeries.coeff w f).coeff n) : Set G) :=
  hL _ (coeff_coeff_mem ht hfL w n)

end Action

end LocalFieldReconstruction
