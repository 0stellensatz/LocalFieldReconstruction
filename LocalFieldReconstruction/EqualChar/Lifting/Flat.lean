module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.Lifting.Basic

/-!
# Flatness of the liftings of a field of characteristic `p`

Let `Ω` be a field of characteristic `p`, not necessarily perfect, and `t` a `p`-basis of a subfield
`L` of `Ω` (`IsPBasis p L t`). The lifting `lifting p L t M` of `L` modulo `p ^ M` is flat over the
integers modulo `p ^ M`, with reduction modulo `p` the field `L`
([Abrashkin 2010, §1.1, p.4][Abrashkin2010]). Read modulo the ideal `wittKer p Ω M`, as every
statement about Witt vectors of length `M` is here, flatness says that an element of
`lifting p L t M` lying in `wittKer p Ω j`, for `j ≤ M`, is `p ^ j * y + v` with
`y ∈ lifting p L t M` and `v ∈ wittKer p Ω M`; equivalently, for `y ∈ lifting p L t M`, the product
`p ^ (M - j) * y` lies in `wittKer p Ω M` exactly when `y` is such a sum.

The case `j = 1` carries the argument. An element `x` of `lifting p L t M` is congruent modulo
`wittKer p Ω M` to a sum `∑ i, w i * WittVector.teichmuller p t ^ (i : ℕ)` whose coefficients have
their coordinates in `powLevel p L (M - 1)`. If the zeroth coordinate of `x` vanishes, the
uniqueness of the expansions in the `p`-basis `t` makes the zeroth coordinate of every `w i` vanish,
so that `w i` is the Verschiebung of the Frobenius of a Witt vector `u i` with coordinates in
`powLevel p L (M - 2)`, that is `p * u i`. The sum `∑ i, u i * WittVector.teichmuller p t ^ (i : ℕ)`
lies in `lifting p L t (M - 1)`, which the liftings' compatibility with truncation writes as an
element of `lifting p L t M` plus an element of `wittKer p Ω (M - 1)`, and multiplying by `p` gives
the claim. Induction on `j` gives the general case, since `p ^ j * y` lies in `wittKer p Ω (j + 1)`
only when the zeroth coordinate of `y` vanishes. For `j = M - 1` this identifies the elements of
`lifting p L t M` in `wittKer p Ω (M - 1)`, modulo `wittKer p Ω M`, with the Witt vectors
`pPowTeichmuller p M u = p ^ (M - 1) * WittVector.teichmuller p u` for a unique `u ∈ L`.

The absolute lifting `absLifting p L t` is the intersection of all the liftings, a subring of the
Witt vectors over `Ω` inside the Witt vectors with coordinates in `L`. A sequence of elements of the
liftings of increasing level, each congruent to the next modulo the appropriate `wittKer`, has a
limit in it; as the liftings are compatible with truncation, every element of `lifting p L t M` is
congruent modulo `wittKer p Ω M` to an element of `absLifting p L t`, and by flatness the elements
of `absLifting p L t` in `wittKer p Ω n` are its multiples by `p ^ n`. So `absLifting p L t` is the
ring that [Abrashkin 2010, §1.1, p.4][Abrashkin2010] calls the absolute lifting of `L`, the inverse
limit of the liftings modulo `p ^ M`.

## Main definitions

* `LocalFieldReconstruction.absLifting p L t`: the absolute lifting of `L`.

## Main statements

* `LocalFieldReconstruction.exists_eq_p_mul_add_of_coeff_zero`: the elements of `lifting p L t M`
  with zeroth coordinate `0` are the sums `p * y + v`.
* `LocalFieldReconstruction.exists_eq_p_pow_mul_add_of_mem_wittKer`,
  `LocalFieldReconstruction.mem_lifting_and_mem_wittKer_iff`,
  `LocalFieldReconstruction.p_pow_sub_mul_mem_wittKer_iff`: flatness.
* `LocalFieldReconstruction.existsUnique_sub_pPowTeichmuller_mem_wittKer`: the elements of
  `lifting p L t M` in `wittKer p Ω (M - 1)` are the Witt vectors `pPowTeichmuller p M u`, `u ∈ L`,
  modulo `wittKer p Ω M`.
* `LocalFieldReconstruction.exists_sub_p_pow_mul_mem_wittKer_succ`,
  `LocalFieldReconstruction.WittVector.p_pow_mul_sub_p_pow_mul_mem_wittKer_succ_iff`: the graded
  pieces of the filtration of `lifting p L t M` by the ideals `wittKer p Ω j` are copies of `L`.
* `LocalFieldReconstruction.exists_frobenius_sub_pow_eq_p_mul_add`: the Frobenius is the `p`-th
  power modulo `p` on `lifting p L t M`.
* `LocalFieldReconstruction.exists_mem_absLifting_forall_sub_mem_wittKer`: limits of compatible
  sequences.
* `LocalFieldReconstruction.mem_lifting_iff_exists_mem_absLifting`,
  `LocalFieldReconstruction.lifting_eq_addWittKer_absLifting`: `lifting p L t M` is the sum of
  `absLifting p L t` and `wittKer p Ω M`.
* `LocalFieldReconstruction.exists_eq_p_pow_mul_of_mem_absLifting`,
  `LocalFieldReconstruction.mem_absLifting_and_mem_wittKer_iff`: the elements of `absLifting p L t`
  in `wittKer p Ω n` are its multiples by `p ^ n`.
* `LocalFieldReconstruction.absLifting_le_wittSubring`,
  `LocalFieldReconstruction.map_constantCoeff_absLifting`: the coordinates of the elements of
  `absLifting p L t` lie in `L`, and the zeroth ones fill `L`.
* `LocalFieldReconstruction.frobenius_mem_absLifting`,
  `LocalFieldReconstruction.map_mem_absLifting`,
  `LocalFieldReconstruction.map_eq_self_of_mem_absLifting`: the Frobenius and the ring endomorphisms
  of `Ω` fixing `L` pointwise preserve `absLifting p L t`, and the latter fix it.

## Notation

* `𝕎 R`: the Witt vectors `WittVector p R`, as a local notation.

## Implementation notes

* As in `LocalFieldReconstruction.EqualChar.Lifting.Basic`, the Witt vectors of length `M` are not
  used: the multiples by `p ^ j` of the paper's lifting modulo `p ^ M` are read as the sums
  `p ^ j * y + v` with `y ∈ lifting p L t M` and `v ∈ wittKer p Ω M`. These do not form a subring,
  so the flatness statements are stated elementwise, as existence statements and as equivalences.
* The hypotheses `1 ≤ M` and `j ≤ M` are left out wherever the statement holds without them: for
  `M = 0` the lifting and `wittKer p Ω 0` are the whole of the Witt vectors, and for `M < j` an
  element of `wittKer p Ω j` lies in `wittKer p Ω M`.
* `absLifting p L t` is the intersection of the liftings `lifting p L t (M + 1)`, a subring of the
  Witt vectors over `Ω`, rather than an inverse limit of rings: by
  `LocalFieldReconstruction.mem_lifting_iff_exists_mem_absLifting` and
  `LocalFieldReconstruction.exists_eq_p_pow_mul_of_mem_absLifting`, its quotient by `p ^ M` is the
  image of `lifting p L t M` in the Witt vectors of length `M`, the paper's lifting modulo `p ^ M`.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

open WittVector (teichmuller)
open LocalFieldReconstruction.WittVector

namespace LocalFieldReconstruction

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕎" => _root_.WittVector p

/-! ## Witt vectors: limits and graded pieces -/

namespace WittVector

section Ring

variable {R : Type*} [CommRing R]

/-- If `x (N + 1) - x N` lies in `wittKer p R (M + N)` for every `N`, then so does `x (N + k) - x N`
for every `k`. -/
private theorem sub_mem_wittKer_of_forall_succ {x : ℕ → 𝕎 R} {M : ℕ}
    (h : ∀ N, x (N + 1) - x N ∈ wittKer p R (M + N)) (N k : ℕ) :
    x (N + k) - x N ∈ wittKer p R (M + N) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h' := Ideal.add_mem _
      (wittKer_antitone p R (by omega : M + N ≤ M + (N + k)) (h (N + k))) ih
    rwa [sub_add_sub_cancel] at h'

/-- If `x (N + 1) - x N` lies in `wittKer p R (M + N)` for every `N`, there is a Witt vector `y`
such that `y - x N` lies in `wittKer p R (M + N)` for every `N`: its coordinate of index `i` is that
of `x (i + 1)`. -/
theorem exists_forall_sub_mem_wittKer (x : ℕ → 𝕎 R) (M : ℕ)
    (h : ∀ N, x (N + 1) - x N ∈ wittKer p R (M + N)) :
    ∃ y : 𝕎 R, ∀ N, y - x N ∈ wittKer p R (M + N) := by
  refine ⟨_root_.WittVector.mk p fun i ↦ (x (i + 1)).coeff i,
    fun N ↦ sub_mem_wittKer_iff.2 fun i hi ↦ ?_⟩
  rw [_root_.WittVector.coeff_mk]
  rcases le_or_gt (i + 1) N with hN | hN
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
    exact (sub_mem_wittKer_iff.1 (sub_mem_wittKer_of_forall_succ h (i + 1) k) i (by omega)).symm
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hN.le
    rw [hk]
    exact sub_mem_wittKer_iff.1 (sub_mem_wittKer_of_forall_succ h N k) i hi

end Ring

/-- Over a reduced ring of characteristic `p`, `p ^ j * x` and `p ^ j * y` are congruent modulo
`wittKer p R (j + 1)` if and only if `x` and `y` have the same zeroth coordinate. -/
theorem p_pow_mul_sub_p_pow_mul_mem_wittKer_succ_iff {R : Type*} [CommRing R] [CharP R p]
    [IsReduced R] {x y : 𝕎 R} {j : ℕ} :
    (p : 𝕎 R) ^ j * x - (p : 𝕎 R) ^ j * y ∈ wittKer p R (j + 1) ↔ x.coeff 0 = y.coeff 0 := by
  rw [← mul_sub, add_comm j 1, p_pow_mul_mem_wittKer_add_iff, mem_wittKer_one_iff,
    _root_.WittVector.sub_coeff_zero, sub_eq_zero]

end WittVector

variable {Ω : Type*} [Field Ω] [CharP Ω p] {L : Subfield Ω} {t : Ω} {M : ℕ}
  {x : _root_.WittVector p Ω}

/-! ## Flatness -/

/-- If `t` is a `p`-basis of `L`, an element of `lifting p L t M` whose zeroth coordinate vanishes
is `p * y + v` for some `y ∈ lifting p L t M` and `v ∈ wittKer p Ω M`
([Abrashkin 2010, §1.1, p.4][Abrashkin2010]). -/
theorem exists_eq_p_mul_add_of_coeff_zero (hL : IsPBasis p L t) (hx : x ∈ lifting p L t M)
    (h0 : x.coeff 0 = 0) : ∃ y ∈ lifting p L t M, ∃ v ∈ wittKer p Ω M, x = (p : 𝕎 Ω) * y + v := by
  rcases M with _ | _ | M
  · exact ⟨0, zero_mem _, x, by simp, by simp⟩
  · exact ⟨0, zero_mem _, x, mem_wittKer_one_iff.2 h0, by simp⟩
  -- step 1: write `x` as a sum of multiples of powers of `teichmuller p t`
  obtain ⟨w, hw, v, hv, rfl⟩ := exists_sum_teichmuller_pow hL.mem hx
  have hw' (i : Fin (p ^ (M + 1 + 1 - 1))) : w i ∈ wittSubring p (powLevel p L (M + 1)) := hw i
  -- step 2: the zeroth coordinates of the coefficients vanish
  choose a ha haw using fun i ↦ mem_powLevel_iff.1 (mem_wittSubring_iff.1 (hw i) 0)
  have hs : ∑ i, a i ^ p ^ (M + 1 + 1 - 1) * t ^ (i : ℕ) = 0 := by
    rw [← h0, ← _root_.WittVector.constantCoeff_apply (p := p)]
    simp only [haw, map_add, map_sum, map_mul, map_pow, _root_.WittVector.constantCoeff_apply,
      WittVector.teichmuller_coeff_zero, mem_wittKer_iff.1 hv 0 (by omega), add_zero]
  have hw0 (i : Fin (p ^ (M + 1 + 1 - 1))) : (w i).coeff 0 = 0 := by
    rw [← haw i, hL.eq_zero_of_sum_eq_zero ha hs i, zero_pow (pow_ne_zero _ hp.out.ne_zero)]
  -- step 3: each coefficient is `p` times a Witt vector with coordinates in `powLevel p L M`
  have key (i : Fin (p ^ (M + 1 + 1 - 1))) :
      ∃ u ∈ wittSubring p (powLevel p L M), w i = p * u := by
    obtain ⟨w', hw'', hww'⟩ :=
      exists_eq_verschiebung_of_mem_wittSubring (hw' i) (mem_wittKer_one_iff.2 (hw0 i))
    rw [powLevel_succ, wittSubring_map_frobenius] at hw''
    obtain ⟨u, hu, rfl⟩ := Subring.mem_map.1 hw''
    exact ⟨u, hu, by rw [hww', _root_.WittVector.verschiebung_frobenius, mul_comm]⟩
  choose u hu hwu using key
  -- step 4: lift `∑ i, u i * teichmuller p t ^ i` from level `M + 1` to level `M + 2`
  have hz : ∑ i, u i * teichmuller p t ^ (i : ℕ) ∈ lifting p L t (M + 1) :=
    sum_mem fun i _ ↦ mul_mem (wittSubring_le_lifting (hu i)) (pow_mem teichmuller_mem_lifting _)
  obtain ⟨y, hy, hzy⟩ := (mem_lifting_iff_exists_succ hL).1 hz
  refine ⟨y, hy, p * (∑ i, u i * teichmuller p t ^ (i : ℕ) - y) + v,
    Ideal.add_mem _ (p_mul_mem_wittKer_succ hzy) hv, ?_⟩
  have hsum : ∑ i, w i * teichmuller p t ^ (i : ℕ) =
      p * ∑ i, u i * teichmuller p t ^ (i : ℕ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hwu i, mul_assoc]
  rw [hsum]
  ring

/-- If `t` is a `p`-basis of `L`, an element of `lifting p L t M` lying in `wittKer p Ω j` is
`p ^ j * y + v` for some `y ∈ lifting p L t M` and `v ∈ wittKer p Ω M`: the lifting is flat over the
integers modulo `p ^ M` ([Abrashkin 2010, §1.1, p.4][Abrashkin2010]). -/
theorem exists_eq_p_pow_mul_add_of_mem_wittKer (hL : IsPBasis p L t) {j : ℕ}
    (hx : x ∈ lifting p L t M) (hxj : x ∈ wittKer p Ω j) :
    ∃ y ∈ lifting p L t M, ∃ v ∈ wittKer p Ω M, x = (p : 𝕎 Ω) ^ j * y + v := by
  induction j generalizing x with
  | zero => exact ⟨x, hx, 0, zero_mem _, by simp⟩
  | succ j ih =>
    rcases le_or_gt (j + 1) M with hj | hj
    swap
    · exact ⟨0, zero_mem _, x, wittKer_antitone p Ω hj.le hxj, by simp⟩
    obtain ⟨y, hy, v, hv, rfl⟩ := ih hx (wittKer_succ_le j hxj)
    have h1 : (p : 𝕎 Ω) ^ j * y ∈ wittKer p Ω (1 + j) := by
      have h := Ideal.sub_mem _ hxj (wittKer_antitone p Ω hj hv)
      rwa [add_sub_cancel_right, add_comm j 1] at h
    obtain ⟨z, hz, v', hv', rfl⟩ := exists_eq_p_mul_add_of_coeff_zero hL hy
      (mem_wittKer_one_iff.1 (p_pow_mul_mem_wittKer_add_iff.1 h1))
    exact ⟨z, hz, (p : 𝕎 Ω) ^ j * v' + v, Ideal.add_mem _ (Ideal.mul_mem_left _ _ hv') hv,
      by ring⟩

/-- If `t` is a `p`-basis of `L` and `j ≤ M`, the elements of `lifting p L t M` lying in
`wittKer p Ω j` are the sums `p ^ j * y + v` with `y ∈ lifting p L t M` and `v ∈ wittKer p Ω M`
([Abrashkin 2010, §1.1, p.4][Abrashkin2010]). -/
theorem mem_lifting_and_mem_wittKer_iff (hL : IsPBasis p L t) {j : ℕ} (hj : j ≤ M) :
    x ∈ lifting p L t M ∧ x ∈ wittKer p Ω j ↔
      ∃ y ∈ lifting p L t M, ∃ v ∈ wittKer p Ω M, x = (p : 𝕎 Ω) ^ j * y + v := by
  refine ⟨fun ⟨hx, hxj⟩ ↦ exists_eq_p_pow_mul_add_of_mem_wittKer hL hx hxj, ?_⟩
  rintro ⟨y, hy, v, hv, rfl⟩
  exact ⟨add_mem (mul_mem (pow_mem (natCast_mem _ p) j) hy) (mem_lifting_of_mem_wittKer hv),
    Ideal.add_mem _ (Ideal.mul_mem_right _ _ (p_pow_mem_wittKer j)) (wittKer_antitone p Ω hj hv)⟩

/-- If `t` is a `p`-basis of `L` and `y ∈ lifting p L t M`, then `p ^ (M - j) * y` lies in
`wittKer p Ω M` if and only if `y` is `p ^ j * z + v` for some `z ∈ lifting p L t M` and
`v ∈ wittKer p Ω M`: modulo `wittKer p Ω M`, the annihilator of `p ^ (M - j)` in the lifting is its
multiples by `p ^ j` ([Abrashkin 2010, §1.1, p.4][Abrashkin2010]). -/
theorem p_pow_sub_mul_mem_wittKer_iff (hL : IsPBasis p L t) {j : ℕ} {y : 𝕎 Ω}
    (hy : y ∈ lifting p L t M) :
    (p : 𝕎 Ω) ^ (M - j) * y ∈ wittKer p Ω M ↔
      ∃ z ∈ lifting p L t M, ∃ v ∈ wittKer p Ω M, y = (p : 𝕎 Ω) ^ j * z + v := by
  rcases le_or_gt j M with hj | hj
  · have h := p_pow_mul_mem_wittKer_add_iff (p := p) (R := Ω) (x := y) (n := j) (j := M - j)
    rw [Nat.add_sub_of_le hj] at h
    exact h.trans ⟨exists_eq_p_pow_mul_add_of_mem_wittKer hL hy,
      fun h' ↦ ((mem_lifting_and_mem_wittKer_iff hL hj).2 h').2⟩
  -- for `M < j`, both sides say that `y` lies in `wittKer p Ω M`
  rw [Nat.sub_eq_zero_of_le hj.le, pow_zero, one_mul]
  refine ⟨fun h ↦ ⟨0, zero_mem _, y, h, by simp⟩, ?_⟩
  rintro ⟨z, -, v, hv, rfl⟩
  exact Ideal.add_mem _
    (wittKer_antitone p Ω hj.le (Ideal.mul_mem_right _ _ (p_pow_mem_wittKer j))) hv

/-- If `t` is a `p`-basis of `L` and `1 ≤ M`, every element of `lifting p L t M` lying in
`wittKer p Ω (M - 1)` is congruent modulo `wittKer p Ω M` to
`pPowTeichmuller p M u = p ^ (M - 1) * teichmuller p u` for a unique `u ∈ L`
([Abrashkin 2010, §1.1, p.4][Abrashkin2010]). -/
theorem existsUnique_sub_pPowTeichmuller_mem_wittKer (hL : IsPBasis p L t) (hM : 1 ≤ M)
    (hx : x ∈ lifting p L t M) (hxM : x ∈ wittKer p Ω (M - 1)) :
    ∃! u ∈ L, x - pPowTeichmuller p M u ∈ wittKer p Ω M := by
  obtain ⟨y, hy, v, hv, rfl⟩ := exists_eq_p_pow_mul_add_of_mem_wittKer hL hx hxM
  have hex : (p : 𝕎 Ω) ^ (M - 1) * y + v - pPowTeichmuller p M (y.coeff 0) ∈ wittKer p Ω M := by
    have e : (p : 𝕎 Ω) ^ (M - 1) * y + v - pPowTeichmuller p M (y.coeff 0) =
        ((p : 𝕎 Ω) ^ (M - 1) * y - pPowTeichmuller p M (y.coeff 0)) + v := by ring
    rw [e]
    exact Ideal.add_mem _ (p_pow_mul_sub_pPowTeichmuller_mem_wittKer M y) hv
  refine ⟨y.coeff 0, ⟨coeff_mem_of_mem_lifting hL.mem hy hM, hex⟩, fun u ⟨_, hu⟩ ↦ ?_⟩
  have h := Ideal.sub_mem _ hu hex
  rw [sub_sub_sub_cancel_left, pPowTeichmuller, pPowTeichmuller, ← mul_sub,
    p_pow_mul_mem_wittKer_iff_coeff_zero hM, WittVector.sub_coeff_zero,
    WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero, sub_eq_zero] at h
  exact h.symm

/-- If `t` is a `p`-basis of `L` and `j < M`, every element of `lifting p L t M` lying in
`wittKer p Ω j` is congruent modulo `wittKer p Ω (j + 1)` to `p ^ j * y` for some
`y ∈ lifting p L t M`. With
`LocalFieldReconstruction.WittVector.p_pow_mul_sub_p_pow_mul_mem_wittKer_succ_iff` and
`LocalFieldReconstruction.exists_mem_lifting_coeff_zero_eq`, this makes `u ↦ p ^ j * y`, for
`y ∈ lifting p L t M` with zeroth coordinate `u`, an additive bijection from `L` onto the elements
of `lifting p L t M` in `wittKer p Ω j` modulo those in `wittKer p Ω (j + 1)`
([Abrashkin 2010, §1.1, p.4][Abrashkin2010]). -/
theorem exists_sub_p_pow_mul_mem_wittKer_succ (hL : IsPBasis p L t) {j : ℕ} (hj : j < M)
    (hx : x ∈ lifting p L t M) (hxj : x ∈ wittKer p Ω j) :
    ∃ y ∈ lifting p L t M, x - (p : 𝕎 Ω) ^ j * y ∈ wittKer p Ω (j + 1) := by
  obtain ⟨y, hy, v, hv, rfl⟩ := exists_eq_p_pow_mul_add_of_mem_wittKer hL hx hxj
  exact ⟨y, hy, by rw [add_sub_cancel_left]; exact wittKer_antitone p Ω hj hv⟩

/-- If `t` is a `p`-basis of `L`, the Frobenius of an element `x` of `lifting p L t M` is congruent
to `x ^ p` modulo `p`: `WittVector.frobenius x - x ^ p` is `p * y + v` for some
`y ∈ lifting p L t M` and `v ∈ wittKer p Ω M`. -/
theorem exists_frobenius_sub_pow_eq_p_mul_add (hL : IsPBasis p L t) (hx : x ∈ lifting p L t M) :
    ∃ y ∈ lifting p L t M, ∃ v ∈ wittKer p Ω M,
      WittVector.frobenius x - x ^ p = (p : 𝕎 Ω) * y + v := by
  refine exists_eq_p_mul_add_of_coeff_zero hL
    (sub_mem (frobenius_mem_lifting hx) (pow_mem hx p)) ?_
  have h : (x ^ p).coeff 0 = x.coeff 0 ^ p := map_pow _root_.WittVector.constantCoeff x p
  rw [WittVector.sub_coeff_zero, WittVector.coeff_frobenius_charP, h, sub_self]

/-! ## The absolute lifting -/

variable (p) in
/-- The absolute lifting of `L` with respect to `t`: the Witt vectors lying in the lifting
`lifting p L t (M + 1)` of `L` modulo `p ^ (M + 1)` for every `M`. When `t` is a `p`-basis of `L`,
it is the inverse limit of the liftings modulo `p ^ M`
([Abrashkin 2010, §1.1, p.4][Abrashkin2010]). -/
def absLifting (L : Subfield Ω) (t : Ω) : Subring (𝕎 Ω) :=
  ⨅ M, lifting p L t (M + 1)

/-- `x` lies in `absLifting p L t` if and only if it lies in `lifting p L t (M + 1)` for every
`M`. -/
theorem mem_absLifting_iff : x ∈ absLifting p L t ↔ ∀ M, x ∈ lifting p L t (M + 1) :=
  Subring.mem_iInf

/-- `absLifting p L t` is contained in every lifting `lifting p L t M`. -/
theorem absLifting_le_lifting (M : ℕ) : absLifting p L t ≤ lifting p L t M :=
  fun _ hx ↦ lifting_antitone L t M.le_succ (mem_absLifting_iff.1 hx M)

/-- A sequence `x` with `x N ∈ lifting p L t (N + 1)` and `x (N + 1) - x N ∈ wittKer p Ω (N + 1)`
for every `N` has a limit in `absLifting p L t`: some `y ∈ absLifting p L t` with
`y - x N ∈ wittKer p Ω (N + 1)` for every `N`. -/
theorem exists_mem_absLifting_forall_sub_mem_wittKer (x : ℕ → 𝕎 Ω)
    (hx : ∀ N, x N ∈ lifting p L t (N + 1))
    (hxx : ∀ N, x (N + 1) - x N ∈ wittKer p Ω (N + 1)) :
    ∃ y ∈ absLifting p L t, ∀ N, y - x N ∈ wittKer p Ω (N + 1) := by
  obtain ⟨y, hy⟩ := WittVector.exists_forall_sub_mem_wittKer x 1 fun N ↦ by
    rw [add_comm]
    exact hxx N
  have hy' (N : ℕ) : y - x N ∈ wittKer p Ω (N + 1) := by
    rw [add_comm]
    exact hy N
  exact ⟨y, mem_absLifting_iff.2 fun N ↦ mem_lifting_of_sub_mem (hx N) (hy' N), hy'⟩

/-- If `t` is a `p`-basis of `L`, an element lies in `lifting p L t M` if and only if it is
congruent modulo `wittKer p Ω M` to an element of `absLifting p L t`
([Abrashkin 2010, §1.1, p.4][Abrashkin2010]). -/
theorem mem_lifting_iff_exists_mem_absLifting (hL : IsPBasis p L t) :
    x ∈ lifting p L t M ↔ ∃ y ∈ absLifting p L t, x - y ∈ wittKer p Ω M := by
  refine ⟨fun hx ↦ ?_, fun ⟨y, hy, hxy⟩ ↦ mem_lifting_of_sub_mem (absLifting_le_lifting M hy) hxy⟩
  choose g hg hgx using fun (K : ℕ) (w : lifting p L t K) ↦
    (mem_lifting_iff_exists_succ hL).1 w.property
  -- lift `x` step by step to elements `F N` of `lifting p L t (M + N)`
  let F : (N : ℕ) → lifting p L t (M + N) := fun N ↦
    Nat.rec (motive := fun N ↦ lifting p L t (M + N)) ⟨x, hx⟩ (fun N w ↦ ⟨g (M + N) w, hg _ w⟩) N
  obtain ⟨y, hy⟩ := WittVector.exists_forall_sub_mem_wittKer (fun N ↦ (F N : 𝕎 Ω)) M fun N ↦ by
    rw [← neg_sub]
    exact neg_mem (hgx (M + N) (F N))
  refine ⟨y, mem_absLifting_iff.2 fun N ↦ ?_, ?_⟩
  · exact lifting_antitone L t (by omega : N + 1 ≤ M + (N + 1))
      (mem_lifting_of_sub_mem (F (N + 1)).property (hy (N + 1)))
  · rw [← neg_sub]
    exact neg_mem (hy 0)

/-- If `t` is a `p`-basis of `L`, the lifting `lifting p L t M` is the sum of `absLifting p L t` and
`wittKer p Ω M` ([Abrashkin 2010, §1.1, p.4][Abrashkin2010]). -/
theorem lifting_eq_addWittKer_absLifting (hL : IsPBasis p L t) (M : ℕ) :
    lifting p L t M = addWittKer (absLifting p L t) M := by
  ext x
  rw [mem_lifting_iff_exists_mem_absLifting hL, mem_addWittKer_iff]

/-- If `t` is a `p`-basis of `L`, an element of `absLifting p L t` lying in `wittKer p Ω n` is
`p ^ n * y` for some `y ∈ absLifting p L t` ([Abrashkin 2010, §1.1, p.4][Abrashkin2010]). -/
theorem exists_eq_p_pow_mul_of_mem_absLifting (hL : IsPBasis p L t) (hx : x ∈ absLifting p L t)
    {n : ℕ} (hxn : x ∈ wittKer p Ω n) : ∃ y ∈ absLifting p L t, x = (p : 𝕎 Ω) ^ n * y := by
  choose z hz v hv hxzv using fun N ↦ exists_eq_p_pow_mul_add_of_mem_wittKer hL
    (absLifting_le_lifting (N + n) hx) hxn
  have hxz (N : ℕ) : x - (p : 𝕎 Ω) ^ n * z N ∈ wittKer p Ω (N + n) := by
    rw [hxzv N, add_sub_cancel_left]
    exact hv N
  -- the coordinate of index `i` of `y` is that of `z (i + 1)`
  obtain ⟨y, hy⟩ : ∃ y : 𝕎 Ω, ∀ i, y.coeff i = (z (i + 1)).coeff i :=
    ⟨_root_.WittVector.mk p fun i ↦ (z (i + 1)).coeff i, fun _ ↦ rfl⟩
  have hpy : (p : 𝕎 Ω) ^ n * y = x := by
    refine WittVector.ext fun k ↦ ?_
    rcases lt_or_ge k n with hk | hk
    · rw [coeff_p_pow_mul_of_lt _ hk, mem_wittKer_iff.1 hxn k hk]
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [coeff_p_pow_mul_add, hy, ← coeff_p_pow_mul_add]
      exact (sub_mem_wittKer_iff.1 (hxz (i + 1)) (i + n) (by omega)).symm
  refine ⟨y, mem_absLifting_iff.2 fun N ↦ ?_, hpy.symm⟩
  have h : (p : 𝕎 Ω) ^ n * (y - z (N + 1)) ∈ wittKer p Ω (N + 1 + n) := by
    rw [mul_sub, hpy]
    exact hxz (N + 1)
  exact mem_lifting_of_sub_mem (lifting_antitone L t (Nat.le_add_right _ _) (hz (N + 1)))
    (p_pow_mul_mem_wittKer_add_iff.1 h)

/-- If `t` is a `p`-basis of `L`, the elements of `absLifting p L t` lying in `wittKer p Ω n` are
its multiples by `p ^ n` ([Abrashkin 2010, §1.1, p.4][Abrashkin2010]). -/
theorem mem_absLifting_and_mem_wittKer_iff (hL : IsPBasis p L t) {n : ℕ} :
    x ∈ absLifting p L t ∧ x ∈ wittKer p Ω n ↔ ∃ y ∈ absLifting p L t, x = (p : 𝕎 Ω) ^ n * y := by
  refine ⟨fun ⟨hx, hxn⟩ ↦ exists_eq_p_pow_mul_of_mem_absLifting hL hx hxn, ?_⟩
  rintro ⟨y, hy, rfl⟩
  exact ⟨mul_mem (pow_mem (natCast_mem _ p) n) hy, Ideal.mul_mem_right _ _ (p_pow_mem_wittKer n)⟩

/-- For `t ∈ L`, every coordinate of an element of `absLifting p L t` lies in `L`. -/
theorem coeff_mem_of_mem_absLifting (ht : t ∈ L) (hx : x ∈ absLifting p L t) (i : ℕ) :
    x.coeff i ∈ L :=
  coeff_mem_of_mem_lifting ht (mem_absLifting_iff.1 hx i) i.lt_succ_self

/-- For `t ∈ L`, `absLifting p L t` is contained in the Witt vectors with coordinates in `L`. -/
theorem absLifting_le_wittSubring (ht : t ∈ L) : absLifting p L t ≤ wittSubring p L :=
  fun _ hx ↦ mem_wittSubring_iff.2 (coeff_mem_of_mem_absLifting ht hx)

/-- If `t` is a `p`-basis of `L`, the zeroth coordinates of the elements of `absLifting p L t` are
the elements of `L` ([Abrashkin 2010, §1.1, p.4][Abrashkin2010]). -/
theorem map_constantCoeff_absLifting (hL : IsPBasis p L t) :
    (absLifting p L t).map _root_.WittVector.constantCoeff = L.toSubring := by
  ext u
  rw [Subring.mem_map, Subfield.mem_toSubring]
  refine ⟨fun ⟨x, hx, hxu⟩ ↦ hxu ▸ coeff_mem_of_mem_absLifting hL.mem hx 0, fun hu ↦ ?_⟩
  obtain ⟨Y, hY, hYu⟩ := exists_mem_lifting_coeff_zero_eq (M := 1) hL hu
  obtain ⟨y, hy, hYy⟩ := (mem_lifting_iff_exists_mem_absLifting hL).1 hY
  refine ⟨y, hy, ?_⟩
  rw [_root_.WittVector.constantCoeff_apply, ← hYu]
  exact (sub_mem_wittKer_iff.1 hYy 0 Nat.one_pos).symm

/-- The Frobenius preserves `absLifting p L t` ([Abrashkin 2010, §1.1, p.4][Abrashkin2010]). -/
theorem frobenius_mem_absLifting (hx : x ∈ absLifting p L t) :
    WittVector.frobenius x ∈ absLifting p L t :=
  mem_absLifting_iff.2 fun M ↦ frobenius_mem_lifting (mem_absLifting_iff.1 hx M)

/-- A ring endomorphism `τ` of `Ω` fixing `L` pointwise and fixing `t` preserves `absLifting p L t`
([Abrashkin 2010, §1.1, p.4][Abrashkin2010]). -/
theorem map_mem_absLifting {τ : Ω →+* Ω} (hτL : ∀ y ∈ L, τ y = y) (hτt : τ t = t)
    (hx : x ∈ absLifting p L t) : WittVector.map τ x ∈ absLifting p L t :=
  mem_absLifting_iff.2 fun M ↦ map_mem_lifting hτL hτt (mem_absLifting_iff.1 hx M)

/-- For `t ∈ L`, a ring endomorphism `τ` of `Ω` fixing `L` pointwise fixes every element of
`absLifting p L t` ([Abrashkin 2010, §1.1, p.4][Abrashkin2010]). -/
theorem map_eq_self_of_mem_absLifting (ht : t ∈ L) {τ : Ω →+* Ω} (hτL : ∀ y ∈ L, τ y = y)
    (hx : x ∈ absLifting p L t) : WittVector.map τ x = x :=
  WittVector.ext fun i ↦ by
    rw [WittVector.map_coeff]
    exact hτL _ (coeff_mem_of_mem_absLifting ht hx i)

end LocalFieldReconstruction
