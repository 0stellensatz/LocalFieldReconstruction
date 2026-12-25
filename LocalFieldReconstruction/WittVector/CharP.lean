module

public import Mathlib
public import TauCeti.RingTheory.WittVector.Frobenius.Basic
public import TauCeti.RingTheory.WittVector.Units

/-!
# Witt vectors over a ring of characteristic `p`

Let `p` be a prime and `R` a commutative ring of characteristic `p`, typically a field `Ω` of
characteristic `p` that need not be perfect. This file collects the elementary arithmetic of the
Witt vectors `𝕎 R` on which the liftings of a field of characteristic `p` modulo `p ^ M` are built
([Abrashkin 2010, §1.1][Abrashkin2010]). A statement about Witt vectors of length `M` is read here
as a statement about `𝕎 R` modulo the ideal `wittKer p R M` of Witt vectors whose first `M`
coordinates vanish, the kernel of the truncation `WittVector.truncate M`.

Everything rests on the identities satisfied by the Frobenius `WittVector.frobenius` and the
Verschiebung `WittVector.verschiebung` over a ring of characteristic `p`, perfect or not: the
Frobenius raises every coordinate to the `p`-th power, the Verschiebung shifts the coordinates by
one, and their composite in either order is multiplication by `p`
([Serre 1979, Chap. II, §6, pp.42–44][Serre1979]). Hence the ideals `wittKer p R n` decrease with
`n` and multiply as `wittKer p R m * wittKer p R n ≤ wittKer p R (m + n)`, multiplication by `p ^ j`
shifts the coordinates by `j` and raises them to the `p ^ j`-th power, so that over a reduced ring
`p ^ j * x` lies in `wittKer p R (n + j)` exactly when `x` lies in `wittKer p R n`, and raising to
the `p`-th power improves a congruence modulo `wittKer p R n` by one step. The Teichmüller
representatives are additive modulo `wittKer p R 1`, so that
`pPowTeichmuller p M u = p ^ (M - 1) * teichmuller p u` is additive modulo `wittKer p R M` and
computes `p ^ (M - 1) * x` modulo `wittKer p R M` from the zeroth coordinate of `x`.

For a subring `E` of `R`, the Witt vectors with all coordinates in `E` form a subring
`wittSubring p E`, the image of `𝕎 E`; it is stable under the Frobenius and the Verschiebung, and
its elements in `wittKer p R n` are the `n`-fold Verschiebungs of its elements.

Over a field `Ω` of characteristic `p`, the Frobenius fixes exactly the Witt vectors with
coordinates in the prime field, the image of `𝕎 (ZMod p)`, and it fixes an element modulo
`wittKer p Ω M` exactly when that element is an integer modulo `wittKer p Ω M`; an integer lies in
`wittKer p Ω M` exactly when `p ^ M` divides it. This is the remark that the elements of the
liftings fixed by the Frobenius are the Witt vectors over the prime field
([Abrashkin 2010, §1.1][Abrashkin2010]).

## Main definitions

* `LocalFieldReconstruction.WittVector.wittKer p R n`: the ideal of Witt vectors whose first `n`
  coordinates vanish.
* `LocalFieldReconstruction.WittVector.pPowTeichmuller p M u`: the Witt vector
  `p ^ (M - 1) * teichmuller p u`.
* `LocalFieldReconstruction.WittVector.wittSubring p E`: the Witt vectors with coordinates in `E`.
* `LocalFieldReconstruction.WittVector.mapEquiv`, `LocalFieldReconstruction.WittVector.mapRingAut`:
  the isomorphisms of Witt vectors induced by ring isomorphisms, and the resulting action of the
  ring automorphisms of `R` on `𝕎 R`.

## Main statements

* `LocalFieldReconstruction.WittVector.mul_wittKer_le`,
  `LocalFieldReconstruction.WittVector.mul_mem_wittKer_add`,
  `LocalFieldReconstruction.WittVector.p_mul_mem_wittKer_succ`,
  `LocalFieldReconstruction.WittVector.p_pow_mem_wittKer`: the ideal calculus.
* `LocalFieldReconstruction.WittVector.coeff_p_pow_mul_of_lt`,
  `LocalFieldReconstruction.WittVector.coeff_p_pow_mul_add`,
  `LocalFieldReconstruction.WittVector.p_pow_mul_mem_wittKer_add_iff`,
  `LocalFieldReconstruction.WittVector.isRegular_p`: multiplication by a power of `p`.
* `LocalFieldReconstruction.WittVector.pow_p_sub_pow_p_mem_wittKer`,
  `LocalFieldReconstruction.WittVector.pow_p_pow_sub_pow_p_pow_mem_wittKer`: `p`-th powers improve
  congruences.
* `LocalFieldReconstruction.WittVector.pPowTeichmuller_eq_iterate_verschiebung`,
  `LocalFieldReconstruction.WittVector.pPowTeichmuller_add_sub_mem_wittKer`,
  `LocalFieldReconstruction.WittVector.pPowTeichmuller_mem_wittKer_iff`,
  `LocalFieldReconstruction.WittVector.p_pow_mul_sub_pPowTeichmuller_mem_wittKer`: the properties of
  `pPowTeichmuller`.
* `LocalFieldReconstruction.WittVector.mem_wittSubring_iff`,
  `LocalFieldReconstruction.WittVector.exists_eq_iterate_verschiebung_of_mem_wittSubring`,
  `LocalFieldReconstruction.WittVector.wittSubring_inter_wittKer_one`,
  `LocalFieldReconstruction.WittVector.wittSubring_map_frobenius`: Witt vectors of a subring.
* `LocalFieldReconstruction.WittVector.map_frobenius_comm`,
  `LocalFieldReconstruction.WittVector.map_mem_wittKer_iff`: functoriality.
* `LocalFieldReconstruction.WittVector.frobenius_eq_self_iff_mem_range_map`,
  `LocalFieldReconstruction.WittVector.intCast_mem_wittKer_iff`,
  `LocalFieldReconstruction.WittVector.frobenius_sub_self_mem_wittKer_iff`: the fixed points of the
  Frobenius, exactly and modulo `wittKer p Ω M`.

## Notation

* `𝕎 R`: the Witt vectors `WittVector p R`, as a local notation.

## Implementation notes

* Witt vectors of length `M` are not used: Mathlib has no Frobenius, Verschiebung, Teichmüller
  representatives or functoriality for `TruncatedWittVector`, so every statement is made in `𝕎 R`
  modulo `wittKer p R M`.
* Nothing here assumes `R` perfect, and the API of `WittVector.frobeniusEquiv`, which does, is not
  used.
* The results live in the namespace `LocalFieldReconstruction.WittVector`, where the namespace
  `WittVector` of Mathlib is opened; they are not reachable by dot notation on `𝕎 R`.
* `wittSubring p E` is defined for any `E` in a `SubringClass`, subrings and subfields alike, as the
  range of `WittVector.map (SubringClass.subtype E)`.
* The prime field of `Ω` is the image of `ZMod.castHom (dvd_refl p) Ω`: Mathlib has no global
  instance `Algebra (ZMod p) Ω`.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
* [Serre1979] J.-P. Serre, *Local Fields*, translated by M. J. Greenberg, Graduate Texts in
  Mathematics **67**, Springer, New York (1979).
-/

@[expose] public section

noncomputable section

open Function

namespace LocalFieldReconstruction.WittVector

open _root_.WittVector

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕎" => WittVector p

/-! ## The ideals `wittKer p R n` -/

section Ring

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

variable (p R) in
/-- The ideal of Witt vectors whose first `n` coordinates vanish: the kernel of the truncation
`WittVector.truncate n` to Witt vectors of length `n`. -/
def wittKer (n : ℕ) : Ideal (𝕎 R) :=
  RingHom.ker (truncate (p := p) (R := R) n)

/-- A Witt vector lies in `wittKer p R n` if and only if its first `n` coordinates vanish. -/
theorem mem_wittKer_iff {x : 𝕎 R} {n : ℕ} : x ∈ wittKer p R n ↔ ∀ i < n, x.coeff i = 0 :=
  mem_ker_truncate n x

/-- A Witt vector lies in `wittKer p R 1` if and only if its zeroth coordinate vanishes. -/
theorem mem_wittKer_one_iff {x : 𝕎 R} : x ∈ wittKer p R 1 ↔ x.coeff 0 = 0 := by
  rw [mem_wittKer_iff]
  exact ⟨fun h ↦ h 0 Nat.one_pos, fun h i hi ↦ (Nat.lt_one_iff.1 hi) ▸ h⟩

/-- Two Witt vectors are congruent modulo `wittKer p R n` if and only if their first `n` coordinates
agree. -/
theorem sub_mem_wittKer_iff {x y : 𝕎 R} {n : ℕ} :
    x - y ∈ wittKer p R n ↔ ∀ i < n, x.coeff i = y.coeff i := by
  rw [wittKer, RingHom.sub_mem_ker_iff, TruncatedWittVector.ext_iff]
  simp only [coeff_truncate]
  exact Fin.forall_iff

/-- Every Witt vector lies in `wittKer p R 0`. -/
@[simp]
theorem wittKer_zero : wittKer p R 0 = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ mem_wittKer_iff.2 fun i hi ↦ absurd hi (Nat.not_lt_zero i)

variable (p R) in
/-- The ideals `wittKer p R n` decrease with `n`. -/
theorem wittKer_antitone : Antitone (wittKer p R) := fun _ _ h _ hx ↦
  mem_wittKer_iff.2 fun i hi ↦ mem_wittKer_iff.1 hx i (lt_of_lt_of_le hi h)

/-- `wittKer p R (n + 1)` is contained in `wittKer p R n`. -/
theorem wittKer_succ_le (n : ℕ) : wittKer p R (n + 1) ≤ wittKer p R n :=
  wittKer_antitone p R (Nat.le_succ n)

/-- The ideals `wittKer p R n` meet in `0`. -/
theorem iInf_wittKer : ⨅ n, wittKer p R n = ⊥ :=
  TruncatedWittVector.iInf_ker_truncate

/-- The Verschiebung sends `wittKer p R n` into `wittKer p R (n + 1)`. -/
theorem verschiebung_mem_wittKer_succ {x : 𝕎 R} {n : ℕ} (hx : x ∈ wittKer p R n) :
    verschiebung x ∈ wittKer p R (n + 1) := by
  rw [mem_wittKer_iff] at hx ⊢
  rintro (_ | i) hi
  · exact verschiebung_coeff_zero x
  · rw [verschiebung_coeff_add_one]
    exact hx i (by omega)

/-- A Witt vector is congruent modulo `wittKer p R 1` to the Teichmüller representative of its
zeroth coordinate. -/
theorem sub_teichmuller_coeff_zero_mem_wittKer_one (x : 𝕎 R) :
    x - teichmuller p (x.coeff 0) ∈ wittKer p R 1 := by
  rw [mem_wittKer_one_iff, sub_coeff_zero]
  simp

/-- The Teichmüller representatives are additive modulo `wittKer p R 1`. -/
theorem teichmuller_add_sub_mem_wittKer_one (a b : R) :
    teichmuller p (a + b) - (teichmuller p a + teichmuller p b) ∈ wittKer p R 1 := by
  rw [mem_wittKer_one_iff, sub_coeff_zero, add_coeff_zero]
  simp

/-- The Teichmüller representative of `-a` is congruent to minus that of `a` modulo
`wittKer p R 1`. -/
theorem teichmuller_neg_add_mem_wittKer_one (a : R) :
    teichmuller p (-a) + teichmuller p a ∈ wittKer p R 1 := by
  rw [mem_wittKer_one_iff, add_coeff_zero]
  simp

/-! ## Functoriality -/

/-- `WittVector.map` is compatible with composition, pointwise. -/
@[simp]
theorem map_map (g : S →+* T) (f : R →+* S) (x : 𝕎 R) : map g (map f x) = map (g.comp f) x :=
  rfl

/-- `WittVector.map` is compatible with composition. -/
theorem map_comp (g : S →+* T) (f : R →+* S) :
    (map (g.comp f) : 𝕎 R →+* 𝕎 T) = (map g).comp (map f) :=
  rfl

/-- `WittVector.map` commutes with the Frobenius. -/
theorem map_frobenius_comm (f : R →+* S) (x : 𝕎 R) :
    map f (frobenius x) = frobenius (map f x) := by
  ext n
  rw [map_coeff, coeff_frobenius, coeff_frobenius]
  exact MvPolynomial.comp_aeval_apply (f := x.coeff) f.toIntAlgHom (frobeniusPoly p n)

/-- `WittVector.map f` sends `wittKer p R n` into `wittKer p S n`. -/
theorem map_mem_wittKer (f : R →+* S) {x : 𝕎 R} {n : ℕ} (hx : x ∈ wittKer p R n) :
    map f x ∈ wittKer p S n := by
  rw [mem_wittKer_iff] at hx ⊢
  intro i hi
  rw [map_coeff, hx i hi, _root_.map_zero]

/-- For an injective `f`, `WittVector.map f x` lies in `wittKer p S n` if and only if `x` lies in
`wittKer p R n`. -/
theorem map_mem_wittKer_iff {f : R →+* S} (hf : Injective f) {x : 𝕎 R} {n : ℕ} :
    map f x ∈ wittKer p S n ↔ x ∈ wittKer p R n := by
  simp only [mem_wittKer_iff, map_coeff, _root_.map_eq_zero_iff f hf]

/-- The isomorphism `𝕎 R ≃+* 𝕎 S` induced coefficientwise by a ring isomorphism `R ≃+* S`. -/
def mapEquiv (e : R ≃+* S) : 𝕎 R ≃+* 𝕎 S :=
  RingEquiv.ofRingHom (map (e : R →+* S)) (map (e.symm : S →+* R))
    (by rw [← map_comp, RingEquiv.comp_symm, WittVector.map_id])
    (by rw [← map_comp, RingEquiv.symm_comp, WittVector.map_id])

/-- `mapEquiv e` acts as `WittVector.map e`. -/
@[simp]
theorem mapEquiv_apply (e : R ≃+* S) (x : 𝕎 R) : mapEquiv e x = map (e : R →+* S) x :=
  rfl

/-- `mapEquiv e` applies `e` to every coordinate. -/
@[simp]
theorem coeff_mapEquiv (e : R ≃+* S) (x : 𝕎 R) (n : ℕ) : (mapEquiv e x).coeff n = e (x.coeff n) :=
  rfl

/-- The inverse of `mapEquiv e` is `mapEquiv e.symm`. -/
@[simp]
theorem mapEquiv_symm (e : R ≃+* S) : (mapEquiv (p := p) e).symm = mapEquiv e.symm :=
  rfl

/-- `mapEquiv` sends the identity of `R` to the identity of `𝕎 R`. -/
@[simp]
theorem mapEquiv_refl : mapEquiv (p := p) (RingEquiv.refl R) = RingEquiv.refl (𝕎 R) :=
  RingEquiv.ext fun _ ↦ rfl

/-- `mapEquiv` is compatible with composition. -/
theorem mapEquiv_trans (e : R ≃+* S) (e' : S ≃+* T) :
    mapEquiv (p := p) (e.trans e') = (mapEquiv e).trans (mapEquiv e') :=
  RingEquiv.ext fun _ ↦ rfl

/-- The action of the ring automorphisms of `R` on `𝕎 R`, coefficientwise. -/
def mapRingAut : RingAut R →* RingAut (𝕎 R) where
  toFun e := mapEquiv e
  map_one' := mapEquiv_refl
  map_mul' e e' := mapEquiv_trans e' e

/-- `mapRingAut e` acts as `WittVector.map e`. -/
@[simp]
theorem mapRingAut_apply (e : RingAut R) (x : 𝕎 R) :
    mapRingAut (p := p) e x = map (e : R →+* R) x :=
  rfl

end Ring

/-! ## Characteristic `p` -/

section CharP

variable {R : Type*} [CommRing R] [CharP R p]

/-- The Frobenius preserves `wittKer p R n`. -/
theorem frobenius_mem_wittKer {x : 𝕎 R} {n : ℕ} (hx : x ∈ wittKer p R n) :
    frobenius x ∈ wittKer p R n := by
  rw [mem_wittKer_iff] at hx ⊢
  intro i hi
  rw [coeff_frobenius_charP, hx i hi, zero_pow hp.out.ne_zero]

/-- Multiplication by `p` sends `wittKer p R n` into `wittKer p R (n + 1)`. -/
theorem p_mul_mem_wittKer_succ {x : 𝕎 R} {n : ℕ} (hx : x ∈ wittKer p R n) :
    (p : 𝕎 R) * x ∈ wittKer p R (n + 1) := by
  rw [mul_comm, ← verschiebung_frobenius]
  exact verschiebung_mem_wittKer_succ (frobenius_mem_wittKer hx)

/-- The product of an element of `wittKer p R m` and one of `wittKer p R n` lies in
`wittKer p R (m + n)`. -/
theorem mul_mem_wittKer_add {a b : 𝕎 R} {m n : ℕ} (ha : a ∈ wittKer p R m)
    (hb : b ∈ wittKer p R n) : a * b ∈ wittKer p R (m + n) := by
  rw [mem_wittKer_iff] at ha hb ⊢
  rw [eq_iterate_verschiebung ha, eq_iterate_verschiebung hb, iterate_verschiebung_mul]
  exact fun i hi ↦ iterate_verschiebung_coeff_eq_zero _ hi

/-- The product of `wittKer p R m` and `wittKer p R n` is contained in `wittKer p R (m + n)`. -/
theorem mul_wittKer_le (m n : ℕ) : wittKer p R m * wittKer p R n ≤ wittKer p R (m + n) :=
  Ideal.mul_le.2 fun _ ha _ hb ↦ mul_mem_wittKer_add ha hb

/-- The `k`-th power of an element of `wittKer p R n` lies in `wittKer p R (k * n)`. -/
theorem pow_mem_wittKer_mul {x : 𝕎 R} {n : ℕ} (hx : x ∈ wittKer p R n) (k : ℕ) :
    x ^ k ∈ wittKer p R (k * n) := by
  induction k with
  | zero => rw [zero_mul, wittKer_zero]; exact Submodule.mem_top
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact mul_mem_wittKer_add ih hx

/-- The coordinates of `p ^ j * x` below `j` vanish. -/
theorem coeff_p_pow_mul_of_lt (x : 𝕎 R) {i j : ℕ} (h : i < j) :
    ((p : 𝕎 R) ^ j * x).coeff i = 0 := by
  rw [mul_comm]
  exact mul_pow_charP_coeff_zero x h

/-- The coordinate of index `i + j` of `p ^ j * x` is the `p ^ j`-th power of the coordinate of
index `i` of `x`. -/
theorem coeff_p_pow_mul_add (x : 𝕎 R) (i j : ℕ) :
    ((p : 𝕎 R) ^ j * x).coeff (i + j) = x.coeff i ^ p ^ j := by
  rw [mul_comm]
  exact mul_pow_charP_coeff_succ x

/-- Multiplication by `p ^ j` sends `wittKer p R n` into `wittKer p R (n + j)`. -/
theorem p_pow_mul_mem_wittKer_add {x : 𝕎 R} {n : ℕ} (hx : x ∈ wittKer p R n) (j : ℕ) :
    (p : 𝕎 R) ^ j * x ∈ wittKer p R (n + j) := by
  rw [mem_wittKer_iff] at hx ⊢
  intro i hi
  rcases lt_or_ge i j with h | h
  · exact coeff_p_pow_mul_of_lt x h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [coeff_p_pow_mul_add, hx k (by omega), zero_pow (pow_ne_zero _ hp.out.ne_zero)]

/-- `p ^ n` lies in `wittKer p R n`. -/
theorem p_pow_mem_wittKer (n : ℕ) : (p : 𝕎 R) ^ n ∈ wittKer p R n := by
  simpa using p_pow_mul_mem_wittKer_add (x := (1 : 𝕎 R)) (n := 0) (by simp) n

/-- If `a - b` lies in `wittKer p R n` with `1 ≤ n`, then `a ^ p - b ^ p` lies in
`wittKer p R (n + 1)`. -/
theorem pow_p_sub_pow_p_mem_wittKer {a b : 𝕎 R} {n : ℕ} (hn : 1 ≤ n)
    (h : a - b ∈ wittKer p R n) : a ^ p - b ^ p ∈ wittKer p R (n + 1) := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out b (a - b)
  rw [add_sub_cancel] at hr
  have hab : a ^ p - b ^ p = (a - b) ^ p + p * (b * (a - b) * r) := by
    rw [hr]
    ring
  rw [hab]
  refine Ideal.add_mem _ (wittKer_antitone p R ?_ (pow_mem_wittKer_mul h p)) ?_
  · nlinarith [hp.out.two_le]
  · exact p_mul_mem_wittKer_succ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h))

/-- If `a - b` lies in `wittKer p R 1`, then `a ^ p ^ j - b ^ p ^ j` lies in
`wittKer p R (j + 1)`. -/
theorem pow_p_pow_sub_pow_p_pow_mem_wittKer {a b : 𝕎 R} (h : a - b ∈ wittKer p R 1) (j : ℕ) :
    a ^ p ^ j - b ^ p ^ j ∈ wittKer p R (j + 1) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [pow_succ, pow_mul, pow_mul]
    exact pow_p_sub_pow_p_mem_wittKer (by omega) ih

/-- The `n`-th iterate of the Frobenius sends `teichmuller p r` to `teichmuller p (r ^ p ^ n)`. -/
@[simp]
theorem iterate_frobenius_teichmuller (r : R) (n : ℕ) :
    WittVector.frobenius^[n] (teichmuller p r) = teichmuller p (r ^ p ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, frobenius_teichmuller, ← _root_.map_pow, ← pow_mul, ← pow_succ]

/-- The Frobenius fixes a Witt vector if and only if it fixes each of its coordinates. -/
theorem frobenius_eq_self_iff_forall_pow_eq_self {x : 𝕎 R} :
    frobenius x = x ↔ ∀ i, x.coeff i ^ p = x.coeff i := by
  rw [WittVector.ext_iff]
  simp only [coeff_frobenius_charP]

section IsReduced

variable [IsReduced R]

/-- Over a reduced ring, `p ^ j * x` lies in `wittKer p R (n + j)` if and only if `x` lies in
`wittKer p R n`. -/
theorem p_pow_mul_mem_wittKer_add_iff {x : 𝕎 R} {n j : ℕ} :
    (p : 𝕎 R) ^ j * x ∈ wittKer p R (n + j) ↔ x ∈ wittKer p R n := by
  refine ⟨fun h ↦ ?_, fun hx ↦ p_pow_mul_mem_wittKer_add hx j⟩
  rw [mem_wittKer_iff] at h ⊢
  intro i hi
  have hi' := h (i + j) (by omega)
  rw [coeff_p_pow_mul_add] at hi'
  exact IsReduced.eq_zero _ ⟨_, hi'⟩

/-- Over a reduced ring and for `1 ≤ M`, `p ^ (M - 1) * x` lies in `wittKer p R M` if and only if
the zeroth coordinate of `x` vanishes. -/
theorem p_pow_mul_mem_wittKer_iff_coeff_zero {x : 𝕎 R} {M : ℕ} (hM : 1 ≤ M) :
    (p : 𝕎 R) ^ (M - 1) * x ∈ wittKer p R M ↔ x.coeff 0 = 0 := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hM
  rw [Nat.add_sub_cancel, add_comm M 1, p_pow_mul_mem_wittKer_add_iff, mem_wittKer_one_iff]

/-- Over a reduced ring, `p` is a regular element of `𝕎 R`. -/
theorem isRegular_p : IsRegular (p : 𝕎 R) := by
  have h : IsLeftRegular (p : 𝕎 R) := fun x y hxy ↦ by
    have hxy : x * p = y * p := by
      rw [mul_comm x, mul_comm y]
      exact hxy
    refine WittVector.ext fun i ↦ _root_.frobenius_inj R p ?_
    simpa only [_root_.frobenius_def, mul_charP_coeff_succ] using
      congrArg (fun z : 𝕎 R ↦ z.coeff (i + 1)) hxy
  exact ⟨h, h.right_of_commute fun _ ↦ Commute.all _ _⟩

end IsReduced

end CharP

/-! ## The Witt vectors `p ^ (M - 1) * teichmuller p u` -/

section PPowTeichmuller

variable {R S : Type*} [CommRing R] [CommRing S]

variable (p) in
/-- The Witt vector `p ^ (M - 1) * teichmuller p u`. Over a ring of characteristic `p` it is
additive in `u` modulo `wittKer p R M`, and over a reduced one, for `1 ≤ M`, it lies in
`wittKer p R M` only for `u = 0`. -/
def pPowTeichmuller (M : ℕ) (u : R) : 𝕎 R :=
  (p : 𝕎 R) ^ (M - 1) * teichmuller p u

/-- `pPowTeichmuller` commutes with `WittVector.map`. -/
@[simp]
theorem map_pPowTeichmuller (f : R →+* S) (M : ℕ) (u : R) :
    map f (pPowTeichmuller p M u) = pPowTeichmuller p M (f u) := by
  simp only [pPowTeichmuller, _root_.map_mul, _root_.map_pow, _root_.map_natCast, map_teichmuller]

variable [CharP R p]

/-- `pPowTeichmuller p M u` is the `(M - 1)`-fold Verschiebung of the Teichmüller representative of
`u ^ p ^ (M - 1)`. -/
theorem pPowTeichmuller_eq_iterate_verschiebung (M : ℕ) (u : R) :
    pPowTeichmuller p M u = verschiebung^[M - 1] (teichmuller p (u ^ p ^ (M - 1))) := by
  rw [pPowTeichmuller, mul_comm, ← iterate_verschiebung_iterate_frobenius,
    iterate_frobenius_teichmuller]

/-- The Frobenius sends `pPowTeichmuller p M u` to `pPowTeichmuller p M (u ^ p)`. -/
@[simp]
theorem frobenius_pPowTeichmuller (M : ℕ) (u : R) :
    frobenius (pPowTeichmuller p M u) = pPowTeichmuller p M (u ^ p) := by
  simp only [pPowTeichmuller, _root_.map_mul, _root_.map_pow, _root_.map_natCast,
    frobenius_teichmuller]

/-- `pPowTeichmuller p M` is additive modulo `wittKer p R M`. -/
theorem pPowTeichmuller_add_sub_mem_wittKer (M : ℕ) (u v : R) :
    pPowTeichmuller p M (u + v) - (pPowTeichmuller p M u + pPowTeichmuller p M v) ∈
      wittKer p R M := by
  have h := p_pow_mul_mem_wittKer_add (teichmuller_add_sub_mem_wittKer_one (p := p) u v) (M - 1)
  rw [mul_sub, mul_add] at h
  exact wittKer_antitone p R (by omega) h

/-- `pPowTeichmuller p M (-u)` is congruent to `-pPowTeichmuller p M u` modulo `wittKer p R M`. -/
theorem pPowTeichmuller_neg_add_mem_wittKer (M : ℕ) (u : R) :
    pPowTeichmuller p M (-u) + pPowTeichmuller p M u ∈ wittKer p R M := by
  have h := p_pow_mul_mem_wittKer_add (teichmuller_neg_add_mem_wittKer_one (p := p) u) (M - 1)
  rw [mul_add] at h
  exact wittKer_antitone p R (by omega) h

/-- Modulo `wittKer p R M`, the product `p ^ (M - 1) * x` depends only on the zeroth coordinate of
`x`: it is congruent to `pPowTeichmuller p M (x.coeff 0)`. -/
theorem p_pow_mul_sub_pPowTeichmuller_mem_wittKer (M : ℕ) (x : 𝕎 R) :
    (p : 𝕎 R) ^ (M - 1) * x - pPowTeichmuller p M (x.coeff 0) ∈ wittKer p R M := by
  have h := p_pow_mul_mem_wittKer_add (sub_teichmuller_coeff_zero_mem_wittKer_one x) (M - 1)
  rw [mul_sub] at h
  exact wittKer_antitone p R (by omega) h

/-- Over a reduced ring and for `1 ≤ M`, `pPowTeichmuller p M u` lies in `wittKer p R M` if and only
if `u = 0`. -/
theorem pPowTeichmuller_mem_wittKer_iff [IsReduced R] {M : ℕ} (hM : 1 ≤ M) {u : R} :
    pPowTeichmuller p M u ∈ wittKer p R M ↔ u = 0 := by
  rw [pPowTeichmuller, p_pow_mul_mem_wittKer_iff_coeff_zero hM, teichmuller_coeff_zero]

end PPowTeichmuller

/-! ## Witt vectors of a subring -/

section Subring

variable {R : Type*} [CommRing R] {A : Type*} [SetLike A R] [SubringClass A R]

variable (p) in
/-- The subring of Witt vectors all of whose coordinates lie in `E`: the image of the Witt vectors
over `E`. -/
def wittSubring (E : A) : Subring (𝕎 R) :=
  (map (SubringClass.subtype E)).range

/-- A Witt vector lies in `wittSubring p E` if and only if all its coordinates lie in `E`. -/
theorem mem_wittSubring_iff {E : A} {x : 𝕎 R} : x ∈ wittSubring p E ↔ ∀ i, x.coeff i ∈ E := by
  rw [wittSubring, RingHom.mem_range]
  constructor
  · rintro ⟨y, rfl⟩ i
    rw [map_coeff]
    exact (y.coeff i).property
  · intro h
    exact ⟨mk p fun i ↦ ⟨x.coeff i, h i⟩, WittVector.ext fun _ ↦ rfl⟩

/-- `wittSubring p E` grows with `E`. -/
theorem wittSubring_mono [LE A] [IsMemLE A R] {E E' : A} (h : E ≤ E') :
    wittSubring p E ≤ wittSubring p E' :=
  fun _ hx ↦ mem_wittSubring_iff.2 fun i ↦ le_iff_mem_imp_mem.1 h (mem_wittSubring_iff.1 hx i)

/-- The Teichmüller representative of an element of `E` lies in `wittSubring p E`. -/
theorem teichmuller_mem_wittSubring {E : A} {a : R} (ha : a ∈ E) :
    teichmuller p a ∈ wittSubring p E := by
  rw [mem_wittSubring_iff]
  rintro (_ | i)
  · rwa [teichmuller_coeff_zero]
  · rw [teichmuller_coeff_pos p a _ i.succ_pos]
    exact zero_mem E

/-- `wittSubring p E` is stable under the Verschiebung. -/
theorem verschiebung_mem_wittSubring {E : A} {x : 𝕎 R} (hx : x ∈ wittSubring p E) :
    verschiebung x ∈ wittSubring p E := by
  rw [mem_wittSubring_iff] at hx ⊢
  rintro (_ | i)
  · rw [verschiebung_coeff_zero]
    exact zero_mem E
  · rw [verschiebung_coeff_add_one]
    exact hx i

/-- `wittSubring p E` is stable under the iterates of the Verschiebung. -/
theorem iterate_verschiebung_mem_wittSubring {E : A} {x : 𝕎 R} (hx : x ∈ wittSubring p E)
    (n : ℕ) : verschiebung^[n] x ∈ wittSubring p E := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [iterate_succ_apply']
    exact verschiebung_mem_wittSubring ih

/-- The elements of `wittSubring p E` lying in `wittKer p R n` are the `n`-fold Verschiebungs of
elements of `wittSubring p E`. -/
theorem exists_eq_iterate_verschiebung_of_mem_wittSubring {E : A} {x : 𝕎 R} {n : ℕ}
    (hx : x ∈ wittSubring p E) (hn : x ∈ wittKer p R n) :
    ∃ y ∈ wittSubring p E, x = verschiebung^[n] y := by
  refine ⟨x.shift n, ?_, eq_iterate_verschiebung (mem_wittKer_iff.1 hn)⟩
  rw [mem_wittSubring_iff] at hx ⊢
  intro i
  rw [shift_coeff]
  exact hx _

/-- The elements of `wittSubring p E` lying in `wittKer p R 1` are the Verschiebungs of elements of
`wittSubring p E`. -/
theorem exists_eq_verschiebung_of_mem_wittSubring {E : A} {x : 𝕎 R} (hx : x ∈ wittSubring p E)
    (h : x ∈ wittKer p R 1) : ∃ y ∈ wittSubring p E, x = verschiebung y := by
  simpa using exists_eq_iterate_verschiebung_of_mem_wittSubring hx h

/-- The elements of `wittSubring p E` lying in `wittKer p R 1` are exactly the Verschiebungs of
elements of `wittSubring p E`. -/
theorem wittSubring_inter_wittKer_one (E : A) :
    (wittSubring p E : Set (𝕎 R)) ∩ wittKer p R 1 = verschiebung '' wittSubring p E := by
  ext x
  constructor
  · rintro ⟨hx, h⟩
    obtain ⟨y, hy, rfl⟩ := exists_eq_verschiebung_of_mem_wittSubring hx h
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨verschiebung_mem_wittSubring hy, verschiebung_mem_wittKer_succ (n := 0) (by simp)⟩

variable [CharP R p]

/-- `wittSubring p E` is stable under the Frobenius. -/
theorem frobenius_mem_wittSubring {E : A} {x : 𝕎 R} (hx : x ∈ wittSubring p E) :
    frobenius x ∈ wittSubring p E := by
  rw [mem_wittSubring_iff] at hx ⊢
  intro i
  rw [coeff_frobenius_charP]
  exact pow_mem (hx i) p

/-- If `u ^ p ^ (M - 1)` lies in `E`, then `pPowTeichmuller p M u` lies in `wittSubring p E`. -/
theorem pPowTeichmuller_mem_wittSubring {E : A} {M : ℕ} {u : R} (hu : u ^ p ^ (M - 1) ∈ E) :
    pPowTeichmuller p M u ∈ wittSubring p E := by
  rw [pPowTeichmuller_eq_iterate_verschiebung]
  exact iterate_verschiebung_mem_wittSubring (teichmuller_mem_wittSubring hu) _

end Subring

/-! ## Fixed points of the Frobenius -/

section Integers

variable {R : Type*} [CommRing R] [CharP R p] [Nontrivial R]

/-- An integer lies in `wittKer p R M` if and only if `p ^ M` divides it. -/
theorem intCast_mem_wittKer_iff (n : ℤ) {M : ℕ} :
    (n : 𝕎 R) ∈ wittKer p R M ↔ (p : ℤ) ^ M ∣ n := by
  rw [← _root_.map_intCast (map (p := p) (ZMod.castHom (dvd_refl p) R)) n,
    map_mem_wittKer_iff (ZMod.castHom (dvd_refl p) R).injective, wittKer, RingHom.mem_ker,
    _root_.map_intCast]
  have := TruncatedWittVector.charP_zmod p M
  rw [CharP.intCast_eq_zero_iff (TruncatedWittVector p M (ZMod p)) (p ^ M), Nat.cast_pow]

/-- A natural number lies in `wittKer p R M` if and only if `p ^ M` divides it. -/
theorem natCast_mem_wittKer_iff (n : ℕ) {M : ℕ} : (n : 𝕎 R) ∈ wittKer p R M ↔ p ^ M ∣ n := by
  have h := intCast_mem_wittKer_iff (p := p) (R := R) (n : ℤ) (M := M)
  rwa [Int.cast_natCast, ← Nat.cast_pow, Int.natCast_dvd_natCast] at h

end Integers

section Field

variable {Ω : Type*} [Field Ω] [CharP Ω p]

/-- In a field of characteristic `p`, the solutions of `u ^ p = u` are the elements of the prime
field. -/
private theorem exists_castHom_eq_of_pow_eq_self {u : Ω} (h : u ^ p = u) :
    ∃ a : ZMod p, ZMod.castHom (dvd_refl p) Ω a = u := by
  have hu := (Subfield.mem_bot_iff_pow_eq_self Ω p).2 h
  rw [← ZMod.fieldRange_castHom_eq_bot p] at hu
  exact RingHom.mem_fieldRange.1 hu

/-- The Frobenius fixes a Witt vector over `Ω` if and only if it is the image of a Witt vector over
the prime field `ZMod p` ([Abrashkin 2010, §1.1][Abrashkin2010]). -/
theorem frobenius_eq_self_iff_mem_range_map {x : 𝕎 Ω} :
    frobenius x = x ↔ x ∈ (map (p := p) (ZMod.castHom (dvd_refl p) Ω)).range := by
  rw [frobenius_eq_self_iff_forall_pow_eq_self, RingHom.mem_range]
  constructor
  · intro h
    choose a ha using fun i ↦ exists_castHom_eq_of_pow_eq_self (h i)
    exact ⟨mk p a, WittVector.ext fun i ↦ ha i⟩
  · rintro ⟨y, rfl⟩ i
    rw [map_coeff, ← _root_.map_pow, ZMod.pow_card]

/-- The Frobenius fixes a Witt vector over `Ω` modulo `wittKer p Ω M` if and only if it is congruent
to an integer modulo `wittKer p Ω M` ([Abrashkin 2010, §1.1][Abrashkin2010]). -/
theorem frobenius_sub_self_mem_wittKer_iff {x : 𝕎 Ω} {M : ℕ} :
    frobenius x - x ∈ wittKer p Ω M ↔ ∃ n : ℤ, x - (n : 𝕎 Ω) ∈ wittKer p Ω M := by
  constructor
  · intro h
    rw [sub_mem_wittKer_iff] at h
    simp only [coeff_frobenius_charP] at h
    have hx : ∀ i, ∃ a : ZMod p, i < M → ZMod.castHom (dvd_refl p) Ω a = x.coeff i := fun i ↦ by
      by_cases hi : i < M
      · obtain ⟨a, ha⟩ := exists_castHom_eq_of_pow_eq_self (h i hi)
        exact ⟨a, fun _ ↦ ha⟩
      · exact ⟨0, fun h' ↦ absurd h' hi⟩
    choose a ha using hx
    -- the truncation of `mk p a` to length `M` is the image of an integer
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective
      ((TruncatedWittVector.zmodEquivTrunc p M).symm (truncate M (mk p a)))
    refine ⟨n, ?_⟩
    have h₁ : x - map (ZMod.castHom (dvd_refl p) Ω) (mk p a) ∈ wittKer p Ω M :=
      sub_mem_wittKer_iff.2 fun i hi ↦ (ha i hi).symm
    have h₂ : mk p a - n ∈ wittKer p (ZMod p) M := by
      rw [wittKer, RingHom.sub_mem_ker_iff, _root_.map_intCast,
        ← _root_.map_intCast (TruncatedWittVector.zmodEquivTrunc p M), hn,
        RingEquiv.apply_symm_apply]
    have h₃ := map_mem_wittKer (ZMod.castHom (dvd_refl p) Ω) h₂
    rw [_root_.map_sub, _root_.map_intCast] at h₃
    have h₄ := Ideal.add_mem _ h₁ h₃
    rwa [sub_add_sub_cancel] at h₄
  · rintro ⟨n, hn⟩
    have h : frobenius x - x = frobenius (x - (n : 𝕎 Ω)) - (x - n) := by
      rw [_root_.map_sub, _root_.map_intCast]
      ring
    rw [h]
    exact Ideal.sub_mem _ (frobenius_mem_wittKer hn) hn

/-- The Witt vectors over `Ω` with coordinates in `E.map (frobenius Ω p)`, the subfield of `p`-th
powers of elements of `E`, are the images under the Frobenius of the Witt vectors with coordinates
in `E`. -/
theorem wittSubring_map_frobenius (E : Subfield Ω) :
    wittSubring p (E.map (_root_.frobenius Ω p)) =
      (wittSubring p E).map (WittVector.frobenius : 𝕎 Ω →+* 𝕎 Ω) := by
  ext x
  rw [mem_wittSubring_iff, Subring.mem_map]
  constructor
  · intro hx
    choose e he hex using fun i ↦ Subfield.mem_map.1 (hx i)
    refine ⟨mk p e, mem_wittSubring_iff.2 he, WittVector.ext fun i ↦ ?_⟩
    rw [coeff_frobenius_charP, coeff_mk, ← hex i, _root_.frobenius_def]
  · rintro ⟨y, hy, rfl⟩ i
    rw [coeff_frobenius_charP]
    exact Subfield.mem_map.2 ⟨y.coeff i, mem_wittSubring_iff.1 hy i, _root_.frobenius_def _ _⟩

end Field

end LocalFieldReconstruction.WittVector
