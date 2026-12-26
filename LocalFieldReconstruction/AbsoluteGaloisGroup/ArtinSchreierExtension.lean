module

public import LocalFieldReconstruction.Basic

/-!
# Artin–Schreier extensions of a field of characteristic `p`

Let `F` be a field of characteristic `p`. In `F` the roots of `X ^ p - X` are the elements of the
prime field, and the polynomial `X ^ p - X - c` is separable, its derivative being `-1`. A root `z`
of `X ^ p - X - x`, for `x ∈ F`, is moved by an automorphism of the algebraic closure over `F` by an
element of the prime field. So the automorphisms fixing `z` form an open normal subgroup
`artinSchreierSubgroup p hz` of the absolute Galois group whose quotient is a `p`-group, and the
kernel of the maximal pro-`p` quotient fixes `z`. Over an algebraically closed field every element
is `y ^ p - y` for some `y`.

## Main statements

* `LocalFieldReconstruction.exists_natCast_eq_of_pow_eq_self`: in characteristic `p` the roots of
  `X ^ p - X` are the elements of the prime field.
* `LocalFieldReconstruction.separable_X_pow_sub_X_sub_C`: `X ^ p - X - c` is separable.
* `LocalFieldReconstruction.galoisStabilizer`: the stabilizer of an element of the algebraic
  closure, an open subgroup of the absolute Galois group.
* `LocalFieldReconstruction.artinSchreierSubgroup`,
  `LocalFieldReconstruction.isPGroup_artinSchreierSubgroup`,
  `LocalFieldReconstruction.galoisAut_apply_of_mem_proPKernel`: the stabilizer of a root of an
  Artin–Schreier polynomial is an open normal subgroup with quotient a `p`-group, so contains the
  kernel of the maximal pro-`p` quotient.
* `LocalFieldReconstruction.mem_range_of_forall_galoisAut_apply_eq`: a separable element of the
  algebraic closure fixed by the absolute Galois group lies in the base.
* `LocalFieldReconstruction.exists_pow_sub_eq`: over an algebraically closed field every element is
  `y ^ p - y`.
-/

@[expose] public section

namespace LocalFieldReconstruction

section PrimeField

open Polynomial

variable {F : Type*} [Field F] (p : ℕ) [hp : Fact p.Prime] [CharP F p]

include p in
/-- In a field of characteristic `p`, the roots of `X ^ p - X` are the elements of the prime
field. -/
theorem exists_natCast_eq_of_pow_eq_self {a : F} (ha : a ^ p = a) : ∃ n : ℕ, a = n := by
  classical
  by_contra hne
  push Not at hne
  have hdeg : (X ^ p - X : F[X]).natDegree = p := natDegree_X_pow_sub_X hp.out.one_lt
  have h0 : (X ^ p - X : F[X]) ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hdeg; exact hp.out.ne_zero hdeg.symm
  have hinj : Set.InjOn (fun n : ℕ ↦ (n : F)) (Finset.range p) := by
    intro m hm n hn hmn
    simp only [Finset.coe_range, Set.mem_Iio] at hm hn
    have h : m % p = n % p := (CharP.natCast_eq_natCast F p).mp hmn
    rwa [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn] at h
  let Z : Finset F := insert a ((Finset.range p).image fun n : ℕ ↦ (n : F))
  have hcard : Z.card = p + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn hinj, Finset.card_range]
    simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
    exact fun n _ h ↦ hne n h.symm
  have hsub : Z.val ⊆ (X ^ p - X : F[X]).roots := by
    intro x hx
    rw [mem_roots h0, IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases Finset.mem_insert.mp (Finset.mem_val.mp hx) with rfl | hx
    · exact ha
    · obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp hx
      have h := map_natCast (frobenius F p) n
      rwa [frobenius_def] at h
  have := card_le_degree_of_subset_roots hsub
  omega

omit hp in
/-- In characteristic `p` the polynomial `X ^ p - X - c` is separable: its derivative is `-1`. -/
theorem separable_X_pow_sub_X_sub_C (c : F) :
    (X ^ p - X - Polynomial.C c : F[X]).Separable := by
  rw [separable_def]
  have hd : derivative (X ^ p - X - Polynomial.C c : F[X]) = -1 := by
    simp [derivative_X_pow, CharP.cast_eq_zero]
  rw [hd]
  exact isCoprime_one_right.neg_right

end PrimeField

section Galois

open IntermediateField

open Polynomial in
/-- In an algebraically closed field, every element is `y ^ p - y` for some `y`, for `p` prime: the
polynomial `X ^ p - X - C x` has degree `p`, so a root. -/
theorem exists_pow_sub_eq {F : Type*} [Field F] [IsAlgClosed F] (p : ℕ) [hp : Fact p.Prime]
    (x : F) : ∃ y : F, y ^ p - y = x := by
  have hdeg : (X ^ p - X - C x : F[X]).degree ≠ 0 := by
    refine degree_ne_of_natDegree_ne ?_
    rw [natDegree_sub_C, natDegree_X_pow_sub_X hp.out.one_lt]
    exact hp.out.ne_zero
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root _ hdeg
  refine ⟨y, sub_eq_zero.mp ?_⟩
  simpa using hy

variable {F : Type*} [Field F] (p : ℕ) [hp : Fact p.Prime] [CharP F p]

include p in
/-- An automorphism `σ` over `F` of the algebraic closure moves a root `z` of `X ^ p - X - x`,
`x ∈ F`, by an element of the prime field. -/
theorem exists_natCast_eq_sub_of_pow_sub_self {z : AlgebraicClosure F} {x : F}
    (hz : z ^ p - z = algebraMap F _ x) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    ∃ n : ℕ, σ z - z = n := by
  refine exists_natCast_eq_of_pow_eq_self p ?_
  have h : σ z ^ p - σ z = z ^ p - z := by
    rw [← map_pow, ← map_sub, hz, AlgEquiv.commutes]
  rw [sub_pow_char]
  linear_combination h

include p in
/-- The `n`th power of an automorphism `σ` over `F` moves a root `z` of `X ^ p - X - x`, `x ∈ F`,
`n` times as far as `σ` does. -/
theorem pow_apply_of_pow_sub_self {z : AlgebraicClosure F} {x : F}
    (hz : z ^ p - z = algebraMap F _ x) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (n : ℕ) : (σ ^ n) z = z + n * (σ z - z) := by
  obtain ⟨m, hm⟩ := exists_natCast_eq_sub_of_pow_sub_self p hz σ
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_add, map_mul, hm, map_natCast, map_natCast]
    rw [← hm]
    push_cast
    ring

omit hp [CharP F p] in
/-- The automorphisms over `F` of the algebraic closure fixing `z`: an open subgroup of the
absolute Galois group. -/
def galoisStabilizer (z : AlgebraicClosure F) : Subgroup (Field.absoluteGaloisGroup F) where
  carrier := {σ | galoisAut σ z = z}
  mul_mem' {σ τ} hσ hτ := by
    change galoisAut σ z = z at hσ
    change galoisAut τ z = z at hτ
    change galoisAut σ (galoisAut τ z) = z
    rw [hτ, hσ]
  one_mem' := rfl
  inv_mem' {σ} hσ := by
    change galoisAut σ z = z at hσ
    change (galoisAut σ).symm z = z
    rw [AlgEquiv.symm_apply_eq, hσ]

omit hp [CharP F p] in
theorem mem_galoisStabilizer {z : AlgebraicClosure F} {σ : Field.absoluteGaloisGroup F} :
    σ ∈ galoisStabilizer z ↔ galoisAut σ z = z :=
  Iff.rfl

omit hp [CharP F p] in
theorem isOpen_galoisStabilizer (z : AlgebraicClosure F) :
    IsOpen (galoisStabilizer z : Set (Field.absoluteGaloisGroup F)) := by
  have hfin : FiniteDimensional F F⟮z⟯ :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
  refine Subgroup.isOpen_mono (H₁ := (F⟮z⟯).fixingSubgroup) (fun σ hσ ↦ ?_)
    (fixingSubgroup_isOpen F⟮z⟯)
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ z (mem_adjoin_simple_self F z)

/-- The automorphisms fixing a root `z` of `X ^ p - X - x`, `x ∈ F`: an open normal subgroup of
the absolute Galois group, with quotient a `p`-group (`isPGroup_artinSchreierSubgroup`). -/
noncomputable def artinSchreierSubgroup {z : AlgebraicClosure F} {x : F}
    (hz : z ^ p - z = algebraMap F _ x) : OpenNormalSubgroup (Field.absoluteGaloisGroup F) where
  toSubgroup := galoisStabilizer z
  isOpen' := isOpen_galoisStabilizer z
  isNormal' := by
    constructor
    intro σ hσ τ
    obtain ⟨m, hm⟩ := exists_natCast_eq_sub_of_pow_sub_self p hz (galoisAut τ⁻¹)
    change galoisAut σ z = z at hσ
    change galoisAut τ (galoisAut σ (galoisAut τ⁻¹ z)) = z
    rw [eq_add_of_sub_eq hm, map_add, map_natCast, hσ, ← eq_add_of_sub_eq hm]
    change galoisAut (τ * τ⁻¹) z = z
    rw [mul_inv_cancel]
    rfl

theorem mem_artinSchreierSubgroup {z : AlgebraicClosure F} {x : F}
    (hz : z ^ p - z = algebraMap F _ x) (σ : Field.absoluteGaloisGroup F) :
    σ ∈ (artinSchreierSubgroup p hz).toSubgroup ↔ galoisAut σ z = z :=
  Iff.rfl

/-- The quotient by `artinSchreierSubgroup p hz` is a `p`-group: the `p`th power of every
automorphism fixes `z`. -/
theorem isPGroup_artinSchreierSubgroup {z : AlgebraicClosure F} {x : F}
    (hz : z ^ p - z = algebraMap F _ x) :
    IsPGroup p (Field.absoluteGaloisGroup F ⧸ (artinSchreierSubgroup p hz).toSubgroup) := by
  intro g
  induction g using QuotientGroup.induction_on with
  | H σ =>
    refine ⟨1, ?_⟩
    rw [pow_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem_artinSchreierSubgroup]
    change (galoisAut σ ^ p) z = z
    rw [pow_apply_of_pow_sub_self p hz, CharP.cast_eq_zero, zero_mul, add_zero]

/-- The kernel of the maximal pro-`p` quotient fixes every root `z` of `X ^ p - X - x`,
`x ∈ F`. -/
theorem galoisAut_apply_of_mem_proPKernel {z : AlgebraicClosure F} {x : F}
    (hz : z ^ p - z = algebraMap F _ x) {σ : Field.absoluteGaloisGroup F}
    (hσ : σ ∈ proPKernel F p) : galoisAut σ z = z := by
  have hle : proPKernel F p ≤ (artinSchreierSubgroup p hz).toSubgroup :=
    iInf_le_of_le (artinSchreierSubgroup p hz) (iInf_le_of_le
      (isPGroup_artinSchreierSubgroup p hz) le_rfl)
  exact hle hσ

omit hp in
include p in
/-- A root of `X ^ p - X - x`, `x ∈ F`, is separable over `F`. -/
theorem mem_separableClosure_of_pow_sub_self {z : AlgebraicClosure F} {x : F}
    (hz : z ^ p - z = algebraMap F _ x) : z ∈ separableClosure F (AlgebraicClosure F) := by
  rw [mem_separableClosure_iff, IsSeparable]
  refine (separable_X_pow_sub_X_sub_C p x).of_dvd (minpoly.dvd F z ?_)
  simp [hz]

omit [CharP F p] in
/-- An element of the separable closure fixed by every automorphism over `F` lies in `F`. -/
theorem mem_range_of_forall_galoisAut_apply_eq {w : AlgebraicClosure F}
    (hw : w ∈ separableClosure F (AlgebraicClosure F))
    (hfix : ∀ σ : Field.absoluteGaloisGroup F, galoisAut σ w = w) :
    w ∈ Set.range (algebraMap F (AlgebraicClosure F)) := by
  set S := separableClosure F (AlgebraicClosure F)
  have : Normal S (AlgebraicClosure F) := Normal.tower_top_of_normal F S _
  obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) (K := S)
    ⟨w, hw⟩).mpr fun τ ↦ by
      apply Subtype.val_injective
      have h := τ.liftNormal_commutes (AlgebraicClosure F) ⟨w, hw⟩
      exact h.symm.trans (hfix (τ.liftNormal (AlgebraicClosure F)))
  exact ⟨a, congrArg Subtype.val ha⟩

end Galois

end LocalFieldReconstruction
