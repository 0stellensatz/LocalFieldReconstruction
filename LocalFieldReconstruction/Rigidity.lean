module

public import LocalFieldReconstruction.ArtinSchreier
public import LocalFieldReconstruction.Basic
public import LocalFieldReconstruction.CohenStructure

/-!
# Field isomorphisms inducing the same map of maximal pro-`p` quotients

Let `K₀`, `K₁` be fields of characteristic `p`, with `K₁` a local field. Two field isomorphisms
`f f' : K₀ ≃+* K₁`, extended to isomorphisms `θ`, `θ'` of algebraic closures, that induce the same
isomorphism of maximal pro-`p` quotients `ProPQuotient K₀ p ≃ ProPQuotient K₁ p` are equal, unless
`p = 2` and the residue field of `K₁` is `𝔽₂`: the uniqueness that lets the isomorphisms of the
pro-`p` theorem for the finite extensions of `K₀` be glued into one for the absolute Galois group
([Abrashkin 2010, p.2][Abrashkin2010]).

The proof reads off the extensions of degree `p`. For `x ∈ K₀` and a root `y` of
`Y ^ p - Y - x`, every `σ` over `K₀` moves `y` by an element `n` of the prime field, and the
conjugates of `σ` by `θ` and `θ'` move `θ y` and `θ' y` by the same `n`. They agree up to the
kernel of the maximal pro-`p` quotient of `K₁`, which fixes every root of an Artin–Schreier
polynomial over `K₁`, since the automorphisms fixing one form an open normal subgroup with
quotient of exponent `p`. So `θ y - θ' y` is fixed by the whole absolute Galois group of `K₁`, and
lies in `K₁`, being separable; hence `f x - f' x` lies in `℘(K₁) = {a ^ p - a}`. The automorphism
`f'⁻¹ ∘ f` of `K₁` then moves every element by an element of `℘(K₁)`, so it is the identity by
Artin–Schreier rigidity (`LocalFieldReconstruction.ArtinSchreier`), carried to `K₁` through a
Laurent series presentation (`LocalFieldReconstruction.CohenStructure`).

## Main statements

* `LocalFieldReconstruction.exists_natCast_eq_of_pow_eq_self`: in characteristic `p` the roots of
  `X ^ p - X` are the elements of the prime field.
* `LocalFieldReconstruction.artinSchreierSubgroup`,
  `LocalFieldReconstruction.isPGroup_artinSchreierSubgroup`,
  `LocalFieldReconstruction.galoisAut_apply_of_mem_proPKernel`: the stabilizer of a root of an
  Artin–Schreier polynomial is an open normal subgroup with quotient a `p`-group, so contains the
  kernel of the maximal pro-`p` quotient.
* `LocalFieldReconstruction.mem_range_of_forall_galoisAut_apply_eq`: a separable element of the
  algebraic closure fixed by the absolute Galois group lies in the base.
* `LocalFieldReconstruction.eq_refl_of_forall_exists_pow_sub_vle`: Artin–Schreier rigidity for a
  local field of characteristic `p`.
* `LocalFieldReconstruction.eq_of_mk_conjugate_eq`: the uniqueness.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux 22 (2010), no. 1, 1–50.
-/

@[expose] public section

open ValuativeRel IsLocalRing HahnSeries WithZero
open scoped LaurentSeries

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


section LocalField

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] (p : ℕ) [hp : Fact p.Prime] [CharP L p]

/-- **Artin–Schreier rigidity** for a local field `L` of characteristic `p`: an automorphism `ε`
of `L` such that each `ε x - x` lies in `℘(L) = {y ^ p - y}` up to an element of valuation at
most that of a fixed `c ≠ 0` is the identity, unless `p = 2` and the residue field is `𝔽₂`. -/
theorem eq_refl_of_forall_exists_pow_sub_vle (hk : p ≠ 2 ∨ 2 < Nat.card 𝓀[L])
    (ε : L ≃+* L) {c : L} (hc : c ≠ 0)
    (hε : ∀ x : L, ∃ y : L, ε x - x - (y ^ p - y) ≤ᵥ c) : ε = RingEquiv.refl L := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  set e := laurentSeriesEquiv p hπ
  set ε' : 𝓀[L]⸨X⸩ ≃+* 𝓀[L]⸨X⸩ := (e.trans ε).trans e.symm
  have hc' : e.symm c ≠ 0 := by simpa using hc
  have key : ε' = RingEquiv.refl _ := by
    refine eq_refl_of_forall_exists_pow_sub p ε' hk (e.symm c).order fun x ↦ ?_
    obtain ⟨y, hy⟩ := hε (e x)
    refine ⟨e.symm y, fun j hj ↦ ?_⟩
    have hle := (vle_map_iff e.symm _ _).mpr hy
    rw [(Valued.v : Valuation 𝓀[L]⸨X⸩ ℤᵐ⁰).vle_iff_le,
      TauCeti.LaurentSeries.valuation_eq_exp_neg_order hc',
      LaurentSeries.valuation_le_iff_coeff_lt_eq_zero] at hle
    have := hle j hj
    simpa [ε', map_sub, map_pow, sub_eq_zero] using this
  ext x
  have := congrArg (fun φ : 𝓀[L]⸨X⸩ ≃+* 𝓀[L]⸨X⸩ ↦ e (φ (e.symm x))) key
  simpa [ε'] using this

end LocalField

section Uniqueness

open Polynomial

variable {K₀ K₁ : Type*} [Field K₀] [Field K₁]

/-- `conjugate hθ σ` acts as `θ.symm`, then `σ`, then `θ`. -/
theorem galoisAut_conjugate_apply {f : K₀ ≃+* K₁} {θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁}
    (hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a))
    (σ : Field.absoluteGaloisGroup K₀) (y : AlgebraicClosure K₁) :
    galoisAut (conjugate hθ σ) y = θ (galoisAut σ (θ.symm y)) :=
  rfl

/-- Every element of the absolute Galois group of `K₁` is a conjugate by `θ`. -/
theorem exists_conjugate_eq {f : K₀ ≃+* K₁} {θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁}
    (hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a))
    (τ : Field.absoluteGaloisGroup K₁) : ∃ σ, conjugate hθ σ = τ := by
  refine ⟨AlgEquiv.ofCommutes (e := (θ.trans (galoisAut τ).toRingEquiv).trans θ.symm)
    fun a ↦ ?_, ?_⟩
  · simp only [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, hθ, AlgEquiv.commutes]
    rw [← hθ, RingEquiv.symm_apply_apply]
  · apply AlgEquiv.ext
    intro y
    change θ (θ.symm (galoisAut τ (θ (θ.symm y)))) = galoisAut τ y
    rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

variable (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP K₁ p]

include p in
/-- Two field isomorphisms `f`, `f'`, extended to the algebraic closures by `θ`, `θ'`, induce the
same isomorphism of maximal pro-`p` quotients only when every `f x - f' x` is an Artin–Schreier
value `a ^ p - a`. -/
theorem exists_pow_sub_eq_of_mk_conjugate_eq {f f' : K₀ ≃+* K₁}
    {θ θ' : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁}
    (hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a))
    (hθ' : ∀ a : K₀, θ' (algebraMap K₀ _ a) = algebraMap K₁ _ (f' a))
    (h : ∀ σ, (QuotientGroup.mk (conjugate hθ σ) : ProPQuotient K₁ p) =
      QuotientGroup.mk (conjugate hθ' σ))
    (x : K₀) : ∃ a : K₁, f x - f' x = a ^ p - a := by
  obtain ⟨y, hy⟩ : ∃ y : AlgebraicClosure K₀, y ^ p - y = algebraMap K₀ _ x := by
    have hdeg : (X ^ p - X - Polynomial.C (algebraMap K₀ (AlgebraicClosure K₀) x)).degree ≠ 0 := by
      refine degree_ne_of_natDegree_ne ?_
      rw [natDegree_sub_C, natDegree_X_pow_sub_X hp.out.one_lt]
      exact hp.out.ne_zero
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root _ hdeg
    refine ⟨y, sub_eq_zero.mp ?_⟩
    simpa using hy
  set y₁ := θ' y
  set y₂ := θ y
  have hy₁ : y₁ ^ p - y₁ = algebraMap K₁ _ (f' x) := by
    rw [← hθ', ← hy, map_sub, map_pow]
  have hy₂ : y₂ ^ p - y₂ = algebraMap K₁ _ (f x) := by
    rw [← hθ, ← hy, map_sub, map_pow]
  have hfix : ∀ τ : Field.absoluteGaloisGroup K₁, galoisAut τ (y₂ - y₁) = y₂ - y₁ := by
    intro τ
    obtain ⟨σ, rfl⟩ := exists_conjugate_eq hθ' τ
    obtain ⟨n, hn⟩ := exists_natCast_eq_sub_of_pow_sub_self p hy (galoisAut σ)
    have h1 : galoisAut (conjugate hθ' σ) y₁ = y₁ + n := by
      rw [galoisAut_conjugate_apply, RingEquiv.symm_apply_apply, eq_add_of_sub_eq hn, map_add,
        map_natCast, add_comm]
    have h2 : galoisAut (conjugate hθ σ) y₂ = y₂ + n := by
      rw [galoisAut_conjugate_apply, RingEquiv.symm_apply_apply, eq_add_of_sub_eq hn, map_add,
        map_natCast, add_comm]
    have hκ : (conjugate hθ σ)⁻¹ * conjugate hθ' σ ∈ proPKernel K₁ p :=
      QuotientGroup.eq.mp (h σ)
    have h3 := galoisAut_apply_of_mem_proPKernel p hy₂ hκ
    have h4 : galoisAut (conjugate hθ' σ) y₂ = y₂ + n := by
      have hc : conjugate hθ' σ = conjugate hθ σ * ((conjugate hθ σ)⁻¹ * conjugate hθ' σ) := by
        group
      rw [hc]
      change galoisAut (conjugate hθ σ)
        (galoisAut ((conjugate hθ σ)⁻¹ * conjugate hθ' σ) y₂) = _
      rw [h3, h2]
    rw [map_sub, h4, h1]
    ring
  have hsep : y₂ - y₁ ∈ separableClosure K₁ (AlgebraicClosure K₁) :=
    sub_mem (mem_separableClosure_of_pow_sub_self p hy₂)
      (mem_separableClosure_of_pow_sub_self p hy₁)
  obtain ⟨a, ha⟩ := mem_range_of_forall_galoisAut_apply_eq hsep hfix
  refine ⟨a, (algebraMap K₁ (AlgebraicClosure K₁)).injective ?_⟩
  rw [map_sub, map_sub, map_pow, ha, ← hy₂, ← hy₁, sub_pow_char]
  ring

variable [ValuativeRel K₁] [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]

include p in
/-- **Uniqueness**: two field isomorphisms `f`, `f'` from `K₀` to a local field `K₁` of
characteristic `p` that, extended to the algebraic closures, induce the same isomorphism of maximal
pro-`p` quotients are equal, unless `p = 2` and the residue field of `K₁` is `𝔽₂`
([Abrashkin 2010, p.2][Abrashkin2010]). -/
theorem eq_of_mk_conjugate_eq (hk : p ≠ 2 ∨ 2 < Nat.card 𝓀[K₁]) {f f' : K₀ ≃+* K₁}
    {θ θ' : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁}
    (hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a))
    (hθ' : ∀ a : K₀, θ' (algebraMap K₀ _ a) = algebraMap K₁ _ (f' a))
    (h : ∀ σ, (QuotientGroup.mk (conjugate hθ σ) : ProPQuotient K₁ p) =
      QuotientGroup.mk (conjugate hθ' σ)) :
    f = f' := by
  set ε : K₁ ≃+* K₁ := f'.symm.trans f
  have hε : ε = RingEquiv.refl K₁ := by
    refine eq_refl_of_forall_exists_pow_sub_vle p hk ε one_ne_zero fun x ↦ ?_
    obtain ⟨a, ha⟩ := exists_pow_sub_eq_of_mk_conjugate_eq p hθ hθ' h (f'.symm x)
    rw [RingEquiv.apply_symm_apply] at ha
    refine ⟨a, ?_⟩
    have : ε x - x - (a ^ p - a) = 0 := by
      simp only [ε, RingEquiv.trans_apply]
      rw [ha, sub_self]
    rw [this]
    exact zero_vle _
  ext x
  have := congrArg (fun φ : K₁ ≃+* K₁ ↦ φ (f' x)) hε
  simpa [ε] using this

end Uniqueness

end LocalFieldReconstruction
