module

public import Mathlib
public import LocalFieldReconstruction.Rigidity
public import LocalFieldReconstruction.Subextension

/-!
# Isomorphisms of algebraic closures compatible with Artin–Schreier extensions

Let `K₀`, `K₁` be fields of characteristic `p`, and
`α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁`. For each finite Galois
subextension `N` of `AlgebraicClosure K₀` over `K₀`, with `N'` the subextension corresponding to it
under `α` (`LocalFieldReconstruction.correspondingField`), the theorem for maximal pro-`p` quotients
yields an isomorphism `Θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁` mapping `N` onto `N'` that
carries each `σ` fixing `N` to `α σ` on the roots of the Artin–Schreier polynomials over `N'`:
`IsASCompatible p α N N' Θ`. This file shows that this property determines `Θ` on `N`, that `Θ` then
carries each `galoisAut τ` to `galoisAut (α τ)` on `N`, and that the isomorphisms for `N ≤ M` agree
on `N`, so that they glue into one isomorphism of separable closures. This is the deduction of the
theorem for absolute Galois groups from the one for maximal pro-`p` quotients, which
[Abrashkin 2010, p.2][Abrashkin2010] calls easy and does not write out.

Uniqueness, equivariance and compatibility all come from one rigidity statement,
`eq_of_isASCompatible_of_le`: two isomorphisms `Θ₁`, `Θ₂` mapping `N` onto `N'`, both compatible
from some `M ≥ N` to `N'`, agree on `N`. For `x ∈ N` and a root `y` of `Y ^ p - Y - x`, each `σ`
fixing `M` moves `y` by an element of the prime field, so `α σ` moves `Θ₁ y` and `Θ₂ y` by that
same element. As `α` maps the fixing subgroup of `M` onto that of a finite separable `M'`, the
difference `w = Θ₁ y - Θ₂ y` lies in `M'`, and `Θ₁ x - Θ₂ x = w ^ p - w`. The elements of `N'` of
this form fall into finitely many classes modulo the `z ^ p - z` with `z ∈ N'`, the class of
`w ^ p - w` being read off the displacements `τ w - w`, for `τ` fixing `N'`, which take finitely
many values. So the automorphism of `N'` given by `Θ₂.symm` followed by `Θ₁` moves every element
by an element of a finite set, up to some `z ^ p - z`, and is the identity by Artin–Schreier
rigidity.

## Main definitions

* `LocalFieldReconstruction.IsASCompatible p α M N' Θ`: `Θ` carries each `σ` fixing `M` to `α σ` on
  the roots `z` of the Artin–Schreier polynomials over `N'`, those with `z ^ p - z ∈ N'`.

## Main statements

* `LocalFieldReconstruction.eq_refl_of_forall_exists_mem_add_pow_sub`: Artin–Schreier rigidity for a
  local field, with an error in a finite set.
* `LocalFieldReconstruction.exists_finite_forall_exists_eq_add_pow_sub`: the elements of `N'` of the
  form `w ^ p - w`, with `w` in a finite extension `M'`, fall into finitely many classes modulo the
  `z ^ p - z` with `z ∈ N'`.
* `LocalFieldReconstruction.eq_of_isASCompatible_of_le`: the rigidity statement.
* `LocalFieldReconstruction.eq_of_isASCompatible`: uniqueness, the case `M = N`.
* `LocalFieldReconstruction.apply_galoisAut_of_isASCompatible`,
  `LocalFieldReconstruction.apply_algebraMap_mem_range_of_isASCompatible`,
  `LocalFieldReconstruction.symm_apply_algebraMap_mem_range_of_isASCompatible`: equivariance,
  `Θ (galoisAut τ x) = galoisAut (α τ) (Θ x)` for every `τ` and every `x ∈ N`; hence `Θ` maps `K₀`
  into `K₁`, and `Θ.symm` maps `K₁` into `K₀` when `N` is separable.
* `LocalFieldReconstruction.mem_iff_of_isASCompatible_of_le`,
  `LocalFieldReconstruction.eq_of_isASCompatible_of_le_of_le`: compatibility; for `N ≤ M`, the
  isomorphism for `M` maps `N` onto `N'`, and agrees on `N` with the isomorphism for `N`.

## Implementation notes

* Artin–Schreier rigidity enters the statements only as a hypothesis on `N'`: an automorphism of
  `N'` moving every element by an element of a finite set, up to some `z ^ p - z`, is the identity.
  `LocalFieldReconstruction.eq_refl_of_forall_exists_mem_add_pow_sub` proves it once `N'` carries
  the structure of a local field. The rest is Galois theory, and puts no valuation on `N'`.
* The rigidity statement needs the finite error set, and not only the `z ^ p - z`: for `N ≤ M`, the
  difference at `x ∈ N` of the isomorphisms for `M` and for `N` is a priori `w ^ p - w` with
  `w ∈ M'` only. Its class gives a homomorphism from the Galois group of `M'` over `N'` to the prime
  field, which nothing forces to vanish before rigidity is applied.
* The image under `α` of a fixing subgroup is written with `α` cast to a monoid homomorphism, as in
  `LocalFieldReconstruction.Subextension`, and membership in it is argued by hand.
* Separability of `N'` and `M'` is asked as `Algebra.IsSeparable`, which `IsGalois` provides.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux 22 (2010), no. 1, 1–50.
-/

@[expose] public section

open IntermediateField

namespace LocalFieldReconstruction

section LocalField

open ValuativeRel

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] (p : ℕ) [Fact p.Prime] [CharP L p]

/-- **Artin–Schreier rigidity** with a finite error set, for a local field `L` of characteristic
`p`: an automorphism `ε` of `L` such that each `ε x - x` is `s + (y ^ p - y)` for some `y` and some
`s` in a fixed finite set `S` is the identity, unless `p = 2` and the residue field is `𝔽₂`. The
errors `s` are bounded in valuation by an element of `insert 1 S` of largest valuation, which is
not `0`, so `LocalFieldReconstruction.eq_refl_of_forall_exists_pow_sub_vle` applies. -/
theorem eq_refl_of_forall_exists_mem_add_pow_sub (hk : p ≠ 2 ∨ 2 < Nat.card 𝓀[L])
    (ε : L ≃+* L) {S : Set L} (hS : S.Finite)
    (hε : ∀ x, ∃ s ∈ S, ∃ y, ε x - x = s + (y ^ p - y)) : ε = RingEquiv.refl L := by
  classical
  obtain ⟨c, -, hmax⟩ := Finset.exists_max_image (hS.insert 1).toFinset (valuation L)
    ⟨1, by simp⟩
  have hc : (1 : L) ≤ᵥ c := (valuation L).vle_iff_le.mpr (hmax 1 (by simp))
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact not_vle_one_zero hc
  refine eq_refl_of_forall_exists_pow_sub_vle p hk ε hc0 fun x ↦ ?_
  obtain ⟨s, hs, y, hy⟩ := hε x
  refine ⟨y, ?_⟩
  rw [hy, add_sub_cancel_right, (valuation L).vle_iff_le]
  exact hmax s (by simp [hs])

end LocalField

section Galois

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

/-- An automorphism `σ` of `AlgebraicClosure K` over `K` maps a normal subextension `N` onto
itself. -/
theorem apply_mem_iff_of_normal {K : Type*} [Field K]
    {N : IntermediateField K (AlgebraicClosure K)} [Normal K N]
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) {x : AlgebraicClosure K} :
    σ x ∈ N ↔ x ∈ N := by
  refine ⟨fun h ↦ ?_, fun h ↦ normal_iff_forall_map_le'.mp ‹_› σ ((mem_map _).mpr ⟨x, h, rfl⟩)⟩
  have h' : σ.symm (σ x) ∈ N :=
    normal_iff_forall_map_le'.mp ‹_› σ.symm ((mem_map _).mpr ⟨σ x, h, rfl⟩)
  rwa [AlgEquiv.symm_apply_apply] at h'

variable {K : Type*} [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]

/-- The elements `a` of `N'` of the form `w ^ p - w`, with `w` in an extension `M'` finite over
`K`, fall into finitely many classes modulo the `y ^ p - y` with `y ∈ N'`, for `N'` separable over
`K`. Each `τ` fixing `N'` moves a root `w` in `M'` of `Y ^ p - Y - a` by an element of the prime
field, which depends on `τ` only through its restriction to `M'`, so these displacements, as `τ`
varies, form one of finitely many functions. When they are the same function for `a` and `b`, the
difference of the roots is fixed by every `τ` fixing `N'`, and separable, so lies in `N'`, and
`a - b` is its image under `y ↦ y ^ p - y`. -/
theorem exists_finite_forall_exists_eq_add_pow_sub
    (N' M' : IntermediateField K (AlgebraicClosure K)) [Algebra.IsSeparable K N']
    [FiniteDimensional K M'] :
    ∃ S : Set N', S.Finite ∧ ∀ a : N', (∃ w ∈ M', w ^ p - w = a) →
      ∃ s ∈ S, ∃ y : N', a = s + (y ^ p - y) := by
  classical
  have hN' := le_separableClosure K (AlgebraicClosure K) N'
  have : Nonempty N' := ⟨0⟩
  -- the restrictions to `M'` of the automorphisms fixing `N'`: finitely many
  let Q : Set (M' →ₐ[K] AlgebraicClosure K) :=
    Set.range fun τ : N'.fixingSubgroup ↦ (τ.val : AlgebraicClosure K →ₐ[K] _).comp M'.val
  -- a root in `M'` of `Y ^ p - Y - a`, when there is one
  let w : N' → M' := fun a ↦
    if h : ∃ w : M', (w : AlgebraicClosure K) ^ p - w = a then h.choose else 0
  let V : Set N' := {a | ∃ w ∈ M', w ^ p - w = (a : AlgebraicClosure K)}
  have hw : ∀ a ∈ V, (w a : AlgebraicClosure K) ^ p - w a = a := by
    rintro a ⟨v, hv, hva⟩
    have h : ∃ w : M', (w : AlgebraicClosure K) ^ p - w = a := ⟨⟨v, hv⟩, hva⟩
    simp only [w, dite_eq_left h]
    exact h.choose_spec
  -- the displacements of the chosen root, which lie in the prime field
  let χ : N' → Q → AlgebraicClosure K := fun a φ ↦ φ.val (w a) - w a
  let T : Set (AlgebraicClosure K) := (fun n : ℕ ↦ (n : AlgebraicClosure K)) '' Set.Iio p
  have hχ : ∀ a ∈ V, ∀ φ, χ a φ ∈ T := by
    rintro a ha ⟨_, τ, rfl⟩
    have hτa : τ.val (a : AlgebraicClosure K) = a :=
      (mem_fixingSubgroup_iff _ _).mp τ.property a a.property
    have h : τ.val (w a : AlgebraicClosure K) ^ p - τ.val (w a) = a := by
      rw [← map_pow, ← map_sub, hw a ha, hτa]
    obtain ⟨n, hn⟩ := exists_natCast_eq_of_pow_eq_self p
      (a := τ.val (w a : AlgebraicClosure K) - w a) (by
        rw [sub_pow_char]
        linear_combination h - hw a ha)
    refine ⟨n % p, Nat.mod_lt n hp.out.pos, ?_⟩
    change ((n % p : ℕ) : AlgebraicClosure K) = τ.val (w a : AlgebraicClosure K) - w a
    rw [hn]
    exact (CharP.cast_eq_mod _ p n).symm
  have hfin : (χ '' V).Finite := by
    refine (Set.Finite.pi' fun _ : Q ↦
      (Set.finite_Iio p).image fun n : ℕ ↦ (n : AlgebraicClosure K)).subset ?_
    rintro _ ⟨a, ha, rfl⟩
    exact hχ a ha
  -- one representative for each function
  refine ⟨Function.invFunOn χ V '' (χ '' V), hfin.image _, fun a ha ↦ ?_⟩
  have hex : ∃ b ∈ V, χ b = χ a := ⟨a, ha, rfl⟩
  set s := Function.invFunOn χ V (χ a)
  have hsV : s ∈ V := Function.invFunOn_mem hex
  have hsχ : χ s = χ a := Function.invFunOn_eq hex
  have hu : ((w a : AlgebraicClosure K) - w s) ^ p - ((w a : AlgebraicClosure K) - w s) =
      a - s := by
    rw [sub_pow_char]
    linear_combination hw a ha - hw s hsV
  have huN : (w a : AlgebraicClosure K) - w s ∈ N' := by
    refine mem_of_forall_fixingSubgroup_apply_eq hN' ?_ fun τ hτ ↦ ?_
    · refine mem_separableClosure_of_pow_sub_self_mem p ?_
      rw [hu]
      exact hN' (sub_mem a.property s.property)
    · have h := congrFun hsχ ⟨_, ⟨τ, hτ⟩, rfl⟩
      change τ (w s : AlgebraicClosure K) - w s = τ (w a) - w a at h
      rw [map_sub]
      linear_combination -h
  refine ⟨s, ⟨χ a, ⟨a, ha, rfl⟩, rfl⟩, ⟨_, huN⟩, Subtype.ext ?_⟩
  change (a : AlgebraicClosure K) =
    s + (((w a : AlgebraicClosure K) - w s) ^ p - ((w a : AlgebraicClosure K) - w s))
  rw [hu]
  ring

end Galois

section Compatibility

variable {K₀ K₁ : Type*} [Field K₀] [Field K₁]

/-- `Θ` is Artin–Schreier compatible with `α` from `M` to `N'`: for every `σ` fixing `M`, and every
root `z` of an Artin–Schreier polynomial over `N'`, that is, with `z ^ p - z ∈ N'`, the conjugate of
`σ` by `Θ` agrees with `α σ` at `z`. The isomorphisms that the theorem for maximal pro-`p` quotients
yields have this property for `N' = correspondingField α M`, the subextension corresponding to `M`,
as the kernel of the maximal pro-`p` quotient of the absolute Galois group of `N'` fixes every such
`z`. -/
def IsASCompatible (p : ℕ) (α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁)
    (M : IntermediateField K₀ (AlgebraicClosure K₀))
    (N' : IntermediateField K₁ (AlgebraicClosure K₁))
    (Θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁) : Prop :=
  ∀ σ : Field.absoluteGaloisGroup K₀, σ ∈ M.fixingSubgroup →
    ∀ z : AlgebraicClosure K₁, z ^ p - z ∈ N' → Θ (galoisAut σ (Θ.symm z)) = galoisAut (α σ) z

variable (p : ℕ) [Fact p.Prime] [CharP K₀ p] [CharP K₁ p]
  (α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁)

/-- The rigidity statement: two isomorphisms `Θ₁`, `Θ₂` of algebraic closures that map `N` onto
`N'` and are Artin–Schreier compatible with `α` from `M ≥ N` to `N'` agree on `N`, provided that
`α` maps the fixing subgroup of `M` onto that of `M'`, finite and separable over `K₁`, that `N'` is
separable over `K₁`, and that Artin–Schreier rigidity with a finite error set holds on `N'`. -/
theorem eq_of_isASCompatible_of_le {N M : IntermediateField K₀ (AlgebraicClosure K₀)}
    {N' M' : IntermediateField K₁ (AlgebraicClosure K₁)} [Algebra.IsSeparable K₁ N']
    [FiniteDimensional K₁ M'] [Algebra.IsSeparable K₁ M'] (hNM : N ≤ M)
    (hfix : M.fixingSubgroup.map
      (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) = M'.fixingSubgroup)
    (hrig : ∀ ε : N' ≃+* N', ∀ S : Set N', S.Finite →
      (∀ x, ∃ s ∈ S, ∃ y, ε x - x = s + (y ^ p - y)) → ε = RingEquiv.refl N')
    {Θ₁ Θ₂ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁} (h₁ : ∀ x, x ∈ N ↔ Θ₁ x ∈ N')
    (h₂ : ∀ x, x ∈ N ↔ Θ₂ x ∈ N') (hΘ₁ : IsASCompatible p α M N' Θ₁)
    (hΘ₂ : IsASCompatible p α M N' Θ₂) : ∀ x ∈ N, Θ₁ x = Θ₂ x := by
  have hN' := le_separableClosure K₁ (AlgebraicClosure K₁) N'
  have hM' := le_separableClosure K₁ (AlgebraicClosure K₁) M'
  -- step 1: each `Θ₁ x - Θ₂ x` is `w ^ p - w` for some `w ∈ M'`
  have hdefect : ∀ x ∈ N, ∃ w ∈ M', w ^ p - w = Θ₁ x - Θ₂ x := by
    intro x hx
    obtain ⟨y, hy⟩ := exists_pow_sub_eq p x
    -- `α σ` moves `Θ y` as `σ` moves `y`, for `σ` fixing `M`
    have hmove : ∀ Θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁, (∀ x, x ∈ N ↔ Θ x ∈ N') →
        IsASCompatible p α M N' Θ → ∀ σ : Field.absoluteGaloisGroup K₀,
          σ ∈ M.fixingSubgroup → galoisAut (α σ) (Θ y) - Θ y = Θ (galoisAut σ y - y) := by
      intro Θ hΘN hΘ σ hσ
      have hz : Θ y ^ p - Θ y ∈ N' := by
        rw [← map_pow, ← map_sub, hy]
        exact (hΘN x).mp hx
      rw [← hΘ σ hσ _ hz, RingEquiv.symm_apply_apply, map_sub]
    -- and `σ` moves `y` by an element of the prime field, on which `Θ₁` and `Θ₂` agree
    have hprime : ∀ σ : Field.absoluteGaloisGroup K₀, σ ∈ M.fixingSubgroup →
        Θ₁ (galoisAut σ y - y) = Θ₂ (galoisAut σ y - y) := by
      intro σ hσ
      have hσx : galoisAut σ x = x := (mem_fixingSubgroup_iff _ _).mp hσ x (hNM hx)
      obtain ⟨n, hn⟩ := exists_natCast_eq_of_pow_eq_self p (a := galoisAut σ y - y) (by
        have h : galoisAut σ y ^ p - galoisAut σ y = x := by
          rw [← map_pow, ← map_sub, hy, hσx]
        rw [sub_pow_char]
        linear_combination h - hy)
      rw [hn, map_natCast, map_natCast]
    have hpow : (Θ₁ y - Θ₂ y) ^ p - (Θ₁ y - Θ₂ y) = Θ₁ x - Θ₂ x := by
      rw [← hy, map_sub, map_sub, map_pow, map_pow, sub_pow_char]
      ring
    refine ⟨Θ₁ y - Θ₂ y, mem_of_forall_fixingSubgroup_apply_eq hM' ?_ fun τ hτ ↦ ?_, hpow⟩
    · refine mem_separableClosure_of_pow_sub_self_mem p (hN' ?_)
      rw [hpow]
      exact sub_mem ((h₁ x).mp hx) ((h₂ x).mp hx)
    · obtain ⟨σ, hσ, rfl⟩ := hfix.ge hτ
      have e₁ := hmove Θ₁ h₁ hΘ₁ σ hσ
      have e₂ := hmove Θ₂ h₂ hΘ₂ σ hσ
      rw [hprime σ hσ] at e₁
      change galoisAut (α σ) (Θ₁ y - Θ₂ y) = Θ₁ y - Θ₂ y
      rw [map_sub]
      linear_combination e₁ - e₂
  -- step 2: these differences fall into finitely many classes
  obtain ⟨S, hSfin, hS⟩ := exists_finite_forall_exists_eq_add_pow_sub p N' M'
  -- step 3: rigidity, for `Θ₂⁻¹` followed by `Θ₁`, as an automorphism of `N'`
  let e₁ : N ≃+* N' := Θ₁.restrict N N' h₁
  let e₂ : N ≃+* N' := Θ₂.restrict N N' h₂
  have hε : e₂.symm.trans e₁ = RingEquiv.refl N' := by
    refine hrig _ S hSfin fun x' ↦ hS _ ?_
    obtain ⟨w, hw, hwx⟩ := hdefect _ (e₂.symm x').property
    refine ⟨w, hw, hwx.trans ?_⟩
    have h : (x' : AlgebraicClosure K₁) = Θ₂ (e₂.symm x') :=
      congrArg Subtype.val (e₂.apply_symm_apply x').symm
    change _ = ((e₁ (e₂.symm x') : N') : AlgebraicClosure K₁) - x'
    rw [h]
    rfl
  intro x hx
  have h := congrArg (fun ε : N' ≃+* N' ↦ ((ε (e₂ ⟨x, hx⟩) : N') : AlgebraicClosure K₁)) hε
  simp only [RingEquiv.trans_apply, RingEquiv.symm_apply_apply, RingEquiv.refl_apply] at h
  exact h

/-- **Uniqueness**: two isomorphisms of algebraic closures that map `N` onto `N'` and are
Artin–Schreier compatible with `α` from `N` to `N'` agree on `N`, provided that `α` maps the fixing
subgroup of `N` onto that of `N'`, finite and separable over `K₁`, and that Artin–Schreier rigidity
with a finite error set holds on `N'`. -/
theorem eq_of_isASCompatible {N : IntermediateField K₀ (AlgebraicClosure K₀)}
    {N' : IntermediateField K₁ (AlgebraicClosure K₁)} [FiniteDimensional K₁ N']
    [Algebra.IsSeparable K₁ N']
    (hfix : N.fixingSubgroup.map
      (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) = N'.fixingSubgroup)
    (hrig : ∀ ε : N' ≃+* N', ∀ S : Set N', S.Finite →
      (∀ x, ∃ s ∈ S, ∃ y, ε x - x = s + (y ^ p - y)) → ε = RingEquiv.refl N')
    {Θ₁ Θ₂ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁} (h₁ : ∀ x, x ∈ N ↔ Θ₁ x ∈ N')
    (h₂ : ∀ x, x ∈ N ↔ Θ₂ x ∈ N') (hΘ₁ : IsASCompatible p α N N' Θ₁)
    (hΘ₂ : IsASCompatible p α N N' Θ₂) : ∀ x ∈ N, Θ₁ x = Θ₂ x :=
  eq_of_isASCompatible_of_le p α le_rfl hfix hrig h₁ h₂ hΘ₁ hΘ₂

/-- **Equivariance**: an isomorphism `Θ` of algebraic closures that maps `N` onto `N'` and is
Artin–Schreier compatible with `α` from `N` to `N'` carries `galoisAut τ` to `galoisAut (α τ)` on
`N`, for every `τ`, when `N` is normal and `N'` finite Galois, under the hypotheses of
`LocalFieldReconstruction.eq_of_isASCompatible`. The conjugate of `Θ` by `τ` and `α τ` again maps
`N` onto `N'` and is compatible from `N` to `N'`, since `N`, `N'` and the fixing subgroup of `N` are
stable under conjugation, so it agrees with `Θ` on `N` by uniqueness. -/
theorem apply_galoisAut_of_isASCompatible {N : IntermediateField K₀ (AlgebraicClosure K₀)}
    {N' : IntermediateField K₁ (AlgebraicClosure K₁)} [Normal K₀ N] [FiniteDimensional K₁ N']
    [IsGalois K₁ N']
    (hfix : N.fixingSubgroup.map
      (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) = N'.fixingSubgroup)
    (hrig : ∀ ε : N' ≃+* N', ∀ S : Set N', S.Finite →
      (∀ x, ∃ s ∈ S, ∃ y, ε x - x = s + (y ^ p - y)) → ε = RingEquiv.refl N')
    {Θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁} (hΘN : ∀ x, x ∈ N ↔ Θ x ∈ N')
    (hΘ : IsASCompatible p α N N' Θ) (τ : Field.absoluteGaloisGroup K₀)
    {x : AlgebraicClosure K₀} (hx : x ∈ N) : Θ (galoisAut τ x) = galoisAut (α τ) (Θ x) := by
  -- the conjugate of `Θ` by `τ` and `α τ`
  let Θ' : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁ :=
    ((galoisAut τ).symm.toRingEquiv.trans Θ).trans (galoisAut (α τ)).toRingEquiv
  have hΘ'_apply (u : AlgebraicClosure K₀) :
      Θ' u = galoisAut (α τ) (Θ ((galoisAut τ).symm u)) :=
    rfl
  have hΘ'_symm_apply (z : AlgebraicClosure K₁) :
      Θ'.symm z = galoisAut τ (Θ.symm ((galoisAut (α τ)).symm z)) :=
    rfl
  have hΘ'N : ∀ u, u ∈ N ↔ Θ' u ∈ N' := by
    intro u
    rw [hΘ'_apply, apply_mem_iff_of_normal, ← hΘN, apply_mem_iff_of_normal]
  have hΘ' : IsASCompatible p α N N' Θ' := by
    intro σ hσ z hz
    have hnormal : N.fixingSubgroup.Normal := N.restrictNormalHom_ker ▸ MonoidHom.normal_ker _
    have hσ' : τ⁻¹ * σ * τ ∈ N.fixingSubgroup := hnormal.conj_mem' σ hσ τ
    have hz' : (galoisAut (α τ)).symm z ^ p - (galoisAut (α τ)).symm z ∈ N' := by
      rw [← map_pow, ← map_sub, apply_mem_iff_of_normal]
      exact hz
    have h := hΘ _ hσ' _ hz'
    rw [map_mul, map_mul, map_inv] at h
    change Θ ((galoisAut τ).symm (galoisAut σ (galoisAut τ
      (Θ.symm ((galoisAut (α τ)).symm z))))) = (galoisAut (α τ)).symm (galoisAut (α σ)
        (galoisAut (α τ) ((galoisAut (α τ)).symm z))) at h
    rw [AlgEquiv.apply_symm_apply] at h
    rw [hΘ'_symm_apply, hΘ'_apply, h, AlgEquiv.apply_symm_apply]
  have h := eq_of_isASCompatible p α hfix hrig hΘ'N hΘN hΘ' hΘ (galoisAut τ x)
    ((apply_mem_iff_of_normal _).mpr hx)
  rw [hΘ'_apply, AlgEquiv.symm_apply_apply] at h
  exact h.symm

/-- Under the hypotheses of `LocalFieldReconstruction.apply_galoisAut_of_isASCompatible`, `Θ` maps
`K₀` into `K₁`: the image of an element of `K₀` is separable, lying in `N'`, and fixed by every
`α τ`, so by the whole absolute Galois group of `K₁`. -/
theorem apply_algebraMap_mem_range_of_isASCompatible
    {N : IntermediateField K₀ (AlgebraicClosure K₀)}
    {N' : IntermediateField K₁ (AlgebraicClosure K₁)} [Normal K₀ N] [FiniteDimensional K₁ N']
    [IsGalois K₁ N']
    (hfix : N.fixingSubgroup.map
      (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) = N'.fixingSubgroup)
    (hrig : ∀ ε : N' ≃+* N', ∀ S : Set N', S.Finite →
      (∀ x, ∃ s ∈ S, ∃ y, ε x - x = s + (y ^ p - y)) → ε = RingEquiv.refl N')
    {Θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁} (hΘN : ∀ x, x ∈ N ↔ Θ x ∈ N')
    (hΘ : IsASCompatible p α N N' Θ) (a : K₀) :
    Θ (algebraMap K₀ _ a) ∈ Set.range (algebraMap K₁ (AlgebraicClosure K₁)) := by
  refine mem_range_of_forall_galoisAut_apply_eq
    (le_separableClosure K₁ _ N' ((hΘN _).mp (IntermediateField.algebraMap_mem N a))) fun ρ ↦ ?_
  obtain ⟨τ, rfl⟩ := α.surjective ρ
  rw [← apply_galoisAut_of_isASCompatible p α hfix hrig hΘN hΘ τ
    (IntermediateField.algebraMap_mem N a)]
  exact congrArg Θ ((galoisAut τ).commutes a)

/-- Under the hypotheses of `LocalFieldReconstruction.apply_galoisAut_of_isASCompatible`, with `N`
separable, `Θ.symm` maps `K₁` into `K₀`: the image of an element of `K₁` lies in `N`, as `K₁` lies
in `N'`, and is fixed by every `galoisAut τ`, which `Θ` carries to `galoisAut (α τ)`, fixing `K₁`.
With `LocalFieldReconstruction.apply_algebraMap_mem_range_of_isASCompatible`, `Θ` thus restricts to
an isomorphism of `K₀` onto `K₁`. -/
theorem symm_apply_algebraMap_mem_range_of_isASCompatible
    {N : IntermediateField K₀ (AlgebraicClosure K₀)}
    {N' : IntermediateField K₁ (AlgebraicClosure K₁)} [Normal K₀ N] [Algebra.IsSeparable K₀ N]
    [FiniteDimensional K₁ N'] [IsGalois K₁ N']
    (hfix : N.fixingSubgroup.map
      (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) = N'.fixingSubgroup)
    (hrig : ∀ ε : N' ≃+* N', ∀ S : Set N', S.Finite →
      (∀ x, ∃ s ∈ S, ∃ y, ε x - x = s + (y ^ p - y)) → ε = RingEquiv.refl N')
    {Θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁} (hΘN : ∀ x, x ∈ N ↔ Θ x ∈ N')
    (hΘ : IsASCompatible p α N N' Θ) (b : K₁) :
    Θ.symm (algebraMap K₁ _ b) ∈ Set.range (algebraMap K₀ (AlgebraicClosure K₀)) := by
  have hx : Θ.symm (algebraMap K₁ _ b) ∈ N := by
    rw [hΘN, RingEquiv.apply_symm_apply]
    exact IntermediateField.algebraMap_mem N' b
  refine mem_range_of_forall_galoisAut_apply_eq (le_separableClosure K₀ _ N hx) fun τ ↦
    Θ.injective ?_
  rw [apply_galoisAut_of_isASCompatible p α hfix hrig hΘN hΘ τ hx, RingEquiv.apply_symm_apply]
  exact (galoisAut (α τ)).commutes b

/-- **Compatibility**, first half: for `N ≤ M` and `N' ≤ M'`, an isomorphism `Θ` of algebraic
closures that maps `M` onto `M'` and is Artin–Schreier compatible with `α` from `M` to `M'` maps `N`
onto `N'`, when `α` maps the fixing subgroups of `N` and `M` onto those of `N'` and `M'`, `M` and
`M'` are finite Galois, and Artin–Schreier rigidity with a finite error set holds on `M'`. By
equivariance, `x ∈ M` is fixed by `τ` exactly when `Θ x` is fixed by `α τ`, and both sides consist
of separable elements, so of the elements fixed by the fixing subgroups. -/
theorem mem_iff_of_isASCompatible_of_le {N M : IntermediateField K₀ (AlgebraicClosure K₀)}
    {N' M' : IntermediateField K₁ (AlgebraicClosure K₁)} [IsGalois K₀ M]
    [FiniteDimensional K₁ M'] [IsGalois K₁ M'] (hNM : N ≤ M) (hNM' : N' ≤ M')
    (hfixN : N.fixingSubgroup.map
      (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) = N'.fixingSubgroup)
    (hfixM : M.fixingSubgroup.map
      (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) = M'.fixingSubgroup)
    (hrigM : ∀ ε : M' ≃+* M', ∀ S : Set M', S.Finite →
      (∀ x, ∃ s ∈ S, ∃ y, ε x - x = s + (y ^ p - y)) → ε = RingEquiv.refl M')
    {Θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁} (hΘM : ∀ x, x ∈ M ↔ Θ x ∈ M')
    (hΘ : IsASCompatible p α M M' Θ) : ∀ x, x ∈ N ↔ Θ x ∈ N' := by
  have hN : N ≤ separableClosure K₀ _ := hNM.trans (le_separableClosure K₀ _ M)
  have hN' : N' ≤ separableClosure K₁ _ := hNM'.trans (le_separableClosure K₁ _ M')
  intro x
  constructor
  · intro hx
    refine mem_of_forall_fixingSubgroup_apply_eq hN'
      (le_separableClosure K₁ _ M' ((hΘM x).mp (hNM hx))) fun ρ hρ ↦ ?_
    obtain ⟨τ, hτ, rfl⟩ := hfixN.ge hρ
    have hτx : galoisAut τ x = x := (mem_fixingSubgroup_iff _ _).mp hτ x hx
    have h := apply_galoisAut_of_isASCompatible p α hfixM hrigM hΘM hΘ τ (hNM hx)
    rw [hτx] at h
    exact h.symm
  · intro hx
    have hxM : x ∈ M := (hΘM x).mpr (hNM' hx)
    refine mem_of_forall_fixingSubgroup_apply_eq hN (le_separableClosure K₀ _ M hxM)
      fun τ hτ ↦ Θ.injective ?_
    have hατ : α τ ∈ N'.fixingSubgroup := hfixN.le ⟨τ, hτ, rfl⟩
    change Θ (galoisAut τ x) = Θ x
    rw [apply_galoisAut_of_isASCompatible p α hfixM hrigM hΘM hΘ τ hxM]
    exact (mem_fixingSubgroup_iff _ _).mp hατ _ hx

/-- **Compatibility**: for `N ≤ M` and `N' ≤ M'`, an isomorphism `ΘM` of algebraic closures that
maps `M` onto `M'` and is Artin–Schreier compatible with `α` from `M` to `M'` agrees on `N` with an
isomorphism `ΘN` that maps `N` onto `N'` and is compatible from `N` to `N'`, when `α` maps the
fixing subgroups of `N` and `M` onto those of `N'` and `M'`, `M` and `M'` are finite Galois, and
Artin–Schreier rigidity with a finite error set holds on `N'` and `M'`. Both are compatible from
`M` to `N'`, and map `N` onto `N'` (`LocalFieldReconstruction.mem_iff_of_isASCompatible_of_le`), so
`LocalFieldReconstruction.eq_of_isASCompatible_of_le` applies. -/
theorem eq_of_isASCompatible_of_le_of_le {N M : IntermediateField K₀ (AlgebraicClosure K₀)}
    {N' M' : IntermediateField K₁ (AlgebraicClosure K₁)} [IsGalois K₀ M]
    [FiniteDimensional K₁ M'] [IsGalois K₁ M'] (hNM : N ≤ M) (hNM' : N' ≤ M')
    (hfixN : N.fixingSubgroup.map
      (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) = N'.fixingSubgroup)
    (hfixM : M.fixingSubgroup.map
      (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) = M'.fixingSubgroup)
    (hrigN : ∀ ε : N' ≃+* N', ∀ S : Set N', S.Finite →
      (∀ x, ∃ s ∈ S, ∃ y, ε x - x = s + (y ^ p - y)) → ε = RingEquiv.refl N')
    (hrigM : ∀ ε : M' ≃+* M', ∀ S : Set M', S.Finite →
      (∀ x, ∃ s ∈ S, ∃ y, ε x - x = s + (y ^ p - y)) → ε = RingEquiv.refl M')
    {ΘN ΘM : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁} (hΘNN : ∀ x, x ∈ N ↔ ΘN x ∈ N')
    (hΘN : IsASCompatible p α N N' ΘN) (hΘMM : ∀ x, x ∈ M ↔ ΘM x ∈ M')
    (hΘM : IsASCompatible p α M M' ΘM) : ∀ x ∈ N, ΘM x = ΘN x := by
  have : Algebra.IsSeparable K₁ N' := (le_separableClosure_iff K₁ _ N').mp
    (hNM'.trans (le_separableClosure K₁ _ M'))
  exact eq_of_isASCompatible_of_le p α hNM hfixM hrigN
    (mem_iff_of_isASCompatible_of_le p α hNM hNM' hfixN hfixM hrigM hΘMM hΘM) hΘNN
    (fun σ hσ z hz ↦ hΘM σ hσ z (hNM' hz))
    (fun σ hσ z hz ↦ hΘN σ (fixingSubgroup_le hNM hσ) z hz)

end Compatibility

end LocalFieldReconstruction
