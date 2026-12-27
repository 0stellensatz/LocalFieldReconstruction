module

public import Mathlib
public import TauCeti.FieldTheory.ArtinSchreier.Basic
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
public import TauCeti.FieldTheory.GaloisCohomology.AdditiveHilbert90
public import TauCeti.Topology.Algebra.ContinuousZModDual
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
public import LocalFieldReconstruction.EqualChar.ArtinSchreier.NormalForm
public import LocalFieldReconstruction.EqualChar.Reduction.Compatibility
public import LocalFieldReconstruction.EqualChar.Reduction.MaximalPExtensionTransport

/-!
# The Artin–Schreier pairing

Let `F` be a field of characteristic `p`. For `x : F`, an element `σ` of the absolute Galois group
`Field.absoluteGaloisGroup F` moves each solution `z` of `z ^ p - z = algebraMap F _ x` in
`AlgebraicClosure F` by an element of the prime field, the same for every solution:
`galoisAut σ z = z + ZMod.cast (artinSchreierCharacter p x σ).toAdd`. This defines the
Artin–Schreier character `artinSchreierCharacter p x`, a continuous homomorphism to
`Multiplicative (ZMod p)`, additive in `x`, and trivial exactly when `x` lies in the image
`artinSchreierRange F p` of the Artin–Schreier map. Its value `artinSchreierPairing p x σ` is the
Artin–Schreier pairing of `x` and `σ`.

The characters descend to an isomorphism `artinSchreierDualEquiv p` of `ArtinSchreierQuotient F p`
onto the continuous `ZMod p`-dual `TauCeti.continuousZModDual p (Field.absoluteGaloisGroup F)`: the
Artin–Schreier duality ([Serre 1979, Chap. X, §3][Serre1979]), which is the case of Witt vectors of
length one of the Witt–Artin–Schreier identification ([Abrashkin 2010, §1.3][Abrashkin2010]). It is
injective by Galois descent, and surjective by the additive Hilbert 90.

The pairing is natural. Conjugation by an isomorphism `θ` of algebraic closures extending a field
isomorphism `f` carries the character of `x` to that of `f x`
([Abrashkin 2010, §2.1][Abrashkin2010]), and the embedding `absoluteGaloisGroupIncl N` of the
absolute Galois group of an intermediate field `N` pulls the character of `x` back to that of
`algebraMap K N x`.

## Main definitions

* `LocalFieldReconstruction.artinSchreierRoot p x`: a chosen solution `z` of
  `z ^ p - z = algebraMap F _ x` in `AlgebraicClosure F`.
* `LocalFieldReconstruction.artinSchreierCharacter p x`,
  `LocalFieldReconstruction.artinSchreierContCharacter p x`: the Artin–Schreier character of `x`, as
  a homomorphism and as a continuous homomorphism.
* `LocalFieldReconstruction.artinSchreierPairing p x σ`: its value at `σ`, in `ZMod p`.
* `LocalFieldReconstruction.artinSchreierDualMap p`,
  `LocalFieldReconstruction.artinSchreierDualEquiv p`: the pairing as a `ZMod p`-linear map, and as
  an isomorphism, from `ArtinSchreierQuotient F p` to the continuous dual of
  `Field.absoluteGaloisGroup F`.

## Main statements

* `LocalFieldReconstruction.galoisAut_apply_eq_add`: `σ` moves every solution `z` by the value of
  the character.
* `LocalFieldReconstruction.artinSchreierCharacter_eq_one_iff`,
  `LocalFieldReconstruction.ker_artinSchreierCharacter`: the kernel of the character is the
  stabilizer of a solution.
* `LocalFieldReconstruction.artinSchreierCharacter_add`,
  `LocalFieldReconstruction.artinSchreierCharacter_pow_sub_self`: the character is additive in `x`
  and trivial on `y ^ p - y`.
* `LocalFieldReconstruction.mem_artinSchreierRange_of_forall_galoisAut_eq`,
  `LocalFieldReconstruction.artinSchreierDualMap_injective`: Galois descent.
* `LocalFieldReconstruction.exists_artinSchreierCharacter_eq`,
  `LocalFieldReconstruction.artinSchreierDualMap_surjective`: every continuous character is an
  Artin–Schreier character.
* `LocalFieldReconstruction.artinSchreierCharacter_conjugate`,
  `LocalFieldReconstruction.artinSchreierDualMap_mapEquiv`: naturality in field isomorphisms.
* `LocalFieldReconstruction.artinSchreierCharacter_absoluteGaloisGroupIncl`,
  `LocalFieldReconstruction.artinSchreierDualMap_comp_map_algebraMap`: naturality in restriction to
  an intermediate field.

## Implementation notes

* The character is Tau Ceti's `TauCeti.ArtinSchreier.translationHom` for
  `Gal(AlgebraicClosure F/F)`, at the chosen solution `artinSchreierRoot p x`. It does not depend on
  the solution (`TauCeti.ArtinSchreier.translationHom_eq_of_same_u`), so every statement is made for
  an arbitrary solution `z` with `hz : z ^ p - z = algebraMap F _ x`, and the chosen one appears in
  the definition only.
* Surjectivity goes through `SeparableClosure F`, compared with `Field.absoluteGaloisGroup F` by
  `TauCeti.absoluteGaloisGroupRestrictEquiv F`: the additive Hilbert 90,
  `TauCeti.isCoboundary₁_of_isCocycle₁_of_isLocallyConstant`, needs a Galois extension, and
  `AlgebraicClosure F` is not one over `F` when `F` is imperfect.
* `Field.absoluteGaloisGroup F` acts on `AlgebraicClosure F` through `galoisAut`. No
  `MulSemiringAction` instance is declared here.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
* [Serre1979] J.-P. Serre, *Local Fields*, translated by M. J. Greenberg, Graduate Texts in
  Mathematics **67**, Springer, New York (1979).
-/

@[expose] public section

noncomputable section

namespace LocalFieldReconstruction

open TauCeti

/-! ## The Artin–Schreier character -/

section Character

variable {F : Type*} [Field F] (p : ℕ) [hp : Fact p.Prime] [CharP F p]

omit hp in
/-- `ZMod.cast` is injective in characteristic `p`. -/
private theorem zmodCast_injective (R : Type*) [Ring R] [CharP R p] :
    Function.Injective (ZMod.cast : ZMod p → R) := fun a b h ↦
  ZMod.castHom_injective R (by simpa only [ZMod.castHom_apply] using h)

/-- A ring homomorphism fixes the image of `ZMod p`. -/
private theorem map_zmodCast {R S G : Type*} [Ring R] [Ring S] [FunLike G R S]
    [RingHomClass G R S] (φ : G) (c : ZMod p) : φ (ZMod.cast c) = ZMod.cast c := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [ZMod.cast_eq_val, ZMod.cast_eq_val, map_natCast]

omit [CharP F p] in
/-- A solution `z` of `z ^ p - z = algebraMap F _ x` in `AlgebraicClosure F`, chosen once and for
all. -/
def artinSchreierRoot (x : F) : AlgebraicClosure F :=
  (exists_pow_sub_eq p (algebraMap F (AlgebraicClosure F) x)).choose

omit [CharP F p] in
/-- `artinSchreierRoot p x` is a solution `z` of `z ^ p - z = algebraMap F _ x`. -/
theorem artinSchreierRoot_spec (x : F) :
    artinSchreierRoot p x ^ p - artinSchreierRoot p x = algebraMap F (AlgebraicClosure F) x :=
  (exists_pow_sub_eq p (algebraMap F (AlgebraicClosure F) x)).choose_spec

/-- The **Artin–Schreier character** of `x : F`: `σ` goes to the element of the prime field by which
it moves the solutions `z` of `z ^ p - z = algebraMap F _ x` in `AlgebraicClosure F`
(`LocalFieldReconstruction.galoisAut_apply_eq_add`). -/
def artinSchreierCharacter (x : F) : Field.absoluteGaloisGroup F →* Multiplicative (ZMod p) :=
  TauCeti.ArtinSchreier.translationHom (artinSchreierRoot_spec p x)

/-- Every `σ` moves every solution `z` of `z ^ p - z = algebraMap F _ x` by the value at `σ` of the
Artin–Schreier character of `x`. -/
theorem galoisAut_apply_eq_add {x : F} {z : AlgebraicClosure F}
    (hz : z ^ p - z = algebraMap F _ x) (σ : Field.absoluteGaloisGroup F) :
    galoisAut σ z = z + ZMod.cast (artinSchreierCharacter p x σ).toAdd := by
  rw [artinSchreierCharacter,
    TauCeti.ArtinSchreier.translationHom_eq_of_same_u (artinSchreierRoot_spec p x) hz]
  exact TauCeti.ArtinSchreier.aut_apply_eq_add_translationHom hz σ

/-- The Artin–Schreier character of `x` is trivial at `σ` exactly when `σ` fixes a solution `z` of
`z ^ p - z = algebraMap F _ x`. -/
theorem artinSchreierCharacter_eq_one_iff {x : F} {z : AlgebraicClosure F}
    (hz : z ^ p - z = algebraMap F _ x) (σ : Field.absoluteGaloisGroup F) :
    artinSchreierCharacter p x σ = 1 ↔ galoisAut σ z = z := by
  rw [galoisAut_apply_eq_add p hz σ, add_eq_left, ← ZMod.cast_zero (n := p),
    (zmodCast_injective p _).eq_iff, toAdd_eq_zero]

/-- The kernel of the Artin–Schreier character of `x` is the stabilizer of a solution `z` of
`z ^ p - z = algebraMap F _ x`. -/
theorem ker_artinSchreierCharacter {x : F} {z : AlgebraicClosure F}
    (hz : z ^ p - z = algebraMap F _ x) :
    (artinSchreierCharacter p x).ker = galoisStabilizer z :=
  Subgroup.ext fun σ ↦ MonoidHom.mem_ker.trans
    ((artinSchreierCharacter_eq_one_iff p hz σ).trans mem_galoisStabilizer.symm)

/-- The Artin–Schreier character is additive in `x`: the sum of solutions for `x` and `x'` is a
solution for `x + x'`. -/
theorem artinSchreierCharacter_add (x x' : F) :
    artinSchreierCharacter p (x + x') =
      artinSchreierCharacter p x * artinSchreierCharacter p x' := by
  obtain ⟨z, hz⟩ : ∃ z, z ^ p - z = algebraMap F (AlgebraicClosure F) x :=
    ⟨_, artinSchreierRoot_spec p x⟩
  obtain ⟨z', hz'⟩ : ∃ z', z' ^ p - z' = algebraMap F (AlgebraicClosure F) x' :=
    ⟨_, artinSchreierRoot_spec p x'⟩
  have hzz : (z + z') ^ p - (z + z') = algebraMap F _ (x + x') := by
    rw [add_pow_char, map_add, ← hz, ← hz']
    ring
  refine MonoidHom.ext fun σ ↦ Multiplicative.toAdd.injective
    (zmodCast_injective p (AlgebraicClosure F) ?_)
  have h := galoisAut_apply_eq_add p hzz σ
  rw [map_add, galoisAut_apply_eq_add p hz σ, galoisAut_apply_eq_add p hz' σ] at h
  rw [MonoidHom.mul_apply, toAdd_mul, ZMod.cast_add']
  linear_combination -h

/-- The Artin–Schreier character of `y ^ p - y` is trivial: every `σ` fixes the solution
`algebraMap F _ y`. -/
theorem artinSchreierCharacter_pow_sub_self (y : F) :
    artinSchreierCharacter p (y ^ p - y) = 1 := by
  have hy : algebraMap F (AlgebraicClosure F) y ^ p - algebraMap F _ y =
      algebraMap F _ (y ^ p - y) := by
    rw [map_sub, map_pow]
  exact MonoidHom.ext fun σ ↦
    (artinSchreierCharacter_eq_one_iff p hy σ).2 ((galoisAut σ).commutes y)

/-- The Artin–Schreier character of `0` is trivial. -/
@[simp]
theorem artinSchreierCharacter_zero : artinSchreierCharacter p (0 : F) = 1 := by
  simpa [zero_pow hp.out.ne_zero] using artinSchreierCharacter_pow_sub_self p (0 : F)

/-- The Artin–Schreier character of `-x` is the inverse of that of `x`. -/
theorem artinSchreierCharacter_neg (x : F) :
    artinSchreierCharacter p (-x) = (artinSchreierCharacter p x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by
    rw [← artinSchreierCharacter_add, neg_add_cancel, artinSchreierCharacter_zero])

/-- The Artin–Schreier character is continuous: its kernel is the stabilizer of a solution, which is
open. -/
theorem continuous_artinSchreierCharacter (x : F) : Continuous (artinSchreierCharacter p x) := by
  rw [MonoidHom.continuous_iff_isOpen_ker,
    ker_artinSchreierCharacter p (artinSchreierRoot_spec p x)]
  exact isOpen_galoisStabilizer _

/-- The Artin–Schreier character of `x`, as a continuous homomorphism. -/
def artinSchreierContCharacter (x : F) :
    Field.absoluteGaloisGroup F →ₜ* Multiplicative (ZMod p) where
  toMonoidHom := artinSchreierCharacter p x
  continuous_toFun := continuous_artinSchreierCharacter p x

/-- `artinSchreierContCharacter p x` has the values of `artinSchreierCharacter p x`. -/
@[simp]
theorem artinSchreierContCharacter_apply (x : F) (σ : Field.absoluteGaloisGroup F) :
    artinSchreierContCharacter p x σ = artinSchreierCharacter p x σ :=
  rfl

/-- The **Artin–Schreier pairing** of `x : F` and `σ`: the element of `ZMod p` by which `σ` moves
the solutions `z` of `z ^ p - z = algebraMap F _ x`. -/
def artinSchreierPairing (x : F) (σ : Field.absoluteGaloisGroup F) : ZMod p :=
  (artinSchreierCharacter p x σ).toAdd

/-- Every `σ` moves every solution `z` of `z ^ p - z = algebraMap F _ x` by the Artin–Schreier
pairing of `x` and `σ`. -/
theorem galoisAut_apply_eq_add_artinSchreierPairing {x : F} {z : AlgebraicClosure F}
    (hz : z ^ p - z = algebraMap F _ x) (σ : Field.absoluteGaloisGroup F) :
    galoisAut σ z = z + ZMod.cast (artinSchreierPairing p x σ) :=
  galoisAut_apply_eq_add p hz σ

end Character

/-! ## Artin–Schreier duality -/

section Duality

variable {F : Type*} [Field F] (p : ℕ) [hp : Fact p.Prime] [CharP F p]

/-- The Artin–Schreier characters, as an additive map from `F` to the continuous `ZMod p`-dual of
`Field.absoluteGaloisGroup F`. -/
def artinSchreierDualHom : F →+ continuousZModDual p (Field.absoluteGaloisGroup F) :=
  AddMonoidHom.mk' (fun x ↦ Additive.ofMul (artinSchreierContCharacter p x)) fun x x' ↦
    Additive.toMul.injective <| ContinuousMonoidHom.ext fun σ ↦ by
      simp [toMul_add, artinSchreierCharacter_add]

/-- The additive map `artinSchreierDualHom p` sends `x` to the continuous Artin–Schreier character
of `x`. -/
@[simp]
theorem artinSchreierDualHom_apply (x : F) :
    artinSchreierDualHom p x = Additive.ofMul (artinSchreierContCharacter p x) :=
  rfl

/-- The Artin–Schreier pairing, as a `ZMod p`-linear map from `ArtinSchreierQuotient F p` to the
continuous `ZMod p`-dual of `Field.absoluteGaloisGroup F`. -/
def artinSchreierDualMap :
    ArtinSchreierQuotient F p →ₗ[ZMod p] continuousZModDual p (Field.absoluteGaloisGroup F) :=
  (ArtinSchreierQuotient.lift p (artinSchreierDualHom p) fun y ↦
    Additive.toMul.injective <| ContinuousMonoidHom.ext fun σ ↦ by
      simp [artinSchreierCharacter_pow_sub_self]).toZModLinearMap p

/-- `artinSchreierDualMap p` sends the class of `x` to the continuous Artin–Schreier character of
`x`. -/
@[simp]
theorem artinSchreierDualMap_mk (x : F) :
    artinSchreierDualMap p (ArtinSchreierQuotient.mk p x) =
      Additive.ofMul (artinSchreierContCharacter p x) :=
  rfl

/-- The image of the class of `x` under `artinSchreierDualMap p` takes the values of the
Artin–Schreier character of `x`. -/
theorem artinSchreierDualMap_mk_apply (x : F) (σ : Field.absoluteGaloisGroup F) :
    Additive.toMul (artinSchreierDualMap p (ArtinSchreierQuotient.mk p x)) σ =
      artinSchreierCharacter p x σ :=
  rfl

/-- **Galois descent** for Artin–Schreier equations: if every `σ` fixes a solution `z` of
`z ^ p - z = algebraMap F _ x`, then `x` is of the form `y ^ p - y`. Indeed `z` is separable, so
lies in `F`. -/
theorem mem_artinSchreierRange_of_forall_galoisAut_eq {x : F} {z : AlgebraicClosure F}
    (hz : z ^ p - z = algebraMap F _ x)
    (h : ∀ σ : Field.absoluteGaloisGroup F, galoisAut σ z = z) : x ∈ artinSchreierRange F p := by
  obtain ⟨a, ha⟩ :=
    mem_range_of_forall_galoisAut_apply_eq (mem_separableClosure_of_pow_sub_self p hz) h
  refine mem_artinSchreierRange.2 ⟨a, (algebraMap F (AlgebraicClosure F)).injective ?_⟩
  rw [map_sub, map_pow, ha, hz]

/-- The Artin–Schreier character of `x` is trivial exactly when `x` is of the form `y ^ p - y`. -/
theorem artinSchreierCharacter_eq_one_iff_mem_artinSchreierRange {x : F} :
    artinSchreierCharacter p x = 1 ↔ x ∈ artinSchreierRange F p := by
  refine ⟨fun h ↦ mem_artinSchreierRange_of_forall_galoisAut_eq p (artinSchreierRoot_spec p x)
    fun σ ↦ (artinSchreierCharacter_eq_one_iff p (artinSchreierRoot_spec p x) σ).1
      (DFunLike.congr_fun h σ), fun h ↦ ?_⟩
  obtain ⟨y, rfl⟩ := mem_artinSchreierRange.1 h
  exact artinSchreierCharacter_pow_sub_self p y

/-- The Artin–Schreier pairing is nondegenerate on `ArtinSchreierQuotient F p`: a class whose
character is trivial vanishes. -/
theorem artinSchreierDualMap_injective : Function.Injective (artinSchreierDualMap (F := F) p) := by
  refine (injective_iff_map_eq_zero (artinSchreierDualMap p)).2 fun q hq ↦ ?_
  obtain ⟨x, rfl⟩ := ArtinSchreierQuotient.mk_surjective p q
  refine (ArtinSchreierQuotient.mk_eq_zero_iff p).2
    ((artinSchreierCharacter_eq_one_iff_mem_artinSchreierRange p).1 (MonoidHom.ext fun σ ↦ ?_))
  have h := DFunLike.congr_fun (congrArg Additive.toMul hq) σ
  rw [artinSchreierDualMap_mk_apply, toMul_zero] at h
  exact h

/-- Every continuous character of `Field.absoluteGaloisGroup F` with values in `ZMod p` is the
Artin–Schreier character of some `x : F`, by the additive Hilbert 90 for the separable closure. -/
theorem exists_artinSchreierCharacter_eq
    (χ : Field.absoluteGaloisGroup F →ₜ* Multiplicative (ZMod p)) :
    ∃ x : F, ∀ σ, artinSchreierCharacter p x σ = χ σ := by
  set e := absoluteGaloisGroupRestrictEquiv F
  -- The cocycle `τ ↦ χ τ` of the absolute Galois group, with values in the prime field.
  set f : AbsoluteGaloisGroup F → SeparableClosure F := fun τ ↦ ZMod.cast (χ (e.symm τ)).toAdd
    with hf
  have hcoc : groupCohomology.IsCocycle₁ f := fun g h ↦ by
    simp only [hf, map_mul, toAdd_mul, ZMod.cast_add', AlgEquiv.smul_def, map_zmodCast]
    exact add_comm _ _
  have hlc : IsLocallyConstant f :=
    ((IsLocallyConstant.iff_continuous _).2 (χ.continuous.comp e.symm.continuous)).comp
      fun c : Multiplicative (ZMod p) ↦ (ZMod.cast c.toAdd : SeparableClosure F)
  obtain ⟨w, hw⟩ := isCoboundary₁_of_isCocycle₁_of_isLocallyConstant hcoc hlc
  -- `w` is moved by each `σ` by the value of `χ`.
  have hσ (σ : Field.absoluteGaloisGroup F) :
      galoisAut σ (w : AlgebraicClosure F) = w + ZMod.cast (χ σ).toAdd := by
    have h := hw (e σ)
    rw [AlgEquiv.smul_def, sub_eq_iff_eq_add'] at h
    simp only [hf, ContinuousMulEquiv.symm_apply_apply] at h
    refine (coe_absoluteGaloisGroupRestrictEquiv_apply F σ w).symm.trans ?_
    rw [h, IntermediateField.coe_add]
    exact congrArg ((w : AlgebraicClosure F) + ·)
      (map_zmodCast p (algebraMap (SeparableClosure F) (AlgebraicClosure F)) _)
  -- So `w ^ p - w` is fixed by every `σ`, and separable: it lies in `F`.
  have hsep : (w : AlgebraicClosure F) ^ p - w ∈ separableClosure F (AlgebraicClosure F) :=
    sub_mem (pow_mem w.property p) w.property
  have hfix (σ : Field.absoluteGaloisGroup F) :
      galoisAut σ ((w : AlgebraicClosure F) ^ p - w) = (w : AlgebraicClosure F) ^ p - w := by
    rw [map_sub, map_pow, hσ σ, add_pow_char, ← ZMod.cast_pow', ZMod.pow_card]
    ring
  obtain ⟨a, ha⟩ := mem_range_of_forall_galoisAut_apply_eq hsep hfix
  refine ⟨a, fun σ ↦ Multiplicative.toAdd.injective
    (zmodCast_injective p (AlgebraicClosure F) ?_)⟩
  have h := galoisAut_apply_eq_add p ha.symm σ
  rw [hσ σ] at h
  exact (add_left_cancel h).symm

/-- Every continuous `ZMod p`-valued character of `Field.absoluteGaloisGroup F` is the image of a
class under `artinSchreierDualMap p`. -/
theorem artinSchreierDualMap_surjective :
    Function.Surjective (artinSchreierDualMap (F := F) p) := fun χ ↦ by
  obtain ⟨x, hx⟩ := exists_artinSchreierCharacter_eq p (Additive.toMul χ)
  exact ⟨ArtinSchreierQuotient.mk p x, Additive.toMul.injective (ContinuousMonoidHom.ext hx)⟩

/-- **Artin–Schreier duality**: the Artin–Schreier pairing identifies `ArtinSchreierQuotient F p`
with the continuous `ZMod p`-dual of `Field.absoluteGaloisGroup F`
([Serre 1979, Chap. X, §3][Serre1979]). It is the case of Witt vectors of length one of the
Witt–Artin–Schreier identification ([Abrashkin 2010, §1.3][Abrashkin2010]). -/
def artinSchreierDualEquiv :
    ArtinSchreierQuotient F p ≃ₗ[ZMod p] continuousZModDual p (Field.absoluteGaloisGroup F) :=
  LinearEquiv.ofBijective (artinSchreierDualMap p)
    ⟨artinSchreierDualMap_injective p, artinSchreierDualMap_surjective p⟩

/-- `artinSchreierDualEquiv p` is `artinSchreierDualMap p`. -/
@[simp]
theorem artinSchreierDualEquiv_apply (q : ArtinSchreierQuotient F p) :
    artinSchreierDualEquiv p q = artinSchreierDualMap p q :=
  LinearEquiv.ofBijective_apply _ q

/-- The image of the class of `x` under `artinSchreierDualEquiv p` takes the values of the
Artin–Schreier character of `x`. -/
theorem artinSchreierDualEquiv_mk_apply (x : F) (σ : Field.absoluteGaloisGroup F) :
    Additive.toMul (artinSchreierDualEquiv p (ArtinSchreierQuotient.mk p x)) σ =
      artinSchreierCharacter p x σ := by
  rw [artinSchreierDualEquiv_apply, artinSchreierDualMap_mk_apply]

end Duality

/-! ## Naturality in field isomorphisms -/

section Conjugation

variable (p : ℕ) [hp : Fact p.Prime] {K₀ K₁ : Type*} [Field K₀] [Field K₁] [CharP K₀ p]
  [CharP K₁ p] {f : K₀ ≃+* K₁} {θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁}
  (hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a))

/-- The Artin–Schreier character of `f x` at the conjugate of `σ` by `θ` is that of `x` at `σ`: `θ`
maps a solution for `x` to one for `f x`, and fixes the prime field
([Abrashkin 2010, §2.1][Abrashkin2010]). -/
theorem artinSchreierCharacter_conjugate (x : K₀) (σ : Field.absoluteGaloisGroup K₀) :
    artinSchreierCharacter p (f x) (conjugate hθ σ) = artinSchreierCharacter p x σ := by
  obtain ⟨z, hz⟩ : ∃ z, z ^ p - z = algebraMap K₀ (AlgebraicClosure K₀) x :=
    ⟨_, artinSchreierRoot_spec p x⟩
  have hθz : θ z ^ p - θ z = algebraMap K₁ _ (f x) := by
    rw [← map_pow, ← map_sub, hz, hθ]
  refine Multiplicative.toAdd.injective (zmodCast_injective p (AlgebraicClosure K₁) ?_)
  have h := galoisAut_apply_eq_add p hθz (conjugate hθ σ)
  rw [galoisAut_conjugate_apply, RingEquiv.symm_apply_apply, galoisAut_apply_eq_add p hz σ,
    map_add, map_zmodCast] at h
  exact (add_left_cancel h).symm

/-- The Artin–Schreier pairing is natural in field isomorphisms: the character of the image under
`f` of a class is the character of the class, transported along the conjugation `conjugateEquiv hθ`
([Abrashkin 2010, §2.1][Abrashkin2010]). -/
theorem artinSchreierDualMap_mapEquiv (q : ArtinSchreierQuotient K₀ p) :
    artinSchreierDualMap p (ArtinSchreierQuotient.mapEquiv p f q) =
      (conjugateEquiv hθ).symm.toContinuousMonoidHom.continuousZModDualMap
        (artinSchreierDualMap p q) := by
  obtain ⟨x, rfl⟩ := ArtinSchreierQuotient.mk_surjective p q
  refine Additive.toMul.injective (ContinuousMonoidHom.ext fun τ ↦ ?_)
  rw [ArtinSchreierQuotient.mapEquiv_mk, ContinuousMonoidHom.toMul_continuousZModDualMap_apply,
    artinSchreierDualMap_mk_apply, artinSchreierDualMap_mk_apply]
  exact (congrArg (artinSchreierCharacter p (f x)) (conjugate_conjugate_symm hθ τ)).symm.trans
    (artinSchreierCharacter_conjugate p hθ x _)

end Conjugation

/-! ## Naturality in restriction to an intermediate field -/

section Inclusion

variable (p : ℕ) [hp : Fact p.Prime] {K : Type*} [Field K] [CharP K p]
  (N : IntermediateField K (AlgebraicClosure K))

/-- The Artin–Schreier character of `x : K` restricted along the embedding
`absoluteGaloisGroupIncl N` is the Artin–Schreier character of `x` read in `N`:
`algebraicClosureEquiv N` maps a solution over `N` to a solution over `K`. -/
theorem artinSchreierCharacter_absoluteGaloisGroupIncl (x : K)
    (σ : Field.absoluteGaloisGroup N) :
    artinSchreierCharacter p x (absoluteGaloisGroupIncl N σ) =
      artinSchreierCharacter p (algebraMap K N x) σ := by
  obtain ⟨w, hw⟩ : ∃ w, w ^ p - w = algebraMap N (AlgebraicClosure N) (algebraMap K N x) :=
    ⟨_, artinSchreierRoot_spec p _⟩
  set e := algebraicClosureEquiv N
  have hz : e w ^ p - e w = algebraMap K (AlgebraicClosure K) x := by
    rw [← map_pow, ← map_sub, hw, AlgEquiv.commutes,
      (IsScalarTower.algebraMap_apply K N (AlgebraicClosure K) x).symm]
  refine Multiplicative.toAdd.injective (zmodCast_injective p (AlgebraicClosure K) ?_)
  have h := galoisAut_apply_eq_add p hz (absoluteGaloisGroupIncl N σ)
  rw [galoisAut_absoluteGaloisGroupIncl_apply, AlgEquiv.symm_apply_apply,
    galoisAut_apply_eq_add p hw σ, map_add, map_zmodCast] at h
  exact (add_left_cancel h).symm

/-- The Artin–Schreier pairing is natural in restriction to `N`: the square formed by
`ArtinSchreierQuotient.map p (algebraMap K N)` and the transpose of `absoluteGaloisGroupIncl N`
commutes. -/
theorem artinSchreierDualMap_comp_map_algebraMap :
    artinSchreierDualMap p ∘ₗ ArtinSchreierQuotient.map p (algebraMap K N) =
      (absoluteGaloisGroupIncl N).continuousZModDualMap ∘ₗ artinSchreierDualMap p := by
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨x, rfl⟩ := ArtinSchreierQuotient.mk_surjective p q
  refine Additive.toMul.injective (ContinuousMonoidHom.ext fun σ ↦ ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ArtinSchreierQuotient.map_mk,
    ContinuousMonoidHom.toMul_continuousZModDualMap_apply, artinSchreierDualMap_mk_apply,
    artinSchreierDualMap_mk_apply]
  exact (artinSchreierCharacter_absoluteGaloisGroupIncl p N x σ).symm

end Inclusion

end LocalFieldReconstruction
