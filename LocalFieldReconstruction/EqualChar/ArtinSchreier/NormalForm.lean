module

public import Mathlib
public import LocalFieldReconstruction.LaurentSeries.ArtinSchreierRigidity
public import LocalFieldReconstruction.EqualChar.ArtinSchreier.Index

/-!
# The Artin–Schreier normal form of Laurent series

For a commutative ring `F` of characteristic `p`, this file defines the Artin–Schreier map
`artinSchreierMap F p`, which sends `y` to `y ^ p - y`, its image `artinSchreierRange F p`, the
quotient `ArtinSchreierQuotient F p` of `F` by that image, a vector space over `ZMod p`, and, for an
additive subgroup `A` of `F`, the quotient `ArtinSchreierPolarQuotient F p A` of `F` by the sum of
that image and `A`, with their universal properties and their functoriality.

Let `k` be a perfect field of characteristic `p`, and σ⁻¹ the inverse `(frobeniusEquiv k p).symm` of
its Frobenius. The file then computes the quotient of `k⸨X⸩` by the sum of the image of the
Artin–Schreier map and the power series `integralPart k`. A power series with zero constant term is
of the form `w ^ p - w`, by Hensel's lemma, so that modulo that image the power series reduce to the
constants. The monomial `single (a * p ^ s) c` is congruent to
`single a ((frobeniusEquiv k p).symm^[s] c)`, which lowers the poles of order divisible by `p`.
Every class then has exactly one representative `polarSum p g`, the sum of the
`single (-(a : ℤ)) (g a)` over the positive integers `a` prime to `p`, for some
`g : PrimeToPNat p →₀ k`: this is the normal form of `k⸨X⸩` modulo the image of the Artin–Schreier
map and `k⟦X⟧`, over any perfect `k`
([Neukirch–Schmidt–Wingberg 2008, Lem. 6.1.6][NeukirchEtAl2008]). The coefficient `g a` of the class
of `z` is `artinSchreierCoord p a z`, the explicit finite sum of the iterates of σ⁻¹ at the
coefficients `z.coeff (-((a * p ^ s : ℕ) : ℤ))` ([Abrashkin 2010, §2.3][Abrashkin2010]).

## Main definitions

* `LocalFieldReconstruction.artinSchreierRange F p`,
  `LocalFieldReconstruction.ArtinSchreierQuotient`,
  `LocalFieldReconstruction.ArtinSchreierPolarQuotient`: the image of the Artin–Schreier map, and
  the quotients by it and by its sum with an additive subgroup.
* `LocalFieldReconstruction.integralPart k`: the power series, inside `k⸨X⸩`.
* `LocalFieldReconstruction.artinSchreierCoord p a`: the coordinate of index `a` of the normal form.
* `LocalFieldReconstruction.coordFinsupp p`, `LocalFieldReconstruction.polarSum p`: all the
  coordinates of a Laurent series, and the polar part with given coordinates.
* `LocalFieldReconstruction.polarQuotientEquiv p`: the normal form, as an isomorphism from
  `PrimeToPNat p →₀ k` onto `ArtinSchreierPolarQuotient k⸨X⸩ p (integralPart k)`.

## Main statements

* `LocalFieldReconstruction.exists_pow_sub_self_eq_of_constantCoeff_eq_zero`: a power series with
  zero constant term is of the form `w ^ p - w`.
* `LocalFieldReconstruction.sup_integralPart_eq`: modulo the image of the Artin–Schreier map, the
  power series reduce to the constants.
* `LocalFieldReconstruction.C_mem_artinSchreierRange_iff`: a constant is of the form `w ^ p - w` in
  `k⸨X⸩` if and only if it is in `k`.
* `LocalFieldReconstruction.single_sub_single_mem`: the lowering of the poles divisible by `p`.
* `LocalFieldReconstruction.artinSchreierCoord_single_mul_pow`,
  `LocalFieldReconstruction.artinSchreierCoord_pow_sub_self`: the coordinates of the monomials, and
  their vanishing on the image of the Artin–Schreier map.
* `LocalFieldReconstruction.sub_polarSum_coordFinsupp_mem`,
  `LocalFieldReconstruction.mem_sup_iff_forall_coord_eq_zero`: existence and uniqueness in the
  normal form.

## Implementation notes

* The coordinate `artinSchreierCoord p a z` is an explicit finite sum, so that its vanishing on
  `y ^ p - y` is a telescoping identity, and uniqueness in the normal form needs no valuation.
* The power series with zero constant term are reached by Hensel's lemma in `k⟦X⟧`
  (`HenselianRing.is_henselian`), not by an explicit series.
* `ArtinSchreierQuotient F p` is a `def`, not an `abbrev`, and gets its `ZMod p`-module structure
  from `QuotientAddGroup.zmodModule`: were it reducible, a `Module (ZMod p) F` in scope, as for a
  finite field, would give it a second module structure through `Submodule.Quotient`. Its
  projection, lift and induction principle are therefore wrapped, since the lemmas about quotients
  `F ⧸ H` do not see through the `def`. The same holds for `ArtinSchreierPolarQuotient F p A`.
* Neither Mathlib nor Tau Ceti has a `CharP` instance on `k⸨X⸩`; `charP_laurentSeries` provides it.
* The index set `PrimeToPNat p` lives in `LocalFieldReconstruction.EqualChar.ArtinSchreier.Index`, a
  file that imports only Mathlib, shared with Abrashkin's algebra.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
* [NeukirchEtAl2008] J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed.,
  Grundlehren der Mathematischen Wissenschaften **323**, Springer, Berlin (2008).
-/

@[expose] public section

noncomputable section

open HahnSeries LaurentSeries
open scoped LaurentSeries PowerSeries

namespace LocalFieldReconstruction

/-! ## The Artin–Schreier quotient -/

section Quotient

variable (F : Type*) [CommRing F] (p : ℕ) [Fact p.Prime] [CharP F p]

/-- The Artin–Schreier map `fun y ↦ y ^ p - y` of a commutative ring of characteristic `p`, which is
additive. -/
def artinSchreierMap : F →+ F where
  toFun y := y ^ p - y
  map_zero' := by rw [zero_pow (Fact.out : p.Prime).ne_zero, sub_zero]
  map_add' x y := by rw [add_pow_char]; ring

/-- The Artin–Schreier map sends `y` to `y ^ p - y`. -/
@[simp]
theorem artinSchreierMap_apply (y : F) : artinSchreierMap F p y = y ^ p - y := rfl

/-- The image of the Artin–Schreier map, an additive subgroup of `F`. -/
def artinSchreierRange : AddSubgroup F := (artinSchreierMap F p).range

variable {F p}

/-- `x` lies in the image of the Artin–Schreier map if and only if `x = y ^ p - y` for some `y`. -/
theorem mem_artinSchreierRange {x : F} : x ∈ artinSchreierRange F p ↔ ∃ y, y ^ p - y = x :=
  AddMonoidHom.mem_range

/-- `y ^ p - y` lies in the image of the Artin–Schreier map. -/
theorem pow_sub_self_mem_artinSchreierRange (y : F) : y ^ p - y ∈ artinSchreierRange F p :=
  mem_artinSchreierRange.2 ⟨y, rfl⟩

variable (p) {F' : Type*} [CommRing F'] [CharP F' p]

/-- A ring homomorphism maps the image of the Artin–Schreier map into the image of the
Artin–Schreier map. -/
theorem artinSchreierRange_le_comap (f : F →+* F') :
    artinSchreierRange F p ≤ (artinSchreierRange F' p).comap (f : F →+ F') := fun x hx ↦ by
  obtain ⟨y, rfl⟩ := mem_artinSchreierRange.1 hx
  exact mem_artinSchreierRange.2 ⟨f y, by simp⟩

/-- A ring isomorphism maps the image of the Artin–Schreier map onto the image of the Artin–Schreier
map. -/
theorem map_artinSchreierRange (f : F ≃+* F') :
    (artinSchreierRange F p).map (f : F →+ F') = artinSchreierRange F' p := by
  refine le_antisymm (AddSubgroup.map_le_iff_le_comap.2
    (artinSchreierRange_le_comap p f.toRingHom)) fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := mem_artinSchreierRange.1 hx
  exact ⟨f.symm y ^ p - f.symm y, pow_sub_self_mem_artinSchreierRange _, by simp⟩

omit [Fact p.Prime] in
theorem nsmul_char_mem (A : AddSubgroup F) (x : F) : p • x ∈ A := by
  rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  exact A.zero_mem

variable (F)

/-- The quotient `F ⧸ artinSchreierRange F p` of a commutative ring of characteristic `p` by the
image of the Artin–Schreier map, a vector space over `ZMod p`. -/
def ArtinSchreierQuotient : Type _ := F ⧸ artinSchreierRange F p

/-- The additive group structure of the quotient. -/
instance : AddCommGroup (ArtinSchreierQuotient F p) :=
  inferInstanceAs (AddCommGroup (F ⧸ artinSchreierRange F p))

/-- The quotient is a vector space over `ZMod p`, as `p • x = 0` in `F`. -/
instance : Module (ZMod p) (ArtinSchreierQuotient F p) :=
  QuotientAddGroup.zmodModule (H := artinSchreierRange F p) (nsmul_char_mem p _)

/-- The quotient `F ⧸ (artinSchreierRange F p ⊔ A)` of a commutative ring of characteristic `p` by
the sum of the image of the Artin–Schreier map and an additive subgroup `A`, a vector space over
`ZMod p`. -/
def ArtinSchreierPolarQuotient (A : AddSubgroup F) : Type _ :=
  F ⧸ (artinSchreierRange F p ⊔ A)

/-- The additive group structure of the quotient. -/
instance (A : AddSubgroup F) : AddCommGroup (ArtinSchreierPolarQuotient F p A) :=
  inferInstanceAs (AddCommGroup (F ⧸ (artinSchreierRange F p ⊔ A)))

/-- The quotient is a vector space over `ZMod p`, as `p • x = 0` in `F`. -/
instance (A : AddSubgroup F) : Module (ZMod p) (ArtinSchreierPolarQuotient F p A) :=
  QuotientAddGroup.zmodModule (H := artinSchreierRange F p ⊔ A) (nsmul_char_mem p _)

variable {F}

namespace ArtinSchreierQuotient

/-- The projection `F → ArtinSchreierQuotient F p`. -/
def mk : F →+ ArtinSchreierQuotient F p := QuotientAddGroup.mk' (artinSchreierRange F p)

/-- The projection `ArtinSchreierQuotient.mk p` is surjective. -/
theorem mk_surjective : Function.Surjective (mk p : F →+ ArtinSchreierQuotient F p) :=
  QuotientAddGroup.mk'_surjective _

/-- The class of `x` vanishes if and only if `x` is of the form `y ^ p - y`. -/
theorem mk_eq_zero_iff {x : F} : mk p x = 0 ↔ x ∈ artinSchreierRange F p :=
  QuotientAddGroup.eq_zero_iff x

/-- Two elements have the same class if and only if their difference is of the form `y ^ p - y`. -/
theorem mk_eq_mk_iff {x y : F} : mk p x = mk p y ↔ x - y ∈ artinSchreierRange F p := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff]

/-- The class of `y ^ p - y` vanishes. -/
@[simp]
theorem mk_pow_sub_self (y : F) : mk p (y ^ p - y) = 0 :=
  (mk_eq_zero_iff p).2 (pow_sub_self_mem_artinSchreierRange y)

/-- The descent to `ArtinSchreierQuotient F p` of an additive map vanishing on every `y ^ p - y`. -/
def lift {M : Type*} [AddCommGroup M] (f : F →+ M) (hf : ∀ y, f (y ^ p - y) = 0) :
    ArtinSchreierQuotient F p →+ M :=
  QuotientAddGroup.lift (artinSchreierRange F p) f fun x hx ↦ by
    obtain ⟨y, rfl⟩ := mem_artinSchreierRange.1 hx
    exact AddMonoidHom.mem_ker.2 (hf y)

/-- The descent of `f` takes the value `f x` at the class of `x`. -/
@[simp]
theorem lift_mk {M : Type*} [AddCommGroup M] (f : F →+ M) (hf : ∀ y, f (y ^ p - y) = 0) (x : F) :
    lift p f hf (mk p x) = f x := rfl

/-- To prove a statement about every element of `ArtinSchreierQuotient F p`, it suffices to prove it
for the classes `mk p x`. -/
@[elab_as_elim]
theorem induction_on {motive : ArtinSchreierQuotient F p → Prop} (q : ArtinSchreierQuotient F p)
    (h : ∀ x, motive (mk p x)) : motive q := by
  obtain ⟨x, rfl⟩ := mk_surjective p q
  exact h x

/-- Two additive maps on `ArtinSchreierQuotient F p` agreeing on the classes `mk p x` are equal. -/
theorem hom_ext {M : Type*} [AddCommGroup M] {f g : ArtinSchreierQuotient F p →+ M}
    (h : ∀ x, f (mk p x) = g (mk p x)) : f = g :=
  AddMonoidHom.ext fun q ↦ induction_on p q h

/-- The `ZMod p`-action on `ArtinSchreierQuotient F p` is multiplication by the image of `ZMod p` in
`F`. -/
theorem smul_mk (c : ZMod p) (y : F) : c • mk p y = mk p ((ZMod.cast c : F) * y) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val c]
  rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, nsmul_eq_mul, ZMod.cast_eq_val]

/-- The projection `F → ArtinSchreierQuotient F p`, as a `ZMod p`-linear map, for a `ZMod p`-module
structure on `F`. -/
def mkₗ [Module (ZMod p) F] : F →ₗ[ZMod p] ArtinSchreierQuotient F p := (mk p).toZModLinearMap p

/-- `ArtinSchreierQuotient.mkₗ p` is the projection. -/
@[simp]
theorem mkₗ_apply [Module (ZMod p) F] (x : F) : mkₗ p x = mk p x := rfl

/-- The `ZMod p`-linear map `ArtinSchreierQuotient F p → ArtinSchreierQuotient F' p` induced by a
ring homomorphism `f : F →+* F'`. -/
def map (f : F →+* F') : ArtinSchreierQuotient F p →ₗ[ZMod p] ArtinSchreierQuotient F' p :=
  (lift p ((mk p).comp f.toAddMonoidHom) fun y ↦ by
    change mk p (f (y ^ p - y)) = 0
    rw [map_sub, map_pow, mk_pow_sub_self]).toZModLinearMap p

/-- The map induced by `f` sends the class of `x` to the class of `f x`. -/
@[simp]
theorem map_mk (f : F →+* F') (x : F) : map p f (mk p x) = mk p (f x) := rfl

/-- The identity induces the identity. -/
@[simp]
theorem map_id : map p (RingHom.id F) = LinearMap.id :=
  LinearMap.ext fun q ↦ induction_on p q fun _ ↦ rfl

/-- The map induced by a composite is the composite of the induced maps. -/
theorem map_comp {F'' : Type*} [CommRing F''] [CharP F'' p] (f : F →+* F') (g : F' →+* F'') :
    map p (g.comp f) = (map p g).comp (map p f) :=
  LinearMap.ext fun q ↦ induction_on p q fun _ ↦ rfl

/-- The `ZMod p`-linear isomorphism `ArtinSchreierQuotient F p ≃ ArtinSchreierQuotient F' p` induced
by a ring isomorphism `f : F ≃+* F'`. -/
def mapEquiv (f : F ≃+* F') : ArtinSchreierQuotient F p ≃ₗ[ZMod p] ArtinSchreierQuotient F' p :=
  LinearEquiv.ofLinearMap (map p f.toRingHom) (map p f.symm.toRingHom)
    (LinearMap.ext fun q ↦ induction_on p q fun x ↦ congrArg (mk p) (f.apply_symm_apply x))
    (LinearMap.ext fun q ↦ induction_on p q fun x ↦ congrArg (mk p) (f.symm_apply_apply x))

/-- The isomorphism induced by `f` sends the class of `x` to the class of `f x`. -/
@[simp]
theorem mapEquiv_mk (f : F ≃+* F') (x : F) : mapEquiv p f (mk p x) = mk p (f x) := rfl

end ArtinSchreierQuotient

namespace ArtinSchreierPolarQuotient

variable (A : AddSubgroup F)

/-- The projection `F → ArtinSchreierPolarQuotient F p A`. -/
def mk : F →+ ArtinSchreierPolarQuotient F p A :=
  QuotientAddGroup.mk' (artinSchreierRange F p ⊔ A)

/-- The projection `ArtinSchreierPolarQuotient.mk p A` is surjective. -/
theorem mk_surjective : Function.Surjective (mk p A) := QuotientAddGroup.mk'_surjective _

/-- The class of `x` vanishes if and only if `x` is `y ^ p - y` plus an element of `A`. -/
theorem mk_eq_zero_iff {x : F} : mk p A x = 0 ↔ x ∈ artinSchreierRange F p ⊔ A :=
  QuotientAddGroup.eq_zero_iff x

/-- The class of `y ^ p - y` vanishes. -/
@[simp]
theorem mk_pow_sub_self (y : F) : mk p A (y ^ p - y) = 0 :=
  (mk_eq_zero_iff p A).2 (le_sup_left (α := AddSubgroup F) (pow_sub_self_mem_artinSchreierRange y))

variable {A}

/-- The descent to `ArtinSchreierPolarQuotient F p A` of an additive map vanishing on every
`y ^ p - y` and on `A`. -/
def lift {M : Type*} [AddCommGroup M] (f : F →+ M) (hf : ∀ y, f (y ^ p - y) = 0)
    (hA : ∀ a ∈ A, f a = 0) : ArtinSchreierPolarQuotient F p A →+ M :=
  QuotientAddGroup.lift (artinSchreierRange F p ⊔ A) f <| sup_le
    (fun x hx ↦ by
      obtain ⟨y, rfl⟩ := mem_artinSchreierRange.1 hx
      exact AddMonoidHom.mem_ker.2 (hf y))
    fun a ha ↦ AddMonoidHom.mem_ker.2 (hA a ha)

/-- The descent of `f` takes the value `f x` at the class of `x`. -/
@[simp]
theorem lift_mk {M : Type*} [AddCommGroup M] (f : F →+ M) (hf : ∀ y, f (y ^ p - y) = 0)
    (hA : ∀ a ∈ A, f a = 0) (x : F) : lift p f hf hA (mk p A x) = f x := rfl

/-- To prove a statement about every element of `ArtinSchreierPolarQuotient F p A`, it suffices to
prove it for the classes `mk p A x`. -/
@[elab_as_elim]
theorem induction_on {motive : ArtinSchreierPolarQuotient F p A → Prop}
    (q : ArtinSchreierPolarQuotient F p A) (h : ∀ x, motive (mk p A x)) : motive q := by
  obtain ⟨x, rfl⟩ := mk_surjective p A q
  exact h x

/-- Two additive maps on `ArtinSchreierPolarQuotient F p A` agreeing on the classes `mk p A x` are
equal. -/
theorem hom_ext {M : Type*} [AddCommGroup M] {f g : ArtinSchreierPolarQuotient F p A →+ M}
    (h : ∀ x, f (mk p A x) = g (mk p A x)) : f = g :=
  AddMonoidHom.ext fun q ↦ induction_on p q h

/-- The additive isomorphism
`ArtinSchreierPolarQuotient F p A ≃+ ArtinSchreierPolarQuotient F' p A'` induced by a ring
isomorphism `f : F ≃+* F'` mapping `A` onto `A'`. -/
def congr {A' : AddSubgroup F'} (f : F ≃+* F') (hA : A.map (f : F →+ F') = A') :
    ArtinSchreierPolarQuotient F p A ≃+ ArtinSchreierPolarQuotient F' p A' :=
  QuotientAddGroup.congr (artinSchreierRange F p ⊔ A) (artinSchreierRange F' p ⊔ A') f.toAddEquiv
    (by rw [← hA, ← map_artinSchreierRange p f, ← AddSubgroup.map_sup]; rfl)

/-- The isomorphism induced by `f` sends the class of `x` to the class of `f x`. -/
@[simp]
theorem congr_mk {A' : AddSubgroup F'} (f : F ≃+* F') (hA : A.map (f : F →+ F') = A') (x : F) :
    congr p f hA (mk p A x) = mk p A' (f x) := rfl

end ArtinSchreierPolarQuotient

namespace ArtinSchreierQuotient

variable (A : AddSubgroup F)

/-- The projection `ArtinSchreierQuotient F p → ArtinSchreierPolarQuotient F p A`. -/
def toPolar : ArtinSchreierQuotient F p →ₗ[ZMod p] ArtinSchreierPolarQuotient F p A :=
  (lift p (ArtinSchreierPolarQuotient.mk p A)
    (ArtinSchreierPolarQuotient.mk_pow_sub_self p A)).toZModLinearMap p

/-- The projection sends the class of `x` to its class. -/
@[simp]
theorem toPolar_mk (x : F) : toPolar p A (mk p x) = ArtinSchreierPolarQuotient.mk p A x := rfl

/-- The projection `ArtinSchreierQuotient.toPolar p A` is surjective. -/
theorem toPolar_surjective : Function.Surjective (toPolar p A) := fun r ↦ by
  obtain ⟨x, rfl⟩ := ArtinSchreierPolarQuotient.mk_surjective p A r
  exact ⟨mk p x, rfl⟩

/-- The kernel of the projection `ArtinSchreierQuotient F p → ArtinSchreierPolarQuotient F p A` is
the image of `A`. -/
theorem ker_toPolar : (LinearMap.ker (toPolar p A)).toAddSubgroup = A.map (mk p) := by
  ext q
  refine induction_on p q fun x ↦ ?_
  rw [Submodule.mem_toAddSubgroup, LinearMap.mem_ker, toPolar_mk,
    ArtinSchreierPolarQuotient.mk_eq_zero_iff, AddSubgroup.mem_sup, AddSubgroup.mem_map]
  constructor
  · rintro ⟨w, hw, a, ha, rfl⟩
    exact ⟨a, ha, (mk_eq_mk_iff p).2 (by rw [show a - (w + a) = -w by abel]; exact neg_mem hw)⟩
  · rintro ⟨a, ha, hax⟩
    exact ⟨x - a, (mk_eq_mk_iff p).1 hax.symm, a, ha, sub_add_cancel x a⟩

end ArtinSchreierQuotient

end Quotient

/-! ## The integral part of a Laurent series -/

section Laurent

variable {k : Type*} [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]

omit hp in
/-- Laurent series over a field of characteristic `p` have characteristic `p`. -/
instance charP_laurentSeries : CharP k⸨X⸩ p :=
  charP_of_injective_algebraMap (algebraMap k k⸨X⸩).injective p

omit [CharP k p] in
/-- A power series with zero constant term over a field is of the form `w ^ p - w`, by Hensel's
lemma in `k⟦X⟧`. -/
theorem exists_pow_sub_self_eq_of_constantCoeff_eq_zero {y : k⟦X⟧}
    (hy : PowerSeries.constantCoeff y = 0) : ∃ w : k⟦X⟧, w ^ p - w = y := by
  let f : Polynomial k⟦X⟧ := Polynomial.X ^ p - Polynomial.X - Polynomial.C y
  have hmonic : f.Monic := by
    have h : (Polynomial.X + Polynomial.C y : Polynomial k⟦X⟧).degree < p := by
      rw [Polynomial.degree_X_add_C]
      exact_mod_cast hp.out.one_lt
    convert Polynomial.monic_X_pow_sub h using 1
    simp only [f]
    ring
  have h0 : f.eval 0 = -y := by simp [f, zero_pow hp.out.ne_zero]
  have h1 : f.derivative.eval 0 = -1 := by
    simp [f, Polynomial.derivative_X_pow, zero_pow (Nat.sub_ne_zero_of_lt hp.out.one_lt)]
  obtain ⟨w, hw, -⟩ := HenselianRing.is_henselian (I := Ideal.span {PowerSeries.X}) f hmonic 0
    (by rw [h0, neg_mem_iff, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, hy])
    (by rw [h1, map_neg, map_one]; exact isUnit_one.neg)
  refine ⟨w, sub_eq_zero.1 ?_⟩
  have := hw.eq_zero
  simpa [f] using this

variable (k) in
/-- The power series `k⟦X⟧`, as an additive subgroup of `k⸨X⸩`. -/
def integralPart : AddSubgroup k⸨X⸩ := (HahnSeries.ofPowerSeries ℤ k).range.toAddSubgroup

omit hp [CharP k p] in
/-- A Laurent series is a power series if and only if its coefficients of negative index vanish. -/
theorem mem_integralPart_iff {z : k⸨X⸩} : z ∈ integralPart k ↔ ∀ j < 0, z.coeff j = 0 := by
  constructor
  · intro hz j hj
    obtain ⟨f, rfl⟩ := RingHom.mem_range.1 hz
    rw [PowerSeries.coeff_coe, ite_eq_left hj]
  · intro h
    refine RingHom.mem_range.2 ⟨PowerSeries.mk fun n ↦ z.coeff n, ?_⟩
    ext j
    rw [PowerSeries.coeff_coe]
    split_ifs with hj
    · exact (h j hj).symm
    · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.1 hj)]

omit hp [CharP k p] in
/-- A power series lies in `integralPart k`. -/
theorem coe_mem_integralPart (f : k⟦X⟧) : (f : k⸨X⸩) ∈ integralPart k :=
  RingHom.mem_range.2 ⟨f, rfl⟩

/-- Modulo the image of the Artin–Schreier map, every power series is a constant. -/
theorem integralPart_le :
    integralPart k ≤ artinSchreierRange k⸨X⸩ p ⊔ (C : k →+* k⸨X⸩).range.toAddSubgroup := by
  intro z hz
  obtain ⟨f, rfl⟩ := RingHom.mem_range.1 hz
  obtain ⟨w, hw⟩ := exists_pow_sub_self_eq_of_constantCoeff_eq_zero p
    (y := f - PowerSeries.C (PowerSeries.constantCoeff f)) (by simp)
  refine AddSubgroup.mem_sup.2 ⟨HahnSeries.ofPowerSeries ℤ k (w ^ p - w),
    mem_artinSchreierRange.2 ⟨HahnSeries.ofPowerSeries ℤ k w, by rw [map_sub, map_pow]⟩,
    C (PowerSeries.constantCoeff f), RingHom.mem_range.2 ⟨_, rfl⟩, ?_⟩
  rw [hw, ← HahnSeries.ofPowerSeries_C, ← map_add, sub_add_cancel]

/-- The sum of the image of the Artin–Schreier map and the power series is the sum of that image and
the constants. -/
theorem sup_integralPart_eq : artinSchreierRange k⸨X⸩ p ⊔ integralPart k =
    artinSchreierRange k⸨X⸩ p ⊔ (C : k →+* k⸨X⸩).range.toAddSubgroup := by
  refine le_antisymm (sup_le le_sup_left (integralPart_le p)) (sup_le_sup_left (fun z hz ↦ ?_) _)
  obtain ⟨c, rfl⟩ := RingHom.mem_range.1 hz
  exact RingHom.mem_range.2 ⟨PowerSeries.C c, HahnSeries.ofPowerSeries_C c⟩

/-- A constant Laurent series is of the form `w ^ p - w` if and only if it is so in `k`. -/
theorem C_mem_artinSchreierRange_iff (c : k) :
    (C c : k⸨X⸩) ∈ artinSchreierRange k⸨X⸩ p ↔ c ∈ artinSchreierRange k p := by
  simp only [mem_artinSchreierRange]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w.coeff 0, ?_⟩
    have h0 := coeff_pow_char_mul p w 0
    rw [mul_zero] at h0
    rw [← h0, ← HahnSeries.coeff_sub, hw, HahnSeries.C_apply, HahnSeries.coeff_single_same]
  · rintro ⟨y, rfl⟩
    exact ⟨C y, by rw [map_sub, map_pow]⟩

omit [CharP k p] in
/-- The coefficients of `z` at the `-((a * p ^ s : ℕ) : ℤ)` vanish for `N ≤ s` when
`-z.order < ((a * p ^ N : ℕ) : ℤ)`. -/
theorem coeff_neg_mul_pow_eq_zero_of_lt {a : PrimeToPNat p} {z : k⸨X⸩} {N : ℕ}
    (hN : -z.order < ((a * p ^ N : ℕ) : ℤ)) {s : ℕ} (hs : N ≤ s) :
    z.coeff (-((a * p ^ s : ℕ) : ℤ)) = 0 := by
  refine coeff_eq_zero_of_lt_order ?_
  have h : ((a * p ^ N : ℕ) : ℤ) ≤ ((a * p ^ s : ℕ) : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.out.pos hs)
  linarith

omit [CharP k p] in
/-- The coefficients of `z` at the `-((a * p ^ s : ℕ) : ℤ)` vanish for
`(-z.order).toNat + 1 ≤ s`. -/
theorem coeff_neg_mul_pow_eq_zero_of_le (a : PrimeToPNat p) (z : k⸨X⸩) (s : ℕ)
    (hs : (-z.order).toNat + 1 ≤ s) : z.coeff (-((a * p ^ s : ℕ) : ℤ)) = 0 := by
  refine coeff_neg_mul_pow_eq_zero_of_lt p ?_ hs
  have h1 : (-z.order).toNat + 1 < p ^ ((-z.order).toNat + 1) := Nat.lt_pow_self hp.out.one_lt
  have h2 : p ^ ((-z.order).toNat + 1) ≤ a * p ^ ((-z.order).toNat + 1) :=
    Nat.le_mul_of_pos_left _ a.coe_pos
  have h3 : ((-z.order).toNat : ℤ) < ((a * p ^ ((-z.order).toNat + 1) : ℕ) : ℤ) := by
    exact_mod_cast (Nat.lt_succ_self _).trans (h1.trans_le h2)
  linarith [Int.self_le_toNat (-z.order)]

/-! ## The coordinates of the normal form -/

variable [PerfectRing k p]

/-- The monomial `single (a * p ^ s) c` is congruent to `single a ((frobeniusEquiv k p).symm^[s] c)`
modulo the image of the Artin–Schreier map. -/
theorem single_sub_single_mem (a : ℤ) (s : ℕ) (c : k) :
    single (a * p ^ s) c - single a ((frobeniusEquiv k p).symm^[s] c) ∈
      artinSchreierRange k⸨X⸩ p := by
  induction s generalizing c with
  | zero => simp
  | succ s ih =>
    have h : single (a * p ^ (s + 1)) c - single (a * p ^ s) ((frobeniusEquiv k p).symm c) ∈
        artinSchreierRange k⸨X⸩ p := by
      refine mem_artinSchreierRange.2 ⟨single (a * p ^ s) ((frobeniusEquiv k p).symm c), ?_⟩
      rw [single_pow, frobeniusEquiv_symm_pow_p, nsmul_eq_mul,
        show (p : ℤ) * (a * p ^ s) = a * p ^ (s + 1) by ring]
    have := add_mem h (ih ((frobeniusEquiv k p).symm c))
    rwa [sub_add_sub_cancel, ← Function.iterate_succ_apply] at this

/-- The sum over `s < N` defining the coordinate of index `a`. -/
def coordSum (a : PrimeToPNat p) (N : ℕ) (z : k⸨X⸩) : k :=
  ∑ s ∈ Finset.range N, (frobeniusEquiv k p).symm^[s] (z.coeff (-((a * p ^ s : ℕ) : ℤ)))

private theorem coordSum_eq_of_le {a : PrimeToPNat p} {z : k⸨X⸩} {M N : ℕ} (hMN : M ≤ N)
    (h : ∀ s, M ≤ s → z.coeff (-((a * p ^ s : ℕ) : ℤ)) = 0) :
    coordSum p a N z = coordSum p a M z :=
  (Finset.sum_subset (Finset.range_subset_range.2 hMN) fun s _ hs ↦ by
    rw [h s (by simpa using hs), iterate_map_zero]).symm

private theorem coordSum_eq {a : PrimeToPNat p} {z : k⸨X⸩} {M N : ℕ}
    (hM : ∀ s, M ≤ s → z.coeff (-((a * p ^ s : ℕ) : ℤ)) = 0)
    (hN : ∀ s, N ≤ s → z.coeff (-((a * p ^ s : ℕ) : ℤ)) = 0) :
    coordSum p a M z = coordSum p a N z := by
  rcases le_total M N with h | h
  · exact (coordSum_eq_of_le p h hM).symm
  · exact coordSum_eq_of_le p h hN

/-- The coordinate of index `a` of the Artin–Schreier normal form, which sends `z` to the sum, over
the `s` with `((a * p ^ s : ℕ) : ℤ) ≤ -z.order`, of
`(frobeniusEquiv k p).symm^[s] (z.coeff (-((a * p ^ s : ℕ) : ℤ)))`
([Abrashkin 2010, §2.3][Abrashkin2010]). -/
def artinSchreierCoord (a : PrimeToPNat p) : k⸨X⸩ →+ k where
  toFun z := coordSum p a ((-z.order).toNat + 1) z
  map_zero' := by simp [coordSum]
  map_add' z w := by
    let N := ((-z.order).toNat + 1) + ((-w.order).toNat + 1) + ((-(z + w).order).toNat + 1)
    change coordSum p a ((-(z + w).order).toNat + 1) (z + w) =
      coordSum p a ((-z.order).toNat + 1) z + coordSum p a ((-w.order).toNat + 1) w
    rw [coordSum_eq p (coeff_neg_mul_pow_eq_zero_of_le p a (z + w)) (N := N)
        fun s hs ↦ coeff_neg_mul_pow_eq_zero_of_le p a (z + w) s (by omega),
      coordSum_eq p (coeff_neg_mul_pow_eq_zero_of_le p a z) (N := N)
        fun s hs ↦ coeff_neg_mul_pow_eq_zero_of_le p a z s (by omega),
      coordSum_eq p (coeff_neg_mul_pow_eq_zero_of_le p a w) (N := N)
        fun s hs ↦ coeff_neg_mul_pow_eq_zero_of_le p a w s (by omega)]
    simp only [coordSum, HahnSeries.coeff_add, iterate_map_add, Finset.sum_add_distrib]

/-- `artinSchreierCoord p a z` is the sum over `s < N`, for any `N` beyond which the coefficients of
`z` at the `-((a * p ^ s : ℕ) : ℤ)` vanish. -/
theorem artinSchreierCoord_eq_sum_of_forall (a : PrimeToPNat p) {z : k⸨X⸩} {N : ℕ}
    (h : ∀ s, N ≤ s → z.coeff (-((a * p ^ s : ℕ) : ℤ)) = 0) :
    artinSchreierCoord p a z = ∑ s ∈ Finset.range N,
      (frobeniusEquiv k p).symm^[s] (z.coeff (-((a * p ^ s : ℕ) : ℤ))) :=
  coordSum_eq p (coeff_neg_mul_pow_eq_zero_of_le p a z) h

/-- `artinSchreierCoord p a z` is the sum over `s < N`, for any `N` with
`-z.order < ((a * p ^ N : ℕ) : ℤ)`. -/
theorem artinSchreierCoord_eq_sum_range (a : PrimeToPNat p) {z : k⸨X⸩} (N : ℕ)
    (hN : -z.order < ((a * p ^ N : ℕ) : ℤ)) :
    artinSchreierCoord p a z = ∑ s ∈ Finset.range N,
      (frobeniusEquiv k p).symm^[s] (z.coeff (-((a * p ^ s : ℕ) : ℤ))) :=
  artinSchreierCoord_eq_sum_of_forall p a fun _ hs ↦ coeff_neg_mul_pow_eq_zero_of_lt p hN hs

/-- `artinSchreierCoord p a z` vanishes when the coefficients of `z` at the `-((a * p ^ s : ℕ) : ℤ)`
do. -/
theorem artinSchreierCoord_eq_zero_of_forall (a : PrimeToPNat p) {z : k⸨X⸩}
    (h : ∀ s, z.coeff (-((a * p ^ s : ℕ) : ℤ)) = 0) : artinSchreierCoord p a z = 0 := by
  rw [artinSchreierCoord_eq_sum_of_forall p a (N := 0) fun s _ ↦ h s, Finset.sum_range_zero]

/-- `artinSchreierCoord p a z` vanishes when `z` has no pole of order at least `a`. -/
theorem artinSchreierCoord_eq_zero_of_order (a : PrimeToPNat p) {z : k⸨X⸩}
    (h : -z.order < (a : ℤ)) : artinSchreierCoord p a z = 0 :=
  artinSchreierCoord_eq_zero_of_forall p a fun s ↦
    coeff_neg_mul_pow_eq_zero_of_lt p (N := 0) (by simpa using h) (Nat.zero_le s)

/-- The coordinate of index `b` of the monomial `single (-((a * p ^ s : ℕ) : ℤ)) c` is
`(frobeniusEquiv k p).symm^[s] c` if `b = a`, and `0` otherwise. -/
theorem artinSchreierCoord_single_mul_pow (a b : PrimeToPNat p) (s : ℕ) (c : k) :
    artinSchreierCoord p b (single (-((a * p ^ s : ℕ) : ℤ)) c) =
      if b = a then (frobeniusEquiv k p).symm^[s] c else 0 := by
  have key {t : ℕ} (h : -((b * p ^ t : ℕ) : ℤ) = -((a * p ^ s : ℕ) : ℤ)) : b = a ∧ t = s :=
    PrimeToPNat.eq_of_mul_pow_eq (by exact_mod_cast neg_inj.1 h)
  rw [artinSchreierCoord_eq_sum_of_forall p b (N := s + 1) fun t ht ↦ by
      rw [HahnSeries.coeff_single, ite_eq_right fun h ↦ by have := (key h).2; omega],
    Finset.sum_eq_single s (fun t _ hts ↦ by
      rw [HahnSeries.coeff_single, ite_eq_right fun h ↦ hts (key h).2, iterate_map_zero])
      fun hs ↦ absurd (Finset.self_mem_range_succ s) hs]
  by_cases hba : b = a
  · subst hba
    simp
  · rw [ite_eq_right hba, HahnSeries.coeff_single, ite_eq_right fun h ↦ hba (key h).1,
      iterate_map_zero]

/-- The coordinate of index `a` of the monomial `single (-((a : ℤ) * (p : ℤ) ^ s)) c` is
`(frobeniusEquiv k p).symm^[s] c`. -/
@[simp]
theorem artinSchreierCoord_single_mul_pow_self (a : PrimeToPNat p) (s : ℕ) (c : k) :
    artinSchreierCoord p a (single (-((a : ℤ) * (p : ℤ) ^ s)) c) =
      (frobeniusEquiv k p).symm^[s] c := by
  rw [show -((a : ℤ) * (p : ℤ) ^ s) = -((a * p ^ s : ℕ) : ℤ) by push_cast; rfl,
    artinSchreierCoord_single_mul_pow, ite_eq_left rfl]

/-- The coordinate of index `a` of the monomial `single (-(b : ℤ)) c` is `c` if `a = b`, and `0`
otherwise. -/
theorem artinSchreierCoord_single (a b : PrimeToPNat p) (c : k) :
    artinSchreierCoord p a (single (-(b : ℤ)) c) = if a = b then c else 0 := by
  simpa using artinSchreierCoord_single_mul_pow p b a 0 c

/-- The coordinates vanish on the image of the Artin–Schreier map: a telescoping sum. -/
theorem artinSchreierCoord_pow_sub_self (a : PrimeToPNat p) (y : k⸨X⸩) :
    artinSchreierCoord p a (y ^ p - y) = 0 := by
  have hy := coeff_neg_mul_pow_eq_zero_of_le p a y
  have hidx (s : ℕ) : -((a * p ^ (s + 1) : ℕ) : ℤ) = p * -((a * p ^ s : ℕ) : ℤ) := by
    push_cast
    ring
  have hyp (s : ℕ) (hs : (-y.order).toNat + 1 + 1 ≤ s) :
      (y ^ p).coeff (-((a * p ^ s : ℕ) : ℤ)) = 0 := by
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    rw [hidx, coeff_pow_char_mul, hy t (by omega), zero_pow hp.out.ne_zero]
  have h0 : (y ^ p).coeff (-((a * p ^ 0 : ℕ) : ℤ)) = 0 :=
    coeff_pow_char_of_not_dvd p y (by
      rw [pow_zero, mul_one, Int.dvd_neg, Int.natCast_dvd_natCast]
      exact a.not_dvd)
  rw [map_sub, artinSchreierCoord_eq_sum_of_forall p a hyp,
    artinSchreierCoord_eq_sum_of_forall p a hy, Finset.sum_range_succ', h0, iterate_map_zero,
    add_zero, sub_eq_zero]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [hidx, coeff_pow_char_mul, Function.iterate_succ_apply, frobeniusEquiv_symm_pow]

/-- The coordinates vanish on the power series. -/
theorem artinSchreierCoord_ofPowerSeries (a : PrimeToPNat p) (f : k⟦X⟧) :
    artinSchreierCoord p a (f : k⸨X⸩) = 0 :=
  artinSchreierCoord_eq_zero_of_forall p a fun s ↦ by
    rw [PowerSeries.coeff_coe, ite_eq_left
      (neg_lt_zero.2 (Nat.cast_pos.2 (Nat.mul_pos a.coe_pos (pow_pos hp.out.pos s))))]

/-- The coordinates vanish on the sum of the image of the Artin–Schreier map and the power
series. -/
theorem artinSchreierCoord_eq_zero_of_mem (a : PrimeToPNat p) {z : k⸨X⸩}
    (hz : z ∈ artinSchreierRange k⸨X⸩ p ⊔ integralPart k) : artinSchreierCoord p a z = 0 := by
  obtain ⟨w, hw, i, hi, rfl⟩ := AddSubgroup.mem_sup.1 hz
  obtain ⟨y, rfl⟩ := mem_artinSchreierRange.1 hw
  obtain ⟨f, rfl⟩ := RingHom.mem_range.1 hi
  rw [map_add, artinSchreierCoord_pow_sub_self, artinSchreierCoord_ofPowerSeries, add_zero]

/-! ## The normal form -/

/-- A Laurent series is the sum of its polar part and of a power series. -/
theorem eq_sum_single_add_ofPowerSeries (z : k⸨X⸩) :
    z = ∑ j ∈ Finset.Ico z.order 0, single j (z.coeff j) +
      HahnSeries.ofPowerSeries ℤ k (PowerSeries.mk fun n ↦ z.coeff n) := by
  ext j
  rw [HahnSeries.coeff_add, HahnSeries.coeff_sum, PowerSeries.coeff_coe]
  have hsum : ∑ i ∈ Finset.Ico z.order 0, (single i (z.coeff i)).coeff j =
      if j ∈ Finset.Ico z.order 0 then z.coeff j else 0 := by
    split_ifs with hj
    · rw [Finset.sum_eq_single j (fun i _ hij ↦ HahnSeries.coeff_single_of_ne (Ne.symm hij))
        fun h ↦ absurd hj h, HahnSeries.coeff_single_same]
    · exact Finset.sum_eq_zero fun i hi ↦ HahnSeries.coeff_single_of_ne fun h ↦ hj (h ▸ hi)
  rw [hsum]
  simp only [Finset.mem_Ico]
  by_cases hj : j < 0
  · rw [ite_eq_left hj, add_zero]
    by_cases hjo : z.order ≤ j
    · rw [ite_eq_left ⟨hjo, hj⟩]
    · rw [ite_eq_right fun h ↦ hjo h.1, coeff_eq_zero_of_lt_order (not_le.1 hjo)]
  · rw [ite_eq_right fun h ↦ hj h.2, ite_eq_right hj, zero_add, PowerSeries.coeff_mk,
      Int.natAbs_of_nonneg (not_lt.1 hj)]

/-- The finite set of indices `a` with `(a : ℕ) ≤ (-z.order).toNat`, outside which the coordinates
of `z` vanish. -/
def coordSupport (z : k⸨X⸩) : Finset (PrimeToPNat p) :=
  (PrimeToPNat.finite_setOf_le p (-z.order).toNat).toFinset

omit hp [CharP k p] [PerfectRing k p] in
/-- `a` lies in `coordSupport p z` if and only if `(a : ℕ) ≤ (-z.order).toNat`. -/
theorem mem_coordSupport {z : k⸨X⸩} {a : PrimeToPNat p} :
    a ∈ coordSupport p z ↔ (a : ℕ) ≤ (-z.order).toNat := by
  simp [coordSupport]

/-- The coordinates `fun a ↦ artinSchreierCoord p a z` of `z`, as a finitely supported function. -/
def coordFinsupp : k⸨X⸩ →+ (PrimeToPNat p →₀ k) where
  toFun z := Finsupp.onFinset (coordSupport p z) (fun a ↦ artinSchreierCoord p a z) fun a ha ↦ by
    rw [mem_coordSupport]
    by_contra h
    exact ha (artinSchreierCoord_eq_zero_of_order p a (by omega))
  map_zero' := by ext; simp
  map_add' z w := by ext; simp

/-- The value of `coordFinsupp p z` at `a` is `artinSchreierCoord p a z`. -/
@[simp]
theorem coordFinsupp_apply (z : k⸨X⸩) (a : PrimeToPNat p) :
    coordFinsupp p z a = artinSchreierCoord p a z := rfl

/-- The polar part with coordinates `g`: the sum of the `single (-(a : ℤ)) (g a)`. -/
def polarSum : (PrimeToPNat p →₀ k) →+ k⸨X⸩ :=
  Finsupp.liftAddHom fun a ↦ single.addMonoidHom (-(a : ℤ))

omit hp [CharP k p] [PerfectRing k p] in
/-- `polarSum p g` is the sum of the `single (-(a : ℤ)) (g a)`. -/
theorem polarSum_apply (g : PrimeToPNat p →₀ k) :
    polarSum p g = g.sum fun a c ↦ single (-(a : ℤ)) c :=
  Finsupp.liftAddHom_apply _ _

omit hp [CharP k p] [PerfectRing k p] in
/-- The polar part with the single coordinate `c` at `a` is `single (-(a : ℤ)) c`. -/
@[simp]
theorem polarSum_single (a : PrimeToPNat p) (c : k) :
    polarSum p (Finsupp.single a c) = single (-(a : ℤ)) c :=
  Finsupp.liftAddHom_apply_single _ _ _

/-- The coordinates of the monomial `single (-((a * p ^ s : ℕ) : ℤ)) c`. -/
theorem coordFinsupp_single_mul_pow (a : PrimeToPNat p) (s : ℕ) (c : k) :
    coordFinsupp p (single (-((a * p ^ s : ℕ) : ℤ)) c) =
      Finsupp.single a ((frobeniusEquiv k p).symm^[s] c) := by
  ext b
  rw [coordFinsupp_apply, artinSchreierCoord_single_mul_pow, Finsupp.single_apply]

/-- The coordinates of the polar part with coordinates `g` are `g`. -/
@[simp]
theorem coordFinsupp_polarSum (g : PrimeToPNat p →₀ k) : coordFinsupp p (polarSum p g) = g := by
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | single a c => simpa using coordFinsupp_single_mul_pow p a 0 c

/-- The coordinates of a power series vanish. -/
theorem coordFinsupp_ofPowerSeries (f : k⟦X⟧) : coordFinsupp p (f : k⸨X⸩) = 0 := by
  ext a
  exact artinSchreierCoord_ofPowerSeries p a f

/-- A Laurent series minus the polar part with its coordinates is `y ^ p - y` plus a power
series. -/
theorem sub_polarSum_coordFinsupp_mem (z : k⸨X⸩) :
    z - polarSum p (coordFinsupp p z) ∈ artinSchreierRange k⸨X⸩ p ⊔ integralPart k := by
  let D : k⸨X⸩ →+ k⸨X⸩ := AddMonoidHom.id _ - (polarSum p).comp (coordFinsupp p)
  have hD (z : k⸨X⸩) : D z = z - polarSum p (coordFinsupp p z) := rfl
  rw [← hD, eq_sum_single_add_ofPowerSeries z, map_add, map_sum]
  refine add_mem (sum_mem fun j hj ↦ ?_) ?_
  · have hj0 : j < 0 := (Finset.mem_Ico.1 hj).2
    obtain ⟨a, s, has⟩ := PrimeToPNat.exists_eq_mul_pow p (-j).toNat (by omega)
    have hjas : j = -((a * p ^ s : ℕ) : ℤ) := by
      rw [← has, Int.toNat_of_nonneg (by omega), neg_neg]
    rw [hjas, hD, coordFinsupp_single_mul_pow, polarSum_single]
    refine le_sup_left (α := AddSubgroup k⸨X⸩) ?_
    have := single_sub_single_mem p (-(a : ℤ)) s (z.coeff (-((a * p ^ s : ℕ) : ℤ)))
    rwa [show -(a : ℤ) * p ^ s = -((a * p ^ s : ℕ) : ℤ) by push_cast; ring] at this
  · rw [hD, coordFinsupp_ofPowerSeries, map_zero, sub_zero]
    exact le_sup_right (α := AddSubgroup k⸨X⸩) (coe_mem_integralPart _)

/-- A Laurent series `z` minus the sum of the `single (-(a : ℤ)) (artinSchreierCoord p a z)` is
`y ^ p - y` plus a power series. -/
theorem sub_sum_coord_mem (z : k⸨X⸩) :
    z - ∑ a ∈ coordSupport p z, single (-(a : ℤ)) (artinSchreierCoord p a z) ∈
      artinSchreierRange k⸨X⸩ p ⊔ integralPart k := by
  have := sub_polarSum_coordFinsupp_mem p z
  rwa [polarSum_apply, coordFinsupp, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Finsupp.onFinset_sum _ fun _ ↦ single_eq_zero] at this

/-- A Laurent series is `y ^ p - y` plus a power series if and only if all its Artin–Schreier
coordinates vanish ([Neukirch–Schmidt–Wingberg 2008, Lem. 6.1.6][NeukirchEtAl2008]). -/
theorem mem_sup_iff_forall_coord_eq_zero {z : k⸨X⸩} :
    z ∈ artinSchreierRange k⸨X⸩ p ⊔ integralPart k ↔ ∀ a, artinSchreierCoord p a z = 0 := by
  refine ⟨fun hz a ↦ artinSchreierCoord_eq_zero_of_mem p a hz, fun h ↦ ?_⟩
  have h0 : coordFinsupp p z = 0 := by
    ext a
    exact h a
  simpa [h0] using sub_polarSum_coordFinsupp_mem p z

/-- The Artin–Schreier normal form of `k⸨X⸩`: the classes modulo the image of the Artin–Schreier map
and `k⟦X⟧` correspond to the finitely supported families `g` of coefficients indexed by the positive
integers prime to `p`, through `polarSum p g`, the sum of the `single (-(a : ℤ)) (g a)`
([Abrashkin 2010, §2.2][Abrashkin2010];
[Neukirch–Schmidt–Wingberg 2008, Lem. 6.1.6][NeukirchEtAl2008]). -/
def polarQuotientEquiv :
    (PrimeToPNat p →₀ k) ≃+ ArtinSchreierPolarQuotient k⸨X⸩ p (integralPart k) where
  toFun g := ArtinSchreierPolarQuotient.mk p _ (polarSum p g)
  invFun := ArtinSchreierPolarQuotient.lift p (coordFinsupp p)
    (fun y ↦ by
      ext a
      exact artinSchreierCoord_pow_sub_self p a y)
    fun i hi ↦ by
      ext a
      exact artinSchreierCoord_eq_zero_of_mem p a (le_sup_right (α := AddSubgroup k⸨X⸩) hi)
  left_inv g := by simp
  right_inv q := ArtinSchreierPolarQuotient.induction_on p q fun z ↦ by
    rw [ArtinSchreierPolarQuotient.lift_mk, ← sub_eq_zero, ← map_sub,
      ArtinSchreierPolarQuotient.mk_eq_zero_iff, ← neg_mem_iff, neg_sub]
    exact sub_polarSum_coordFinsupp_mem p z
  map_add' g h := by simp

/-- The normal form sends the single coordinate `c` at `a` to the class of `single (-(a : ℤ)) c`. -/
@[simp]
theorem polarQuotientEquiv_single (a : PrimeToPNat p) (c : k) :
    polarQuotientEquiv p (Finsupp.single a c) =
      ArtinSchreierPolarQuotient.mk p (integralPart k) (single (-(a : ℤ)) c) :=
  congrArg (ArtinSchreierPolarQuotient.mk p (integralPart k)) (polarSum_single p a c)

/-- The coordinates of the class of `z` are the `artinSchreierCoord p a z`. -/
@[simp]
theorem polarQuotientEquiv_symm_mk_apply (z : k⸨X⸩) (a : PrimeToPNat p) :
    (polarQuotientEquiv p).symm (ArtinSchreierPolarQuotient.mk p (integralPart k) z) a =
      artinSchreierCoord p a z := rfl

/-- The Artin–Schreier normal form `polarQuotientEquiv p`, as a `ZMod p`-linear isomorphism, for a
`ZMod p`-module structure on `k`. -/
def polarQuotientLinearEquiv [Module (ZMod p) k] :
    (PrimeToPNat p →₀ k) ≃ₗ[ZMod p] ArtinSchreierPolarQuotient k⸨X⸩ p (integralPart k) :=
  (polarQuotientEquiv p).toLinearEquiv (ZMod.map_smul (polarQuotientEquiv p))

/-- `polarQuotientLinearEquiv p` is `polarQuotientEquiv p`. -/
@[simp]
theorem coe_polarQuotientLinearEquiv [Module (ZMod p) k] :
    ⇑(polarQuotientLinearEquiv p (k := k)) = polarQuotientEquiv p := rfl

/-- Modulo the image of the Artin–Schreier map, the monomial `single (-((a * p ^ s : ℕ) : ℤ)) c` is
congruent to `single (-(a : ℤ)) ((frobeniusEquiv k p).symm^[s] c)`. -/
theorem ArtinSchreierQuotient.mk_single_mul_pow (a : PrimeToPNat p) (s : ℕ) (c : k) :
    ArtinSchreierQuotient.mk p (single (-((a * p ^ s : ℕ) : ℤ)) c) =
      ArtinSchreierQuotient.mk p (single (-(a : ℤ)) ((frobeniusEquiv k p).symm^[s] c)) := by
  rw [ArtinSchreierQuotient.mk_eq_mk_iff]
  have := single_sub_single_mem p (-(a : ℤ)) s c
  rwa [show -(a : ℤ) * p ^ s = -((a * p ^ s : ℕ) : ℤ) by push_cast; ring] at this

/-- Modulo the image of the Artin–Schreier map and `A`, the monomial
`single (-((a * p ^ s : ℕ) : ℤ)) c` is congruent to
`single (-(a : ℤ)) ((frobeniusEquiv k p).symm^[s] c)`. -/
theorem ArtinSchreierPolarQuotient.mk_single_mul_pow (A : AddSubgroup k⸨X⸩) (a : PrimeToPNat p)
    (s : ℕ) (c : k) :
    ArtinSchreierPolarQuotient.mk p A (single (-((a * p ^ s : ℕ) : ℤ)) c) =
      ArtinSchreierPolarQuotient.mk p A (single (-(a : ℤ)) ((frobeniusEquiv k p).symm^[s] c)) :=
  congrArg (ArtinSchreierQuotient.toPolar p A) (ArtinSchreierQuotient.mk_single_mul_pow p a s c)

end Laurent

end LocalFieldReconstruction
