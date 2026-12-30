module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.ArtinSchreier.PoleFiltration
public import LocalFieldReconstruction.EqualChar.CompatibleSystem.RestrictionCoeff

/-!
# Twists and restrictions of the additive maps on the classes of Laurent series

Let `κ` be a perfect field of characteristic `p`. A family `D` of special coefficients acts on the
classes of `κ⸨X⸩` modulo the image of the Artin–Schreier map and the power series by the additive
map `evalPolar p D`, with values in `κ`. This file defines two operations on the additive maps `Φ`
from these classes to `κ`, and computes them on the maps `evalPolar p D`.

A ring automorphism `τ` of `κ` acts on the coefficients of the Laurent series, and so on their
classes, by `polarQuotientMap p`. The *twist* `frobeniusTwist p τ Φ` is the composite of `Φ` with
the action of the inverse of `τ`. In the paper, `κ` is the residue field of the maximal unramified
`p`-extension of a local field with a chosen uniformizer, and the automorphism $\mathrm{Fr} (t)$ of
that extension fixes the uniformizer and induces the Frobenius on `κ`; for `τ` the automorphism of
`κ` that a power of it induces, the twist `frobeniusTwist p τ` is the map that the paper attaches to
that power ([Abrashkin 2010, §3.5][Abrashkin2010]). For a nonzero power series `θ` with zero
constant coefficient, the *restriction* `restrictionDual p hθ hθ₀ Φ` is the composite of `Φ` with
the map `polarSubst p hθ hθ₀` that the substitution of `θ` induces on the classes; when `θ`
expresses the uniformizer of a field in that of a totally ramified extension, it is the map that the
inclusion of the fields induces on the additive maps.

On the maps `evalPolar p D`, the twist by the power of exponent `d : ℤ` of the Frobenius is the
shift `twistInt p d` of the second index, and the restriction along `θ` is `restrictionCoeff p θ`.
Over an infinite field `κ`, the twist by an automorphism that is not such a power sends no map
`evalPolar p D` with `D ≠ 0` to a map of that form. The twists compose, and the restriction commutes
with the twists, up to the action of the automorphism on the coefficients of `θ`.

## Main definitions

* `LocalFieldReconstruction.frobeniusTwist p τ Φ`: the twist of the additive map `Φ` by the ring
  automorphism `τ` of `κ`.
* `LocalFieldReconstruction.restrictionDual p hθ hθ₀ Φ`: the restriction of the additive map `Φ`
  along the power series `θ`.

## Main statements

* `LocalFieldReconstruction.frobeniusTwist_refl`, `LocalFieldReconstruction.frobeniusTwist_mul`: the
  twist by the identity is the identity, and the twist by a product is the composite of the twists.
* `LocalFieldReconstruction.restrictionDual_evalPolar`: the restriction along `θ` of `evalPolar p D`
  is `evalPolar p (restrictionCoeff p θ D)`.
* `LocalFieldReconstruction.frobeniusTwist_evalPolar_frobeniusZPow`,
  `LocalFieldReconstruction.frobeniusTwist_frobeniusZPow_eq_iff`: the twist of `evalPolar p D` by
  `frobeniusZPow κ p d` is `evalPolar p (twistInt p d D)`, and over an infinite field it is
  `evalPolar p E` only for `E = twistInt p d D`.
* `LocalFieldReconstruction.exists_eq_frobeniusZPow_of_frobeniusTwist_eq`: over an infinite field,
  an automorphism whose twist sends `evalPolar p D`, with `D ≠ 0`, to a map `evalPolar p E` is a
  power `frobeniusZPow κ p n` of the Frobenius.
* `LocalFieldReconstruction.polarQuotientMap_polarSubst`,
  `LocalFieldReconstruction.restrictionDual_frobeniusTwist`: the substitution of `θ` commutes with
  the base change of the coefficients along a ring homomorphism `γ`, the series `θ` being replaced
  by `PowerSeries.map γ θ`, and so the restriction commutes with the twists.

## Implementation notes

* The additive maps on the classes are not given a type of their own, and neither are the maps
  `evalPolar p D` among them: a statement on the paper's module $M_{K \infty}$, which
  `SpecialCoeff p κ` models, is a statement on the maps `evalPolar p D`, with `D` a family of
  special coefficients. The prime `p` is an explicit argument of every declaration, as in
  `LocalFieldReconstruction.evalPolar`.
* The paper states without proof that its system $\mathrm{Fr} (t)^{\bar n *}$ is special admissible
  only for the exponent `0` ([Abrashkin 2010, §3.5][Abrashkin2010]). For the exponents that are not
  integers this follows from
  `LocalFieldReconstruction.exists_eq_frobeniusZPow_of_frobeniusTwist_eq`, which is proved by
  Dedekind's lemma on the independence of characters, `linearIndependent_monoidHom`, applied to the
  powers of the Frobenius and to their composites with the automorphism.
* In the proof of [Abrashkin 2010, Prop. 6.1][Abrashkin2010], the paper uses
  [Abrashkin 2010, Prop. 3.5][Abrashkin2010] to show that the composite of the system attached to
  the smaller fields with the restriction of the twist attached to the larger ones is admissible,
  which amounts to the equality of the twists attached to the two comparable systems. The proof of
  that proposition uses that the map which the inclusion of the fields induces on the additive maps
  is surjective, which does not hold when the extension is ramified. The statements of this file
  serve a comparison of the twists that does not use that proposition: the twist by an automorphism
  that is not a power of the Frobenius of exponent in `ℤ` is excluded by
  `LocalFieldReconstruction.exists_eq_frobeniusZPow_of_frobeniusTwist_eq`, and the other twists are
  the shifts `twistInt p d`.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

open scoped LaurentSeries PowerSeries

namespace LocalFieldReconstruction

/-!
## Functoriality of the base change of the coefficients

In this section, `f` is a ring homomorphism between fields `k` and `k'` of characteristic a prime
number `p`, which are perfect in the statement on the classes of the monomials.
-/

section BaseChange

variable {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
  {k' : Type*} [Field k'] [CharP k' p] [PerfectRing k' p] (f : k →+* k')

/-- The map induced by `f` sends the class `polarQuotientMonomial p b x` of the monomial of exponent
`-(b : ℤ)` and coefficient `x` to the class `polarQuotientMonomial p b (f x)`. -/
@[simp]
theorem polarQuotientMap_polarQuotientMonomial (b : PrimeToPNat p) (x : k) :
    polarQuotientMap p f (polarQuotientMonomial p b x) = polarQuotientMonomial p b (f x) := by
  change polarQuotientMap p f (polarQuotientEquiv p (Finsupp.single b x)) =
    polarQuotientEquiv p (Finsupp.single b (f x))
  rw [polarQuotientMap_polarQuotientEquiv, Finsupp.mapRange_single]

omit [PerfectRing k p] in
/-- The map induced by the identity of `k` is the identity. -/
theorem polarQuotientMap_id :
    polarQuotientMap p (RingHom.id k) =
      AddMonoidHom.id (ArtinSchreierPolarQuotient k⸨X⸩ p (integralPart k)) :=
  AddMonoidHom.ext fun v ↦ ArtinSchreierPolarQuotient.induction_on p v fun z ↦ by
    rw [polarQuotientMap_mk, HahnSeries.mapRingHom_id, RingHom.id_apply, AddMonoidHom.id_apply]

omit [PerfectRing k p] [PerfectRing k' p] in
/-- The map induced by a composite `g.comp f` of ring homomorphisms between fields of characteristic
`p` is the composite of the maps induced by `f` and by `g`. -/
theorem polarQuotientMap_comp {k'' : Type*} [Field k''] [CharP k'' p] (g : k' →+* k'') :
    polarQuotientMap p (g.comp f) = (polarQuotientMap p g).comp (polarQuotientMap p f) :=
  AddMonoidHom.ext fun v ↦ ArtinSchreierPolarQuotient.induction_on p v fun z ↦ by
    rw [AddMonoidHom.comp_apply, polarQuotientMap_mk, polarQuotientMap_mk, polarQuotientMap_mk,
      HahnSeries.mapRingHom_comp, RingHom.comp_apply]

end BaseChange

/-!
## The twist and the restriction of an additive map

Throughout, `κ` is a perfect field of characteristic a prime number `p`, and `Φ` is an additive map
from the classes of `κ⸨X⸩` modulo the image of the Artin–Schreier map and the power series to `κ`.
-/

section Twist

variable (p : ℕ) [hp : Fact p.Prime] {κ : Type*} [Field κ] [CharP κ p] [PerfectRing κ p]

local notation "V°" => ArtinSchreierPolarQuotient κ⸨X⸩ p (integralPart κ)

/-- The twist by a ring automorphism `τ` of `κ` of an additive map `Φ` from the classes of `κ⸨X⸩`
modulo the image of the Artin–Schreier map and the power series to `κ`: the composite of `Φ` with
the map that `τ.symm` induces on the classes, so that its value at the class of a series `z` is the
value of `Φ` at the class of the series obtained by applying `τ.symm` to the coefficients of `z`.
When `τ` is the automorphism of the residue field that a power of the automorphism $\mathrm{Fr} (t)$
of the paper induces, `frobeniusTwist p τ` is the map that the paper attaches to that power
([Abrashkin 2010, §3.5][Abrashkin2010]). -/
def frobeniusTwist (τ : κ ≃+* κ) (Φ : V° →+ κ) : V° →+ κ :=
  Φ.comp (polarQuotientMap p (τ.symm : κ →+* κ))

omit [PerfectRing κ p] in
/-- The value of `frobeniusTwist p τ Φ` at a class `v` is the value of `Φ` at the image of `v` under
the map that `τ.symm` induces on the classes. -/
@[simp]
theorem frobeniusTwist_apply (τ : κ ≃+* κ) (Φ : V° →+ κ) (v : V°) :
    frobeniusTwist p τ Φ v = Φ (polarQuotientMap p (τ.symm : κ →+* κ) v) :=
  rfl

omit [PerfectRing κ p] in
/-- The twist by the identity of `κ` is the identity. -/
theorem frobeniusTwist_refl (Φ : V° →+ κ) : frobeniusTwist p (RingEquiv.refl κ) Φ = Φ :=
  AddMonoidHom.ext fun v ↦ by
    rw [frobeniusTwist_apply, RingEquiv.symm_refl, RingEquiv.toRingHom_refl, polarQuotientMap_id,
      AddMonoidHom.id_apply]

omit [PerfectRing κ p] in
/-- The twist by the product `τ * τ'` of two ring automorphisms of `κ`, which is the composite that
applies `τ'` first, is the twist by `τ'` followed by the twist by `τ`. -/
theorem frobeniusTwist_mul (τ τ' : κ ≃+* κ) (Φ : V° →+ κ) :
    frobeniusTwist p (τ * τ') Φ = frobeniusTwist p τ (frobeniusTwist p τ' Φ) := by
  have h : ((τ * τ').symm : κ →+* κ) = (τ'.symm : κ →+* κ).comp (τ.symm : κ →+* κ) :=
    RingHom.ext fun _ ↦ rfl
  exact AddMonoidHom.ext fun v ↦ by
    rw [frobeniusTwist_apply, frobeniusTwist_apply, frobeniusTwist_apply, h, polarQuotientMap_comp,
      AddMonoidHom.comp_apply]

/-- Let `κ` be a perfect field of characteristic `p`, let `f` be a ring endomorphism of `κ`, and let
`D` be a family of special coefficients. The value of `evalPolar p D` at the image of a class `v`
under the map induced by `f` is the sum, over the indices `a`, of the values of `sigmaPoly p (D a)`
at the images under `f` of the coordinates of `v`. Applied to the inverse of a ring automorphism of
`κ`, this computes the twist of `evalPolar p D` by that automorphism. -/
theorem evalPolar_polarQuotientMap (f : κ →+* κ) (D : SpecialCoeff p κ) (v : V°) :
    evalPolar p D (polarQuotientMap p f v) =
      ((polarQuotientEquiv p).symm v).sum fun a x ↦ sigmaPoly p (D a) (f x) := by
  rw [evalPolar_apply, polarQuotientEquiv_symm_polarQuotientMap,
    Finsupp.sum_mapRange_index fun a ↦ map_zero (sigmaPoly p (D a))]

/-- The restriction along a nonzero power series `θ` with zero constant coefficient of an additive
map `Φ` from the classes of `κ⸨X⸩` modulo the image of the Artin–Schreier map and the power series
to `κ`: the composite of `Φ` with the map `polarSubst p hθ hθ₀` that the substitution of `θ`
induces, so that its value at the class of a series `z` is the value of `Φ` at the class of the
series obtained by substituting `θ` for the variable in `z`. When `θ` expresses the uniformizer of a
field in that of a totally ramified extension, it is the map that the inclusion of the fields
induces on these additive maps. -/
def restrictionDual {θ : κ⟦X⟧} (hθ : PowerSeries.constantCoeff θ = 0) (hθ₀ : θ ≠ 0)
    (Φ : V° →+ κ) : V° →+ κ :=
  Φ.comp (polarSubst p hθ hθ₀)

omit [PerfectRing κ p] in
/-- For a nonzero power series `θ` with zero constant coefficient, the value of
`restrictionDual p hθ hθ₀ Φ` at a class `v` is the value of `Φ` at `polarSubst p hθ hθ₀ v`. -/
@[simp]
theorem restrictionDual_apply {θ : κ⟦X⟧} (hθ : PowerSeries.constantCoeff θ = 0) (hθ₀ : θ ≠ 0)
    (Φ : V° →+ κ) (v : V°) : restrictionDual p hθ hθ₀ Φ v = Φ (polarSubst p hθ hθ₀ v) :=
  rfl

/-- For a nonzero power series `θ` with zero constant coefficient, the restriction along `θ` of the
action `evalPolar p D` of a family `D` of special coefficients is the action of
`restrictionCoeff p θ D`. -/
theorem restrictionDual_evalPolar {θ : κ⟦X⟧} (hθ : PowerSeries.constantCoeff θ = 0) (hθ₀ : θ ≠ 0)
    (D : SpecialCoeff p κ) :
    restrictionDual p hθ hθ₀ (evalPolar p D) = evalPolar p (restrictionCoeff p θ D) :=
  AddMonoidHom.ext fun v ↦ (evalPolar_restrictionCoeff p hθ hθ₀ D v).symm

/-! ## The twists by the powers of the Frobenius -/

/-- The inverse of the power of exponent `d` of the Frobenius is the power of exponent `-d`. -/
theorem frobeniusZPow_symm (d : ℤ) : (frobeniusZPow κ p d).symm = frobeniusZPow κ p (-d) :=
  RingEquiv.ext fun x ↦ (frobeniusZPow κ p d).symm_apply_eq.2 <| by
    rw [← frobeniusZPow_add, add_neg_cancel, frobeniusZPow_zero, RingEquiv.refl_apply]

/-- The combination of the powers of the Frobenius whose coefficients are those of index `a` of
`twistInt p d D` is the combination with the coefficients `D a`, composed with the power of exponent
`-d` of the Frobenius. -/
theorem sigmaPoly_twistInt (d : ℤ) (D : SpecialCoeff p κ) (a : PrimeToPNat p) (x : κ) :
    sigmaPoly p (twistInt p d D a) x = sigmaPoly p (D a) (frobeniusZPow κ p (-d) x) := by
  have h : twistInt p d D a = (D a).equivMapDomain (Equiv.addRight (-d)) := rfl
  rw [h, sigmaPoly_apply, Finsupp.sum_equivMapDomain, sigmaPoly_apply]
  refine Finsupp.sum_congr fun n _ ↦ ?_
  rw [Equiv.coe_addRight, frobeniusZPow_add]

/-- The twist by the power of exponent `d : ℤ` of the Frobenius of the action `evalPolar p D` of a
family `D` of special coefficients is the action of `twistInt p d D`, the family `D` with its second
index shifted by `d`. For `d = 1`, the shift `twistInt p 1` sends `specialGen p a n` to
`specialGen p a (n - 1)`, as the map that the automorphism $\mathrm{Fr} (t)$ of the paper induces
does on the corresponding generators of the paper ([Abrashkin 2010, Prop. 2.1][Abrashkin2010]). -/
theorem frobeniusTwist_evalPolar_frobeniusZPow (d : ℤ) (D : SpecialCoeff p κ) :
    frobeniusTwist p (frobeniusZPow κ p d) (evalPolar p D) = evalPolar p (twistInt p d D) :=
  AddMonoidHom.ext fun v ↦ by
    rw [frobeniusTwist_apply, frobeniusZPow_symm, evalPolar_polarQuotientMap, evalPolar_apply]
    exact Finsupp.sum_congr fun a _ ↦ (sigmaPoly_twistInt p d D a _).symm

/-! ## The twists by the other automorphisms -/

/-- Let `κ` be an infinite perfect field of characteristic `p`, and let `τ` be a ring automorphism
of `κ` that is none of the powers `frobeniusZPow κ p n` of the Frobenius, with `n : ℤ`. If two
combinations `sigmaPoly p c` and `sigmaPoly p e` of these powers satisfy
`sigmaPoly p c (τ x) = sigmaPoly p e x` for every `x`, then `c = 0` and `e = 0`. Indeed, the powers
of the Frobenius and their composites with `τ` are pairwise distinct multiplicative maps from `κ` to
`κ`, and such maps are linearly independent, by `linearIndependent_monoidHom`. -/
theorem eq_zero_of_forall_sigmaPoly_comp_eq [Infinite κ] {τ : κ ≃+* κ}
    (hτ : ∀ n : ℤ, τ ≠ frobeniusZPow κ p n) {c e : ℤ →₀ κ}
    (h : ∀ x, sigmaPoly p c (τ x) = sigmaPoly p e x) : c = 0 ∧ e = 0 := by
  -- the multiplicative maps `x ↦ frobeniusZPow κ p n (τ x)` and `frobeniusZPow κ p m`
  let χ : ℤ ⊕ ℤ → (κ →* κ) := Sum.elim
    (fun n ↦ ((frobeniusZPow κ p n * τ : κ ≃+* κ) : κ →* κ))
    fun m ↦ ((frobeniusZPow κ p m : κ ≃+* κ) : κ →* κ)
  -- a composite with `τ` is not a power of the Frobenius
  have hne : ∀ n m : ℤ, (∀ x, frobeniusZPow κ p n (τ x) = frobeniusZPow κ p m x) → False :=
    fun n m hx ↦ hτ (-n + m) (RingEquiv.ext fun x ↦ by
      rw [frobeniusZPow_add, ← hx, ← frobeniusZPow_add, neg_add_cancel, frobeniusZPow_zero,
        RingEquiv.refl_apply])
  -- these maps are pairwise distinct
  have hχ : Function.Injective χ := by
    rintro (n | n) (m | m) hnm
    · refine congrArg Sum.inl (frobeniusZPow_injective (κ := κ) p (RingEquiv.ext fun x ↦ ?_))
      have hx : frobeniusZPow κ p n (τ (τ.symm x)) = frobeniusZPow κ p m (τ (τ.symm x)) :=
        DFunLike.congr_fun hnm (τ.symm x)
      rwa [τ.apply_symm_apply] at hx
    · exact (hne n m fun x ↦ DFunLike.congr_fun hnm x).elim
    · exact (hne m n fun x ↦ (DFunLike.congr_fun hnm x).symm).elim
    · exact congrArg Sum.inr
        (frobeniusZPow_injective (κ := κ) p (RingEquiv.ext fun x ↦ DFunLike.congr_fun hnm x))
  -- the relation between them that `h` gives has zero coefficients
  have h0 : ∀ i ∈ c.support.disjSum e.support, Sum.elim (fun n ↦ c n) (fun m ↦ -e m) i = 0 := by
    refine linearIndependent_iff'.1 ((linearIndependent_monoidHom κ κ).comp χ hχ) _ _
      (funext fun x ↦ ?_)
    rw [Finset.sum_apply, Finset.sum_disjSum]
    simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Pi.smul_apply, smul_eq_mul, neg_mul,
      Finset.sum_neg_distrib, Pi.zero_apply, χ]
    exact add_neg_eq_zero.2 (h x)
  exact ⟨Finsupp.support_eq_empty.1 <| Finset.eq_empty_of_forall_notMem fun n hn ↦
      Finsupp.mem_support_iff.1 hn (h0 (Sum.inl n) (Finset.inl_mem_disjSum.2 hn)),
    Finsupp.support_eq_empty.1 <| Finset.eq_empty_of_forall_notMem fun m hm ↦
      Finsupp.mem_support_iff.1 hm (neg_eq_zero.1 (h0 (Sum.inr m) (Finset.inr_mem_disjSum.2 hm)))⟩

/-- Let `κ` be an infinite perfect field of characteristic `p`, let `D` be a nonzero family of
special coefficients, and let `τ` be a ring automorphism of `κ`. If the twist by `τ` of the action
`evalPolar p D` is the action `evalPolar p E` of a family `E` of special coefficients, then `τ` is a
power `frobeniusZPow κ p n` of the Frobenius, with `n : ℤ`. It follows that, when `τ` is induced by
a power of the automorphism $\mathrm{Fr} (t)$ of the paper whose exponent is not an integer, the
twist `frobeniusTwist p τ` sends no map `evalPolar p D` with `D ≠ 0` to a map of that form, that is,
the paper's map attached to that power does not preserve the module that `SpecialCoeff p κ` models,
and so is not special admissible, which the paper states without proof
([Abrashkin 2010, §3.5][Abrashkin2010]). -/
theorem exists_eq_frobeniusZPow_of_frobeniusTwist_eq [Infinite κ] {D E : SpecialCoeff p κ}
    (hD : D ≠ 0) {τ : κ ≃+* κ} (h : frobeniusTwist p τ (evalPolar p D) = evalPolar p E) :
    ∃ n : ℤ, τ = frobeniusZPow κ p n := by
  by_contra hτ
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hD
  refine ha (eq_zero_of_forall_sigmaPoly_comp_eq p (fun n hn ↦ hτ ⟨n, hn⟩) (c := E a) (e := D a)
    fun y ↦ ?_).2
  have hy := DFunLike.congr_fun h (polarQuotientMonomial p a (τ y))
  rw [frobeniusTwist_apply, polarQuotientMap_polarQuotientMonomial, RingHom.coe_coe,
    RingEquiv.symm_apply_apply, evalPolar_monomial, evalPolar_monomial] at hy
  exact hy.symm

/-- Let `κ` be an infinite perfect field of characteristic `p`, and let `D` and `E` be families of
special coefficients. The twist by the power of exponent `d : ℤ` of the Frobenius of the action
`evalPolar p D` is the action `evalPolar p E` if and only if `E = twistInt p d D`. -/
theorem frobeniusTwist_frobeniusZPow_eq_iff [Infinite κ] (d : ℤ) (D E : SpecialCoeff p κ) :
    frobeniusTwist p (frobeniusZPow κ p d) (evalPolar p D) = evalPolar p E ↔
      E = twistInt p d D := by
  rw [frobeniusTwist_evalPolar_frobeniusZPow]
  exact ⟨fun h ↦ (evalPolar_injective p fun v ↦ DFunLike.congr_fun h v).symm, fun h ↦ by rw [h]⟩

end Twist

/-!
## The restriction and the twists

In this section, `κ` and `κ'` are fields of characteristic a prime number `p`.
-/

section Naturality

variable (p : ℕ) [hp : Fact p.Prime] {κ κ' : Type*} [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field κ'] [CharP κ' p] [PerfectRing κ' p]

local notation "V°" => ArtinSchreierPolarQuotient κ⸨X⸩ p (integralPart κ)

omit [PerfectRing κ p] [PerfectRing κ' p] in
/-- Let `γ` be a ring homomorphism between fields `κ` and `κ'` of characteristic `p`, let `θ` be a
nonzero power series over `κ` with zero constant coefficient, and let `θ₂` be a nonzero power series
over `κ'` with zero constant coefficient such that `PowerSeries.map γ θ = θ₂`. Then the map that `γ`
induces on the classes of Laurent series intertwines the map `polarSubst p hθ hθ₀` that the
substitution of `θ` induces with the map `polarSubst p hθ₂ hθ₂₀` that the substitution of `θ₂`
induces. The conditions on `θ₂` follow from those on `θ`; the series `θ₂` is an argument so that it
can be given in a normal form. -/
theorem polarQuotientMap_polarSubst (γ : κ →+* κ') {θ : κ⟦X⟧}
    (hθ : PowerSeries.constantCoeff θ = 0) (hθ₀ : θ ≠ 0) {θ₂ : κ'⟦X⟧}
    (hθ₂ : PowerSeries.constantCoeff θ₂ = 0) (hθ₂₀ : θ₂ ≠ 0) (h : PowerSeries.map γ θ = θ₂)
    (v : V°) :
    polarQuotientMap p γ (polarSubst p hθ hθ₀ v) =
      polarSubst p hθ₂ hθ₂₀ (polarQuotientMap p γ v) :=
  ArtinSchreierPolarQuotient.induction_on p v fun z ↦ by
    rw [polarSubst_mk, polarQuotientMap_mk, polarQuotientMap_mk, polarSubst_mk,
      TauCeti.LaurentSeries.mapRingHom_substAlgHom hθ hθ₀ γ hθ₂ hθ₂₀ h z]

omit [PerfectRing κ p] in
/-- Let `γ` be a ring automorphism of `κ`, let `θ` and `θ₂` be nonzero power series over `κ` with
zero constant coefficient such that `PowerSeries.map (γ : κ →+* κ) θ = θ₂`, and let `Φ` be an
additive map from the classes of `κ⸨X⸩` modulo the image of the Artin–Schreier map and the power
series to `κ`. Then the restriction along `θ₂` of the twist of `Φ` by `γ` is the twist by `γ` of the
restriction of `Φ` along `θ`: the restriction commutes with the twists, the automorphism acting on
the coefficients of the power series. -/
theorem restrictionDual_frobeniusTwist (γ : κ ≃+* κ) {θ : κ⟦X⟧}
    (hθ : PowerSeries.constantCoeff θ = 0) (hθ₀ : θ ≠ 0) {θ₂ : κ⟦X⟧}
    (hθ₂ : PowerSeries.constantCoeff θ₂ = 0) (hθ₂₀ : θ₂ ≠ 0)
    (h : PowerSeries.map (γ : κ →+* κ) θ = θ₂) (Φ : V° →+ κ) :
    restrictionDual p hθ₂ hθ₂₀ (frobeniusTwist p γ Φ) =
      frobeniusTwist p γ (restrictionDual p hθ hθ₀ Φ) := by
  have h' : PowerSeries.map (γ.symm : κ →+* κ) θ₂ = θ := PowerSeries.ext fun n ↦ by
    rw [← h, PowerSeries.coeff_map, PowerSeries.coeff_map, RingHom.coe_coe,
      RingHom.coe_coe, RingEquiv.symm_apply_apply]
  exact AddMonoidHom.ext fun v ↦
    congrArg Φ (polarQuotientMap_polarSubst p (γ.symm : κ →+* κ) hθ₂ hθ₂₀ hθ hθ₀ h' v)

end Naturality

end LocalFieldReconstruction
