module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.CompatibleSystem.FrobeniusTwistDual

/-!
# The rigidity of the twist between comparable special admissible maps

Let `κ` be a perfect field of characteristic `p`. In the paper, `κ` is the residue field of the
maximal unramified `p`-extensions of two pairs of local fields, each pair a field and a larger field
containing it, and a system of maps from the modules attached to the larger field of the first pair
to those attached to the larger field of the second is *comparable* with a system between the
modules attached to the smaller fields when the maps that the inclusions of the fields induce
intertwine the two systems ([Abrashkin 2010, §3.7][Abrashkin2010]). On the module `SpecialCoeff p κ`
of special coefficients, the map that the inclusion of a smaller field in a larger one induces is
the restriction `restrictionCoeff p θ` along the power series `θ` that expresses the uniformizer of
the smaller field in that of the larger, and the two systems are special admissible linear maps: `G`
for the larger fields and `F` for the smaller ones.

This file proves that `F` and `G` are not comparable up to a nontrivial twist. Let `θ` and `θ₁` be
nonzero power series with zero constant coefficient and nonzero derivative. If the composite of `G`
and of the restriction along `θ₁` is the composite of the restriction along `θ`, of `F` and of the
shift `twistInt p d` of the second index, the shift being applied before or after `F`, then `d = 0`.
Over an infinite field `κ`, the same holds for the twist `frobeniusTwist p τ` by any ring
automorphism `τ` of `κ`, which acts on the additive maps from the classes of Laurent series to `κ`,
in particular on the actions `evalPolar p D` of the families of special coefficients: such a `τ` is
the identity. It follows that, if the twists by the inverses of two automorphisms `nL` and `nK` of
the actions of two special admissible maps are comparable, then `nL = nK`.

The proofs use the depth filtration `depthLT p κ ρ`. A special admissible map and its inverse
preserve it, the restriction along a power series preserves it, and the shift `twistInt p d`
translates it by `d`. When the derivative of `θ` is nonzero, the restriction along `θ` of some
generator `specialGen p b (-1)`, which has depth below `0`, does not have depth below `-1`. A shift
by `d ≠ 0` between the two composites contradicts this, for `θ` when `d < 0` and for `θ₁` when
`0 < d`. The twist by an automorphism that is not a power of the Frobenius is excluded by
`LocalFieldReconstruction.exists_eq_frobeniusZPow_of_frobeniusTwist_eq`, and the twist by the power
of exponent `d` is the shift `twistInt p d`.

## Main statements

* `LocalFieldReconstruction.IsSpecialAdmissible.map_mem_depthLT_iff`: a special admissible map and
  its inverse preserve the depth filtration.
* `LocalFieldReconstruction.exists_specialGen_notMem_depthLT`: the restriction along a power series
  with nonzero derivative of some generator `specialGen p b (-1)` does not have depth below `-1`.
* `LocalFieldReconstruction.eq_zero_of_comparable_twistInt_outer`,
  `LocalFieldReconstruction.eq_zero_of_comparable_twistInt_inner`: two special admissible maps that
  are comparable up to the shift `twistInt p d`, applied after or before the map for the smaller
  fields, have `d = 0`.
* `LocalFieldReconstruction.twist_eq_refl_of_comparable_outer`,
  `LocalFieldReconstruction.twist_eq_refl_of_comparable_inner`: over an infinite field, two special
  admissible maps that are comparable up to the twist by a ring automorphism `τ` of `κ` have
  `τ = RingEquiv.refl κ`.
* `LocalFieldReconstruction.eq_of_comparable_frobeniusTwist`: over an infinite field, if the twists
  by `nL.symm` and by `nK.symm` of the actions of two special admissible maps are comparable, then
  `nL = nK`.

## Implementation notes

* In the proof of [Abrashkin 2010, Prop. 6.1][Abrashkin2010], the paper compares the twists attached
  to two comparable systems through [Abrashkin 2010, Prop. 3.5][Abrashkin2010], by which the system
  attached to the smaller fields is admissible when the one attached to the larger fields is
  admissible and compatible with the action of the inertia subgroups. The proof of that proposition
  uses that the map which the inclusion of the fields induces on the modules is surjective, which
  does not hold when the extension is ramified. The statements of this file replace that use of the
  proposition: they compare the twists directly, and their proofs use neither the proposition nor
  the surjectivity.
* The power series `θ` and `θ₁` are assumed to have a nonzero derivative. This holds for the series
  that expresses the uniformizer of a field in that of a finite separable totally ramified
  extension, and it is the only form in which separability enters.
* Nothing is assumed on the inverses of `F` and `G`: the inverse of a special admissible map
  preserves the depth filtration, by
  `LocalFieldReconstruction.IsSpecialArray.mem_depthLT_of_arrayMap_mem`.
* The twist `frobeniusTwist p τ` acts on the additive maps on the classes of Laurent series, and
  need not send the action of a family of special coefficients to such an action. In
  `LocalFieldReconstruction.twist_eq_refl_of_comparable_inner`, where the twist is applied before
  `F`, the hypothesis therefore provides, for each `D`, a family whose action is the twisted one. In
  the paper, the systems are defined on a module that the twists preserve, and no such family is
  needed.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

open scoped PowerSeries

namespace LocalFieldReconstruction

/-!
## The depth of a family of special coefficients

In this section, `κ` is a field and `p` is a natural number.
-/

section Depth

variable (p : ℕ) {κ : Type*} [Field κ]

/-- For `n < ρ`, the generator `specialGen p b n` has depth below `ρ`. -/
theorem specialGen_mem_depthLT {b : PrimeToPNat p} {n ρ : ℤ} (h : n < ρ) :
    (specialGen p b n : SpecialCoeff p κ) ∈ depthLT p κ ρ := fun a m hm ↦ by
  rw [specialGen_apply, ite_eq_right]
  rintro ⟨-, rfl⟩
  omega

variable {p} in
/-- A family of special coefficients whose coefficient of index `(a, n)` is nonzero does not have
depth below `ρ` for `ρ ≤ n`. -/
theorem notMem_depthLT_of_apply_ne_zero {D : SpecialCoeff p κ} {a : PrimeToPNat p} {n ρ : ℤ}
    (hρ : ρ ≤ n) (h : D a n ≠ 0) : D ∉ depthLT p κ ρ := fun hD ↦ h (hD a n hρ)

end Depth

/-!
## Special admissible maps and the depth filtration

From here on, `κ` is a perfect field of characteristic a prime number `p`, the maps `F` and `G` are
linear endomorphisms of the module of special coefficients, and `θ` and `θ₁` are power series over
`κ`.
-/

variable (p : ℕ) [hp : Fact p.Prime] {κ : Type*} [Field κ] [CharP κ p] [PerfectRing κ p]
  {F G : SpecialCoeff p κ →ₗ[κ] SpecialCoeff p κ} {θ θ₁ : κ⟦X⟧}

section Admissible

variable {p}

/-- A special admissible endomorphism of the module of special coefficients is injective. -/
theorem IsSpecialAdmissible.injective (hF : IsSpecialAdmissible p F) : Function.Injective F :=
  hF.bijective.1

/-- A special admissible endomorphism of the module of special coefficients is surjective. -/
theorem IsSpecialAdmissible.surjective (hF : IsSpecialAdmissible p F) : Function.Surjective F :=
  hF.bijective.2

/-- Let `F` be a special admissible endomorphism of the module of special coefficients. Then `F D`
has depth below `ρ` if and only if `D` has depth below `ρ`: both `F` and its inverse preserve the
depth filtration. -/
theorem IsSpecialAdmissible.map_mem_depthLT_iff (hF : IsSpecialAdmissible p F) {ρ : ℤ}
    {D : SpecialCoeff p κ} : F D ∈ depthLT p κ ρ ↔ D ∈ depthLT p κ ρ := by
  rw [hF.2]
  exact ⟨hF.1.mem_depthLT_of_arrayMap_mem, arrayMap_mem_depthLT p _⟩

end Admissible

/-! ## The depth of the restriction of a generator -/

/-- Let `θ` be a nonzero power series with zero constant coefficient and nonzero derivative. Then
there are indices `a` and `b` such that the coefficient of index `(a, -1)` of the restriction along
`θ` of the generator `specialGen p b (-1)` is nonzero. -/
theorem exists_restrictionCoeff_specialGen_ne_zero (hθ : PowerSeries.constantCoeff θ = 0)
    (hθ₀ : θ ≠ 0) (hθ' : d⁄dX θ ≠ 0) :
    ∃ a b : PrimeToPNat p, restrictionCoeff p θ (specialGen p b (-1)) a (-1) ≠ 0 := by
  obtain ⟨a, b, h⟩ := exists_restrCoeff_ne_zero p hθ hθ₀ hθ'
  refine ⟨a, b, ?_⟩
  rw [restrictionCoeff_specialGen_neg_one]
  exact (frobeniusZPow κ p (-1)).map_ne_zero_iff.2 h

/-- Let `θ` be a nonzero power series with zero constant coefficient and nonzero derivative. Then
there is an index `b` such that the restriction along `θ` of the generator `specialGen p b (-1)`,
which has depth below `0`, does not have depth below `-1`. -/
theorem exists_specialGen_notMem_depthLT (hθ : PowerSeries.constantCoeff θ = 0) (hθ₀ : θ ≠ 0)
    (hθ' : d⁄dX θ ≠ 0) :
    ∃ b : PrimeToPNat p, restrictionCoeff p θ (specialGen p b (-1)) ∉ depthLT p κ (-1) := by
  obtain ⟨a, b, h⟩ := exists_restrictionCoeff_specialGen_ne_zero p hθ hθ₀ hθ'
  exact ⟨b, notMem_depthLT_of_apply_ne_zero le_rfl h⟩

/-!
## The twists by the powers of the Frobenius

The twist by the power of exponent `d : ℤ` of the Frobenius is the shift `twistInt p d` on the
module of special coefficients.
-/

/-- Let `G` be a special admissible endomorphism of the module of special coefficients, let `θ` and
`θ₁` be nonzero power series with zero constant coefficient and nonzero derivative, and let `T` be a
map of the module to itself such that `T D` has depth below `ρ` if and only if `D` has depth below
`ρ + d`. If `restrictionCoeff p θ₁ (G D) = T (restrictionCoeff p θ D)` for every `D`, then
`d = 0`. -/
private theorem eq_zero_of_comparable_of_mem_depthLT_iff (hG : IsSpecialAdmissible p G)
    (hθ : PowerSeries.constantCoeff θ = 0) (hθ₀ : θ ≠ 0) (hθ' : d⁄dX θ ≠ 0)
    (hθ₁ : PowerSeries.constantCoeff θ₁ = 0) (hθ₁₀ : θ₁ ≠ 0) (hθ₁' : d⁄dX θ₁ ≠ 0) {d : ℤ}
    {T : SpecialCoeff p κ → SpecialCoeff p κ}
    (hT : ∀ (ρ : ℤ) (D : SpecialCoeff p κ), T D ∈ depthLT p κ ρ ↔ D ∈ depthLT p κ (ρ + d))
    (h : ∀ D, restrictionCoeff p θ₁ (G D) = T (restrictionCoeff p θ D)) : d = 0 := by
  rcases lt_trichotomy d 0 with hd | hd | hd
  · -- for `d < 0`, the restriction along `θ` of a generator of depth below `0` has depth below `d`
    obtain ⟨b, hb⟩ := exists_specialGen_notMem_depthLT p hθ hθ₀ hθ'
    refine (hb (depthLT_mono p κ (by omega) ((hT 0 _).1 ?_))).elim
    rw [← h]
    exact restrictionCoeff_mem_depthLT p θ₁
      (hG.map_mem_depthLT_iff.2 (specialGen_mem_depthLT p (by omega)))
  · exact hd
  · -- for `0 < d`, the restriction along `θ₁` of such a generator, which is some `G D`, has depth
    -- below `-d`
    obtain ⟨b, hb⟩ := exists_specialGen_notMem_depthLT p hθ₁ hθ₁₀ hθ₁'
    obtain ⟨D, hD⟩ := hG.surjective (specialGen p b (-1))
    have hD₀ : G D ∈ depthLT p κ 0 := by
      rw [hD]
      exact specialGen_mem_depthLT p (by omega)
    refine (hb (depthLT_mono p κ (by omega : -d ≤ -1) ?_)).elim
    rw [← hD, h, hT, neg_add_cancel]
    exact restrictionCoeff_mem_depthLT p θ (hG.map_mem_depthLT_iff.1 hD₀)

/-- Let `F` and `G` be special admissible endomorphisms of the module of special coefficients over a
perfect field `κ` of characteristic `p`, and let `θ` and `θ₁` be nonzero power series over `κ` with
zero constant coefficient and nonzero derivative. If the composite of `G` and of the restriction
along `θ₁` is the composite of the restriction along `θ`, of `F` and of the shift `twistInt p d`,
then `d = 0`: two special admissible maps that are comparable up to a shift applied after the map
for the smaller fields are comparable. In the proof of [Abrashkin 2010, Prop. 6.1][Abrashkin2010],
this takes the place, for the twists by the powers of the Frobenius, of
[Abrashkin 2010, Prop. 3.5][Abrashkin2010], whose proof uses a surjectivity that fails for the
ramified extensions; it is proved here through the depth filtration. -/
theorem eq_zero_of_comparable_twistInt_outer (hF : IsSpecialAdmissible p F)
    (hG : IsSpecialAdmissible p G) (hθ : PowerSeries.constantCoeff θ = 0) (hθ₀ : θ ≠ 0)
    (hθ' : d⁄dX θ ≠ 0) (hθ₁ : PowerSeries.constantCoeff θ₁ = 0) (hθ₁₀ : θ₁ ≠ 0)
    (hθ₁' : d⁄dX θ₁ ≠ 0) {d : ℤ}
    (h : restrictionCoeff p θ₁ ∘ₗ G =
      (twistInt (κ := κ) p d : SpecialCoeff p κ →ₗ[κ] SpecialCoeff p κ) ∘ₗ F ∘ₗ
        restrictionCoeff p θ) :
    d = 0 :=
  eq_zero_of_comparable_of_mem_depthLT_iff p hG hθ hθ₀ hθ' hθ₁ hθ₁₀ hθ₁'
    (T := fun D ↦ twistInt p d (F D))
    (fun _ _ ↦ mem_depthLT_twistInt.trans hF.map_mem_depthLT_iff) fun D ↦ LinearMap.congr_fun h D

/-- Let `F` and `G` be special admissible endomorphisms of the module of special coefficients over a
perfect field `κ` of characteristic `p`, and let `θ` and `θ₁` be nonzero power series over `κ` with
zero constant coefficient and nonzero derivative. If the composite of `G` and of the restriction
along `θ₁` is the composite of the restriction along `θ`, of the shift `twistInt p d` and of `F`,
then `d = 0`: two special admissible maps that are comparable up to a shift applied before the map
for the smaller fields are comparable. As
`LocalFieldReconstruction.eq_zero_of_comparable_twistInt_outer`, this is proved through the depth
filtration, and not as [Abrashkin 2010, Prop. 3.5][Abrashkin2010], whose proof uses a surjectivity
that fails for the ramified extensions. -/
theorem eq_zero_of_comparable_twistInt_inner (hF : IsSpecialAdmissible p F)
    (hG : IsSpecialAdmissible p G) (hθ : PowerSeries.constantCoeff θ = 0) (hθ₀ : θ ≠ 0)
    (hθ' : d⁄dX θ ≠ 0) (hθ₁ : PowerSeries.constantCoeff θ₁ = 0) (hθ₁₀ : θ₁ ≠ 0)
    (hθ₁' : d⁄dX θ₁ ≠ 0) {d : ℤ}
    (h : restrictionCoeff p θ₁ ∘ₗ G =
      F ∘ₗ (twistInt (κ := κ) p d : SpecialCoeff p κ →ₗ[κ] SpecialCoeff p κ) ∘ₗ
        restrictionCoeff p θ) :
    d = 0 :=
  eq_zero_of_comparable_of_mem_depthLT_iff p hG hθ hθ₀ hθ' hθ₁ hθ₁₀ hθ₁'
    (T := fun D ↦ F (twistInt p d D))
    (fun _ _ ↦ hF.map_mem_depthLT_iff.trans mem_depthLT_twistInt) fun D ↦ LinearMap.congr_fun h D

/-!
## The twists by the ring automorphisms

In this section, `κ` is moreover infinite.
-/

/-- Let `F` and `G` be special admissible endomorphisms of the module of special coefficients over
an infinite perfect field `κ` of characteristic `p`, let `θ` and `θ₁` be nonzero power series over
`κ` with zero constant coefficient and nonzero derivative, and let `τ` be a ring automorphism of
`κ`. If, for every family `D`, the twist by `τ` of the action of `F (restrictionCoeff p θ D)` is the
action of `restrictionCoeff p θ₁ (G D)`, then `τ` is the identity: two special admissible maps that
are comparable up to a twist applied after the map for the smaller fields are comparable. In the
proof of [Abrashkin 2010, Prop. 6.1][Abrashkin2010], this takes the place of
[Abrashkin 2010, Prop. 3.5][Abrashkin2010], whose proof uses that the map which the inclusion of the
fields induces is surjective, which fails for the ramified extensions. Here, the automorphism is a
power of the Frobenius by `LocalFieldReconstruction.exists_eq_frobeniusZPow_of_frobeniusTwist_eq`,
and its exponent is zero by `LocalFieldReconstruction.eq_zero_of_comparable_twistInt_outer`. -/
theorem twist_eq_refl_of_comparable_outer [Infinite κ] (hF : IsSpecialAdmissible p F)
    (hG : IsSpecialAdmissible p G) (hθ : PowerSeries.constantCoeff θ = 0) (hθ₀ : θ ≠ 0)
    (hθ' : d⁄dX θ ≠ 0) (hθ₁ : PowerSeries.constantCoeff θ₁ = 0) (hθ₁₀ : θ₁ ≠ 0)
    (hθ₁' : d⁄dX θ₁ ≠ 0) {τ : κ ≃+* κ}
    (h : ∀ D, frobeniusTwist p τ (evalPolar p (F (restrictionCoeff p θ D))) =
      evalPolar p (restrictionCoeff p θ₁ (G D))) :
    τ = RingEquiv.refl κ := by
  -- the restriction of some generator is nonzero, and so is its image under `F`
  obtain ⟨b, hb⟩ := exists_specialGen_notMem_depthLT p hθ hθ₀ hθ'
  have hP : F (restrictionCoeff p θ (specialGen p b (-1))) ≠ 0 := fun h0 ↦ hb <| by
    rw [hF.injective (h0.trans (map_zero F).symm)]
    exact zero_mem _
  -- so `τ` is a power of the Frobenius, and its twist is a shift
  obtain ⟨d, rfl⟩ := exists_eq_frobeniusZPow_of_frobeniusTwist_eq p hP (h _)
  rw [eq_zero_of_comparable_twistInt_outer p hF hG hθ hθ₀ hθ' hθ₁ hθ₁₀ hθ₁' (d := d)
    (LinearMap.ext fun D ↦ (frobeniusTwist_frobeniusZPow_eq_iff p d _ _).1 (h D)),
    frobeniusZPow_zero]

/-- Let `F` and `G` be special admissible endomorphisms of the module of special coefficients over
an infinite perfect field `κ` of characteristic `p`, let `θ` and `θ₁` be nonzero power series over
`κ` with zero constant coefficient and nonzero derivative, and let `τ` be a ring automorphism of
`κ`. Suppose that, for every family `D`, there is a family `E` such that the twist by `τ` of the
action of `restrictionCoeff p θ D` is the action of `E` and `restrictionCoeff p θ₁ (G D) = F E`.
Then `τ` is the identity: two special admissible maps that are comparable up to a twist applied
before the map for the smaller fields are comparable. The family `E` is the twist of
`restrictionCoeff p θ D`, to which `F` is applied; in the paper, the systems are defined on a module
that the twists preserve, and the hypothesis is the commutation of the diagram of comparable systems
([Abrashkin 2010, §3.7][Abrashkin2010]) up to the twist. -/
theorem twist_eq_refl_of_comparable_inner [Infinite κ] (hF : IsSpecialAdmissible p F)
    (hG : IsSpecialAdmissible p G) (hθ : PowerSeries.constantCoeff θ = 0) (hθ₀ : θ ≠ 0)
    (hθ' : d⁄dX θ ≠ 0) (hθ₁ : PowerSeries.constantCoeff θ₁ = 0) (hθ₁₀ : θ₁ ≠ 0)
    (hθ₁' : d⁄dX θ₁ ≠ 0) {τ : κ ≃+* κ}
    (h : ∀ D, ∃ E, frobeniusTwist p τ (evalPolar p (restrictionCoeff p θ D)) = evalPolar p E ∧
      restrictionCoeff p θ₁ (G D) = F E) :
    τ = RingEquiv.refl κ := by
  -- the restriction of some generator is nonzero
  obtain ⟨b, hb⟩ := exists_specialGen_notMem_depthLT p hθ hθ₀ hθ'
  have hP : restrictionCoeff p θ (specialGen p b (-1)) ≠ 0 := fun h0 ↦ hb <| by
    rw [h0]
    exact zero_mem _
  -- so `τ` is a power of the Frobenius, and its twist is a shift
  obtain ⟨E₀, hE₀, -⟩ := h (specialGen p b (-1))
  obtain ⟨d, rfl⟩ := exists_eq_frobeniusZPow_of_frobeniusTwist_eq p hP hE₀
  rw [eq_zero_of_comparable_twistInt_inner p hF hG hθ hθ₀ hθ' hθ₁ hθ₁₀ hθ₁' (d := d)
    (LinearMap.ext fun D ↦ by
      obtain ⟨E, hE, hGE⟩ := h D
      exact hGE.trans (congrArg F ((frobeniusTwist_frobeniusZPow_eq_iff p d _ _).1 hE))),
    frobeniusZPow_zero]

/-- Let `gK` and `gL` be special admissible endomorphisms of the module of special coefficients over
an infinite perfect field `κ` of characteristic `p`, let `θ` and `θ₁` be nonzero power series over
`κ` with zero constant coefficient and nonzero derivative, and let `nL` and `nK` be ring
automorphisms of `κ`. Suppose that, for every family `D`, the restriction along `θ₁` of the twist by
`nL.symm` of the action of `gL D` is the twist by `nK.symm` of the action of
`gK (restrictionCoeff p θ D)`. Then `nL = nK`. In the paper, `gL` and `gK` are the special
admissible systems that are the composites of two comparable systems, attached to two pairs of
fields $K \subseteq L$ and $K' \subseteq L'$, with the twists by the automorphisms `nL` and `nK` of
the residue field, which are induced by the powers of exponents $\bar n_{L L'}$ and $\bar n_{K K'}$
of the automorphisms $\mathrm{Fr} (t_{L'})$ and $\mathrm{Fr} (t_{K'})$; the hypothesis `hcomp` is
the comparability of the two systems, and the conclusion `nL = nK` amounts to the admissibility that
the proof of [Abrashkin 2010, Prop. 6.1][Abrashkin2010] draws from
[Abrashkin 2010, Prop. 3.5][Abrashkin2010]. Here, applying the twist by `nL` turns the hypothesis
into that of `LocalFieldReconstruction.twist_eq_refl_of_comparable_outer`, for the automorphism
`nL * nK.symm` and the series `PowerSeries.map (nL : κ →+* κ) θ₁` in place of `θ₁`. -/
theorem eq_of_comparable_frobeniusTwist [Infinite κ]
    {gK gL : SpecialCoeff p κ →ₗ[κ] SpecialCoeff p κ} (hgK : IsSpecialAdmissible p gK)
    (hgL : IsSpecialAdmissible p gL) (hθ : PowerSeries.constantCoeff θ = 0) (hθ₀ : θ ≠ 0)
    (hθ' : d⁄dX θ ≠ 0) (hθ₁ : PowerSeries.constantCoeff θ₁ = 0) (hθ₁₀ : θ₁ ≠ 0)
    (hθ₁' : d⁄dX θ₁ ≠ 0) (nL nK : κ ≃+* κ)
    (hcomp : ∀ D, restrictionDual p hθ₁ hθ₁₀ (frobeniusTwist p nL.symm (evalPolar p (gL D))) =
      frobeniusTwist p nK.symm (evalPolar p (gK (restrictionCoeff p θ D)))) :
    nL = nK := by
  -- the series obtained by applying `nL` to the coefficients of `θ₁`
  have hθ₂ : PowerSeries.constantCoeff (PowerSeries.map (nL : κ →+* κ) θ₁) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hθ₁, map_zero]
  have hθ₂₀ : PowerSeries.map (nL : κ →+* κ) θ₁ ≠ 0 := (PowerSeries.map_eq_zero _ _).not.2 hθ₁₀
  have hθ₂' : d⁄dX (PowerSeries.map (nL : κ →+* κ) θ₁) ≠ 0 := by
    rw [PowerSeries.derivative_map]
    exact (PowerSeries.map_eq_zero _ _).not.2 hθ₁'
  have hL : nL * nL.symm = RingEquiv.refl κ := mul_inv_cancel nL
  -- the twist by `nL` of the hypothesis is a comparability up to the twist by `nL * nK.symm`
  refine mul_inv_eq_one.1 (twist_eq_refl_of_comparable_outer p hgK hgL hθ hθ₀ hθ' hθ₂ hθ₂₀ hθ₂'
    (τ := nL * nK.symm) fun D ↦ ?_)
  rw [frobeniusTwist_mul, ← hcomp, ← restrictionDual_frobeniusTwist p nL hθ₁ hθ₁₀ hθ₂ hθ₂₀ rfl,
    ← frobeniusTwist_mul, hL, frobeniusTwist_refl, restrictionDual_evalPolar]

end LocalFieldReconstruction
