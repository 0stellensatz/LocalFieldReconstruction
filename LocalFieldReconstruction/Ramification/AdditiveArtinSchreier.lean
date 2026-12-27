module

public import Mathlib
public import TauCeti.FieldTheory.ArtinSchreier.Additive
public import TauCeti.NumberTheory.LocalField.Eisenstein.TotallyRamified
public import LocalFieldReconstruction.Ramification.ArtinSchreierBreak
public import LocalFieldReconstruction.Ramification.HerbrandExamples

/-!
# Additive Artin–Schreier extensions of local fields, and the Kummer step

Let `F` be a nonarchimedean local field of characteristic `p`, with a uniformizer `ϖ`, and let `V`
be a finite additive subgroup of `F` whose nonzero elements are units. Let `c` be an element of `F`
of valuation `valuation F ϖ ^ (-(m : ℤ))`, where `m` is prime to `p`, and let `U` be a root of
`V.additivePolynomial - C c` that generates an extension `L` of `F`. Then `L` / `F` is Galois with
group isomorphic to `V` (`AddSubgroup.artinSchreierAutEquiv`), totally ramified of degree
`Fintype.card V`, and every automorphism `σ ≠ 1` has lower index `m + 1`. So the lower ramification
filtration has the single break `m`, and the inverse Herbrand function takes the value
`m + Fintype.card V * (y - m)` at `y` for `(m : ℝ) ≤ y`. The paper builds the auxiliary field of its
proof inside such an extension, with `V` a finite subfield of `F` and `c` a negative power of a
uniformizer, and refers elsewhere for the details ([Abrashkin 2010, §4.3.1][Abrashkin2010]); it does
not state or prove the ramification computed here.

Separately, if `u ^ n = algebraMap F L π` for a uniformizer `π` of `F` and `u` generates `L` over
`F`, then `L` / `F` is totally ramified of degree `n`, `u` is a uniformizer of `L`, and `L` / `F` is
tamely ramified when the residue characteristic does not divide `n`: `X ^ n - C π` is an Eisenstein
polynomial. Finally, the additive polynomial of a finite additive subgroup is carried along an
injective ring homomorphism.

## Main statements

* `LocalFieldReconstruction.exists_card_addSubgroup_eq_pow`,
  `LocalFieldReconstruction.coprime_card_addSubgroup` and
  `LocalFieldReconstruction.dvd_card_addSubgroup_of_mem`: in characteristic `p`, the order of a
  finite additive subgroup is a power of `p`.
* `LocalFieldReconstruction.one_lt_valuation_of_aeval_additivePolynomial_eq` and
  `LocalFieldReconstruction.valuation_pow_card_of_aeval_additivePolynomial_eq`: the valuation of
  `U`.
* `LocalFieldReconstruction.ramificationIndex_eq_card_of_aeval_additivePolynomial_eq`,
  `LocalFieldReconstruction.finrank_eq_card_of_aeval_additivePolynomial_eq`,
  `LocalFieldReconstruction.isTotallyRamified_of_aeval_additivePolynomial_eq` and
  `LocalFieldReconstruction.natCard_aut_of_aeval_additivePolynomial_eq`: `L` / `F` is totally
  ramified of degree `Fintype.card V`.
* `LocalFieldReconstruction.lowerIndex_eq_of_aeval_additivePolynomial_eq`: every automorphism
  `σ ≠ 1` has lower index `m + 1`.
* `LocalFieldReconstruction.lowerFiltrationTwoStep_of_aeval_additivePolynomial_eq`,
  `LocalFieldReconstruction.coe_inverseHerbrand_of_aeval_additivePolynomial_eq_of_ge` and
  `LocalFieldReconstruction.upperRamificationGroup_eq_bot_of_aeval_additivePolynomial_eq`: the
  ramification filtrations.
* `LocalFieldReconstruction.isTotallyRamified_of_pow_eq_algebraMap`,
  `LocalFieldReconstruction.ramificationIndex_eq_of_pow_eq_algebraMap`,
  `LocalFieldReconstruction.finrank_eq_of_pow_eq_algebraMap`,
  `LocalFieldReconstruction.irreducible_of_pow_eq_algebraMap` and
  `LocalFieldReconstruction.isTamelyRamified_of_pow_eq_algebraMap`: the Kummer step.
* `LocalFieldReconstruction.additivePolynomial_map`: the additive polynomial of the image of `V`
  under an injective ring homomorphism.

## Implementation notes

* The nonzero elements of `V` are assumed to be units. Without this the lower filtration may have
  several breaks: an automorphism `σ ≠ 1` moves `U` by an element of `V`, and the uniformizer below
  by an element whose valuation is that of the uniformizer to the power `m + 1` times that of the
  translation, so the lower index of `σ` exceeds `m + 1` when the translation is not a unit. Only
  the valuation of `U` and the degree need the weaker assumption that `V` lies in the valuation
  ring.
* `Fintype.card V` is a power of `p`, since `V` is a vector space over `ZMod p`, so it is prime to
  `m`. The positivity of `m` is not assumed: `¬ p ∣ m` excludes `m = 0`.
* The element `U` is not integral, so the lower index is computed on the uniformizer
  `U ^ α * algebraMap F L ϖ ^ β` given by Bezout's identity `Fintype.card V * β - m * α = 1`
  (`LocalFieldReconstruction.exists_irreducible_zpow_mul_algebraMap_zpow`), whose displacement is
  `LocalFieldReconstruction.valuation_apply_zpow_mul_sub_self`. The exponent `α` is prime to `p`,
  since `p` divides `Fintype.card V`, so it has valuation `1`.
* The lower index and the statements about the ramification filtrations take `[Module.Finite F L]`,
  and those about the upper filtration and the inverse Herbrand function also `[IsGalois F L]`, as
  instance arguments: Tau Ceti defines the action of `L ≃ₐ[F] L` on the valuation ring of `L`, the
  ramification groups and the Herbrand functions under these instances, so they must be in scope
  where the statement is elaborated. A caller gets them from
  `AddSubgroup.finiteDimensional_of_aeval_additivePolynomial_eq` and
  `AddSubgroup.isGalois_of_aeval_additivePolynomial_eq`.
* The Kummer step is the Eisenstein criterion and needs no hypothesis on the characteristic.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
* [Serre1979] J.-P. Serre, *Local Fields*, translated by M. J. Greenberg, Graduate Texts in
  Mathematics **67**, Springer, New York (1979).
-/

@[expose] public section

open ValuativeRel TauCeti TauCeti.LocalFieldsRamification Polynomial
open scoped IntermediateField

namespace LocalFieldReconstruction

/-! ## The order of a finite additive subgroup -/

section CardAddSubgroup

variable {F : Type*} [Field F] (p : ℕ) [hp : Fact p.Prime] [CharP F p] (V : AddSubgroup F)
  [Fintype V]

/-- In characteristic `p`, the order of a finite additive subgroup `V` is a power of `p`: `V` is a
vector space over `ZMod p`. -/
theorem exists_card_addSubgroup_eq_pow : ∃ k : ℕ, Fintype.card V = p ^ k := by
  have h (x : V) : p • x = 0 := Subtype.ext (by simp [nsmul_eq_mul])
  let _ : Module (ZMod p) V := AddCommGroup.zmodModule h
  exact ⟨Module.finrank (ZMod p) V, by rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]⟩

/-- In characteristic `p`, a natural number `m` prime to `p` is prime to the order of a finite
additive subgroup `V`. -/
theorem coprime_card_addSubgroup {m : ℕ} (hpm : ¬ p ∣ m) : m.Coprime (Fintype.card V) := by
  obtain ⟨k, hk⟩ := exists_card_addSubgroup_eq_pow p V
  rw [hk]
  exact Nat.Coprime.pow_right k ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hpm).symm

omit hp in
/-- In characteristic `p`, if a finite additive subgroup `V` has a nonzero element `x`, then `p`
divides its order: `Fintype.card V • x = 0`. -/
theorem dvd_card_addSubgroup_of_mem {x : F} (hx : x ∈ V) (hx0 : x ≠ 0) : p ∣ Fintype.card V := by
  have h := congrArg ((↑) : V → F) (card_nsmul_eq_zero (x := (⟨x, hx⟩ : V)))
  rw [AddSubgroup.coe_nsmul, nsmul_eq_mul, AddSubgroup.coe_zero] at h
  exact (CharP.cast_eq_zero_iff F p _).1 ((mul_eq_zero.1 h).resolve_right hx0)

end CardAddSubgroup

/-! ## The valuation of a root of `V.additivePolynomial - C c` -/

section Valuation

variable {F L : Type*} [Field F] [ValuativeRel F] [Field L] [ValuativeRel L] [Algebra F L]
  [ValuativeExtension F L] (V : AddSubgroup F) [Fintype V] {c : F} {U : L}

/-- Let `V` be a finite additive subgroup of `F` contained in the valuation ring, and let `U` be a
root of `V.additivePolynomial - C c`, with `c` of valuation greater than `1`. Then `U` has valuation
greater than `1`: otherwise every factor `U - algebraMap F L x` of `aeval U V.additivePolynomial`
has valuation at most `1`, and so has `algebraMap F L c`. -/
theorem one_lt_valuation_of_aeval_additivePolynomial_eq (hVint : ∀ x ∈ V, valuation F x ≤ 1)
    (hc1 : 1 < valuation F c) (hU : aeval U V.additivePolynomial = algebraMap F L c) :
    1 < valuation L U := by
  by_contra! h
  have hle : valuation L (aeval U V.additivePolynomial) ≤ 1 := by
    rw [V.aeval_additivePolynomial, map_prod]
    refine Finset.prod_le_one fun x _ ↦ Valuation.map_sub_le _ h ?_
    rw [Valuation.HasExtension.val_map_le_one_iff (vR := valuation F) (vA := valuation L)]
    exact hVint x x.property
  rw [hU, Valuation.HasExtension.val_map_le_one_iff (vR := valuation F) (vA := valuation L)] at hle
  exact hc1.not_ge hle

/-- Let `V` be a finite additive subgroup of `F` contained in the valuation ring, and let `U` be a
root of `V.additivePolynomial - C c`, with `c` of valuation greater than `1`. Then
`valuation L U ^ Fintype.card V` is the valuation of `algebraMap F L c`: every factor
`U - algebraMap F L x` of `aeval U V.additivePolynomial` has valuation `valuation L U`. -/
theorem valuation_pow_card_of_aeval_additivePolynomial_eq (hVint : ∀ x ∈ V, valuation F x ≤ 1)
    (hc1 : 1 < valuation F c) (hU : aeval U V.additivePolynomial = algebraMap F L c) :
    valuation L U ^ Fintype.card V = valuation L (algebraMap F L c) := by
  have hU1 := one_lt_valuation_of_aeval_additivePolynomial_eq V hVint hc1 hU
  rw [← hU, V.aeval_additivePolynomial, map_prod, ← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun x _ ↦ (Valuation.map_sub_eq_of_lt_left _ ?_).symm
  refine lt_of_le_of_lt ?_ hU1
  rw [Valuation.HasExtension.val_map_le_one_iff (vR := valuation F) (vA := valuation L)]
  exact hVint x x.property

/-- Let `V` be a finite additive subgroup of `F` contained in the valuation ring, and let `U` be a
root of `V.additivePolynomial - C c`, with `c` of valuation greater than `1`. Then `U ≠ 0`. -/
theorem ne_zero_of_aeval_additivePolynomial_eq (hVint : ∀ x ∈ V, valuation F x ≤ 1)
    (hc1 : 1 < valuation F c) (hU : aeval U V.additivePolynomial = algebraMap F L c) : U ≠ 0 :=
  (valuation L).ne_zero_iff.1
    (one_lt_valuation_of_aeval_additivePolynomial_eq V hVint hc1 hU).ne_bot

omit [Fintype V] in
/-- The elements of `V` lie in the valuation ring when its nonzero elements are units. -/
private theorem valuation_le_one_of_forall_ne_zero
    (hV : ∀ x ∈ V, x ≠ 0 → valuation F x = 1) : ∀ x ∈ V, valuation F x ≤ 1 := fun x hx ↦ by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · exact (hV x hx hx0).le

/-- An element of valuation `valuation F ϖ ^ (-(m : ℤ))`, with `m` prime to `p`, has valuation
greater than `1`. -/
private theorem one_lt_valuation_of_valuation_eq_zpow {p : ℕ} {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ)
    {m : ℕ} (hpm : ¬ p ∣ m) (hc : valuation F c = valuation F (ϖ : F) ^ (-(m : ℤ))) :
    1 < valuation F c := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact hpm (dvd_zero p))
  rw [hc]
  exact one_lt_zpow_of_neg₀ ((valuation F).pos_iff.2 fun h ↦ hϖ.ne_zero (Subtype.ext h))
    (Valuation.Integer.not_isUnit_iff_valuation_lt_one.1 hϖ.not_isUnit) (by omega)

end Valuation

/-! ## Additive Artin–Schreier extensions -/

section AdditiveArtinSchreier

variable {F L : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L] (V : AddSubgroup F)
  [Fintype V] {ϖ : 𝒪[F]} {m : ℕ} {c : F} {U : L}

/-- The normalized valuation of `c` is `-m`. -/
private theorem toAdd_normalizedValuation_of_valuation_eq_zpow (hϖ : Irreducible ϖ)
    (hc : valuation F c = valuation F (ϖ : F) ^ (-(m : ℤ))) (hc0 : c ≠ 0) :
    (normalizedValuation F (Units.mk0 c hc0)).toAdd = -m :=
  (toAdd_normalizedValuation_eq_iff_valuation_eq_zpow (normalizedValuation_irreducible hϖ)
    (-(m : ℤ)) (Units.mk0 c hc0)).2 (by simpa using hc)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- In `L`, the normalized valuation of `U` raised to the power `Fintype.card V` is that of `c`. -/
private theorem normalizedValuation_pow_card_eq (hVint : ∀ x ∈ V, valuation F x ≤ 1)
    (hc1 : 1 < valuation F c) (hU : aeval U V.additivePolynomial = algebraMap F L c) (hU0 : U ≠ 0)
    (hc0 : c ≠ 0) :
    normalizedValuation L (Units.mk0 U hU0) ^ Fintype.card V =
      normalizedValuation L (Units.map (algebraMap F L : F →* L) (Units.mk0 c hc0)) := by
  rw [← map_pow]
  apply Multiplicative.toAdd.injective
  rw [toAdd_normalizedValuation_eq_iff_valuation_eq]
  simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.coe_map, MonoidHom.coe_ofClass,
    map_pow]
  exact valuation_pow_card_of_aeval_additivePolynomial_eq V hVint hc1 hU

variable {p : ℕ} [hp : Fact p.Prime] [CharP F p] (hV : ∀ x ∈ V, x ≠ 0 → valuation F x = 1)
  (hϖ : Irreducible ϖ) (hpm : ¬ p ∣ m) (hc : valuation F c = valuation F (ϖ : F) ^ (-(m : ℤ)))
  (hU : aeval U V.additivePolynomial = algebraMap F L c) (hgen : F⟮U⟯ = ⊤)
include hV hϖ hpm hc hU hgen

/-- Let `V` be a finite additive subgroup of `F` whose nonzero elements are units, and let `L` be
generated by a root `U` of `V.additivePolynomial - C c`, with `c` of valuation
`valuation F ϖ ^ (-(m : ℤ))` and `m` prime to `p`. Then `L` / `F` has ramification index
`Fintype.card V`: `valuation L U ^ Fintype.card V = valuation L (algebraMap F L c)`, with `m` prime
to `Fintype.card V`, makes `Fintype.card V` divide it, and it is at most the degree, which is at
most `Fintype.card V`. -/
theorem ramificationIndex_eq_card_of_aeval_additivePolynomial_eq :
    ramificationIndex F L = Fintype.card V := by
  have hVint := valuation_le_one_of_forall_ne_zero V hV
  have hc1 := one_lt_valuation_of_valuation_eq_zpow hϖ hpm hc
  have hc0 : c ≠ 0 := (valuation F).ne_zero_iff.1 hc1.ne_bot
  have hU0 := ne_zero_of_aeval_additivePolynomial_eq V hVint hc1 hU
  have hcop : (normalizedValuation F (Units.mk0 c hc0)).toAdd.natAbs.Coprime (Fintype.card V) := by
    rw [toAdd_normalizedValuation_of_valuation_eq_zpow hϖ hc hc0, Int.natAbs_neg,
      Int.natAbs_natCast]
    exact coprime_card_addSubgroup p V hpm
  have hdvd := dvd_ramificationIndex_of_normalizedValuation_pow_eq hcop
    (normalizedValuation_pow_card_eq V hVint hc1 hU hU0 hc0)
  have hle : ramificationIndex F L ≤ Fintype.card V :=
    (Nat.le_mul_of_pos_right _ inertiaDegree_pos).trans
      ((ramificationIndex_mul_inertiaDegree F L).trans_le
        (V.finrank_le_card_of_aeval_additivePolynomial_eq hU hgen))
  exact le_antisymm hle (Nat.le_of_dvd ramificationIndex_pos hdvd)

/-- Let `V` be a finite additive subgroup of `F` whose nonzero elements are units, and let `L` be
generated by a root `U` of `V.additivePolynomial - C c`, with `c` of valuation
`valuation F ϖ ^ (-(m : ℤ))` and `m` prime to `p`. Then `L` / `F` has degree `Fintype.card V`. -/
theorem finrank_eq_card_of_aeval_additivePolynomial_eq : Module.finrank F L = Fintype.card V := by
  refine le_antisymm (V.finrank_le_card_of_aeval_additivePolynomial_eq hU hgen) ?_
  rw [← ramificationIndex_eq_card_of_aeval_additivePolynomial_eq V hV hϖ hpm hc hU hgen,
    ← ramificationIndex_mul_inertiaDegree F L]
  exact Nat.le_mul_of_pos_right _ inertiaDegree_pos

/-- Let `V` be a finite additive subgroup of `F` whose nonzero elements are units, and let `L` be
generated by a root `U` of `V.additivePolynomial - C c`, with `c` of valuation
`valuation F ϖ ^ (-(m : ℤ))` and `m` prime to `p`. Then `L` / `F` is totally ramified. -/
theorem isTotallyRamified_of_aeval_additivePolynomial_eq : IsTotallyRamified F L := by
  rw [isTotallyRamified_iff_ramificationIndex_eq_finrank,
    ramificationIndex_eq_card_of_aeval_additivePolynomial_eq V hV hϖ hpm hc hU hgen,
    finrank_eq_card_of_aeval_additivePolynomial_eq V hV hϖ hpm hc hU hgen]

/-- Let `V` be a finite additive subgroup of `F` whose nonzero elements are units, and let `L` be
generated by a root `U` of `V.additivePolynomial - C c`, with `c` of valuation
`valuation F ϖ ^ (-(m : ℤ))` and `m` prime to `p`. Then the normalized valuation of `U` in `L` is
`-m`. -/
theorem toAdd_normalizedValuation_of_aeval_additivePolynomial_eq (hU0 : U ≠ 0) :
    (normalizedValuation L (Units.mk0 U hU0)).toAdd = -m := by
  have hc1 := one_lt_valuation_of_valuation_eq_zpow hϖ hpm hc
  have hc0 : c ≠ 0 := (valuation F).ne_zero_iff.1 hc1.ne_bot
  have h := congrArg Multiplicative.toAdd (normalizedValuation_pow_card_eq V
    (valuation_le_one_of_forall_ne_zero V hV) hc1 hU hU0 hc0)
  rw [toAdd_pow, toAdd_normalizedValuation_algebraMap,
    ramificationIndex_eq_card_of_aeval_additivePolynomial_eq V hV hϖ hpm hc hU hgen,
    toAdd_normalizedValuation_of_valuation_eq_zpow hϖ hc hc0, nsmul_eq_mul] at h
  exact mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero) h

/-- Let `V` be a finite additive subgroup of `F` whose nonzero elements are units, and let `L` be
generated by a root `U` of `V.additivePolynomial - C c`, with `c` of valuation
`valuation F ϖ ^ (-(m : ℤ))` and `m` prime to `p`. Then the Galois group of `L` / `F` has order
`Fintype.card V`; it is isomorphic to `V` by `AddSubgroup.artinSchreierAutEquiv`. -/
theorem natCard_aut_of_aeval_additivePolynomial_eq : Nat.card (L ≃ₐ[F] L) = Fintype.card V := by
  have := V.finiteDimensional_of_aeval_additivePolynomial_eq hU hgen
  have := V.isGalois_of_aeval_additivePolynomial_eq hU hgen
  rw [IsGalois.card_aut_eq_finrank,
    finrank_eq_card_of_aeval_additivePolynomial_eq V hV hϖ hpm hc hU hgen]

/-- Let `V` be a finite additive subgroup of `F` whose nonzero elements are units, and let `L` be
generated by a root `U` of `V.additivePolynomial - C c`, with `c` of valuation
`valuation F ϖ ^ (-(m : ℤ))` and `m` prime to `p`. Then every automorphism `σ ≠ 1` of `L` / `F` has
lower index `m + 1`: it moves `U` by a nonzero element of `V`, a unit, and so moves the uniformizer
of `L` that Bezout's identity builds from `U` and `ϖ`
(`LocalFieldReconstruction.exists_irreducible_zpow_mul_algebraMap_zpow`) by an element whose
valuation is that of the uniformizer to the power `m + 1` (cf.
[Serre 1979, Chap. IV, §2, Exercise 5][Serre1979], the case where `V` is the prime field). -/
theorem lowerIndex_eq_of_aeval_additivePolynomial_eq [Module.Finite F L] (σ : L ≃ₐ[F] L)
    (hσ : σ ≠ 1) : TauCeti.IsLocalRing.lowerIndex 𝒪[L] σ = m + 1 := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
  have hc1 := one_lt_valuation_of_valuation_eq_zpow hϖ hpm hc
  have hU1 := one_lt_valuation_of_aeval_additivePolynomial_eq V
    (valuation_le_one_of_forall_ne_zero V hV) hc1 hU
  have hU0 : U ≠ 0 := (valuation L).ne_zero_iff.1 hU1.ne_bot
  have hv := toAdd_normalizedValuation_of_aeval_additivePolynomial_eq V hV hϖ hpm hc hU hgen hU0
  obtain ⟨α, β, hzmem, hαβ, hz⟩ := exists_irreducible_zpow_mul_algebraMap_zpow hϖ hU0
    (ramificationIndex_eq_card_of_aeval_additivePolynomial_eq V hV hϖ hpm hc hU hgen)
    (coprime_card_addSubgroup p V hpm) hv
  -- `σ` moves `U` by a nonzero element `t` of `V`, a unit
  set t : V := (V.artinSchreierTranslationHom hU σ).toAdd with ht
  have hσU : σ U = U + algebraMap F L (t : F) :=
    V.aut_apply_eq_add_artinSchreierTranslationHom hU σ
  have ht0 : t ≠ 0 := by
    intro h
    apply hσ
    apply V.artinSchreierTranslationHom_injective hU hgen
    apply Multiplicative.toAdd.injective
    simpa [t] using h
  have htF0 : (t : F) ≠ 0 := by simpa using ht0
  have htv : valuation L (algebraMap F L (t : F)) = 1 := by
    rw [Valuation.HasExtension.val_map_eq_one_iff (vR := valuation F) (vA := valuation L)]
    exact hV t t.property htF0
  -- the exponent `α` is prime to `p`, which divides `Fintype.card V`, so it has valuation `1`
  have hα : valuation L (α : L) = 1 := valuation_intCast_eq_one_of_not_dvd _
    (not_dvd_of_mul_sub_mul_eq_one (dvd_card_addSubgroup_of_mem p V t.property htF0) hαβ)
  have hdisp := valuation_apply_zpow_mul_sub_self σ hσU (by rwa [htv]) hα β (ϖ : F)
  have hvU : valuation L U = valuation L (U ^ α * algebraMap F L ϖ ^ β) ^ (-(m : ℤ)) := by
    simpa using (toAdd_normalizedValuation_eq_iff_valuation_eq_zpow
      (normalizedValuation_irreducible hz) (-(m : ℤ)) (Units.mk0 U hU0)).1 hv
  have h := lowerIndex_eq_of_valuation_sub (isTotallyRamified_of_aeval_additivePolynomial_eq V hV
    hϖ hpm hc hU hgen) hz σ (n := m + 1) (by
      change valuation L (σ (U ^ α * algebraMap F L ϖ ^ β) - U ^ α * algebraMap F L ϖ ^ β) =
        valuation L (U ^ α * algebraMap F L ϖ ^ β) ^ (m + 1)
      rw [hdisp, htv, mul_one, hvU, ← zpow_neg, neg_neg, zpow_natCast, ← pow_succ'])
  rw [h]
  push_cast
  rfl

/-! ### The ramification filtrations -/

/-- Let `V` be a finite additive subgroup of `F` whose nonzero elements are units, and let `L` be
generated by a root `U` of `V.additivePolynomial - C c`, with `c` of valuation
`valuation F ϖ ^ (-(m : ℤ))` and `m` prime to `p`. Then the lower ramification group
`lowerRamificationGroupReal F L u` is the whole Galois group for `u ≤ m`. -/
theorem lowerRamificationGroupReal_eq_top_of_aeval_additivePolynomial_eq [Module.Finite F L]
    {u : ℝ} (hu : u ≤ m) : lowerRamificationGroupReal F L u = ⊤ :=
  lowerRamificationGroupReal_eq_top_of_le
    (lowerIndex_eq_of_aeval_additivePolynomial_eq V hV hϖ hpm hc hU hgen) hu

/-- Let `V` be a finite additive subgroup of `F` whose nonzero elements are units, and let `L` be
generated by a root `U` of `V.additivePolynomial - C c`, with `c` of valuation
`valuation F ϖ ^ (-(m : ℤ))` and `m` prime to `p`. Then the lower ramification group
`lowerRamificationGroupReal F L u` is trivial for `(m : ℝ) < u`. -/
theorem lowerRamificationGroupReal_eq_bot_of_aeval_additivePolynomial_eq [Module.Finite F L]
    {u : ℝ} (hu : (m : ℝ) < u) : lowerRamificationGroupReal F L u = ⊥ :=
  lowerRamificationGroupReal_eq_bot_of_lt
    (lowerIndex_eq_of_aeval_additivePolynomial_eq V hV hϖ hpm hc hU hgen) hu

/-- Let `V` be a finite additive subgroup of `F` whose nonzero elements are units, and let `L` be
generated by a root `U` of `V.additivePolynomial - C c`, with `c` of valuation
`valuation F ϖ ^ (-(m : ℤ))` and `m` prime to `p`. Then the lower ramification filtration of `L` /
`F` is the whole Galois group at the positive indices up to `m`, and trivial past `m`. -/
theorem lowerFiltrationTwoStep_of_aeval_additivePolynomial_eq [Module.Finite F L] :
    LowerFiltrationTwoStep F L ⊤ m :=
  LowerFiltrationTwoStep.of_forall_lowerIndex_eq
    (lowerIndex_eq_of_aeval_additivePolynomial_eq V hV hϖ hpm hc hU hgen)

/-- Let `V` be a finite additive subgroup of `F` whose nonzero elements are units, and let `L` be
generated by a root `U` of `V.additivePolynomial - C c`, with `c` of valuation
`valuation F ϖ ^ (-(m : ℤ))` and `m` prime to `p`. Then the inverse Herbrand function takes the
value `m + Fintype.card V * (y - m)` at `y` for `(m : ℝ) ≤ y`. -/
theorem coe_inverseHerbrand_of_aeval_additivePolynomial_eq_of_ge [Module.Finite F L]
    [IsGalois F L] (y : RamificationIndexDomain) (hy : (m : ℝ) ≤ y) :
    (inverseHerbrand F L y : ℝ) = m + Fintype.card V * (y - m) := by
  rw [coe_inverseHerbrand_of_forall_lowerIndex_eq_of_ge
    (lowerIndex_eq_of_aeval_additivePolynomial_eq V hV hϖ hpm hc hU hgen) hy,
    finrank_eq_card_of_aeval_additivePolynomial_eq V hV hϖ hpm hc hU hgen]

/-- Let `V` be a finite additive subgroup of `F` whose nonzero elements are units, and let `L` be
generated by a root `U` of `V.additivePolynomial - C c`, with `c` of valuation
`valuation F ϖ ^ (-(m : ℤ))` and `m` prime to `p`. Then the inverse Herbrand function is the
identity up to `m`. -/
theorem inverseHerbrand_eq_self_of_aeval_additivePolynomial_eq_of_le [Module.Finite F L]
    [IsGalois F L] (y : RamificationIndexDomain) (hy : (y : ℝ) ≤ m) :
    inverseHerbrand F L y = y :=
  inverseHerbrand_eq_self_of_le
    (lowerIndex_eq_of_aeval_additivePolynomial_eq V hV hϖ hpm hc hU hgen) hy

/-- Let `V` be a finite additive subgroup of `F` whose nonzero elements are units, and let `L` be
generated by a root `U` of `V.additivePolynomial - C c`, with `c` of valuation
`valuation F ϖ ^ (-(m : ℤ))` and `m` prime to `p`. Then the upper ramification group
`upperRamificationGroup F L y` is the whole Galois group for `(y : ℝ) ≤ m`. -/
theorem upperRamificationGroup_eq_top_of_aeval_additivePolynomial_eq [Module.Finite F L]
    [IsGalois F L] (y : RamificationIndexDomain) (hy : (y : ℝ) ≤ m) :
    upperRamificationGroup F L y = ⊤ :=
  upperRamificationGroup_eq_top_of_le
    (lowerIndex_eq_of_aeval_additivePolynomial_eq V hV hϖ hpm hc hU hgen) hy

/-- Let `V` be a finite additive subgroup of `F` whose nonzero elements are units, and let `L` be
generated by a root `U` of `V.additivePolynomial - C c`, with `c` of valuation
`valuation F ϖ ^ (-(m : ℤ))` and `m` prime to `p`. Then the upper ramification group
`upperRamificationGroup F L y` is trivial for `(m : ℝ) < y`: the single upper break is `m`. -/
theorem upperRamificationGroup_eq_bot_of_aeval_additivePolynomial_eq [Module.Finite F L]
    [IsGalois F L] (y : RamificationIndexDomain) (hy : (m : ℝ) < y) :
    upperRamificationGroup F L y = ⊥ :=
  upperRamificationGroup_eq_bot_of_forall_lowerIndex_eq
    (lowerIndex_eq_of_aeval_additivePolynomial_eq V hV hϖ hpm hc hU hgen) hy

end AdditiveArtinSchreier

/-! ## The Kummer step -/

section Kummer

variable {F L : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L] {π : 𝒪[F]}
  (hπ : Irreducible π) {n : ℕ} (hn : 0 < n) {u : L} (hu : u ^ n = algebraMap F L π)
  (hgen : F⟮u⟯ = ⊤)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] in
include hn hu in
/-- An `n`th root `u` of an element `π` of the valuation ring of `F`, with `0 < n`, lies in the
valuation ring of `L`. -/
theorem valuation_le_one_of_pow_eq_algebraMap : valuation L u ≤ 1 := by
  refine (pow_le_one_iff hn.ne').1 ?_
  rw [← map_pow, hu, Valuation.HasExtension.val_map_le_one_iff (vR := valuation F)
    (vA := valuation L)]
  exact π.property

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] in
include hn hu in
/-- The element `u` of the valuation ring of `L` is a root of `X ^ n - C π`. -/
private theorem isRoot_X_pow_sub_C_of_pow_eq_algebraMap :
    ((X ^ n - C π).map (algebraMap 𝒪[F] 𝒪[L])).IsRoot
      ⟨u, valuation_le_one_of_pow_eq_algebraMap hn hu⟩ := by
  rw [IsRoot.def, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
  exact Subtype.ext (by simpa using hu)

include hπ hn hu hgen

/-- An extension `L` / `F` generated by an `n`th root `u` of a uniformizer `π` of `F`, with `0 < n`,
is totally ramified: `X ^ n - C π` is an Eisenstein polynomial
([Serre 1979, Chap. I, §6, Prop. 17][Serre1979]). -/
theorem isTotallyRamified_of_pow_eq_algebraMap : IsTotallyRamified F L :=
  isTotallyRamified_of_eisenstein_adjoin_eq_top (isEisensteinAt_X_pow_sub_C_of_irreducible hπ hn)
    (isRoot_X_pow_sub_C_of_pow_eq_algebraMap hn hu) hgen

/-- An extension `L` / `F` generated by an `n`th root `u` of a uniformizer `π` of `F`, with `0 < n`,
has ramification index `n`. -/
theorem ramificationIndex_eq_of_pow_eq_algebraMap : ramificationIndex F L = n := by
  rw [ramificationIndex_eq_natDegree_of_eisenstein_adjoin_eq_top _
    (isEisensteinAt_X_pow_sub_C_of_irreducible hπ hn) _
    (isRoot_X_pow_sub_C_of_pow_eq_algebraMap hn hu) hgen, natDegree_X_pow_sub_C]

/-- An extension `L` / `F` generated by an `n`th root `u` of a uniformizer `π` of `F`, with `0 < n`,
has degree `n`. -/
theorem finrank_eq_of_pow_eq_algebraMap : Module.finrank F L = n :=
  ((isTotallyRamified_iff_ramificationIndex_eq_finrank F L).1
    (isTotallyRamified_of_pow_eq_algebraMap hπ hn hu hgen)).symm.trans
    (ramificationIndex_eq_of_pow_eq_algebraMap hπ hn hu hgen)

/-- If an `n`th root `u` of a uniformizer `π` of `F`, with `0 < n`, generates `L` over `F`, then `u`
is a uniformizer of `L` ([Serre 1979, Chap. I, §6, Prop. 17][Serre1979]). -/
theorem irreducible_of_pow_eq_algebraMap :
    Irreducible (⟨u, valuation_le_one_of_pow_eq_algebraMap hn hu⟩ : 𝒪[L]) :=
  irreducible_of_eisenstein_adjoin_eq_top _ (isEisensteinAt_X_pow_sub_C_of_irreducible hπ hn) _
    (isRoot_X_pow_sub_C_of_pow_eq_algebraMap hn hu) hgen

/-- An extension `L` / `F` generated by an `n`th root `u` of a uniformizer `π` of `F`, with `n`
positive and not divisible by the residue characteristic, is tamely ramified. -/
theorem isTamelyRamified_of_pow_eq_algebraMap (hpn : ¬ ringChar 𝓀[F] ∣ n) :
    IsTamelyRamified F L := by
  rw [isTamelyRamified_iff, ramificationIndex_eq_of_pow_eq_algebraMap hπ hn hu hgen]
  exact hpn

end Kummer

/-! ## Transport of the additive polynomial -/

/-- The additive polynomial of the image `W` of a finite additive subgroup `V` under an injective
ring homomorphism `f` is the image under `f` of the additive polynomial of `V`. -/
theorem additivePolynomial_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) (V : AddSubgroup R) [Fintype V] {W : AddSubgroup S} [Fintype W]
    (hW : V.map f.toAddMonoidHom = W) : W.additivePolynomial = V.additivePolynomial.map f := by
  subst hW
  rw [AddSubgroup.additivePolynomial_eq_prod, AddSubgroup.additivePolynomial_eq_prod,
    Polynomial.map_prod]
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  exact (Fintype.prod_equiv (V.equivMapOfInjective f.toAddMonoidHom hf) _ _ fun _ ↦ by simp).symm

end LocalFieldReconstruction
