module

public import Mathlib
public import LocalFieldReconstruction.Ramification.ArtinSchreierBreak
public import LocalFieldReconstruction.EqualChar.ArtinSchreier.Duality
public import LocalFieldReconstruction.EqualChar.ArtinSchreier.PoleFiltration
public import LocalFieldReconstruction.LocalField.CohenStructure
public import LocalFieldReconstruction.EqualChar.Reduction.Rigidity

/-!
# The ramification filtration on Artin–Schreier characters

Let `K` be a nonarchimedean local field of characteristic `p`, with a uniformizer `ϖ`, and let
`poleLE ϖ n` be the additive subgroup of the elements of valuation at most
`valuation K ϖ ^ (-(n : ℤ))`, those with a pole of order at most `n`. For `0 ≤ (v : ℝ)`, the
Artin–Schreier character of `x : K` is trivial on `localAbsoluteUpperRamificationGroup K v` if and
only if `x` lies in `artinSchreierRange K p ⊔ poleLE ϖ (poleBound v)`, where `poleBound v` is
`⌈(v : ℝ)⌉₊ - 1`. At `(v : ℝ) = 0` this says that the characters trivial on `inertiaSubgroup K` are
those of the elements of `artinSchreierRange K p ⊔ (𝒪[K]).toAddSubgroup`: the unramified
Artin–Schreier extensions are those of the Teichmüller constants. Through the duality of
`LocalFieldReconstruction.EqualChar.ArtinSchreier.Duality`, the image of the upper ramification
group under the character map is the annihilator of the image
`artinSchreierPoleLE p ϖ (poleBound v)` of `poleLE ϖ (poleBound v)` in `ArtinSchreierQuotient K p`,
and the image of inertia is the dual of the quotient of `K` by
`artinSchreierRange K p ⊔ (𝒪[K]).toAddSubgroup` ([Abrashkin 2010, §2.2][Abrashkin2010]).

## Main definitions

* `LocalFieldReconstruction.poleLE ϖ n`: the elements of valuation at most
  `valuation K ϖ ^ (-(n : ℤ))`.
* `LocalFieldReconstruction.poleBound v`: `⌈(v : ℝ)⌉₊ - 1`, which for `0 < (v : ℝ)` is the largest
  pole order smaller than the break `v`.
* `LocalFieldReconstruction.artinSchreierPoleLE p ϖ n`: the image of `poleLE ϖ n` in
  `ArtinSchreierQuotient K p`.
* `LocalFieldReconstruction.inertiaCharEquiv p`: the image of inertia under the character map is the
  dual of `ArtinSchreierPolarQuotient K p (𝒪[K]).toAddSubgroup`.
* `LocalFieldReconstruction.polarQuotientEquivOfIrreducible p hϖ`: the normal form of that quotient,
  in the coordinates given by `ϖ`.

## Main statements

* `LocalFieldReconstruction.valuation_laurentSeriesEquiv` and
  `LocalFieldReconstruction.map_laurentPoleLE`: the identification `laurentSeriesEquiv p hϖ` of `K`
  with Laurent series sends the order of a series to the valuation, and `laurentPoleLE 𝓀[K] n` onto
  `poleLE ϖ n`.
* `LocalFieldReconstruction.mem_sup_poleLE_iff`,
  `LocalFieldReconstruction.exists_eq_add_of_notMem_sup`,
  `LocalFieldReconstruction.integer_le_sup_teichmuller` and
  `LocalFieldReconstruction.sub_sum_teichmullerLift_mul_zpow_mem`: the Artin–Schreier normal form,
  on `K`.
* `LocalFieldReconstruction.galoisAut_eq_of_mem_inertiaSubgroup`: inertia fixes the roots of
  `X ^ p - X - c` for a Teichmüller constant `c`.
* `LocalFieldReconstruction.forall_mem_localAbsoluteUpperRamificationGroup_iff` and
  `LocalFieldReconstruction.forall_mem_proPFiltration_iff`: the characters trivial on the upper
  ramification group `localAbsoluteUpperRamificationGroup K v`, and on its image
  `proPFiltration K p v` in the maximal pro-`p` quotient.
* `LocalFieldReconstruction.forall_mem_inertiaSubgroup_iff` and
  `LocalFieldReconstruction.mem_sup_integer_iff`: the characters trivial on inertia.
* `LocalFieldReconstruction.artinSchreierOrth_localAbsoluteUpperRamificationGroup`,
  `LocalFieldReconstruction.map_artinSchreierChar_localAbsoluteUpperRamificationGroup` and
  `LocalFieldReconstruction.map_artinSchreierProPChar_proPFiltration`: the image of the upper
  ramification filtration under the character maps ([Abrashkin 2010, §2.3][Abrashkin2010]).
* `LocalFieldReconstruction.map_artinSchreierChar_inertiaSubgroup`: the image of inertia.

## Implementation notes

* The description of the characters trivial on `localAbsoluteUpperRamificationGroup K v` is proved
  element by element, from the break of a single Artin–Schreier extension
  (`LocalFieldReconstruction.localAbsoluteUpperRamificationGroup_le_galoisStabilizer_iff`), and not
  through Herbrand's theorem on finite quotients. The elements whose character is trivial on the
  group form an additive subgroup. It contains `artinSchreierRange K p`, the Teichmüller constants
  and the monomials `c * (ϖ : K) ^ (-(a : ℤ))`, for a Teichmüller constant `c`, with `a` prime to
  `p` and `(a : ℝ) < v`, which together span `poleLE ϖ (poleBound v)` modulo
  `artinSchreierRange K p`. Conversely, an element outside that sum is congruent to `h + l` with `l`
  inside it and `valuation K h = valuation K ϖ ^ (-(b : ℤ))` for some `b` prime to `p` with
  `(v : ℝ) ≤ b`, and the group moves the roots of `X ^ p - X - h`: the element `h` need not be a
  monomial.
* `poleBound v` is the natural number `⌈(v : ℝ)⌉₊ - 1`, with truncated subtraction, so that
  `poleBound v = 0` for `(v : ℝ) ≤ 1`. The statements hold for every `0 ≤ (v : ℝ)`, and at
  `(v : ℝ) = 0` they describe inertia through `TauCeti.localAbsoluteUpperRamificationGroup_zero`,
  with `poleLE ϖ 0 = (𝒪[K]).toAddSubgroup`, which involves no uniformizer.
* The constants of `𝓀[K]⸨X⸩` go to the Teichmüller lifts. Inertia fixes the roots `y` of
  `X ^ p - X - c` for such a lift `c`: as `c ^ q = c` for the order `q` of the residue field,
  `y ^ q - y` lies in the prime field, so that `y ^ q ^ p = y`.
* `poleLE ϖ n` and `artinSchreierPoleLE p ϖ n` depend on `ϖ` only through its valuation, so are
  intrinsic, whereas `polarQuotientEquivOfIrreducible p hϖ` depends on `ϖ` through the coordinates
  `laurentSeriesEquiv p hϖ`.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

open ValuativeRel TauCeti TauCeti.LocalFieldsRamification HahnSeries WithZero
open scoped LaurentSeries PowerSeries

namespace LocalFieldReconstruction

/-! ## The elements with a pole of bounded order -/

section PoleLE

variable {K : Type*} [Field K] [ValuativeRel K]

/-- The elements of `K` of valuation at most `valuation K ϖ ^ (-(n : ℤ))`: for a uniformizer `ϖ`,
those with a pole of order at most `n`. They form an additive subgroup, by the ultrametric
inequality. -/
def poleLE (ϖ : 𝒪[K]) (n : ℕ) : AddSubgroup K where
  carrier := {x | valuation K x ≤ valuation K (ϖ : K) ^ (-(n : ℤ))}
  add_mem' hx hy := (valuation K).map_add_le hx hy
  zero_mem' := by simp
  neg_mem' {x} hx := by simpa only [Set.mem_ofPred_eq, Valuation.map_neg] using hx

/-- `x` lies in `poleLE ϖ n` if and only if its valuation is at most
`valuation K ϖ ^ (-(n : ℤ))`. -/
theorem mem_poleLE {ϖ : 𝒪[K]} {n : ℕ} {x : K} :
    x ∈ poleLE ϖ n ↔ valuation K x ≤ valuation K (ϖ : K) ^ (-(n : ℤ)) :=
  Iff.rfl

/-- The elements without a pole are the integers. -/
theorem poleLE_zero (ϖ : 𝒪[K]) : poleLE ϖ 0 = (𝒪[K]).toAddSubgroup := by
  ext x
  rw [mem_poleLE, Subring.mem_toAddSubgroup, Valuation.mem_integer_iff, Nat.cast_zero, neg_zero,
    zpow_zero]

/-- The filtration by the order of the poles is increasing. -/
theorem poleLE_mono {ϖ : 𝒪[K]} (hϖ : ϖ ≠ 0) : Monotone (poleLE ϖ) := fun m n hmn _ hx ↦
  (mem_poleLE.1 hx).trans (zpow_le_zpow_right_of_le_one₀
    ((valuation K).pos_iff.2 fun h ↦ hϖ (Subtype.ext h)) ϖ.property (by omega))

end PoleLE

/-! ## Valuations of Laurent series -/

section Laurent

/-- A membership in the image of an additive subgroup under a ring isomorphism. -/
private theorem mem_map_ringEquiv_iff {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S)
    {H : AddSubgroup R} {x : S} : x ∈ H.map (e : R →+ S) ↔ e.symm x ∈ H := by
  refine ⟨?_, fun h ↦ ⟨e.symm x, h, e.apply_symm_apply x⟩⟩
  rintro ⟨y, hy, rfl⟩
  change e.symm (e y) ∈ H
  rwa [RingEquiv.symm_apply_apply]

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (p : ℕ) [hp : Fact p.Prime] [CharP K p] {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ)

/-- The Teichmüller lift as a ring homomorphism is `TauCeti.teichmullerLift K`. -/
@[simp]
theorem teichmullerRingHom_apply (c : 𝓀[K]) :
    teichmullerRingHom K p c = TauCeti.teichmullerLift K c :=
  rfl

/-- The identification of `K` with Laurent series in `ϖ` sends the constant `c` to its Teichmüller
lift. -/
theorem laurentSeriesEquiv_C (c : 𝓀[K]) :
    laurentSeriesEquiv p hϖ (HahnSeries.C c) = (TauCeti.teichmullerLift K c : K) := by
  rw [← HahnSeries.ofPowerSeries_C (Γ := ℤ), laurentSeriesEquiv_coe, powerSeriesEquiv_C]

/-- The identification of `K` with Laurent series in `ϖ` sends the monomial `single n c` to
`(TauCeti.teichmullerLift K c : K) * (ϖ : K) ^ n`. -/
theorem laurentSeriesEquiv_single (n : ℤ) (c : 𝓀[K]) :
    laurentSeriesEquiv p hϖ (single n c) = (TauCeti.teichmullerLift K c : K) * (ϖ : K) ^ n := by
  have h : (single n c : 𝓀[K]⸨X⸩) = HahnSeries.C c * single (1 : ℤ) 1 ^ n := by
    rw [← RatFunc.single_zpow, HahnSeries.C_apply, single_mul_single, zero_add, mul_one]
  rw [h, map_mul, map_zpow₀, laurentSeriesEquiv_C, ← HahnSeries.ofPowerSeries_X (Γ := ℤ),
    laurentSeriesEquiv_coe, powerSeriesEquiv_X]

private theorem laurentSeriesEquiv_single_one (n : ℤ) :
    laurentSeriesEquiv p hϖ (single n 1) = (ϖ : K) ^ n := by
  rw [laurentSeriesEquiv_single, map_one, OneMemClass.coe_one, one_mul]

/-- The identification of `K` with Laurent series in `ϖ` sends the order of a nonzero series to the
valuation: `valuation K (laurentSeriesEquiv p hϖ z)` is `valuation K ϖ ^ z.order`. -/
theorem valuation_laurentSeriesEquiv {z : 𝓀[K]⸨X⸩} (hz : z ≠ 0) :
    valuation K (laurentSeriesEquiv p hϖ z) = valuation K (ϖ : K) ^ z.order := by
  have hv : Valued.v z = Valued.v (single z.order (1 : 𝓀[K])) := by
    rw [TauCeti.LaurentSeries.valuation_eq_exp_neg_order hz,
      _root_.LaurentSeries.valuation_single_zpow]
  rw [← map_zpow₀, ← laurentSeriesEquiv_single_one p hϖ]
  refine le_antisymm ?_ ?_ <;>
  · rw [← (valuation K).vle_iff_le, vle_map_iff, (Valued.v : Valuation 𝓀[K]⸨X⸩ ℤᵐ⁰).vle_iff_le,
      hv]

/-- An element of `K` has a pole of order at most `n` if and only if the corresponding Laurent
series in `ϖ` has. -/
theorem mem_poleLE_iff_symm_mem {n : ℕ} {x : K} :
    x ∈ poleLE ϖ n ↔ (laurentSeriesEquiv p hϖ).symm x ∈ laurentPoleLE 𝓀[K] n := by
  have hs : (laurentSeriesEquiv p hϖ).symm ((ϖ : K) ^ (-(n : ℤ))) = single (-(n : ℤ)) 1 := by
    rw [RingEquiv.symm_apply_eq, laurentSeriesEquiv_single_one]
  rw [mem_poleLE, ← map_zpow₀, ← (valuation K).vle_iff_le,
    ← vle_map_iff (laurentSeriesEquiv p hϖ).symm, hs,
    (Valued.v : Valuation 𝓀[K]⸨X⸩ ℤᵐ⁰).vle_iff_le, _root_.LaurentSeries.valuation_single_zpow,
    _root_.LaurentSeries.valuation_le_iff_coeff_lt_eq_zero, mem_laurentPoleLE_iff]

/-- The identification of `K` with Laurent series in `ϖ` maps `laurentPoleLE 𝓀[K] n` onto
`poleLE ϖ n`. -/
theorem map_laurentPoleLE (n : ℕ) :
    (laurentPoleLE 𝓀[K] n).map (laurentSeriesEquiv p hϖ : 𝓀[K]⸨X⸩ →+ K) = poleLE ϖ n := by
  ext x
  rw [mem_map_ringEquiv_iff, mem_poleLE_iff_symm_mem p hϖ]

/-- The identification of `K` with Laurent series in `ϖ` maps the power series onto the integers. -/
theorem map_integralPart :
    (integralPart 𝓀[K]).map (laurentSeriesEquiv p hϖ : 𝓀[K]⸨X⸩ →+ K) = (𝒪[K]).toAddSubgroup := by
  rw [integralPart_eq_laurentPoleLE_zero, map_laurentPoleLE, poleLE_zero]

private theorem map_sup_laurentPoleLE (n : ℕ) :
    (artinSchreierRange 𝓀[K]⸨X⸩ p ⊔ laurentPoleLE 𝓀[K] n).map
      (laurentSeriesEquiv p hϖ : 𝓀[K]⸨X⸩ →+ K) = artinSchreierRange K p ⊔ poleLE ϖ n := by
  rw [AddSubgroup.map_sup, map_artinSchreierRange, map_laurentPoleLE]

private theorem map_sup_integralPart :
    (artinSchreierRange 𝓀[K]⸨X⸩ p ⊔ integralPart 𝓀[K]).map
      (laurentSeriesEquiv p hϖ : 𝓀[K]⸨X⸩ →+ K) = artinSchreierRange K p ⊔ (𝒪[K]).toAddSubgroup := by
  rw [AddSubgroup.map_sup, map_artinSchreierRange, map_integralPart]

/-! ## The Artin–Schreier normal form on `K` -/

/-- An element of `K` is `y ^ p - y` plus an element with a pole of order at most `n` if and only if
the Artin–Schreier coordinates of index `a` with `n < a` of the corresponding Laurent series in `ϖ`
vanish ([Abrashkin 2010, §2.3][Abrashkin2010]). -/
theorem mem_sup_poleLE_iff (n : ℕ) {x : K} :
    x ∈ artinSchreierRange K p ⊔ poleLE ϖ n ↔ ∀ a : PrimeToPNat p, n < (a : ℕ) →
      artinSchreierCoord p a ((laurentSeriesEquiv p hϖ).symm x) = 0 := by
  rw [← map_sup_laurentPoleLE p hϖ, mem_map_ringEquiv_iff, mem_sup_laurentPoleLE_iff]

include hϖ in
/-- An element `x` of `K` that is not `y ^ p - y` plus an element with a pole of order at most `n`
is congruent, modulo the image of the Artin–Schreier map, to `h + l`, where `l` has a pole of order
at most `n` and `h` has valuation `valuation K ϖ ^ (-(b : ℤ))` for some `b` prime to `p` with
`n < b`. -/
theorem exists_eq_add_of_notMem_sup {n : ℕ} {x : K}
    (hx : x ∉ artinSchreierRange K p ⊔ poleLE ϖ n) :
    ∃ (h l : K) (b : PrimeToPNat p), n < (b : ℕ) ∧ x - (h + l) ∈ artinSchreierRange K p ∧
      l ∈ poleLE ϖ n ∧ valuation K h = valuation K (ϖ : K) ^ (-(b : ℤ)) := by
  rw [← map_sup_laurentPoleLE p hϖ, mem_map_ringEquiv_iff] at hx
  obtain ⟨h, l, b, hnb, hsub, hl, h0, hord⟩ := exists_eq_add_of_notMem p n hx
  refine ⟨laurentSeriesEquiv p hϖ h, laurentSeriesEquiv p hϖ l, b, hnb, ?_,
    (mem_poleLE_iff_symm_mem p hϖ).2 (by rwa [RingEquiv.symm_apply_apply]),
    by rw [valuation_laurentSeriesEquiv p hϖ h0, hord]⟩
  have := AddSubgroup.mem_map_of_mem (laurentSeriesEquiv p hϖ : 𝓀[K]⸨X⸩ →+ K) hsub
  rw [map_artinSchreierRange] at this
  convert this using 1
  change _ = laurentSeriesEquiv p hϖ _
  rw [map_sub, map_add, RingEquiv.apply_symm_apply]

/-- Modulo the image of the Artin–Schreier map, every integer of `K` is a Teichmüller constant. -/
theorem integer_le_sup_teichmuller :
    (𝒪[K]).toAddSubgroup ≤ artinSchreierRange K p ⊔
      ((𝒪[K]).subtype.comp (teichmullerRingHom K p)).range.toAddSubgroup := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  rw [← map_integralPart p hϖ]
  refine (AddSubgroup.map_mono (integralPart_le p)).trans ?_
  rw [AddSubgroup.map_sup, map_artinSchreierRange]
  refine sup_le_sup_left ?_ _
  rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
  exact ⟨c, (laurentSeriesEquiv_C p hϖ c).symm⟩

/-- An element `x` of `K` minus the sum of the
`(TauCeti.teichmullerLift K (artinSchreierCoord p a z) : K) * (ϖ : K) ^ (-(a : ℤ))`, where `z` is
the Laurent series in `ϖ` corresponding to `x`, is `y ^ p - y` plus an integer
([Abrashkin 2010, §1.3][Abrashkin2010]). -/
theorem sub_sum_teichmullerLift_mul_zpow_mem (x : K) :
    x - ∑ a ∈ coordSupport p ((laurentSeriesEquiv p hϖ).symm x),
        (TauCeti.teichmullerLift K (artinSchreierCoord p a ((laurentSeriesEquiv p hϖ).symm x)) :
          K) * (ϖ : K) ^ (-(a : ℤ)) ∈ artinSchreierRange K p ⊔ (𝒪[K]).toAddSubgroup := by
  set z := (laurentSeriesEquiv p hϖ).symm x
  have hx : x = laurentSeriesEquiv p hϖ z := ((laurentSeriesEquiv p hϖ).apply_symm_apply x).symm
  rw [hx]
  simp_rw [← laurentSeriesEquiv_single p hϖ, ← map_sum, ← map_sub]
  rw [← map_sup_integralPart p hϖ]
  exact AddSubgroup.mem_map_of_mem _ (sub_sum_coord_mem p z)

/-! ## Inertia and the Teichmüller constants -/

/-- The inertia subgroup fixes the roots `y` of `X ^ p - X - c` for a Teichmüller constant
`c = TauCeti.teichmullerLift K a`: with `q` the order of the residue field, `c ^ q = c`, so that
`y ^ q - y` lies in the prime field and `y ^ q ^ p = y`. -/
theorem galoisAut_eq_of_mem_inertiaSubgroup (a : 𝓀[K]) {y : AlgebraicClosure K}
    (hy : y ^ p - y = algebraMap K (AlgebraicClosure K) (TauCeti.teichmullerLift K a : K))
    {σ : Field.absoluteGaloisGroup K} (hσ : σ ∈ inertiaSubgroup K) : galoisAut σ y = y := by
  classical
  let _ := Fintype.ofFinite 𝓀[K]
  obtain ⟨f, -, hf⟩ := FiniteField.card 𝓀[K] p
  obtain ⟨m, hq⟩ : ∃ m : ℕ, Nat.card 𝓀[K] = p ^ m := ⟨f, by rw [Nat.card_eq_fintype_card, hf]⟩
  set u := algebraMap K (AlgebraicClosure K) (TauCeti.teichmullerLift K a : K)
  have hu : u ^ p ^ m = u := by
    rw [← hq, ← map_pow, ← SubmonoidClass.coe_pow, TauCeti.teichmullerLift_pow_natCard]
  have hyp : y ^ p = y + u := by rw [← hy, add_sub_cancel]
  set w := y ^ p ^ m - y with hw_def
  have hw : w ^ p = w := by
    have h : (y ^ p ^ m) ^ p = (y ^ p) ^ p ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
    rw [hw_def, sub_pow_char, h, hyp, add_pow_char_pow, hu]
    ring
  have hwq (k : ℕ) : w ^ p ^ k = w := by
    induction k with
    | zero => rw [pow_zero, pow_one]
    | succ k ih => rw [pow_succ, pow_mul, ih, hw]
  have hiter (j : ℕ) : y ^ (p ^ m) ^ j = y + j • w := by
    induction j with
    | zero => rw [pow_zero, pow_one, zero_smul, add_zero]
    | succ j ih =>
      have hj := map_nsmul (iterateFrobenius (AlgebraicClosure K) p m) j w
      simp only [iterateFrobenius_def] at hj
      rw [pow_succ, pow_mul, ih, add_pow_char_pow, hj, hwq, succ_nsmul, hw_def]
      abel
  have hfin : y ^ Nat.card 𝓀[K] ^ p = y := by
    rw [hq, hiter p, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, add_zero]
  exact (mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self.1 hσ) y p hp.out.ne_zero hfin

/-- The Artin–Schreier character of a Teichmüller constant is trivial on inertia. -/
theorem artinSchreierCharacter_teichmullerLift_eq_one (a : 𝓀[K]) {σ : Field.absoluteGaloisGroup K}
    (hσ : σ ∈ inertiaSubgroup K) :
    artinSchreierCharacter p (TauCeti.teichmullerLift K a : K) σ = 1 :=
  (artinSchreierCharacter_eq_one_iff p (artinSchreierRoot_spec p _) σ).2
    (galoisAut_eq_of_mem_inertiaSubgroup p a (artinSchreierRoot_spec p _) hσ)

end Laurent

/-! ## The characters trivial on a subgroup -/

section Orthogonal

variable {F : Type*} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]

/-- The elements of `F` whose Artin–Schreier character is trivial on `H`. -/
def charTrivialOn (H : Subgroup (Field.absoluteGaloisGroup F)) : AddSubgroup F :=
  (artinSchreierOrth p H).toAddSubgroup.comap (ArtinSchreierQuotient.mk p)

private theorem mem_charTrivialOn {H : Subgroup (Field.absoluteGaloisGroup F)} {x : F} :
    x ∈ charTrivialOn p H ↔ ∀ σ ∈ H, artinSchreierCharacter p x σ = 1 := by
  rw [charTrivialOn, AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup, mem_artinSchreierOrth]
  simp only [artinSchreierChar_apply_mk, toAdd_eq_zero]

/-- The class of `x` lies in the image of `A` if and only if `x` is `y ^ p - y` plus an element of
`A`. -/
private theorem mk_mem_map_mk_iff (A : AddSubgroup F) {x : F} :
    ArtinSchreierQuotient.mk p x ∈ A.map (ArtinSchreierQuotient.mk p) ↔
      x ∈ artinSchreierRange F p ⊔ A := by
  rw [← ArtinSchreierQuotient.ker_toPolar, Submodule.mem_toAddSubgroup, LinearMap.mem_ker,
    ArtinSchreierQuotient.toPolar_mk, ArtinSchreierPolarQuotient.mk_eq_zero_iff]

/-- The image of `A` in `ArtinSchreierQuotient F p` is the kernel of the projection onto
`ArtinSchreierPolarQuotient F p A`. -/
private theorem toZModSubmodule_map_mk (A : AddSubgroup F) :
    AddSubgroup.toZModSubmodule p (A.map (ArtinSchreierQuotient.mk p)) =
      LinearMap.ker (ArtinSchreierQuotient.toPolar p A) :=
  Submodule.toAddSubgroup_injective (ArtinSchreierQuotient.ker_toPolar p A).symm

/-- The linear forms on `ArtinSchreierPolarQuotient F p A` are the linear forms on
`ArtinSchreierQuotient F p` vanishing on the image of `A`, through the projection. -/
def polarDualEquiv (A : AddSubgroup F) :
    Module.Dual (ZMod p) (ArtinSchreierPolarQuotient F p A) ≃ₗ[ZMod p]
      (LinearMap.ker (ArtinSchreierQuotient.toPolar p A)).dualAnnihilator :=
  ((ArtinSchreierQuotient.toPolar p A).quotKerEquivOfSurjective
    (ArtinSchreierQuotient.toPolar_surjective p A)).dualMap.trans
      (LinearMap.ker (ArtinSchreierQuotient.toPolar p A)).dualQuotEquivDualAnnihilator

private theorem polarDualEquiv_apply (A : AddSubgroup F)
    (φ : Module.Dual (ZMod p) (ArtinSchreierPolarQuotient F p A)) (q : ArtinSchreierQuotient F p) :
    (polarDualEquiv p A φ : Module.Dual (ZMod p) (ArtinSchreierQuotient F p)) q =
      φ (ArtinSchreierQuotient.toPolar p A q) :=
  rfl

end Orthogonal

/-! ## The upper ramification groups -/

section Filtration

/-- The natural number `⌈(v : ℝ)⌉₊ - 1`, with truncated subtraction: for `0 < (v : ℝ)` it is the
largest pole order smaller than the break `v`, and it is `0` for every `(v : ℝ) ≤ 1`. -/
def poleBound (v : RamificationIndexDomain) : ℕ := ⌈(v : ℝ)⌉₊ - 1

/-- A positive integer `a` at most `poleBound v` is smaller than `v`. -/
theorem coe_lt_of_le_poleBound {v : RamificationIndexDomain} {a : ℕ} (ha : 0 < a)
    (h : a ≤ poleBound v) : (a : ℝ) < v := by
  have : a < ⌈(v : ℝ)⌉₊ := by
    unfold poleBound at h
    omega
  exact Nat.lt_ceil.1 this

/-- An integer `b` larger than `poleBound v` is at least `v`. -/
theorem le_of_poleBound_lt {v : RamificationIndexDomain} {b : ℕ} (h : poleBound v < b) :
    (v : ℝ) ≤ b := by
  have : ⌈(v : ℝ)⌉₊ ≤ b := by
    unfold poleBound at h
    omega
  exact (Nat.le_ceil _).trans (by exact_mod_cast this)

/-- `poleBound v` vanishes for `(v : ℝ) ≤ 1`. -/
theorem poleBound_eq_zero_of_le_one {v : RamificationIndexDomain} (hv : (v : ℝ) ≤ 1) :
    poleBound v = 0 := by
  have : ⌈(v : ℝ)⌉₊ ≤ 1 := Nat.ceil_le.2 (by exact_mod_cast hv)
  unfold poleBound
  omega

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (p : ℕ) [hp : Fact p.Prime] [CharP K p] {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ)

include hϖ in
/-- The character of `c` with `valuation K c = valuation K ϖ ^ (-(b : ℤ))` and `(b : ℝ) < v` is
trivial on `localAbsoluteUpperRamificationGroup K v`. -/
private theorem artinSchreierCharacter_eq_one_of_lt {b : ℕ} (hpb : ¬ p ∣ b) {c : K}
    (hc : valuation K c = valuation K (ϖ : K) ^ (-(b : ℤ))) {v : RamificationIndexDomain}
    (hbv : (b : ℝ) < v) {σ : Field.absoluteGaloisGroup K}
    (hσ : σ ∈ localAbsoluteUpperRamificationGroup K v) : artinSchreierCharacter p c σ = 1 :=
  (artinSchreierCharacter_eq_one_iff p (artinSchreierRoot_spec p c) σ).2 <|
    mem_galoisStabilizer.1 <| (localAbsoluteUpperRamificationGroup_le_galoisStabilizer_iff p hϖ hpb
      hc (artinSchreierRoot_spec p c) v).2 hbv hσ

include hϖ in
/-- The elements of `artinSchreierRange K p ⊔ poleLE ϖ (poleBound v)` have a character trivial on
`localAbsoluteUpperRamificationGroup K v`. -/
private theorem sup_poleLE_le {v : RamificationIndexDomain} (hv : 0 ≤ (v : ℝ)) :
    artinSchreierRange K p ⊔ poleLE ϖ (poleBound v) ≤
      charTrivialOn p (localAbsoluteUpperRamificationGroup K v) := by
  set e := laurentSeriesEquiv p hϖ
  have hR : artinSchreierRange K p ≤ charTrivialOn p (localAbsoluteUpperRamificationGroup K v) :=
    fun x hx ↦ by
      rw [charTrivialOn, AddSubgroup.mem_comap, (ArtinSchreierQuotient.mk_eq_zero_iff p).2 hx]
      exact zero_mem _
  refine sup_le hR fun l hl ↦ ?_
  -- step 1: the Laurent series whose image has a character trivial on the group
  set S := (charTrivialOn p (localAbsoluteUpperRamificationGroup K v)).comap
    (e : 𝓀[K]⸨X⸩ →+ K)
  have hR' : artinSchreierRange 𝓀[K]⸨X⸩ p ≤ S := fun w hw ↦ hR (by
    rw [← map_artinSchreierRange p e]
    exact AddSubgroup.mem_map_of_mem _ hw)
  have hC : (HahnSeries.C : 𝓀[K] →+* 𝓀[K]⸨X⸩).range.toAddSubgroup ≤ S := by
    rintro _ ⟨c, rfl⟩
    refine AddSubgroup.mem_comap.2 ((mem_charTrivialOn p).2 fun σ hσ ↦ ?_)
    change artinSchreierCharacter p (e (HahnSeries.C c)) σ = 1
    rw [laurentSeriesEquiv_C]
    exact artinSchreierCharacter_teichmullerLift_eq_one p c
      (localAbsoluteUpperRamificationGroup_le_inertiaSubgroup K hv hσ)
  have hmon (a : PrimeToPNat p) (ha : (a : ℕ) ≤ poleBound v) (c : 𝓀[K]) :
      single (-(a : ℤ)) c ∈ S := by
    rcases eq_or_ne c 0 with rfl | hc
    · rw [single_eq_zero]
      exact zero_mem _
    refine AddSubgroup.mem_comap.2 ((mem_charTrivialOn p).2 fun σ hσ ↦ ?_)
    refine artinSchreierCharacter_eq_one_of_lt p hϖ a.not_dvd ?_
      (coe_lt_of_le_poleBound a.coe_pos ha) hσ
    change valuation K (e (single (-(a : ℤ)) c)) = _
    rw [valuation_laurentSeriesEquiv p hϖ (single_ne_zero hc), order_single hc]
  -- step 2: the Laurent series with a pole of order at most `poleBound v`
  set z := e.symm l
  have hz : z ∈ laurentPoleLE 𝓀[K] (poleBound v) := (mem_poleLE_iff_symm_mem p hϖ).1 hl
  have hzS : z ∈ S := by
    rw [← sub_add_cancel z (polarSum p (coordFinsupp p z))]
    refine add_mem ?_ ?_
    · have h := sub_polarSum_coordFinsupp_mem p z
      rw [sup_integralPart_eq] at h
      exact sup_le hR' hC h
    · rw [polarSum_apply]
      exact sum_mem fun a ha ↦ hmon a (not_lt.1 fun hna ↦ Finsupp.mem_support_iff.1 ha
        (artinSchreierCoord_eq_zero_of_mem_laurentPoleLE p hna hz)) _
  have h := AddSubgroup.mem_comap.1 hzS
  rwa [show (e : 𝓀[K]⸨X⸩ →+ K) z = l from e.apply_symm_apply l] at h

include hϖ in
/-- For `0 ≤ (v : ℝ)`, the Artin–Schreier character of `x` is trivial on the upper ramification
group `localAbsoluteUpperRamificationGroup K v` if and only if `x` is `y ^ p - y` plus an element
with a pole of order at most `poleBound v`, which for `0 < (v : ℝ)` means a pole of order smaller
than `v` ([Abrashkin 2010, §2.3][Abrashkin2010]). -/
theorem forall_mem_localAbsoluteUpperRamificationGroup_iff {v : RamificationIndexDomain}
    (hv : 0 ≤ (v : ℝ)) (x : K) :
    (∀ σ ∈ localAbsoluteUpperRamificationGroup K v, artinSchreierCharacter p x σ = 1) ↔
      x ∈ artinSchreierRange K p ⊔ poleLE ϖ (poleBound v) := by
  rw [← mem_charTrivialOn]
  refine ⟨fun hx ↦ ?_, fun hx ↦ sup_poleLE_le p hϖ hv hx⟩
  by_contra hnot
  obtain ⟨h, l, b, hnb, hsub, hl, hh⟩ := exists_eq_add_of_notMem_sup p hϖ hnot
  have hS : h ∈ charTrivialOn p (localAbsoluteUpperRamificationGroup K v) := by
    rw [show h = x - (x - (h + l)) - l by abel]
    exact sub_mem (sub_mem hx (sup_poleLE_le p hϖ hv (AddSubgroup.mem_sup_left hsub)))
      (sup_poleLE_le p hϖ hv (AddSubgroup.mem_sup_right hl))
  obtain ⟨σ, hσ, hne⟩ := exists_mem_localAbsoluteUpperRamificationGroup_apply_ne p hϖ b.not_dvd hh
    (artinSchreierRoot_spec p h) (le_of_poleBound_lt hnb)
  exact hne ((artinSchreierCharacter_eq_one_iff p (artinSchreierRoot_spec p h) σ).1
    ((mem_charTrivialOn p).1 hS σ hσ))

include hϖ in
/-- For `0 ≤ (v : ℝ)`, the descended Artin–Schreier character of `x` is trivial on the image
`proPFiltration K p v` of the upper ramification group in the maximal pro-`p` quotient if and only
if `x` is `y ^ p - y` plus an element with a pole of order at most `poleBound v`. -/
theorem forall_mem_proPFiltration_iff {v : RamificationIndexDomain} (hv : 0 ≤ (v : ℝ)) (x : K) :
    (∀ τ ∈ proPFiltration K p v, artinSchreierProPCharacter p x τ = 1) ↔
      x ∈ artinSchreierRange K p ⊔ poleLE ϖ (poleBound v) := by
  rw [← forall_mem_localAbsoluteUpperRamificationGroup_iff p hϖ hv]
  refine ⟨fun h σ hσ ↦ h _ (Subgroup.mem_map_of_mem _ hσ), ?_⟩
  rintro h _ ⟨σ, hσ, rfl⟩
  exact h σ hσ

/-- The Artin–Schreier character of `x` is trivial on inertia if and only if `x` is `y ^ p - y` plus
an integer: the unramified Artin–Schreier extensions ([Abrashkin 2010, §2.2][Abrashkin2010]). -/
theorem forall_mem_inertiaSubgroup_iff (x : K) :
    (∀ σ ∈ inertiaSubgroup K, artinSchreierCharacter p x σ = 1) ↔
      x ∈ artinSchreierRange K p ⊔ (𝒪[K]).toAddSubgroup := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  rw [← localAbsoluteUpperRamificationGroup_zero K,
    forall_mem_localAbsoluteUpperRamificationGroup_iff p hϖ le_rfl,
    poleBound_eq_zero_of_le_one (by norm_num), poleLE_zero]

/-- An element of `K` is `y ^ p - y` plus an integer if and only if it is `y ^ p - y` plus a
Teichmüller constant: the unramified classes are those of the residue field
([Abrashkin 2010, §2.2][Abrashkin2010]). -/
theorem mem_sup_integer_iff {x : K} :
    x ∈ artinSchreierRange K p ⊔ (𝒪[K]).toAddSubgroup ↔
      ∃ a : 𝓀[K], x - (TauCeti.teichmullerLift K a : K) ∈ artinSchreierRange K p := by
  constructor
  · intro hx
    obtain ⟨w, hw, i, hi, rfl⟩ := AddSubgroup.mem_sup.1 hx
    obtain ⟨w', hw', t, ⟨a, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 (integer_le_sup_teichmuller p hi)
    refine ⟨a, ?_⟩
    convert add_mem hw hw' using 1
    rw [← add_assoc]
    exact add_sub_cancel_right (w + w') _
  · rintro ⟨a, ha⟩
    rw [← sub_add_cancel x (TauCeti.teichmullerLift K a : K)]
    exact add_mem (AddSubgroup.mem_sup_left ha)
      (AddSubgroup.mem_sup_right
        (Subring.mem_toAddSubgroup.2 (TauCeti.teichmullerLift K a).property))

/-! ## The image of the filtration under the character maps -/

/-- The image of `poleLE ϖ n` in `ArtinSchreierQuotient K p`, a `ZMod p`-subspace. It depends on `ϖ`
only through its valuation. -/
def artinSchreierPoleLE (ϖ : 𝒪[K]) (n : ℕ) : Submodule (ZMod p) (ArtinSchreierQuotient K p) :=
  AddSubgroup.toZModSubmodule p ((poleLE ϖ n).map (ArtinSchreierQuotient.mk p))

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The class of `x` lies in `artinSchreierPoleLE p ϖ n` if and only if `x` is `y ^ p - y` plus an
element with a pole of order at most `n`. -/
theorem mk_mem_artinSchreierPoleLE {n : ℕ} {x : K} :
    ArtinSchreierQuotient.mk p x ∈ artinSchreierPoleLE p ϖ n ↔
      x ∈ artinSchreierRange K p ⊔ poleLE ϖ n := by
  rw [artinSchreierPoleLE, AddSubgroup.mem_toZModSubmodule, mk_mem_map_mk_iff]

include hϖ in
/-- For `0 ≤ (v : ℝ)`, the classes whose Artin–Schreier character is trivial on
`localAbsoluteUpperRamificationGroup K v` are those of the elements with a pole of order at most
`poleBound v` ([Abrashkin 2010, §2.3][Abrashkin2010]). -/
theorem artinSchreierOrth_localAbsoluteUpperRamificationGroup {v : RamificationIndexDomain}
    (hv : 0 ≤ (v : ℝ)) :
    artinSchreierOrth p (localAbsoluteUpperRamificationGroup K v) =
      artinSchreierPoleLE p ϖ (poleBound v) := by
  ext q
  refine ArtinSchreierQuotient.induction_on p q fun x ↦ ?_
  rw [mk_mem_artinSchreierPoleLE, ← forall_mem_localAbsoluteUpperRamificationGroup_iff p hϖ hv]
  exact mem_charTrivialOn p

include hϖ in
/-- For `0 ≤ (v : ℝ)`, the image of `localAbsoluteUpperRamificationGroup K v` under the character
map is the annihilator of the classes of the elements with a pole of order at most `poleBound v`
([Abrashkin 2010, §2.3][Abrashkin2010]). -/
theorem map_artinSchreierChar_localAbsoluteUpperRamificationGroup {v : RamificationIndexDomain}
    (hv : 0 ≤ (v : ℝ)) :
    ((localAbsoluteUpperRamificationGroup K v).map (artinSchreierChar p) :
        Set (Multiplicative (Module.Dual (ZMod p) (ArtinSchreierQuotient K p)))) =
      Multiplicative.toAdd ⁻¹' ((artinSchreierPoleLE p ϖ (poleBound v)).dualAnnihilator :
        Set (Module.Dual (ZMod p) (ArtinSchreierQuotient K p))) := by
  rw [map_artinSchreierChar_of_isClosed p (isClosed_localAbsoluteUpperRamificationGroup K v),
    artinSchreierOrth_localAbsoluteUpperRamificationGroup p hϖ hv]

include hϖ in
/-- For `0 ≤ (v : ℝ)`, the image of `proPFiltration K p v` under the character map of the maximal
pro-`p` quotient is the annihilator of the classes of the elements with a pole of order at most
`poleBound v` ([Abrashkin 2010, §2.3][Abrashkin2010]). -/
theorem map_artinSchreierProPChar_proPFiltration {v : RamificationIndexDomain}
    (hv : 0 ≤ (v : ℝ)) :
    ((proPFiltration K p v).map (artinSchreierProPChar p) :
        Set (Multiplicative (Module.Dual (ZMod p) (ArtinSchreierQuotient K p)))) =
      Multiplicative.toAdd ⁻¹' ((artinSchreierPoleLE p ϖ (poleBound v)).dualAnnihilator :
        Set (Module.Dual (ZMod p) (ArtinSchreierQuotient K p))) := by
  rw [proPFiltration, Subgroup.map_map, artinSchreierProPChar_comp_mk,
    map_artinSchreierChar_localAbsoluteUpperRamificationGroup p hϖ hv]

/-! ## The image of inertia -/

/-- The classes whose Artin–Schreier character is trivial on inertia are those of the integers
([Abrashkin 2010, §2.2][Abrashkin2010]). -/
theorem artinSchreierOrth_inertiaSubgroup :
    artinSchreierOrth p (inertiaSubgroup K) =
      AddSubgroup.toZModSubmodule p ((𝒪[K]).toAddSubgroup.map (ArtinSchreierQuotient.mk p)) := by
  ext q
  refine ArtinSchreierQuotient.induction_on p q fun x ↦ ?_
  rw [AddSubgroup.mem_toZModSubmodule, mk_mem_map_mk_iff, ← forall_mem_inertiaSubgroup_iff]
  exact mem_charTrivialOn p

/-- The image of inertia under the character map is the annihilator of the classes of the integers
([Abrashkin 2010, §2.2][Abrashkin2010]). -/
theorem map_artinSchreierChar_inertiaSubgroup :
    ((inertiaSubgroup K).map (artinSchreierChar p) :
        Set (Multiplicative (Module.Dual (ZMod p) (ArtinSchreierQuotient K p)))) =
      Multiplicative.toAdd ⁻¹' ((AddSubgroup.toZModSubmodule p
        ((𝒪[K]).toAddSubgroup.map (ArtinSchreierQuotient.mk p))).dualAnnihilator :
          Set (Module.Dual (ZMod p) (ArtinSchreierQuotient K p))) := by
  rw [map_artinSchreierChar_of_isClosed p (isClosed_inertiaSubgroup K),
    artinSchreierOrth_inertiaSubgroup]

theorem mem_map_artinSchreierChar_inertiaSubgroup_iff
    {φ : Multiplicative (Module.Dual (ZMod p) (ArtinSchreierQuotient K p))} :
    φ ∈ (inertiaSubgroup K).map (artinSchreierChar p) ↔ Multiplicative.toAdd φ ∈
      (LinearMap.ker (ArtinSchreierQuotient.toPolar p (𝒪[K]).toAddSubgroup)).dualAnnihilator := by
  rw [← SetLike.mem_coe, map_artinSchreierChar_inertiaSubgroup, toZModSubmodule_map_mk]
  rfl

/-- The image of inertia under the character map is the `ZMod p`-dual of the quotient of `K` by the
sum of the image of the Artin–Schreier map and the integers: a linear form on
`ArtinSchreierQuotient K p` is the image of an element of inertia if and only if it factors through
`ArtinSchreierPolarQuotient K p (𝒪[K]).toAddSubgroup` ([Abrashkin 2010, §2.2][Abrashkin2010]). -/
def inertiaCharEquiv :
    (inertiaSubgroup K).map (artinSchreierChar p) ≃*
      Multiplicative (Module.Dual (ZMod p) (ArtinSchreierPolarQuotient K p (𝒪[K]).toAddSubgroup))
    where
  toFun τ := Multiplicative.ofAdd ((polarDualEquiv p _).symm
    ⟨Multiplicative.toAdd (τ : Multiplicative _),
      (mem_map_artinSchreierChar_inertiaSubgroup_iff p).1 τ.property⟩)
  invFun φ := ⟨Multiplicative.ofAdd (polarDualEquiv p _ (Multiplicative.toAdd φ) :
      Module.Dual (ZMod p) (ArtinSchreierQuotient K p)),
    (mem_map_artinSchreierChar_inertiaSubgroup_iff p).2 (polarDualEquiv p _ _).property⟩
  left_inv τ := Subtype.ext (by simp)
  right_inv φ := by simp
  map_mul' τ τ' := Multiplicative.toAdd.injective (by
    rw [toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd, ← map_add]
    rfl)

/-- `inertiaCharEquiv p τ` sends the class of `x` to the value at the class of `x` of the linear
form `τ`. -/
theorem inertiaCharEquiv_apply_mk (τ : (inertiaSubgroup K).map (artinSchreierChar p)) (x : K) :
    Multiplicative.toAdd (inertiaCharEquiv p τ)
        (ArtinSchreierPolarQuotient.mk p (𝒪[K]).toAddSubgroup x) =
      Multiplicative.toAdd (τ : Multiplicative (Module.Dual (ZMod p) (ArtinSchreierQuotient K p)))
        (ArtinSchreierQuotient.mk p x) := by
  change (polarDualEquiv p _).symm _ _ = _
  rw [← ArtinSchreierQuotient.toPolar_mk, ← polarDualEquiv_apply, LinearEquiv.apply_symm_apply]

/-- The Artin–Schreier normal form of `K` in the uniformizer `ϖ`: the classes modulo the image of
the Artin–Schreier map and the integers correspond to the finitely supported families of residues
indexed by the positive integers prime to `p`, the class of
`(TauCeti.teichmullerLift K c : K) * (ϖ : K) ^ (-(a : ℤ))` corresponding to `Finsupp.single a c`. It
depends on `ϖ` ([Abrashkin 2010, §2.2][Abrashkin2010]). -/
def polarQuotientEquivOfIrreducible :
    (PrimeToPNat p →₀ 𝓀[K]) ≃+ ArtinSchreierPolarQuotient K p (𝒪[K]).toAddSubgroup :=
  (polarQuotientEquiv p).trans
    (ArtinSchreierPolarQuotient.congr p (laurentSeriesEquiv p hϖ) (map_integralPart p hϖ))

/-- The normal form sends the single coordinate `c` at `a` to the class of
`(TauCeti.teichmullerLift K c : K) * (ϖ : K) ^ (-(a : ℤ))`. -/
theorem polarQuotientEquivOfIrreducible_single (a : PrimeToPNat p) (c : 𝓀[K]) :
    polarQuotientEquivOfIrreducible p hϖ (Finsupp.single a c) =
      ArtinSchreierPolarQuotient.mk p (𝒪[K]).toAddSubgroup
        ((TauCeti.teichmullerLift K c : K) * (ϖ : K) ^ (-(a : ℤ))) := by
  rw [polarQuotientEquivOfIrreducible, AddEquiv.trans_apply, polarQuotientEquiv_single,
    ArtinSchreierPolarQuotient.congr_mk, laurentSeriesEquiv_single]

end Filtration

end LocalFieldReconstruction
