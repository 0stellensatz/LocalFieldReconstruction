module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.CompatibleSystem.RestrictionCoeff
public import LocalFieldReconstruction.EqualChar.Analytic.Rigidity

/-!
# The analytic part of a special admissible map

Let `κ` be a perfect field of characteristic `p`, and let `F` be a special admissible endomorphism
of the module `SpecialCoeff p κ`. The *analytic part* of `F` is the family of the entries
`arrayOf p F b (a, 0)` of its column array, the coefficients $\alpha_{a, b, 0}$ of the paper. The
paper defines the analytic part of an admissible system as the restriction to the exact
differentials of its map on the differentials ([Abrashkin 2010, §3.6][Abrashkin2010]); these entries
determine that restriction. The map `F` is *analytic*, with coordinate a formal coordinate `ψ`, when
its analytic part is the matrix of the analytic coefficients of `ψ`: `arrayOf p F b (a, 0)` is
`analyticCoeff ψ.toPowerSeries a b` for all `a b : PrimeToPNat p`. The restriction along the
compositional inverse of `ψ` is such a map, by
`LocalFieldReconstruction.arrayOf_restrictionCoeff_inv_zero`.

This file proves that the analytic part of a composite is the product of the analytic parts, so that
the composite `G ∘ₗ F` of analytic maps with coordinates `ψF` and `ψG` is analytic with coordinate
`ψF * ψG`, and that the coordinate of an analytic map is unique. It deduces the first step of the
proof of [Abrashkin 2010, Prop. 3.6][Abrashkin2010]: if an analytic map with coordinate `ψ`
intertwines the restrictions along the compositional inverses of `ρ` and `ρ'`, then
`ρ * ψ = ψ * ρ'`. It then computes the map `infMap p F` on the derivatives: for `F` analytic with
coordinate `ψ`, it sends `d⁄dX Q` to the derivative of `Q.subst ψ.toPowerSeries`. Last, a power
series `ω` that the Cartier operator `PowerSeries.cartier κ p (p - 1)` kills, which is a derivative,
is the image under the residue map `piInf p` of the family `exactFormCoeff p ω`, whose coefficients
of second index other than `0` vanish.

## Main statements

* `LocalFieldReconstruction.arrayOf_comp_zero`,
  `LocalFieldReconstruction.arrayOf_comp_zero_of_analyticCoeff`: the analytic part of a composite of
  special admissible maps, and the coordinate of a composite of analytic maps.
* `LocalFieldReconstruction.mul_eq_mul_of_comp_restrictionCoeff_inv`: an analytic map that
  intertwines two changes of uniformizer makes their formal coordinates commute with its own.
* `LocalFieldReconstruction.infMap_derivative`: the map on the power series attached to an analytic
  map with coordinate `ψ` sends `d⁄dX Q` to the derivative of `Q.subst ψ.toPowerSeries`.
* `LocalFieldReconstruction.piInf_exactFormCoeff`: a power series that the Cartier operator kills is
  the image under `piInf p` of a family whose coefficients of second index other than `0` vanish.

## Implementation notes

* The product `φ * ψ` of two formal coordinates is the composite φ(ψ(X))
  (`TauCeti.FormalCoordinate.toPowerSeries_mul`), and `restrictionCoeff p ψ⁻¹.toPowerSeries` is the
  map $\eta^*$ of the paper for the automorphism that sends the uniformizer to the series `ψ` in the
  uniformizer. With these conventions the coordinate of `G ∘ₗ F` is the product of the coordinate of
  `F` and of that of `G`, in this order.
* A differential is recorded by the power series that multiplies the differential of the
  uniformizer, as in `LocalFieldReconstruction.piInf`. The exact differential of a power series `Q`
  is then `d⁄dX Q`, and `LocalFieldReconstruction.infMap_derivative` says that the map on the
  differentials attached to an analytic map with coordinate `ψ` sends the exact differential of `Q`
  to that of `Q.subst ψ.toPowerSeries`.
* No field and no compatible system appears: the statements are about linear endomorphisms of the
  one module `SpecialCoeff p κ`, which models the modules $M_{K \infty}$ of all the local fields of
  characteristic `p` whose maximal `p`-extension has residue field `κ`, once their uniformizers are
  chosen.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

open PowerSeries

namespace LocalFieldReconstruction

/-! ## Sums over the indices prime to `p` -/

/-- A sum over the positive integers prime to `p` that are at most `n` is the sum over all the
natural numbers that are at most `n`, if the terms of index divisible by `p` vanish. -/
private theorem sum_finsetLE (p : ℕ) {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M)
    (hf : ∀ j, p ∣ j → f j = 0) :
    ∑ c ∈ PrimeToPNat.finsetLE p n, f c = ∑ j ∈ Finset.range (n + 1), f j := by
  refine (Finset.sum_map (PrimeToPNat.finsetLE p n)
    ⟨fun c : PrimeToPNat p ↦ (c : ℕ), PrimeToPNat.coe_injective⟩ f).symm.trans
    (Finset.sum_subset (fun j hj ↦ ?_) fun j hj hj' ↦ hf j (not_not.1 fun h ↦ hj' ?_))
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 hj
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (PrimeToPNat.mem_finsetLE.1 hc))
  · exact Finset.mem_map.2 ⟨⟨j, Nat.pos_of_ne_zero fun h0 ↦ h (h0 ▸ dvd_zero p), h⟩,
      PrimeToPNat.mem_finsetLE.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), rfl⟩

/-- Let `v` be a column whose entries `v (a, m)` vanish unless `(a : ℕ) * p ^ m ≤ b`. A sum over the
entries of `v` whose terms of second index other than `0` vanish is the sum of its terms of index
`(a, 0)`, over the `a` in Z(p) with `(a : ℕ) ≤ b`. -/
private theorem sum_eq_sum_finsetLE (p : ℕ) [hp : Fact p.Prime] {κ M : Type*} [Zero κ]
    [AddCommMonoid M] {v : PrimeToPNat p × ℕ →₀ κ} {b : ℕ}
    (hv : ∀ a m, v (a, m) ≠ 0 → (a : ℕ) * p ^ m ≤ b) (T : PrimeToPNat p × ℕ → κ → M)
    (hT : ∀ am, T am 0 = 0) (hT' : ∀ a m, m ≠ 0 → T (a, m) (v (a, m)) = 0) :
    v.sum T = ∑ a ∈ PrimeToPNat.finsetLE p b, T (a, 0) (v (a, 0)) := by
  have hs : v.support ⊆ PrimeToPNat.finsetLE p b ×ˢ Finset.range (b + 1) := fun am ham ↦ by
    have h := hv am.1 am.2 (Finsupp.mem_support_iff.1 ham)
    exact Finset.mem_product.2 ⟨PrimeToPNat.mem_finsetLE.2
      ((Nat.le_mul_of_pos_right _ (pow_pos hp.out.pos _)).trans h), Finset.mem_range.2
      (Nat.lt_succ_of_le ((Nat.lt_pow_self hp.out.one_lt).le.trans
        ((Nat.le_mul_of_pos_left _ am.1.coe_pos).trans h)))⟩
  rw [Finsupp.sum_of_support_subset v hs T fun am _ ↦ hT am, Finset.sum_product]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_eq_single 0 (fun m _ hm ↦ hT' a m hm)
    fun h ↦ absurd (Finset.mem_range.2 b.succ_pos) h

/-- For `0 < N`, the coefficient of index `N - 1` of the derivative of `f` is `N` times the
coefficient of index `N` of `f`. -/
private theorem coeff_sub_one_derivative {κ : Type*} [CommSemiring κ] (f : κ⟦X⟧) {N : ℕ}
    (hN : 0 < N) : coeff (N - 1) (d⁄dX f) = coeff N f * (N : κ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [Nat.succ_sub_one, coeff_derivative, Nat.cast_succ]

/-- In characteristic `p`, the coefficient of index `N - 1` of a derivative vanishes if `0 < N` and
`p` divides `N`. -/
private theorem coeff_sub_one_derivative_of_dvd (p : ℕ) {κ : Type*} [CommSemiring κ] [CharP κ p]
    (f : κ⟦X⟧) {N : ℕ} (hN : 0 < N) (h : p ∣ N) : coeff (N - 1) (d⁄dX f) = 0 := by
  rw [coeff_sub_one_derivative f hN, (CharP.cast_eq_zero_iff κ p N).2 h, mul_zero]

variable (p : ℕ) [hp : Fact p.Prime] {κ : Type*} [Field κ] [CharP κ p] [PerfectRing κ p]
  {F G : SpecialCoeff p κ →ₗ[κ] SpecialCoeff p κ} {ψ ψ' ψF ψG : TauCeti.FormalCoordinate κ}

/-!
## The analytic part of a composite

From here on, `κ` is a perfect field of characteristic a prime number `p`, and `F` and `G` are
linear endomorphisms of the module `SpecialCoeff p κ`. The uniqueness of the coordinate does not use
that `κ` is perfect, and `LocalFieldReconstruction.piInf_exactFormCoeff` holds over every field `κ`.
-/

/-- Let `F` and `G` be special admissible endomorphisms of the module of special coefficients. The
entry of index `(b, (a, 0))` of the column array of `G ∘ₗ F` is the sum, over the `c` in Z(p) with
`(c : ℕ) ≤ b`, of `arrayOf p G b (c, 0) * arrayOf p F c (a, 0)`: the analytic part of a composite is
the product of the analytic parts. The entries `arrayOf p G b (c, m)` with `0 < m` do not
contribute, because they multiply the coefficients of `F (specialGen p a 0)` of positive second
index, which vanish. The paper uses this when it restricts an equality between composites of maps on
the differentials to the exact differentials ([Abrashkin 2010, Prop. 3.6][Abrashkin2010]). -/
theorem arrayOf_comp_zero (hF : IsSpecialAdmissible p F) (hG : IsSpecialAdmissible p G)
    (a b : PrimeToPNat p) :
    arrayOf p (G ∘ₗ F) b (a, 0) =
      ∑ c ∈ PrimeToPNat.finsetLE p b, arrayOf p G b (c, 0) * arrayOf p F c (a, 0) := by
  -- the coefficients of `F (specialGen p a 0)`
  have hF0 (c : PrimeToPNat p) : F (specialGen p a 0) c 0 = arrayOf p F c (a, 0) := by
    have h := arrayMap_specialGen p (arrayOf p F) a c 0
    rwa [← hF.2, Nat.cast_zero, neg_zero] at h
  have hFpos (c : PrimeToPNat p) {n : ℤ} (hn : 0 < n) : F (specialGen p a 0) c n = 0 := by
    have h := arrayMap_specialGen_of_pos p (arrayOf p F) a c hn
    rwa [← hF.2] at h
  by_cases hab : (a : ℕ) ≤ b
  · have hab' : (a : ℕ) * p ^ 0 ≤ b := by rwa [pow_zero, mul_one]
    have h1 : G (F (specialGen p a 0)) b 0 =
        arrayMap p (arrayOf p G) (F (specialGen p a 0)) b 0 :=
      DFunLike.congr_fun (congrFun (LinearMap.congr_fun hG.2 _) b) 0
    rw [arrayOf_apply_of_le p _ hab', LinearMap.comp_apply, Nat.cast_zero, neg_zero, h1,
      arrayMap_apply, colMap_apply]
    refine (sum_eq_sum_finsetLE p (hG.1.1 b) _ (fun _ ↦ ?_) fun c m hm ↦ ?_).trans
      (Finset.sum_congr rfl fun c _ ↦ ?_)
    · rw [map_zero, zero_mul]
    · rw [hFpos c (n := 0 + (m : ℤ)) (by omega), mul_zero]
    · simp only [Nat.cast_zero, add_zero, frobeniusZPow_zero, RingEquiv.refl_apply, hF0]
  · have hab' : ¬(a : ℕ) * p ^ 0 ≤ b := by rwa [pow_zero, mul_one]
    rw [arrayOf, Finsupp.onFinset_apply, ite_eq_right hab']
    refine (Finset.sum_eq_zero fun c hc ↦ ?_).symm
    have h0 : arrayOf p F c (a, 0) = 0 := not_not.1 fun h ↦ hab' <|
      (hF.1.1 c a 0 h).trans (PrimeToPNat.mem_finsetLE.1 hc)
    rw [h0, mul_zero]

/-- Let `F` and `G` be special admissible endomorphisms of the module of special coefficients that
are analytic with coordinates the formal coordinates `ψF` and `ψG`: the entries
`arrayOf p F b (a, 0)` are the analytic coefficients `analyticCoeff ψF.toPowerSeries a b`, and the
entries `arrayOf p G b (a, 0)` are the `analyticCoeff ψG.toPowerSeries a b`. Then `G ∘ₗ F` is
analytic with coordinate `ψF * ψG`, the formal coordinate that substitutes `ψG` into `ψF`. -/
theorem arrayOf_comp_zero_of_analyticCoeff (hF : IsSpecialAdmissible p F)
    (hG : IsSpecialAdmissible p G)
    (hFan : ∀ a b : PrimeToPNat p, arrayOf p F b (a, 0) = analyticCoeff ψF.toPowerSeries a b)
    (hGan : ∀ a b : PrimeToPNat p, arrayOf p G b (a, 0) = analyticCoeff ψG.toPowerSeries a b)
    (a b : PrimeToPNat p) :
    arrayOf p (G ∘ₗ F) b (a, 0) = analyticCoeff (ψF * ψG).toPowerSeries a b := by
  rw [arrayOf_comp_zero p hF hG, analyticCoeff_mul]
  refine (Finset.sum_congr rfl fun c _ ↦ ?_).trans ((sum_finsetLE p b
    (fun j ↦ analyticCoeff ψF.toPowerSeries a j * analyticCoeff ψG.toPowerSeries j b)
    fun j hj ↦ ?_).trans (Finset.sum_subset (fun j hj ↦ ?_) fun j hj hj' ↦ ?_).symm)
  · rw [hFan, hGan, mul_comm]
  · rw [analyticCoeff_of_natCast_eq_zero_right ((CharP.cast_eq_zero_iff κ p j).2 hj), zero_mul]
  · exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_Icc.1 hj).2)
  · rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc] at hj'
    rw [analyticCoeff_of_lt ψF.constantCoeff_toPowerSeries (by omega), zero_mul]

omit [PerfectRing κ p] in
/-- The coordinate of an analytic map is unique: if the entries `arrayOf p F b (a, 0)` of the column
array of a linear endomorphism `F` of the module of special coefficients are the analytic
coefficients `analyticCoeff ψ.toPowerSeries a b` of a formal coordinate `ψ`, and also the analytic
coefficients `analyticCoeff ψ'.toPowerSeries a b` of a formal coordinate `ψ'`, then `ψ = ψ'`. This
is the rigidity of the matrix of the analytic coefficients,
`LocalFieldReconstruction.eq_of_analyticCoeff_eq` ([Abrashkin 2010, Prop. 2.7][Abrashkin2010]). -/
theorem eq_of_arrayOf_eq_analyticCoeff
    (hψ : ∀ a b : PrimeToPNat p, arrayOf p F b (a, 0) = analyticCoeff ψ.toPowerSeries a b)
    (hψ' : ∀ a b : PrimeToPNat p, arrayOf p F b (a, 0) = analyticCoeff ψ'.toPowerSeries a b) :
    ψ = ψ' :=
  eq_of_analyticCoeff_eq p 1 fun c b hc hcb hpc hpb ↦
    (hψ ⟨c, hc, hpc⟩ ⟨b, hc.trans hcb, hpb⟩).symm.trans (hψ' ⟨c, hc, hpc⟩ ⟨b, hc.trans hcb, hpb⟩)

/-- Let `G` be a special admissible endomorphism of the module of special coefficients that is
analytic with coordinate a formal coordinate `ψ`: its entries `arrayOf p G b (a, 0)` are the
analytic coefficients `analyticCoeff ψ.toPowerSeries a b`. Let `ρ` and `ρ'` be formal coordinates
such that `G` intertwines the restrictions along their compositional inverses:
`G ∘ₗ restrictionCoeff p ρ⁻¹.toPowerSeries = restrictionCoeff p ρ'⁻¹.toPowerSeries ∘ₗ G`. Then
`ρ * ψ = ψ * ρ'`: substituting `ψ` into `ρ` gives the same series as substituting `ρ'` into `ψ`.

This is the first step of the proof of Prop. 3.6 of the paper. There `G` is the map on
$M_{L \infty}$ of a special admissible, locally analytic system $g_{L L'}$ that satisfies condition
C, `ψ` is the series of the isomorphism $\eta_{L L'}$ attached to it, `ρ` is the series of an
element $\tau$ of the inertia group of $L / K$, and `ρ'` is the series of the element
$\kappa (\tau)$ that condition C attaches to it. The hypothesis `h` is the equality
$\tau^* g_{L L' \infty} = g_{L L' \infty} \kappa (\tau)^*$, in which the paper composes from left to
right, and the conclusion `ρ * ψ = ψ * ρ'` is $\tau \eta_{L L'} = \eta_{L L'} \kappa (\tau)$. The
paper obtains it by restricting the hypothesis to the exact differentials; here it follows from the
multiplicativity of the analytic parts,
`LocalFieldReconstruction.arrayOf_comp_zero_of_analyticCoeff`, and from the uniqueness of the
coordinate ([Abrashkin 2010, Prop. 3.6][Abrashkin2010]). -/
theorem mul_eq_mul_of_comp_restrictionCoeff_inv (hG : IsSpecialAdmissible p G)
    (hGan : ∀ a b : PrimeToPNat p, arrayOf p G b (a, 0) = analyticCoeff ψ.toPowerSeries a b)
    {ρ ρ' : TauCeti.FormalCoordinate κ}
    (h : G ∘ₗ restrictionCoeff p ρ⁻¹.toPowerSeries = restrictionCoeff p ρ'⁻¹.toPowerSeries ∘ₗ G) :
    ρ * ψ = ψ * ρ' := by
  refine eq_of_arrayOf_eq_analyticCoeff p (F := G ∘ₗ restrictionCoeff p ρ⁻¹.toPowerSeries)
    (arrayOf_comp_zero_of_analyticCoeff p (isSpecialAdmissible_restrictionCoeff_inv p ρ) hG
      (arrayOf_restrictionCoeff_inv_zero p ρ) hGan) ?_
  rw [h]
  exact arrayOf_comp_zero_of_analyticCoeff p hG (isSpecialAdmissible_restrictionCoeff_inv p ρ')
    hGan (arrayOf_restrictionCoeff_inv_zero p ρ')

/-! ## The map on the exact differentials -/

/-- Let `A` be a column array whose entries `A b (a, m)` vanish unless `(a : ℕ) * p ^ m ≤ b`, and
whose entries `A b (a, 0)` are the analytic coefficients `analyticCoeff ψ.toPowerSeries a b` of a
formal coordinate `ψ`. Then `arrayInf p A` sends the derivative of a power series `Q` to the
derivative of `Q.subst ψ.toPowerSeries`. Only the entries of second index `0` enter: an entry
`A b (a, m)` with `0 < m` multiplies coefficients of `d⁄dX Q` whose index is `N - 1` for a multiple
`N` of `p`, and these vanish in characteristic `p`. -/
theorem arrayInf_derivative {A : ColArray p κ}
    (hA : ∀ b a m, A b (a, m) ≠ 0 → (a : ℕ) * p ^ m ≤ b)
    (hA0 : ∀ a b : PrimeToPNat p, A b (a, 0) = analyticCoeff ψ.toPowerSeries a b) (Q : κ⟦X⟧) :
    arrayInf p A (d⁄dX Q) = d⁄dX (Q.subst ψ.toPowerSeries : κ⟦X⟧) := by
  ext j
  obtain ⟨b, k, rfl⟩ := PrimeToPNat.exists_eq_mul_pow_sub_one p j
  have hpos (a : PrimeToPNat p) (n : ℕ) : 0 < (a : ℕ) * p ^ n :=
    Nat.mul_pos a.coe_pos (pow_pos hp.out.pos n)
  rw [coeff_arrayInf]
  obtain rfl | hk := eq_or_ne k 0
  · have hb : ((b : ℕ) : κ) ≠ 0 := (CharP.cast_eq_zero_iff κ p b).not.2 b.not_dvd
    rw [pow_zero, mul_one, coeff_sub_one_derivative _ b.coe_pos,
      coeff_subst_eq_sum_range Q ψ.constantCoeff_toPowerSeries, Finset.sum_mul]
    refine (sum_eq_sum_finsetLE p (hA b) _ (fun _ ↦ ?_) fun a m hm ↦ ?_).trans
      ((Finset.sum_congr rfl fun a _ ↦ ?_).trans (sum_finsetLE p b
        (fun i ↦ coeff i Q • coeff b (ψ.toPowerSeries ^ i) * ((b : ℕ) : κ)) fun i hi ↦ ?_))
    · rw [map_zero, zero_mul]
    · rw [coeff_sub_one_derivative_of_dvd p _ (hpos a (0 + m))
        (Dvd.dvd.mul_left (dvd_pow_self p (by omega : 0 + m ≠ 0)) _), mul_zero]
    · have ha : ((a : ℕ) : κ) ≠ 0 := (CharP.cast_eq_zero_iff κ p a).not.2 a.not_dvd
      simp only [add_zero, Nat.cast_zero, frobeniusZPow_zero, RingEquiv.refl_apply, pow_zero,
        mul_one]
      rw [coeff_sub_one_derivative _ a.coe_pos, hA0, analyticCoeff, smul_eq_mul]
      linear_combination ((b : ℕ) : κ) * coeff (b : ℕ) (ψ.toPowerSeries ^ (a : ℕ)) *
        coeff (a : ℕ) Q * inv_mul_cancel₀ ha
    · rw [coeff_pow_eq_zero_of_natCast_eq_zero _ ((CharP.cast_eq_zero_iff κ p i).2 hi) hb,
        smul_zero, zero_mul]
  · rw [coeff_sub_one_derivative_of_dvd p _ (hpos b k) (Dvd.dvd.mul_left (dvd_pow_self p hk) _),
      Finsupp.sum]
    exact Finset.sum_eq_zero fun am _ ↦ by
      rw [coeff_sub_one_derivative_of_dvd p _ (hpos am.1 (k + am.2))
        (Dvd.dvd.mul_left (dvd_pow_self p (by omega : k + am.2 ≠ 0)) _), mul_zero]

/-- Let `F` be a special admissible endomorphism of the module of special coefficients that is
analytic with coordinate a formal coordinate `ψ`: its entries `arrayOf p F b (a, 0)` are the
analytic coefficients `analyticCoeff ψ.toPowerSeries a b`. Then `infMap p F` sends the derivative of
a power series `Q` to the derivative of `Q.subst ψ.toPowerSeries`. A differential being recorded by
the power series that multiplies the differential of the uniformizer, the map on the differentials
attached to `F` sends the exact differential of `Q` to that of `Q.subst ψ.toPowerSeries`: on the
exact differentials it is the map that the isomorphism substituting `ψ` induces, as the paper states
for the isomorphism attached to a special admissible, locally analytic system
([Abrashkin 2010, Prop. 3.4][Abrashkin2010]). -/
theorem infMap_derivative (hF : IsSpecialAdmissible p F)
    (hFan : ∀ a b : PrimeToPNat p, arrayOf p F b (a, 0) = analyticCoeff ψ.toPowerSeries a b)
    (Q : κ⟦X⟧) : infMap p F (d⁄dX Q) = d⁄dX (Q.subst ψ.toPowerSeries : κ⟦X⟧) :=
  arrayInf_derivative p hF.1.1 hFan Q

/-! ## Exact differentials as residues -/

/-- The family whose coefficient of index `(a, 0)` is the coefficient of index `(a : ℕ) - 1` of the
power series `ω`, and whose other coefficients vanish. For the differential recorded by `ω`, it is
the sum over the `a` in Z(p) of the coefficient of index `(a : ℕ) - 1` of `ω` times
`specialGen p a 0`. -/
def exactFormCoeff (ω : κ⟦X⟧) : SpecialCoeff p κ :=
  fun a ↦ Finsupp.single 0 (coeff ((a : ℕ) - 1) ω)

omit [CharP κ p] [PerfectRing κ p] in
/-- Let `ω` be a power series that the Cartier operator `PowerSeries.cartier κ p (p - 1)` kills: its
coefficients of index `p * n + (p - 1)`, for `n : ℕ`, vanish, which says in characteristic `p` that
`ω` is a derivative. Then `ω` is the image under the residue map `piInf p` of the family
`exactFormCoeff p ω`: an exact differential is the image under `piInf p`, the map $\pi_{K \infty}$
of the paper, of a family in which only the generators `specialGen p a 0` of second index `0` occur
([Abrashkin 2010, §3.2][Abrashkin2010]). -/
theorem piInf_exactFormCoeff {ω : κ⟦X⟧} (hω : PowerSeries.cartier κ p (p - 1) ω = 0) :
    piInf p (exactFormCoeff p ω) = ω := by
  ext j
  obtain ⟨b, k, rfl⟩ := PrimeToPNat.exists_eq_mul_pow_sub_one p j
  rw [coeff_piInf, exactFormCoeff]
  obtain _ | n := k
  · rw [Nat.cast_zero, Finsupp.single_eq_same, pow_zero, mul_one]
  · have hidx : p * ((b : ℕ) * p ^ n - 1) + (p - 1) = (b : ℕ) * p ^ (n + 1) - 1 := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
        (Nat.mul_pos b.coe_pos (pow_pos hp.out.pos n)).ne'
      rw [pow_succ, ← mul_assoc, hm, Nat.succ_sub_one, Nat.succ_mul,
        Nat.add_sub_assoc hp.out.one_le, mul_comm]
    have h := congrArg (coeff ((b : ℕ) * p ^ n - 1)) hω
    rw [coeff_cartier, map_zero, hidx] at h
    rw [Finsupp.single_eq_of_ne (Nat.cast_ne_zero.2 n.succ_ne_zero), h]

end LocalFieldReconstruction
