module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.ArtinSchreier.NormalForm

/-!
# The pole filtration of the Artin–Schreier normal form

This file continues `LocalFieldReconstruction.EqualChar.ArtinSchreier.NormalForm`. Let `k` be a
perfect field of characteristic `p`. The classes of `k⸨X⸩` modulo the sum of the image of the
Artin–Schreier map and the power series `integralPart k` correspond there to the finitely supported
families of coefficients indexed by the positive integers prime to `p`, through the coordinates
`artinSchreierCoord p a` ([Neukirch–Schmidt–Wingberg 2008, Lem. 6.1.6][NeukirchEtAl2008]).

The power series are the first step of the filtration of `k⸨X⸩` by the order of the poles: the
additive subgroup `laurentPoleLE k n` consists of the Laurent series with poles of order at most
`n`, and `laurentPoleLE k 0` is `integralPart k`. A Laurent series lies in the sum of the image of
the Artin–Schreier map and `laurentPoleLE k n` if and only if its coordinates of index `a` with
`n < a` vanish ([Abrashkin 2010, §2.3][Abrashkin2010]). When it does not, it is congruent modulo
that image to `h + l`, with `l` in `laurentPoleLE k n` and `h` a nonzero polar part of order
`-(b : ℤ)` for some index `b` prime to `p` with `n < b`.

For a ring homomorphism `f : k →+* k'` to another perfect field of characteristic `p`, the
coefficientwise map `HahnSeries.mapRingHom f` commutes with the coordinates. The map
`polarQuotientMap p f` it induces between the quotients by the image of the Artin–Schreier map and
the power series is therefore `Finsupp.mapRange f` in the coordinates of the normal form, and is
injective.

## Main definitions

* `LocalFieldReconstruction.laurentPoleLE k n`: the Laurent series with poles of order at most `n`.
* `LocalFieldReconstruction.polarQuotientMap p f`: the map induced by `HahnSeries.mapRingHom f` on
  the quotients by the image of the Artin–Schreier map and the power series.

## Main statements

* `LocalFieldReconstruction.integralPart_eq_laurentPoleLE_zero`,
  `LocalFieldReconstruction.laurentPoleLE_mono`: the filtration starts at the power series, and
  increases.
* `LocalFieldReconstruction.mem_sup_laurentPoleLE_iff`: the sum of the image of the Artin–Schreier
  map and `laurentPoleLE k n`, through the coordinates.
* `LocalFieldReconstruction.order_sum_single_neg`: the order of a polar part.
* `LocalFieldReconstruction.exists_eq_add_of_notMem`: a Laurent series outside that sum is congruent
  to a polar part of order below `-(n : ℤ)` plus an element of `laurentPoleLE k n`.
* `LocalFieldReconstruction.artinSchreierCoord_map`: the coordinates commute with the base change of
  the coefficients.
* `LocalFieldReconstruction.polarQuotientMap_injective`,
  `LocalFieldReconstruction.polarQuotientEquiv_symm_polarQuotientMap`: the induced map on the
  quotients is injective, and is `Finsupp.mapRange f` in the coordinates.

## Implementation notes

* This file is split from `LocalFieldReconstruction.EqualChar.ArtinSchreier.NormalForm` for length.
* `laurentPoleLE k n` is defined through the coefficients, with no valuation, so that membership in
  it is `Iff.rfl` from the vanishing of the coefficients of index below `-(n : ℤ)`. It takes `k`
  explicitly, as `integralPart k` and `Polynomial.degreeLE` do, since no other explicit argument
  determines it.
* Mathlib bounds the order of a sum of Hahn series only from below
  (`HahnSeries.min_order_le_order_add`), so the order of a polar part is computed coefficient by
  coefficient.
* A ring homomorphism of fields is injective, so `polarQuotientMap_injective` needs no hypothesis on
  `f`.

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

/-! ## The pole filtration -/

section PoleFiltration

variable {k : Type*} [Field k]

variable (k) in
/-- The Laurent series with poles of order at most `n`: those whose coefficients of index below
`-(n : ℤ)` vanish. For `n = 0` these are the power series, `integralPart k`. -/
def laurentPoleLE (n : ℕ) : AddSubgroup k⸨X⸩ where
  carrier := {z | ∀ j < -(n : ℤ), z.coeff j = 0}
  add_mem' {z w} hz hw j hj := by rw [HahnSeries.coeff_add, hz j hj, hw j hj, add_zero]
  zero_mem' _ _ := HahnSeries.coeff_zero
  neg_mem' {z} hz j hj := by rw [HahnSeries.coeff_neg, hz j hj, neg_zero]

/-- `z` lies in `laurentPoleLE k n` if and only if its coefficients of index below `-(n : ℤ)`
vanish. -/
theorem mem_laurentPoleLE_iff {n : ℕ} {z : k⸨X⸩} :
    z ∈ laurentPoleLE k n ↔ ∀ j < -(n : ℤ), z.coeff j = 0 :=
  Iff.rfl

/-- The filtration by the order of the poles is increasing. -/
theorem laurentPoleLE_mono : Monotone (laurentPoleLE k) :=
  fun _ _ hmn _ hz j hj ↦ mem_laurentPoleLE_iff.1 hz j (by omega)

/-- The power series are the Laurent series without poles. -/
theorem integralPart_eq_laurentPoleLE_zero : integralPart k = laurentPoleLE k 0 := by
  ext z
  rw [mem_integralPart_iff, mem_laurentPoleLE_iff, Nat.cast_zero, neg_zero]

/-- The power series have poles of order at most `n`. -/
theorem integralPart_le_laurentPoleLE (n : ℕ) : integralPart k ≤ laurentPoleLE k n := by
  rw [integralPart_eq_laurentPoleLE_zero]
  exact laurentPoleLE_mono (Nat.zero_le n)

/-- The monomial `single j c` has poles of order at most `n` when `-(n : ℤ) ≤ j`. -/
theorem single_mem_laurentPoleLE {n : ℕ} {j : ℤ} (hj : -(n : ℤ) ≤ j) (c : k) :
    single j c ∈ laurentPoleLE k n :=
  mem_laurentPoleLE_iff.2 fun _ hi ↦ HahnSeries.coeff_single_of_ne (by omega)

variable (p : ℕ)

/-- The polar part `polarSum p g` has poles of order at most `n` when every index in the support of
`g` is at most `n`. -/
theorem polarSum_mem_laurentPoleLE {n : ℕ} {g : PrimeToPNat p →₀ k}
    (hg : ∀ a ∈ g.support, (a : ℕ) ≤ n) : polarSum p g ∈ laurentPoleLE k n := by
  rw [polarSum_apply]
  exact sum_mem fun a ha ↦ single_mem_laurentPoleLE (by have := hg a ha; omega) _

/-- The order of a polar part `∑ a ∈ s, single (-(a : ℤ)) (c a)` is `-(b : ℤ)` when `b ∈ s` is the
largest index with `c b ≠ 0`. -/
theorem order_sum_single_neg {s : Finset (PrimeToPNat p)} {c : PrimeToPNat p → k}
    {b : PrimeToPNat p} (hb : b ∈ s) (hcb : c b ≠ 0) (hmax : ∀ a ∈ s, c a ≠ 0 → a ≤ b) :
    (∑ a ∈ s, single (-(a : ℤ)) (c a)).order = -(b : ℤ) := by
  have hcoeff : (∑ a ∈ s, single (-(a : ℤ)) (c a)).coeff (-(b : ℤ)) = c b := by
    rw [HahnSeries.coeff_sum, Finset.sum_eq_single b (fun a _ hab ↦ HahnSeries.coeff_single_of_ne
      fun h ↦ hab (PrimeToPNat.ext (by exact_mod_cast (neg_inj.1 h).symm))) fun h ↦ absurd hb h,
      HahnSeries.coeff_single_same]
  have hne : (∑ a ∈ s, single (-(a : ℤ)) (c a)).coeff (-(b : ℤ)) ≠ 0 := hcoeff ▸ hcb
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hne)
    ((HahnSeries.le_order_iff_forall (HahnSeries.ne_zero_of_coeff_ne_zero hne)).2 fun j hj ↦ ?_)
  rw [HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  rw [HahnSeries.coeff_single]
  split_ifs with hja
  · by_contra hca
    have hab : (a : ℕ) ≤ b := (PrimeToPNat.coe_le_coe a b).2 (hmax a ha hca)
    omega
  · rfl

variable [hp : Fact p.Prime] [CharP k p] [PerfectRing k p]

/-- The coordinates of index `a` with `n < a` vanish on the Laurent series with poles of order at
most `n`. -/
theorem artinSchreierCoord_eq_zero_of_mem_laurentPoleLE {n : ℕ} {a : PrimeToPNat p}
    (ha : n < (a : ℕ)) {z : k⸨X⸩} (hz : z ∈ laurentPoleLE k n) : artinSchreierCoord p a z = 0 :=
  artinSchreierCoord_eq_zero_of_forall p a fun s ↦ mem_laurentPoleLE_iff.1 hz _ (by
    have h : ((n : ℕ) : ℤ) < ((a * p ^ s : ℕ) : ℤ) := by
      exact_mod_cast ha.trans_le (Nat.le_mul_of_pos_right _ (pow_pos hp.out.pos s))
    exact neg_lt_neg h)

/-- A Laurent series is `y ^ p - y` plus a series with poles of order at most `n` if and only if its
Artin–Schreier coordinates of index `a` with `n < a` vanish
([Abrashkin 2010, §2.3][Abrashkin2010]). -/
theorem mem_sup_laurentPoleLE_iff (n : ℕ) {z : k⸨X⸩} :
    z ∈ artinSchreierRange k⸨X⸩ p ⊔ laurentPoleLE k n ↔
      ∀ a : PrimeToPNat p, n < (a : ℕ) → artinSchreierCoord p a z = 0 := by
  constructor
  · intro hz a ha
    obtain ⟨w, hw, l, hl, rfl⟩ := AddSubgroup.mem_sup.1 hz
    obtain ⟨y, rfl⟩ := mem_artinSchreierRange.1 hw
    rw [map_add, artinSchreierCoord_pow_sub_self,
      artinSchreierCoord_eq_zero_of_mem_laurentPoleLE p ha hl, add_zero]
  · intro h
    have hpol : polarSum p (coordFinsupp p z) ∈ laurentPoleLE k n :=
      polarSum_mem_laurentPoleLE p fun a ha ↦
        not_lt.1 fun hna ↦ Finsupp.mem_support_iff.1 ha (h a hna)
    rw [← sub_add_cancel z (polarSum p (coordFinsupp p z))]
    exact add_mem (sup_le_sup_left (integralPart_le_laurentPoleLE n) _
      (sub_polarSum_coordFinsupp_mem p z)) (le_sup_right (α := AddSubgroup k⸨X⸩) hpol)

/-- A Laurent series `z` that is not `y ^ p - y` plus a series with poles of order at most `n` is
congruent, modulo the image of the Artin–Schreier map, to `h + l`, where `l` has poles of order at
most `n` and `h` is nonzero of order `-(b : ℤ)` for an index `b` prime to `p` with `n < b`. -/
theorem exists_eq_add_of_notMem (n : ℕ) {z : k⸨X⸩}
    (hz : z ∉ artinSchreierRange k⸨X⸩ p ⊔ laurentPoleLE k n) :
    ∃ (h l : k⸨X⸩) (b : PrimeToPNat p), n < (b : ℕ) ∧ z - (h + l) ∈ artinSchreierRange k⸨X⸩ p ∧
      l ∈ laurentPoleLE k n ∧ h ≠ 0 ∧ h.order = -(b : ℤ) := by
  set gh := (coordFinsupp p z).filter fun a : PrimeToPNat p ↦ n < (a : ℕ) with hgh
  set gl := (coordFinsupp p z).filter fun a : PrimeToPNat p ↦ ¬n < (a : ℕ)
  obtain ⟨w, hw, i, hi, hwi⟩ := AddSubgroup.mem_sup.1 (sub_polarSum_coordFinsupp_mem p z)
  obtain ⟨a, hna, hza⟩ : ∃ a : PrimeToPNat p, n < (a : ℕ) ∧ artinSchreierCoord p a z ≠ 0 :=
    Classical.byContradiction fun hcon ↦ hz ((mem_sup_laurentPoleLE_iff p n).2 fun a ha ↦
      not_not.1 fun hza ↦ hcon ⟨a, ha, hza⟩)
  have haS : a ∈ gh.support := Finsupp.mem_support_iff.2 (by
    rw [hgh, Finsupp.filter_apply_pos (fun a : PrimeToPNat p ↦ n < (a : ℕ)) _ hna]
    exact hza)
  set b := gh.support.max' ⟨a, haS⟩
  have hbS : b ∈ gh.support := gh.support.max'_mem _
  have hnb : n < (b : ℕ) := by
    by_contra hnb
    exact Finsupp.mem_support_iff.1 hbS (Finsupp.filter_apply_neg _ _ hnb)
  refine ⟨polarSum p gh, polarSum p gl + i, b, hnb, ?_, ?_, ?_, ?_⟩
  · rw [← add_assoc, ← map_add, Finsupp.filter_add_filter_not, ← sub_sub, ← hwi,
      add_sub_cancel_right]
    exact hw
  · refine add_mem (polarSum_mem_laurentPoleLE p fun c hc ↦ not_lt.1 fun hnc ↦
      Finsupp.mem_support_iff.1 hc (Finsupp.filter_apply_neg _ _ (not_not.2 hnc)))
      (integralPart_le_laurentPoleLE n hi)
  · intro h0
    have := coordFinsupp_polarSum p gh
    rw [h0, map_zero] at this
    exact Finsupp.mem_support_iff.1 haS (by rw [← this, FunLike.coe_zero, Pi.zero_apply])
  · rw [polarSum_apply]
    exact order_sum_single_neg p hbS (Finsupp.mem_support_iff.1 hbS)
      fun c hc _ ↦ gh.support.le_max' c hc

end PoleFiltration

/-! ## Base change of the coefficients -/

section BaseChange

variable {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
  {k' : Type*} [Field k'] [CharP k' p] [PerfectRing k' p] (f : k →+* k')

/-- The coefficientwise map `HahnSeries.mapRingHom f` commutes with the Artin–Schreier
coordinates. -/
@[simp]
theorem artinSchreierCoord_map (a : PrimeToPNat p) (z : k⸨X⸩) :
    artinSchreierCoord p a (HahnSeries.mapRingHom f z) = f (artinSchreierCoord p a z) := by
  have hz := coeff_neg_mul_pow_eq_zero_of_le p a z
  rw [artinSchreierCoord_eq_sum_of_forall p a hz,
    artinSchreierCoord_eq_sum_of_forall p a (z := HahnSeries.mapRingHom f z) fun s hs ↦ by
      rw [HahnSeries.coeff_mapRingHom, hz s hs, map_zero],
    map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [HahnSeries.coeff_mapRingHom, RingHom.map_iterate_frobeniusEquiv_symm]

/-- The additive map from the quotient of `k⸨X⸩` by the sum of the image of the Artin–Schreier map
and the power series to that of `k'⸨X⸩`, induced by the coefficientwise map
`HahnSeries.mapRingHom f`. -/
def polarQuotientMap :
    ArtinSchreierPolarQuotient k⸨X⸩ p (integralPart k) →+
      ArtinSchreierPolarQuotient k'⸨X⸩ p (integralPart k') :=
  ArtinSchreierPolarQuotient.lift p
    ((ArtinSchreierPolarQuotient.mk p (integralPart k')).comp
      (HahnSeries.mapRingHom f : k⸨X⸩ →+* k'⸨X⸩).toAddMonoidHom)
    (fun y ↦ by
      rw [AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, map_sub,
        map_pow, ArtinSchreierPolarQuotient.mk_pow_sub_self])
    fun i hi ↦ by
      rw [AddMonoidHom.comp_apply, ArtinSchreierPolarQuotient.mk_eq_zero_iff]
      refine le_sup_right (α := AddSubgroup k'⸨X⸩) (mem_integralPart_iff.2 fun j hj ↦ ?_)
      rw [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, HahnSeries.coeff_mapRingHom,
        mem_integralPart_iff.1 hi j hj, map_zero]

omit [PerfectRing k p] [PerfectRing k' p] in
/-- The map induced by `f` sends the class of `z` to the class of `HahnSeries.mapRingHom f z`. -/
@[simp]
theorem polarQuotientMap_mk (z : k⸨X⸩) :
    polarQuotientMap p f (ArtinSchreierPolarQuotient.mk p (integralPart k) z) =
      ArtinSchreierPolarQuotient.mk p (integralPart k') (HahnSeries.mapRingHom f z) :=
  rfl

/-- In the coordinates of the normal form, the map induced by `f` is `Finsupp.mapRange f`: the
coordinates of the image of `q` are the images under `f` of those of `q`. -/
@[simp]
theorem polarQuotientEquiv_symm_polarQuotientMap
    (q : ArtinSchreierPolarQuotient k⸨X⸩ p (integralPart k)) :
    (polarQuotientEquiv p).symm (polarQuotientMap p f q) =
      Finsupp.mapRange f (map_zero f) ((polarQuotientEquiv p).symm q) := by
  refine ArtinSchreierPolarQuotient.induction_on p q fun z ↦ ?_
  ext a
  rw [polarQuotientMap_mk, polarQuotientEquiv_symm_mk_apply, Finsupp.mapRange_apply,
    polarQuotientEquiv_symm_mk_apply, artinSchreierCoord_map]

/-- The map induced by `f` sends the class with coordinates `g` to the class with coordinates
`Finsupp.mapRange f (map_zero f) g`. -/
@[simp]
theorem polarQuotientMap_polarQuotientEquiv (g : PrimeToPNat p →₀ k) :
    polarQuotientMap p f (polarQuotientEquiv p g) =
      polarQuotientEquiv p (Finsupp.mapRange f (map_zero f) g) :=
  (polarQuotientEquiv p).symm_apply_eq.1 <| by
    rw [polarQuotientEquiv_symm_polarQuotientMap, AddEquiv.symm_apply_apply]

/-- The map induced by `f` is injective: a Laurent series over `k` that becomes `y ^ p - y` plus a
power series over `k'` is already so over `k`. -/
theorem polarQuotientMap_injective : Function.Injective (polarQuotientMap p f) := fun q q' h ↦
  (polarQuotientEquiv p).symm.injective <| Finsupp.ext fun a ↦ f.injective <| by
    simpa only [polarQuotientEquiv_symm_polarQuotientMap, Finsupp.mapRange_apply] using
      DFunLike.congr_fun (congrArg (polarQuotientEquiv p).symm h) a

end BaseChange

end LocalFieldReconstruction
