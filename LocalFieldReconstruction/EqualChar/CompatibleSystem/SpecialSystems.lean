module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.CompatibleSystem.Basic
public import LocalFieldReconstruction.EqualChar.CompatibleSystem.ResidueMap

/-!
# The limit map of a special compatible system

Let `Ω` be an algebraically closed field of characteristic `p`, let `N0` be a positive integer, and
let `kp` be a perfect subfield of `Ω` that contains every level field
`powFixedSubfield Ω p (N0 * p ^ s)`. The limit coefficients of a compatible system `φ` of
endomorphisms of the quotients `levelSpace Ω p N0 s` form the column array `φ.infArray kp hkp`, and
this file studies the linear endomorphism `φ.specialMap kp hkp` of `SpecialCoeff p kp` that this
array defines. When `φ` is the system of the transposes of a special admissible system f of the
paper, it is the restriction to the module $M_{K \infty}$ of the limit $f_{ur}$ of the morphisms of
f ([Abrashkin 2010, §3.3][Abrashkin2010]).

For an eventually admissible system `φ`, the action of `φ.specialMap kp hkp D` on the classes that
come from the level `s` is the action of `D` composed with the endomorphism of level `s` of `φ`. A
family of special coefficients is determined by its action on the classes that come from the levels,
because finitely many powers of the Frobenius are linearly independent on the level field of every
large level, so this property characterizes the map. For a special system the map is special
admissible, hence bijective and compatible with the residue map `piInf p`: this is the
characterization of the special admissible systems by the coefficients of their levels, in the
direction that constructs the limit ([Abrashkin 2010, Prop. 3.3][Abrashkin2010]). The map of a
composite is the composite of the maps in the reverse order, the map of the identity system is the
identity, and a special system has an inverse system, which is special and whose map is the inverse
map.

## Main definitions

* `LocalFieldReconstruction.CompatibleSystem.symm`: the system of the inverses of the maps of a
  filtered system.
* `LocalFieldReconstruction.CompatibleSystem.specialMap`: the endomorphism of the module of special
  coefficients that the limit coefficients of a compatible system define.

## Main statements

* `LocalFieldReconstruction.eq_zero_of_forall_sigmaPoly_inclusion`: a combination of powers of the
  Frobenius whose exponents are pairwise incongruent modulo `N0 * p ^ s` vanishes on the level field
  of level `s` only if its coefficients vanish.
* `LocalFieldReconstruction.CompatibleSystem.infCoeff_comp_zero`: the limit coefficients of index
  `0` of a composite of eventually admissible systems are the products of those of the factors.
* `LocalFieldReconstruction.CompatibleSystem.evalPolar_specialMap`: the action of
  `φ.specialMap kp hkp D` on the classes that come from a level.
* `LocalFieldReconstruction.CompatibleSystem.eq_of_forall_evalPolar_levelToInf`,
  `LocalFieldReconstruction.CompatibleSystem.specialMap_eq_of_forall`: a family is determined by its
  action on the classes that come from the levels, and `φ.specialMap kp hkp` by the previous
  property.
* `LocalFieldReconstruction.CompatibleSystem.IsSpecial.isSpecialAdmissible_specialMap`,
  `LocalFieldReconstruction.CompatibleSystem.IsSpecial.piInf_specialMap`,
  `LocalFieldReconstruction.CompatibleSystem.IsSpecial.specialMap_bijective`: the map of a special
  system is special admissible, compatible with the residue map, and bijective.
* `LocalFieldReconstruction.CompatibleSystem.specialMap_comp`,
  `LocalFieldReconstruction.CompatibleSystem.specialMap_id`: the maps of a composite and of the
  identity system.
* `LocalFieldReconstruction.CompatibleSystem.IsSpecial.specialMap_symm`,
  `LocalFieldReconstruction.CompatibleSystem.IsSpecial.isSpecialAdmissible_symm`: the map of the
  inverse of a special system is the inverse map, which is special admissible.

## Implementation notes

* The paper defines $f_{ur}$ as a limit of maps between inverse limits, and proves that it maps
  $M_{K \infty}$ into the corresponding module of the second field by checking that the projections
  to every level of a difference vanish ([Abrashkin 2010, Prop. 3.3][Abrashkin2010]). No inverse
  limit is built here. The map `φ.specialMap kp hkp` is defined by the array of the limit
  coefficients, and the projection to the level `s` of a family `D` is the additive map
  `(evalPolar p D).comp (levelToInf p N0 kp hkp s)`. That the projections determine `D` is not a
  property of an inverse limit here: it is Dedekind's lemma for the level field of a level so large
  that the exponents of the Frobenius that occur in a component of `D` are pairwise incongruent
  modulo `N0 * p ^ s`. The subfield `kp` need not be infinite.
* The paper asserts that every compatible system whose coefficients satisfy its condition is special
  admissible. This fails for the system of the zero maps. The statements of this file that need the
  limit map to be an isomorphism assume `φ.IsSpecial`, which adds the hypothesis `φ.IsFiltered`; the
  others assume only `φ.EventuallyAdmissible`. The converse assertion of the paper is not
  formalized.
* A system is a family of transposes, and transposition reverses composites: for the systems `φ` and
  `ψ` of the transposes of two systems f and g of the paper, `φ.comp ψ` is the system of the
  transposes of the composite that applies f first, and `(φ.comp ψ).specialMap kp hkp` is
  `ψ.specialMap kp hkp ∘ₗ φ.specialMap kp hkp`.
* The subfield `kp` and the hypothesis `hkp` are explicit, as in
  `LocalFieldReconstruction.CompatibleSystem`; in the lemmas on the level fields that precede the
  namespace `LocalFieldReconstruction.CompatibleSystem`, `p` and `N0` are explicit and come first,
  as in `LocalFieldReconstruction.EqualChar.CompatibleSystem.UnramifiedTowerDual`.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

open Filter

namespace LocalFieldReconstruction

/-! ## The powers of the Frobenius on the level fields -/

/-- For `p` prime and `N0 ≠ 0`, every natural number `s` is less than `N0 * p ^ s`. -/
private theorem self_lt_mul_pow (p N0 : ℕ) [hp : Fact p.Prime] [NeZero N0] (s : ℕ) :
    s < N0 * p ^ s :=
  (Nat.lt_pow_self hp.out.one_lt).trans_le (Nat.le_mul_of_pos_left _ (NeZero.pos N0))

/-- For `p` prime, `N0 ≠ 0` and a finitely supported function `c` on `ℤ`, the integers `n` with
`c n ≠ 0` are pairwise incongruent modulo `N0 * p ^ s` at all large levels `s`. -/
theorem exists_level_injOn (p N0 : ℕ) [hp : Fact p.Prime] [NeZero N0] {M : Type*} [Zero M]
    (c : ℤ →₀ M) :
    ∀ᶠ s in atTop, Set.InjOn (fun n : ℤ ↦ (n : ZMod (N0 * p ^ s))) c.support := by
  refine eventually_atTop.2 ⟨2 * c.support.sup Int.natAbs, fun s hs n hn n' hn' h ↦ ?_⟩
  have h1 : n.natAbs ≤ c.support.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hn
  have h2 : n'.natAbs ≤ c.support.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hn'
  have h3 := self_lt_mul_pow p N0 s
  have h4 := Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_eq_intCast_iff_dvd_sub n n' _).1 h)
    (abs_lt.2 ⟨by omega, by omega⟩)
  omega

section Level

variable {Ω : Type*} [Field Ω] (p : ℕ) [hp : Fact p.Prime] [CharP Ω p] (N0 : ℕ)
  (kp : Subfield Ω) [PerfectRing kp p] (hkp : ∀ s, powFixedSubfield Ω p (N0 * p ^ s) ≤ kp)

/-- For a perfect subfield `kp` of `Ω` that contains every level field and `x` in the level field of
level `s`, the powers of the Frobenius of `kp` whose exponents `m` and `n` are congruent modulo
`N0 * p ^ s` agree at `x`, read in `kp`. -/
theorem frobeniusZPow_inclusion_eq (s : ℕ) (x : powFixedSubfield Ω p (N0 * p ^ s)) {m n : ℤ}
    (h : (m : ZMod (N0 * p ^ s)) = n) :
    frobeniusZPow kp p m (Subfield.inclusion (hkp s) x) =
      frobeniusZPow kp p n (Subfield.inclusion (hkp s) x) :=
  frobeniusZPow_eq_of_pow_eq p (N := N0 * p ^ s)
    (Subtype.ext (mem_powFixedSubfield_iff.1 x.property)) h

variable [NeZero N0]

/-- For `N0 ≠ 0`, a perfect subfield `kp` of `Ω` that contains every level field and `x` in the
level field of level `s`, the power of exponent `n : ℤ` of the Frobenius of `kp` sends `x`, read in
`kp`, to its power of exponent `p ^ (n : ZMod (N0 * p ^ s)).val`. -/
theorem frobeniusZPow_inclusion (s : ℕ) (x : powFixedSubfield Ω p (N0 * p ^ s)) (n : ℤ) :
    frobeniusZPow kp p n (Subfield.inclusion (hkp s) x) =
      Subfield.inclusion (hkp s) x ^ p ^ (n : ZMod (N0 * p ^ s)).val := by
  rw [← frobeniusZPow_natCast]
  exact frobeniusZPow_inclusion_eq p N0 kp hkp s x
    (by rw [Int.cast_natCast, ZMod.natCast_zmod_val])

/-- **Dedekind's lemma** at a level, for the powers of the Frobenius of exponent in `ℤ`. Let `Ω` be
algebraically closed, `N0 ≠ 0`, and let `kp` be a perfect subfield of `Ω` that contains every level
field. If the integers `n` with `c n ≠ 0` are pairwise incongruent modulo `N0 * p ^ s`, and the
combination `sigmaPoly p c` of the powers of the Frobenius of `kp` vanishes at every element of the
level field of level `s`, then `c = 0`. -/
theorem eq_zero_of_forall_sigmaPoly_inclusion [IsAlgClosed Ω] (s : ℕ) (c : ℤ →₀ kp)
    (hc : Set.InjOn (fun n : ℤ ↦ (n : ZMod (N0 * p ^ s))) c.support)
    (h : ∀ x : powFixedSubfield Ω p (N0 * p ^ s),
      sigmaPoly p c (Subfield.inclusion (hkp s) x) = 0) : c = 0 := by
  -- the sum of the coefficients over each class modulo `N0 * p ^ s` vanishes
  have key : (fun r : ZMod (N0 * p ^ s) ↦
      ∑ n ∈ c.support.filter (fun n : ℤ ↦ (n : ZMod (N0 * p ^ s)) = r), c n) = 0 := by
    refine eq_zero_of_forall_sum_pow_pow p N0 (Subfield.inclusion (hkp s)) _ fun x ↦ ?_
    refine Eq.trans ?_ (h x)
    rw [sigmaPoly_apply, Finsupp.sum,
      ← Finset.sum_fiberwise c.support fun n : ℤ ↦ (n : ZMod (N0 * p ^ s))]
    refine Finset.sum_congr rfl fun r _ ↦
      (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun n hn ↦ ?_)
    rw [frobeniusZPow_inclusion p N0 kp hkp s x n, (Finset.mem_filter.1 hn).2]
  refine Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun n hn ↦ ?_)
  have h0 : ∑ n' ∈ c.support.filter (fun n' : ℤ ↦ (n' : ZMod (N0 * p ^ s)) = n), c n' = 0 :=
    congrFun key n
  rw [Finset.sum_eq_single n (fun n' hn' hne ↦ absurd
    (hc (Finset.mem_filter.1 hn').1 hn (Finset.mem_filter.1 hn').2) hne)
    fun hnot ↦ (hnot (Finset.mem_filter.2 ⟨hn, rfl⟩)).elim] at h0
  exact Finsupp.mem_support_iff.1 hn h0

end Level

namespace CompatibleSystem

variable {Ω : Type*} [Field Ω] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p] {N0 : ℕ} [NeZero N0]

/-! ## The inverse of a filtered system -/

/-- For `N0 ≠ 0`, every endomorphism of a filtered compatible system `φ` is bijective: a class has
poles of bounded order, and an injective endomorphism that preserves the pole filtration maps the
finite set of the classes with poles of order below a given bound onto itself. -/
theorem IsFiltered.bijective {φ : CompatibleSystem Ω p N0} (h : φ.IsFiltered) (s : ℕ) :
    Function.Bijective (φ.toLinearMap s) := by
  refine ⟨(h s).1, fun v ↦ ?_⟩
  have hv : v ∈ polarPoleSubmodule p
      (((polarQuotientEquiv p).symm v).support.sup fun a ↦ (a : ℕ)) := fun a ha ↦ by
    by_contra h0
    have ha' : a ∈ ((polarQuotientEquiv p).symm v).support := Finsupp.mem_support_iff.2 h0
    exact (Finset.le_sup (f := fun a : PrimeToPNat p ↦ (a : ℕ)) ha').not_gt ha
  obtain ⟨w, -, hw⟩ := (h s).2.surjOn (h s).1 _ hv
  exact ⟨w, hw⟩

/-- The inverse of a filtered compatible system `φ`, for `N0 ≠ 0`: the system of the inverses of the
endomorphisms of `φ`, which are bijective. -/
protected def symm (φ : CompatibleSystem Ω p N0) (h : φ.IsFiltered) : CompatibleSystem Ω p N0 where
  toLinearMap s := (LinearEquiv.ofBijective (φ.toLinearMap s) (h.bijective s)).symm
  map_levelIncl s v := (h (s + 1)).1 <| by
    rw [φ.map_levelIncl, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_ofBijective_symm_apply, LinearEquiv.apply_ofBijective_symm_apply]

/-- For `N0 ≠ 0`, the endomorphism of level `s` of the inverse `φ.symm h` of a filtered compatible
system `φ` is the inverse of that of `φ`. -/
@[simp]
theorem symm_toLinearMap (φ : CompatibleSystem Ω p N0) (h : φ.IsFiltered) (s : ℕ) :
    (φ.symm h).toLinearMap s = (LinearEquiv.ofBijective (φ.toLinearMap s) (h.bijective s)).symm :=
  rfl

/-- For `N0 ≠ 0`, the composite of a filtered compatible system `φ` with its inverse `φ.symm h` is
the identity system. -/
theorem comp_symm (φ : CompatibleSystem Ω p N0) (h : φ.IsFiltered) :
    φ.comp (φ.symm h) = CompatibleSystem.id :=
  CompatibleSystem.ext fun _ ↦ LinearMap.ext fun _ ↦
    LinearEquiv.apply_ofBijective_symm_apply _ _

/-- For `N0 ≠ 0`, the composite of the inverse `φ.symm h` of a filtered compatible system `φ` with
`φ` is the identity system. -/
theorem symm_comp (φ : CompatibleSystem Ω p N0) (h : φ.IsFiltered) :
    (φ.symm h).comp φ = CompatibleSystem.id :=
  CompatibleSystem.ext fun _ ↦ LinearMap.ext fun _ ↦
    LinearEquiv.ofBijective_symm_apply_apply (h := h.bijective _) _ _

variable [IsAlgClosed Ω]

/-- For an algebraically closed field `Ω` and `N0 ≠ 0`, the inverse of a special compatible system
is special: the inverse of a linear automorphism that is admissible below a bound and preserves the
pole filtration has both properties. -/
theorem IsSpecial.symm {φ : CompatibleSystem Ω p N0} (h : φ.IsSpecial) :
    (φ.symm h.2).IsSpecial := by
  refine ⟨fun B ↦ (h.1 B).mono fun s hs ↦ ?_, fun s ↦ ⟨LinearEquiv.injective _,
    MapsPoleFiltration.symm (LinearEquiv.ofBijective _ (h.2.bijective s)) (h.2 s).2⟩⟩
  let := ZMod.algebra (powFixedSubfield Ω p (N0 * p ^ s)) p
  exact IsAdmissibleBelow.symm (LinearEquiv.ofBijective _ (h.2.bijective s)) hs (h.2 s).2

/-! ## The limit coefficients of index `0` of a composite -/

/-- Let `Ω` be algebraically closed, `N0 ≠ 0`, and let `φ` and `ψ` be eventually admissible
compatible systems such that every endomorphism of `ψ` preserves the pole filtration. The limit
coefficient of indices `a`, `b` and `0` of `φ.comp ψ` is the sum, over the indices `c` with `a ≤ c`
and `(c : ℕ) ≤ b`, of the `φ.infCoeff a c 0 * ψ.infCoeff c b 0`. The limit coefficients of index `0`
are the coefficients of the analytic part of an admissible system of the paper, which is the
restriction of its limit to the exact differentials. The formula says that the analytic part of a
composite is the composite of the analytic parts, as the compatibility of the limit with composition
implies ([Abrashkin 2010, §§3.3, 3.6][Abrashkin2010]). -/
theorem infCoeff_comp_zero {φ ψ : CompatibleSystem Ω p N0} (hφ : φ.EventuallyAdmissible)
    (hψ : ψ.EventuallyAdmissible) (hψ' : ∀ s, MapsPoleFiltration p (ψ.toLinearMap s))
    (a b : PrimeToPNat p) :
    (φ.comp ψ).infCoeff a b 0 = ∑ c ∈ (PrimeToPNat.finsetLE p b).filter (a ≤ ·),
      φ.infCoeff a c 0 * ψ.infCoeff c b 0 := by
  -- a level `s` with `(b : ℕ) < p ^ (N0 * p ^ s)` where `φ` and `ψ` are admissible below
  -- `(a : ℕ) + b + 1`: there, the coefficients of index `0` are the limit coefficients
  obtain ⟨s, h₁, h₂, hbs⟩ := ((hφ (a + b + 1)).and
    ((hψ (a + b + 1)).and (eventually_ge_atTop (b : ℕ)))).exists
  have hlt : (b : ℕ) < p ^ (N0 * p ^ s) :=
    hbs.trans_lt ((self_lt_mul_pow p N0 s).trans (Nat.lt_pow_self hp.out.one_lt))
  have key (χ : CompatibleSystem Ω p N0) (hχ : χ.EventuallyAdmissible) (c d : PrimeToPNat p)
      (hd : (d : ℕ) ≤ b) : χ.coeff s c d 0 = χ.infCoeff c d 0 := by
    have h0 := hχ.coeff_neg_eq_infCoeff c d (NeZero.pos (N0 * p ^ s))
      (hd.trans_lt (hlt.trans_le (Nat.le_mul_of_pos_left _ c.coe_pos)))
    rwa [Nat.cast_zero, neg_zero] at h0
  let := ZMod.algebra (powFixedSubfield Ω p (N0 * p ^ s)) p
  have hN := natCard_powFixedSubfield (F := Ω) p (N0 * p ^ s)
  have hcomp := _root_.LocalFieldReconstruction.analyticArray_comp h₁ h₂ (hψ' s)
    (a := a) (b := b) (by omega) (by omega)
    (hlt.trans_le (Nat.le_mul_of_pos_left _ a.coe_pos))
  -- the sum over the integers from `a` to `b` is a sum over the indices prime to `p`
  have hsum : ∑ c ∈ Finset.Icc (a : ℕ) b, analyticArray p hN (φ.toLinearMap s) a c *
      analyticArray p hN (ψ.toLinearMap s) c b =
      ∑ c ∈ (PrimeToPNat.finsetLE p b).filter (a ≤ ·),
        levelCoeff p N0 (φ.toLinearMap s) a c 0 * levelCoeff p N0 (ψ.toLinearMap s) c b 0 := by
    refine Eq.trans (Finset.sum_subset (fun c hc ↦ ?_) fun c hc hc' ↦ ?_).symm
      ((Finset.sum_map _ (⟨fun c ↦ (c : ℕ), PrimeToPNat.coe_injective⟩ : PrimeToPNat p ↪ ℕ) _).trans
        (Finset.sum_congr rfl fun c _ ↦ congrArg₂ (· * ·) (analyticArray_coe p hN _ a c)
          (analyticArray_coe p hN _ c b)))
    · obtain ⟨c', hc', rfl⟩ := Finset.mem_map.1 hc
      rw [Finset.mem_filter, PrimeToPNat.mem_finsetLE] at hc'
      exact Finset.mem_Icc.2 ⟨hc'.2, hc'.1⟩
    · have hc0 : c = 0 ∨ p ∣ c := by
        by_contra h
        rw [not_or] at h
        exact hc' (Finset.mem_map.2 ⟨⟨c, Nat.pos_of_ne_zero h.1, h.2⟩, Finset.mem_filter.2
          ⟨PrimeToPNat.mem_finsetLE.2 (Finset.mem_Icc.1 hc).2, (Finset.mem_Icc.1 hc).1⟩, rfl⟩)
      rw [analyticArray_eq_zero_of_left p hN _ hc0, mul_zero]
  rw [← key _ (hφ.comp hψ hψ') a b le_rfl]
  refine (congrArg Subtype.val ((analyticArray_coe p hN _ a b).symm.trans
    (hcomp.trans hsum))).trans ?_
  rw [AddSubmonoidClass.coe_finsetSum]
  exact Finset.sum_congr rfl fun c hc ↦ congrArg₂ (· * ·)
    (key φ hφ a c (PrimeToPNat.mem_finsetLE.1 (Finset.mem_filter.1 hc).1)) (key ψ hψ c b le_rfl)

/-! ## The limit map -/

section Infinity

variable (kp : Subfield Ω) [PerfectRing kp p]
  (hkp : ∀ s, powFixedSubfield Ω p (N0 * p ^ s) ≤ kp)

/-- The limit map of a compatible system `φ`, for an algebraically closed field `Ω`, `N0 ≠ 0` and a
perfect subfield `kp` of `Ω` that contains every level field: the linear endomorphism of the module
of special coefficients over `kp` that the array `φ.infArray kp hkp` of the limit coefficients
defines. For the system `φ` of the transposes of a special admissible system f of the paper, it is
the restriction to the module $M_{K \infty}$ of the limit $f_{ur}$ of the morphisms of f, in the
form in which the paper describes it: it commutes with the Frobenius, and it sends the generator
`specialGen p a 0` to the sum of the `φ.infArray kp hkp b (a, m)` times `specialGen p b (-(m : ℤ))`
([Abrashkin 2010, §3.4][Abrashkin2010]). -/
def specialMap (φ : CompatibleSystem Ω p N0) : SpecialCoeff p kp →ₗ[kp] SpecialCoeff p kp :=
  arrayMap p (φ.infArray kp hkp)

/-- Let `Ω` be algebraically closed, `N0 ≠ 0`, let `kp` be a perfect subfield of `Ω` that contains
every level field, and let `φ` be an eventually admissible compatible system. The action of
`φ.specialMap kp hkp D` on a class that comes from the level `s` is the action of `D` on the image
of that class under the endomorphism of level `s` of `φ`. In the paper, this is the statement that
the projection to every level of the difference between the image of a generator under $f_{ur}$ and
its expected expansion vanishes ([Abrashkin 2010, Prop. 3.3][Abrashkin2010]). -/
theorem evalPolar_specialMap {φ : CompatibleSystem Ω p N0} (h : φ.EventuallyAdmissible)
    (D : SpecialCoeff p kp) (s : ℕ) (v : levelSpace Ω p N0 s) :
    evalPolar p (φ.specialMap kp hkp D) (levelToInf p N0 kp hkp s v) =
      evalPolar p D (levelToInf p N0 kp hkp s (φ.toLinearMap s v)) := by
  -- it suffices to expand the image of the class of a monomial
  suffices hmono : ∀ (b : PrimeToPNat p) (x : powFixedSubfield Ω p (N0 * p ^ s)),
      levelToInf p N0 kp hkp s (φ.toLinearMap s (polarQuotientMonomial p b x)) =
        (φ.infArray kp hkp b).sum fun am c ↦ polarQuotientMonomial p am.1
          (c * frobeniusZPow kp p (-(am.2 : ℤ)) (Subfield.inclusion (hkp s) x)) by
    rw [eq_sum_polarQuotientMonomial p v ((polarQuotientEquiv p).symm v).support fun b hb ↦
      (polarQuotientCoord_apply p b v).trans (Finsupp.notMem_support_iff.1 hb)]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [levelToInf_monomial, evalPolar_monomial, specialMap, arrayMap_apply, sigmaPoly_colMap,
      hmono, map_finsuppSum]
    simp only [evalPolar_monomial]
  intro b x
  refine polarQuotientCoord_injective p fun a ↦ ?_
  have hsupp : (φ.infArray kp hkp b).support ⊆
      insert a (PrimeToPNat.finsetLE p b) ×ˢ Finset.range (b + 1) :=
    Finsupp.support_onFinset_subset.trans
      (Finset.product_subset_product_left (Finset.subset_insert a _))
  -- the coordinate of index `a` of the right side
  have hR : ((φ.infArray kp hkp b).sum fun am c ↦ polarQuotientCoord p a
      (polarQuotientMonomial p am.1
        (c * frobeniusZPow kp p (-(am.2 : ℤ)) (Subfield.inclusion (hkp s) x)))) =
      ∑ m ∈ Finset.range (b + 1), φ.infArray kp hkp b (a, m) *
        frobeniusZPow kp p (-(m : ℤ)) (Subfield.inclusion (hkp s) x) := by
    refine (Finsupp.sum_of_support_subset _ hsupp _ fun am _ ↦ ?_).trans ?_
    · rw [zero_mul, map_zero, map_zero]
    rw [Finset.sum_product, Finset.sum_eq_single a]
    · exact Finset.sum_congr rfl fun m _ ↦ by rw [polarQuotientCoord_monomial, ite_eq_left rfl]
    · exact fun a' _ ha' ↦ Finset.sum_eq_zero fun m _ ↦ by
        rw [polarQuotientCoord_monomial, ite_eq_right ha'.symm]
    · exact fun ha ↦ absurd (Finset.mem_insert_self _ _) ha
  rw [polarQuotientCoord_levelToInf, levelCoeff_spec, map_finsuppSum, hR, map_sum]
  refine Subtype.ext ?_
  rw [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum,
    ← Finset.sum_fiberwise (Finset.range (b + 1)) fun m : ℕ ↦ -(m : ZMod (N0 * p ^ s))]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  -- the projection formula writes the coefficients of level `s` in the limit coefficients
  change φ.coeff s a b n * (x : Ω) ^ p ^ n.val = _
  rw [h.coeff_eq_sum_infCoeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [MulMemClass.coe_mul, coe_infArray_apply kp hkp h, frobeniusZPow_inclusion p N0 kp hkp s x,
    Int.cast_neg, Int.cast_natCast, (Finset.mem_filter.1 hm).2]
  rfl

/-- Let `Ω` be algebraically closed, `N0 ≠ 0`, and let `kp` be a perfect subfield of `Ω` that
contains every level field. Two families of special coefficients over `kp` with the same action on
the classes that come from every level are equal. The paper uses this as the step from the vanishing
of all the projections of an element to the vanishing of the element, which holds by definition in
an inverse limit; for the module of special coefficients it follows from Dedekind's lemma at a
level, and `kp` need not be infinite ([Abrashkin 2010, Prop. 3.3][Abrashkin2010]). -/
theorem eq_of_forall_evalPolar_levelToInf {D D' : SpecialCoeff p kp}
    (h : ∀ s (v : levelSpace Ω p N0 s), evalPolar p D (levelToInf p N0 kp hkp s v) =
      evalPolar p D' (levelToInf p N0 kp hkp s v)) : D = D' := by
  refine funext fun b ↦ sub_eq_zero.1 ?_
  obtain ⟨s, hs⟩ := (exists_level_injOn p N0 (D b - D' b)).exists
  refine eq_zero_of_forall_sigmaPoly_inclusion p N0 kp hkp s _ hs fun x ↦ ?_
  rw [sigmaPoly_sub, AddMonoidHom.sub_apply, ← evalPolar_monomial, ← evalPolar_monomial,
    ← levelToInf_monomial p N0 kp hkp s, h, sub_self]

/-- Let `Ω` be algebraically closed, `N0 ≠ 0`, let `kp` be a perfect subfield of `Ω` that contains
every level field, and let `φ` be an eventually admissible compatible system. A linear endomorphism
`F` of the module of special coefficients over `kp` such that, for every family `D` and every level
`s`, the action of `F D` on a class that comes from the level `s` is the action of `D` on the image
of that class under the endomorphism of level `s` of `φ`, is `φ.specialMap kp hkp`. -/
theorem specialMap_eq_of_forall {φ : CompatibleSystem Ω p N0}
    (F : SpecialCoeff p kp →ₗ[kp] SpecialCoeff p kp) (h : φ.EventuallyAdmissible)
    (hF : ∀ D s (v : levelSpace Ω p N0 s), evalPolar p (F D) (levelToInf p N0 kp hkp s v) =
      evalPolar p D (levelToInf p N0 kp hkp s (φ.toLinearMap s v))) :
    F = φ.specialMap kp hkp :=
  LinearMap.ext fun D ↦ eq_of_forall_evalPolar_levelToInf kp hkp fun s v ↦
    (hF D s v).trans (evalPolar_specialMap kp hkp h D s v).symm

/-- For an algebraically closed field `Ω`, `N0 ≠ 0`, a perfect subfield `kp` of `Ω` that contains
every level field and an eventually admissible compatible system `φ`, the entries of the column
array of `φ.specialMap kp hkp` are the limit coefficients of `φ`: the entry at `b` and `(a, m)` is
`φ.infCoeff a b m`, in `Ω` ([Abrashkin 2010, §3.4][Abrashkin2010]). -/
theorem arrayOf_specialMap {φ : CompatibleSystem Ω p N0} (h : φ.EventuallyAdmissible)
    (a b : PrimeToPNat p) (m : ℕ) :
    (arrayOf p (φ.specialMap kp hkp) b (a, m) : Ω) = φ.infCoeff a b m := by
  rw [specialMap, arrayOf_arrayMap p (φ.mul_pow_le_of_infArray_ne_zero kp hkp),
    coe_infArray_apply kp hkp h]

/-! ## The limit map of a special system -/

/-- For an algebraically closed field `Ω`, `N0 ≠ 0`, a perfect subfield `kp` of `Ω` that contains
every level field and a special compatible system `φ`, the limit map `φ.specialMap kp hkp` is
special admissible. The paper asserts this for every compatible system whose coefficients satisfy
its condition, which is the hypothesis `φ.EventuallyAdmissible` once the range of the last index of
the coefficients is corrected; the assertion fails for the system of the zero maps, and holds under
the further hypothesis `φ.IsFiltered`. The converse assertion of the paper is not formalized
([Abrashkin 2010, Prop. 3.3][Abrashkin2010]). -/
theorem IsSpecial.isSpecialAdmissible_specialMap {φ : CompatibleSystem Ω p N0} (h : φ.IsSpecial) :
    IsSpecialAdmissible p (φ.specialMap kp hkp) :=
  isSpecialAdmissible_arrayMap p (h.isSpecialArray_infArray kp hkp)

/-- For an algebraically closed field `Ω`, `N0 ≠ 0`, a perfect subfield `kp` of `Ω` that contains
every level field and a special compatible system `φ`, the residue map `piInf p` intertwines
`φ.specialMap kp hkp` and the endomorphism `infMap p (φ.specialMap kp hkp)` of the power series.
This endomorphism is bijective, by `LocalFieldReconstruction.IsSpecialAdmissible.infMap_bijective`,
which gives the first of the three conditions that define the admissible systems in the paper. The
other two are `LocalFieldReconstruction.cartier_arrayInf` and
`LocalFieldReconstruction.X_pow_dvd_arrayInf` for the column array of the limit map
([Abrashkin 2010, §3.3][Abrashkin2010]). -/
theorem IsSpecial.piInf_specialMap {φ : CompatibleSystem Ω p N0} (h : φ.IsSpecial)
    (D : SpecialCoeff p kp) :
    piInf p (φ.specialMap kp hkp D) = infMap p (φ.specialMap kp hkp) (piInf p D) :=
  (h.isSpecialAdmissible_specialMap kp hkp).piInf_apply D

/-- For an algebraically closed field `Ω`, `N0 ≠ 0`, a perfect subfield `kp` of `Ω` that contains
every level field and a special compatible system `φ`, the limit map `φ.specialMap kp hkp` is
bijective ([Abrashkin 2010, Prop. 3.3][Abrashkin2010]). -/
theorem IsSpecial.specialMap_bijective {φ : CompatibleSystem Ω p N0} (h : φ.IsSpecial) :
    Function.Bijective (φ.specialMap kp hkp) :=
  (h.isSpecialAdmissible_specialMap kp hkp).bijective

/-! ## Composites, the identity and inverses -/

/-- Let `Ω` be algebraically closed, `N0 ≠ 0`, let `kp` be a perfect subfield of `Ω` that contains
every level field, and let `φ` and `ψ` be eventually admissible compatible systems such that every
endomorphism of `ψ` preserves the pole filtration. The limit map of `φ.comp ψ` is the composite of
the limit maps, that of `φ` first. For the systems of the transposes of two systems f and g of the
paper, `φ.comp ψ` is the system of the transposes of the composite that applies f first, and this is
the compatibility of the limit with composition ([Abrashkin 2010, §3.3][Abrashkin2010]). -/
theorem specialMap_comp {φ ψ : CompatibleSystem Ω p N0} (hφ : φ.EventuallyAdmissible)
    (hψ : ψ.EventuallyAdmissible) (hψ' : ∀ s, MapsPoleFiltration p (ψ.toLinearMap s)) :
    (φ.comp ψ).specialMap kp hkp = ψ.specialMap kp hkp ∘ₗ φ.specialMap kp hkp :=
  (specialMap_eq_of_forall kp hkp _ (hφ.comp hψ hψ') fun D s v ↦ by
    rw [LinearMap.comp_apply, evalPolar_specialMap kp hkp hψ, evalPolar_specialMap kp hkp hφ,
      comp_toLinearMap, LinearMap.comp_apply]).symm

/-- For an algebraically closed field `Ω`, `N0 ≠ 0` and a perfect subfield `kp` of `Ω` that contains
every level field, the limit map of the identity system is the identity. -/
theorem specialMap_id :
    (CompatibleSystem.id : CompatibleSystem Ω p N0).specialMap kp hkp = LinearMap.id :=
  (specialMap_eq_of_forall kp hkp _ isSpecial_id.1 fun D s v ↦ by
    rw [LinearMap.id_apply, id_toLinearMap, LinearMap.id_apply]).symm

/-- For an algebraically closed field `Ω`, `N0 ≠ 0`, a perfect subfield `kp` of `Ω` that contains
every level field and a special compatible system `φ`, the limit map of the inverse system
`φ.symm h.2` is a left inverse of the limit map of `φ`. -/
theorem IsSpecial.specialMap_symm {φ : CompatibleSystem Ω p N0} (h : φ.IsSpecial) :
    (φ.symm h.2).specialMap kp hkp ∘ₗ φ.specialMap kp hkp = LinearMap.id := by
  rw [← specialMap_comp kp hkp h.1 h.symm.1 fun s ↦ (h.symm.2 s).2, comp_symm, specialMap_id]

/-- For an algebraically closed field `Ω`, `N0 ≠ 0`, a perfect subfield `kp` of `Ω` that contains
every level field and a special compatible system `φ`, the limit map of the inverse system
`φ.symm h.2` is a right inverse of the limit map of `φ`. -/
theorem IsSpecial.specialMap_comp_specialMap_symm {φ : CompatibleSystem Ω p N0}
    (h : φ.IsSpecial) :
    φ.specialMap kp hkp ∘ₗ (φ.symm h.2).specialMap kp hkp = LinearMap.id := by
  rw [← specialMap_comp kp hkp h.symm.1 h.1 fun s ↦ (h.2 s).2, symm_comp, specialMap_id]

/-- For an algebraically closed field `Ω`, `N0 ≠ 0`, a perfect subfield `kp` of `Ω` that contains
every level field and a special compatible system `φ`, the inverse of the limit map of `φ` is
special admissible: it is the limit map of the inverse system `φ.symm h.2`, which is special. -/
theorem IsSpecial.isSpecialAdmissible_symm {φ : CompatibleSystem Ω p N0} (h : φ.IsSpecial) :
    IsSpecialAdmissible p ((LinearEquiv.ofBijective _ (h.specialMap_bijective kp hkp)).symm :
      SpecialCoeff p kp →ₗ[kp] SpecialCoeff p kp) := by
  have heq : ((LinearEquiv.ofBijective _ (h.specialMap_bijective kp hkp)).symm :
      SpecialCoeff p kp →ₗ[kp] SpecialCoeff p kp) = (φ.symm h.2).specialMap kp hkp :=
    LinearMap.ext fun D ↦ (LinearEquiv.symm_apply_eq _).2
      (LinearMap.congr_fun (h.specialMap_comp_specialMap_symm kp hkp) D).symm
  rw [heq]
  exact h.symm.isSpecialAdmissible_specialMap kp hkp

end Infinity

end CompatibleSystem

end LocalFieldReconstruction
