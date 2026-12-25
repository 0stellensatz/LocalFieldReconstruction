module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.CompatibleSystem.UnramifiedTowerDual
public import LocalFieldReconstruction.EqualChar.CompatibleSystem.SpecialCoeff
public import LocalFieldReconstruction.EqualChar.ArtinSchreier.Admissible

/-!
# Compatible systems of endomorphisms of the levels of the unramified tower

Let `Ω` be an algebraically closed field of characteristic `p`, let `N0` be a positive integer, and
let `levelSpace Ω p N0 s` be the quotient attached to the level `s` of the tower of the unramified
`p`-extensions of a field of Laurent series over the field with `p ^ N0` elements. A
*compatible system* is a family of `ZMod p`-linear endomorphisms of these quotients, one for each
level, that commute with the maps `levelIncl p N0 (Nat.le_succ s)`. Such a family is the family of
the transposes of a compatible system of continuous morphisms between the abelianized inertia groups
modulo `p` of the levels of the towers of two fields of Laurent series with the same residue field,
read through a uniformizer of each field ([Abrashkin 2010, §3.3][Abrashkin2010]).

A compatible system `φ` has an array of coefficients `φ.coeff s a b n` at each level, and the arrays
of two levels are related by the reduction of the indices. The system is *eventually admissible*,
`φ.EventuallyAdmissible`, when for every bound `B` its maps are admissible below `B` at all large
levels. For such a system, the coefficient of indices `a`, `b` and the class of `-(m : ℤ)` does not
depend on the level once the level is large, and its limit value is `φ.infCoeff a b m`. Every level
array is recovered from the limit coefficients, which vanish for `(b : ℕ) < a * p ^ m`. They form a
column array `φ.infArray kp hkp` over any subfield `kp` of `Ω` that contains the level fields. When
the maps of the system are moreover injective and preserve the pole filtration, which is
`φ.IsFiltered`, no diagonal entry of this array vanishes, and the array is special. This is the
characterization of the special admissible systems of the paper by the coefficients of their levels,
in the direction that constructs the limit ([Abrashkin 2010, Prop. 3.3][Abrashkin2010]).

## Main definitions

* `LocalFieldReconstruction.CompatibleSystem Ω p N0`: the compatible systems of endomorphisms of the
  quotients of the levels.
* `LocalFieldReconstruction.CompatibleSystem.coeff`: the array of coefficients of a level of a
  compatible system, with values in `Ω`.
* `LocalFieldReconstruction.CompatibleSystem.AdmissibleBelow`,
  `LocalFieldReconstruction.CompatibleSystem.EventuallyAdmissible`: the map of level `s` is
  admissible below `B`; for every `B`, this holds at all large levels.
* `LocalFieldReconstruction.CompatibleSystem.IsFiltered`: every map of the system is injective and
  preserves the pole filtration.
* `LocalFieldReconstruction.CompatibleSystem.IsSpecial`: the system is eventually admissible and
  filtered.
* `LocalFieldReconstruction.CompatibleSystem.infCoeff`: the limit coefficients of a compatible
  system.
* `LocalFieldReconstruction.CompatibleSystem.infArray`: the column array of the limit coefficients,
  over a subfield of `Ω` that contains the level fields.

## Main statements

* `LocalFieldReconstruction.CompatibleSystem.coeff_eq_sum_of_le`: each coefficient of level `s` is
  the sum of the coefficients of level `s'` over a fiber of the reduction of the indices, for
  `s ≤ s'`.
* `LocalFieldReconstruction.CompatibleSystem.coeff_neg_eq_of_le`: the coefficient of indices `a`,
  `b` and the class of `-(m : ℤ)` is the same at the levels `s ≤ s'`, when the system is admissible
  below a bound above `a` and `b` at level `s'`, `(b : ℕ) < p ^ (N0 * p ^ s)` and `m < N0 * p ^ s`.
* `LocalFieldReconstruction.CompatibleSystem.EventuallyAdmissible.eventually_coeff_eq_infCoeff`: at
  all large levels, the coefficients of an eventually admissible system are its limit coefficients.
* `LocalFieldReconstruction.CompatibleSystem.EventuallyAdmissible.infCoeff_eq_zero_of_lt`: the limit
  coefficient of indices `a`, `b`, `m` vanishes for `(b : ℕ) < a * p ^ m`.
* `LocalFieldReconstruction.CompatibleSystem.IsSpecial.infCoeff_self_ne_zero`: the diagonal limit
  coefficients of index `0` of a special system do not vanish.
* `LocalFieldReconstruction.CompatibleSystem.EventuallyAdmissible.coeff_eq_sum_infCoeff`: the
  projection formula, which writes every coefficient of every level of an eventually admissible
  system as a sum of limit coefficients.
* `LocalFieldReconstruction.CompatibleSystem.IsSpecial.comp`: the composite of two special systems
  is special.
* `LocalFieldReconstruction.CompatibleSystem.IsSpecial.isSpecialArray_infArray`: the array of the
  limit coefficients of a special system is special.

## Implementation notes

* A system is a family of transposes, as in
  `LocalFieldReconstruction.EqualChar.CompatibleSystem.UnramifiedTowerDual`: the map of level `s` is
  an endomorphism of `levelSpace Ω p N0 s`, and the two fields of the paper enter only through the
  uniformizers that identify their levels with Laurent series. Transposition reverses composites,
  and `φ.comp ψ` is the system of the transposes of the composite, in the order of the paper, of the
  systems that `φ` and `ψ` transpose.
* The paper states its condition on the coefficients of indices `a`, `b` and the class of `-(m : ℤ)`
  for all `m : ℕ` ([Abrashkin 2010, Prop. 3.3][Abrashkin2010]). Read in this way the condition fails
  for the identity system: for `a = b` and `m = N0 * p ^ s` it asks that a diagonal coefficient of
  index `0` vanish, and this coefficient is `1`. This file corrects the range to `m < N0 * p ^ s`,
  which is the range in the definition of the admissible automorphisms of one level
  ([Abrashkin 2010, §2.3][Abrashkin2010]). The same restriction is needed in the statement of the
  paper that the coefficients do not depend on the level.
* The paper asserts that a compatible system whose coefficients satisfy the condition is special
  admissible. This is false for the system of the zero maps, which satisfies the condition for every
  bound, and whose limit is zero and not an isomorphism. The hypothesis that is missing is
  `φ.IsFiltered`, and `φ.IsSpecial` is the conjunction of the two. The converse assertion of the
  paper, that the coefficients of a special admissible system satisfy the condition, is not
  formalized.
* The limit coefficient `φ.infCoeff a b m` is the eventual value of the coefficients of the levels
  when there is one, and `0` otherwise. It lies in every subfield of `Ω` that contains the level
  fields, without any hypothesis on `φ`.
* The subfield `kp` is a parameter of the last section only, as in
  `LocalFieldReconstruction.EqualChar.CompatibleSystem.UnramifiedTowerDual`, and `kp` and `hkp` are
  explicit there.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

open Filter

namespace LocalFieldReconstruction

/-- For `p` prime and `N0 ≠ 0`, every natural number `s` is less than `N0 * p ^ s`. -/
private theorem lt_mul_pow (p N0 : ℕ) [hp : Fact p.Prime] [NeZero N0] (s : ℕ) : s < N0 * p ^ s :=
  (Nat.lt_pow_self hp.out.one_lt).trans_le (Nat.le_mul_of_pos_left _ (NeZero.pos N0))

/-! ## Compatible systems -/

variable (Ω : Type*) [Field Ω] (p : ℕ) [hp : Fact p.Prime] [CharP Ω p] (N0 : ℕ)

/-- A compatible system of `ZMod p`-linear endomorphisms of the quotients of the levels: a family of
endomorphisms of the `levelSpace Ω p N0 s`, for `s : ℕ`, that commute with the maps
`levelIncl p N0 (Nat.le_succ s)`. These are the transposes of the morphisms of a compatible system
of continuous morphisms between the abelianized inertia groups modulo `p` of the levels of the
towers of two fields of Laurent series, where the quotient of level `s` stands for both fields,
through a uniformizer of each ([Abrashkin 2010, §3.3][Abrashkin2010]). -/
structure CompatibleSystem where
  /-- The endomorphism of the quotient of level `s`. -/
  toLinearMap (s : ℕ) : levelSpace Ω p N0 s →ₗ[ZMod p] levelSpace Ω p N0 s
  /-- The endomorphisms of two consecutive levels commute with the map between the levels. -/
  map_levelIncl (s : ℕ) (v : levelSpace Ω p N0 s) :
    toLinearMap (s + 1) (levelIncl p N0 (Nat.le_succ s) v) =
      levelIncl p N0 (Nat.le_succ s) (toLinearMap s v)

namespace CompatibleSystem

variable {Ω p N0}

/-- Two compatible systems with the same endomorphism at every level are equal. -/
@[ext]
theorem ext {φ ψ : CompatibleSystem Ω p N0} (h : ∀ s, φ.toLinearMap s = ψ.toLinearMap s) :
    φ = ψ := by
  obtain ⟨f, _⟩ := φ
  obtain ⟨g, _⟩ := ψ
  obtain rfl : f = g := funext h
  rfl

/-- The compatible system of the identity maps. -/
protected def id : CompatibleSystem Ω p N0 where
  toLinearMap _ := LinearMap.id
  map_levelIncl _ _ := rfl

/-- The endomorphism of level `s` of the identity system is the identity. -/
@[simp]
theorem id_toLinearMap (s : ℕ) :
    (CompatibleSystem.id : CompatibleSystem Ω p N0).toLinearMap s = LinearMap.id :=
  rfl

/-- The composite of two compatible systems, level by level. When `φ` and `ψ` are the systems of the
transposes of two compatible systems f and g of morphisms of the paper, `φ.comp ψ` is the system of
the transposes of their composite, which applies f first: transposition reverses the order
([Abrashkin 2010, §3.3][Abrashkin2010]). -/
protected def comp (φ ψ : CompatibleSystem Ω p N0) : CompatibleSystem Ω p N0 where
  toLinearMap s := φ.toLinearMap s ∘ₗ ψ.toLinearMap s
  map_levelIncl s v := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ψ.map_levelIncl, φ.map_levelIncl]

/-- The endomorphism of level `s` of `φ.comp ψ` is the composite of those of `φ` and `ψ`. -/
@[simp]
theorem comp_toLinearMap (φ ψ : CompatibleSystem Ω p N0) (s : ℕ) :
    (φ.comp ψ).toLinearMap s = φ.toLinearMap s ∘ₗ ψ.toLinearMap s :=
  rfl

variable [NeZero N0]

/-- For `N0 ≠ 0` and `s ≤ s'`, the endomorphisms of levels `s` and `s'` of a compatible system
commute with the map `levelIncl p N0 h` between the two levels. -/
theorem map_levelIncl_of_le (φ : CompatibleSystem Ω p N0) {s s' : ℕ} (h : s ≤ s')
    (v : levelSpace Ω p N0 s) :
    φ.toLinearMap s' (levelIncl p N0 h v) = levelIncl p N0 h (φ.toLinearMap s v) := by
  induction s', h using Nat.le_induction with
  | base => rw [levelIncl_refl, AddMonoidHom.id_apply, AddMonoidHom.id_apply]
  | succ s' h ih =>
    rw [levelIncl_trans p N0 h (Nat.le_succ s'), AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
      φ.map_levelIncl, ih]

/-! ## The arrays of coefficients of the levels -/

variable [IsAlgClosed Ω]

/-- The array of coefficients of level `s` of a compatible system `φ`, for an algebraically closed
field `Ω` and `N0 ≠ 0`: the coefficient `levelCoeff p N0 (φ.toLinearMap s) a b n`, as an element of
`Ω`. For the system `φ` of the transposes of a compatible system f of the paper, these are the
coefficients $\alpha_{abn}$ of the morphism of level `s` of f
([Abrashkin 2010, §3.4][Abrashkin2010]). -/
def coeff (φ : CompatibleSystem Ω p N0) (s : ℕ) (a b : PrimeToPNat p) (n : ZMod (N0 * p ^ s)) : Ω :=
  levelCoeff p N0 (φ.toLinearMap s) a b n

/-- The coefficients of level `s` of a compatible system lie in the level field of level `s`, for an
algebraically closed field `Ω` and `N0 ≠ 0`. -/
theorem coeff_mem (φ : CompatibleSystem Ω p N0) (s : ℕ) (a b : PrimeToPNat p)
    (n : ZMod (N0 * p ^ s)) : φ.coeff s a b n ∈ powFixedSubfield Ω p (N0 * p ^ s) :=
  (levelCoeff p N0 (φ.toLinearMap s) a b n).property

/-- The arrays of two levels of a compatible system are compatible: for an algebraically closed
field `Ω`, `N0 ≠ 0` and `s ≤ s'`, the coefficient of index `n` of level `s` is the sum of the
coefficients of level `s'` of the indices `n'` with `levelRed p N0 h n' = n`
([Abrashkin 2010, §3.1][Abrashkin2010]). -/
theorem coeff_eq_sum_of_le (φ : CompatibleSystem Ω p N0) {s s' : ℕ} (h : s ≤ s')
    (a b : PrimeToPNat p) (n : ZMod (N0 * p ^ s)) :
    φ.coeff s a b n =
      ∑ n' ∈ Finset.univ.filter (fun n' ↦ levelRed p N0 h n' = n), φ.coeff s' a b n' :=
  levelCoeff_eq_sum_of_comp p N0 h _ _ (φ.map_levelIncl_of_le h) a b n

/-- For an algebraically closed field `Ω` and `N0 ≠ 0`, the coefficient of index `n` of level `s` of
a compatible system is the sum of the coefficients of level `s + 1` of the indices that reduce to
`n` ([Abrashkin 2010, §3.1][Abrashkin2010]). -/
theorem coeff_succ (φ : CompatibleSystem Ω p N0) (s : ℕ) (a b : PrimeToPNat p)
    (n : ZMod (N0 * p ^ s)) :
    φ.coeff s a b n = ∑ n' ∈ Finset.univ.filter (fun n' ↦ levelRed p N0 (Nat.le_succ s) n' = n),
      φ.coeff (s + 1) a b n' :=
  φ.coeff_eq_sum_of_le (Nat.le_succ s) a b n

/-! ## Admissibility -/

/-- The endomorphism of level `s` of a compatible system `φ` is admissible below `B`, for an
algebraically closed field `Ω` and `N0 ≠ 0`: it satisfies
`LocalFieldReconstruction.IsAdmissibleBelow` for the level field of level `s`, which has
`p ^ (N0 * p ^ s)` elements. -/
def AdmissibleBelow (φ : CompatibleSystem Ω p N0) (s B : ℕ) : Prop :=
  letI := ZMod.algebra (powFixedSubfield Ω p (N0 * p ^ s)) p
  IsAdmissibleBelow p (natCard_powFixedSubfield p (N0 * p ^ s)) B (φ.toLinearMap s)

/-- For an algebraically closed field `Ω` and `N0 ≠ 0`, the endomorphism of level `s` of a
compatible system `φ` is admissible below `B` if and only if, for all indices `a` and `b` below `B`
and every `m < N0 * p ^ s` with `(b : ℕ) < a * p ^ m`, the coefficient of `φ` of level `s` of
indices `a`, `b` and the class of `-(m : ℤ)` vanishes. -/
theorem admissibleBelow_iff {φ : CompatibleSystem Ω p N0} {s B : ℕ} :
    φ.AdmissibleBelow s B ↔ ∀ a b : PrimeToPNat p, (a : ℕ) < B → (b : ℕ) < B →
      ∀ m < N0 * p ^ s, (b : ℕ) < a * p ^ m → φ.coeff s a b (-(m : ZMod (N0 * p ^ s))) = 0 := by
  let := ZMod.algebra (powFixedSubfield Ω p (N0 * p ^ s)) p
  refine (isAdmissibleBelow_iff (hN := natCard_powFixedSubfield p (N0 * p ^ s))).trans ?_
  exact forall₄_congr fun a b _ _ ↦ forall₃_congr fun m _ _ ↦ ZeroMemClass.coe_eq_zero.symm

/-- For an algebraically closed field `Ω` and `N0 ≠ 0`, a compatible system that is admissible below
`B` at level `s` is admissible below every `B' ≤ B` at level `s`. -/
theorem AdmissibleBelow.mono {φ : CompatibleSystem Ω p N0} {s B B' : ℕ}
    (h : φ.AdmissibleBelow s B) (hB : B' ≤ B) : φ.AdmissibleBelow s B' :=
  admissibleBelow_iff.2 fun a b ha hb ↦
    admissibleBelow_iff.1 h a b (ha.trans_le hB) (hb.trans_le hB)

/-- A compatible system `φ` is eventually admissible, for an algebraically closed field `Ω` and
`N0 ≠ 0`: for every bound `B`, it is admissible below `B` at all large levels. This is the condition
of the paper that there are bounds `v s`, tending to infinity with `s`, such that the coefficients
of level `s` of indices `a`, `b` below `v s` and the class of `-(m : ℤ)` vanish for
`(b : ℕ) < a * p ^ m`. The paper lets `m` be any natural number, which makes the condition fail for
the identity system at `m = N0 * p ^ s` and `a = b`; here `m < N0 * p ^ s`, as in the definition of
the admissible automorphisms of one level ([Abrashkin 2010, Prop. 3.3][Abrashkin2010]). -/
def EventuallyAdmissible (φ : CompatibleSystem Ω p N0) : Prop :=
  ∀ B, ∀ᶠ s in atTop, φ.AdmissibleBelow s B

/-- For an algebraically closed field `Ω` and `N0 ≠ 0`, a compatible system `φ` that is admissible
below `v s` at every level `s`, for a sequence `v` of bounds that tends to infinity, is eventually
admissible ([Abrashkin 2010, Prop. 3.3][Abrashkin2010]). -/
theorem EventuallyAdmissible.of_tendsto {φ : CompatibleSystem Ω p N0} (v : ℕ → ℕ)
    (hv : Tendsto v atTop atTop) (h : ∀ s, φ.AdmissibleBelow s (v s)) : φ.EventuallyAdmissible :=
  fun B ↦ (hv.eventually_ge_atTop B).mono fun s hs ↦ (h s).mono hs

/-- For an algebraically closed field `Ω` and `N0 ≠ 0`, an eventually admissible compatible system
`φ` is admissible below `v s` at every level `s`, for some sequence `v` of bounds that tends to
infinity ([Abrashkin 2010, Prop. 3.3][Abrashkin2010]). -/
theorem EventuallyAdmissible.exists_tendsto {φ : CompatibleSystem Ω p N0}
    (h : φ.EventuallyAdmissible) :
    ∃ v : ℕ → ℕ, Tendsto v atTop atTop ∧ ∀ s, φ.AdmissibleBelow s (v s) := by
  classical
  refine ⟨fun s ↦ Nat.findGreatest (fun B ↦ φ.AdmissibleBelow s B) s,
    tendsto_atTop.2 fun B ↦ ?_, fun s ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop B, h B] with s hBs hB
    exact Nat.le_findGreatest hBs hB
  · exact Nat.findGreatest_spec (P := fun B ↦ φ.AdmissibleBelow s B) (Nat.zero_le s)
      (admissibleBelow_iff.2 fun a _ ha ↦ absurd ha (Nat.not_lt_zero _))

omit [IsAlgClosed Ω] in
/-- A compatible system `φ` is filtered, for `N0 ≠ 0`: each of its endomorphisms is injective and
preserves the pole filtration. For the system of the transposes of a compatible system of the paper,
this holds when the morphism of each level is an isomorphism that preserves the image of the
ramification filtration. The paper does not state this hypothesis in its characterization of the
special admissible systems, which is false without it: the system of the zero maps satisfies the
condition on the coefficients, and its limit is not an isomorphism
([Abrashkin 2010, Prop. 3.3][Abrashkin2010]). -/
def IsFiltered (φ : CompatibleSystem Ω p N0) : Prop :=
  ∀ s, Function.Injective (φ.toLinearMap s) ∧ MapsPoleFiltration p (φ.toLinearMap s)

/-- A compatible system is special, for an algebraically closed field `Ω` and `N0 ≠ 0`: it is
eventually admissible and filtered. The paper defines the special admissible systems by properties
of their limit, and characterizes them by the first condition alone; the second one is needed for
the limit to be an isomorphism ([Abrashkin 2010, §§3.3, 3.4][Abrashkin2010]). -/
def IsSpecial (φ : CompatibleSystem Ω p N0) : Prop :=
  φ.EventuallyAdmissible ∧ φ.IsFiltered

/-! ## The stability of the coefficients and the limit coefficients -/

/-- Let `Ω` be algebraically closed, `N0 ≠ 0` and `s ≤ s'`, and let `φ` be a compatible system that
is admissible below `B` at level `s'`. For indices `a` and `b` below `B` with
`(b : ℕ) < p ^ (N0 * p ^ s)` and for `m < N0 * p ^ s`, the coefficients of `φ` of indices `a`, `b`
and the class of `-(m : ℤ)` at the levels `s` and `s'` are equal: the other coefficients of level
`s'` whose index reduces to the class of `-(m : ℤ)` vanish. The paper states this without the
hypothesis `m < N0 * p ^ s`, which cannot be dropped: for the identity system, `a = b` and
`m = N0 * p ^ s`, the coefficient is `1` at level `s` and `0` at level `s + 1`
([Abrashkin 2010, Prop. 3.3][Abrashkin2010]). -/
theorem coeff_neg_eq_of_le (φ : CompatibleSystem Ω p N0) {s s' B : ℕ} (h : s ≤ s')
    (hB : φ.AdmissibleBelow s' B) {a b : PrimeToPNat p} (ha : (a : ℕ) < B) (hb : (b : ℕ) < B)
    (hbs : (b : ℕ) < p ^ (N0 * p ^ s)) {m : ℕ} (hm : m < N0 * p ^ s) :
    φ.coeff s a b (-(m : ZMod (N0 * p ^ s))) = φ.coeff s' a b (-(m : ZMod (N0 * p ^ s'))) := by
  rw [φ.coeff_eq_sum_of_le h]
  refine Finset.sum_eq_single _ (fun n' hn' hne ↦ ?_) fun hnot ↦
    (hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, levelRed_neg_natCast p N0 h m⟩)).elim
  -- an index `n'` of the fiber other than the class of `-(m : ℤ)` has `N0 * p ^ s ≤ (-n').val`
  have hle := le_val_neg_of_levelRed_eq p N0 h hm (Finset.mem_filter.1 hn').2 hne
  have h0 := admissibleBelow_iff.1 hB a b ha hb (-n').val (ZMod.val_lt _) (hbs.trans_le
    ((Nat.pow_le_pow_right hp.out.pos hle).trans (Nat.le_mul_of_pos_left _ a.coe_pos)))
  rwa [ZMod.natCast_zmod_val, neg_neg] at h0

open Classical in
/-- The limit coefficients of a compatible system `φ`, for an algebraically closed field `Ω` and
`N0 ≠ 0`: `φ.infCoeff a b m` is the common value of the coefficients of `φ` of indices `a`, `b` and
the class of `-(m : ℤ)` at all large levels, when there is one, and `0` otherwise. For an eventually
admissible system there is one, and these are the coefficients $\alpha^\infty_{a, b, -m}$ of the
paper ([Abrashkin 2010, Prop. 3.3][Abrashkin2010]). -/
def infCoeff (φ : CompatibleSystem Ω p N0) (a b : PrimeToPNat p) (m : ℕ) : Ω :=
  if h : ∃ c, ∀ᶠ s in atTop, φ.coeff s a b (-(m : ZMod (N0 * p ^ s))) = c then h.choose else 0

/-- For an algebraically closed field `Ω`, `N0 ≠ 0` and an eventually admissible compatible system
`φ`, the coefficient of `φ` of indices `a`, `b` and the class of `-(m : ℤ)` is the limit coefficient
`φ.infCoeff a b m` at all large levels ([Abrashkin 2010, Prop. 3.3][Abrashkin2010]). -/
theorem EventuallyAdmissible.eventually_coeff_eq_infCoeff {φ : CompatibleSystem Ω p N0}
    (h : φ.EventuallyAdmissible) (a b : PrimeToPNat p) (m : ℕ) :
    ∀ᶠ s in atTop, φ.coeff s a b (-(m : ZMod (N0 * p ^ s))) = φ.infCoeff a b m := by
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (h (a + b + 1))
  -- from the level `max s₀ (max (b : ℕ) m)` on, the coefficient does not change
  have hbm : (b : ℕ) < N0 * p ^ max s₀ (max (b : ℕ) m) ∧ m < N0 * p ^ max s₀ (max (b : ℕ) m) :=
    ⟨lt_of_le_of_lt (by omega) (lt_mul_pow p N0 _), lt_of_le_of_lt (by omega) (lt_mul_pow p N0 _)⟩
  have hex : ∃ c, ∀ᶠ s in atTop, φ.coeff s a b (-(m : ZMod (N0 * p ^ s))) = c :=
    ⟨_, eventually_atTop.2 ⟨max s₀ (max (b : ℕ) m), fun s hs ↦
      (φ.coeff_neg_eq_of_le hs (hs₀ s ((le_max_left _ _).trans hs)) (by omega) (by omega)
        (hbm.1.trans (Nat.lt_pow_self hp.out.one_lt)) hbm.2).symm⟩⟩
  have hinf : φ.infCoeff a b m = hex.choose := dite_eq_left hex
  rw [hinf]
  exact hex.choose_spec

/-- For an algebraically closed field `Ω` and `N0 ≠ 0`, the limit coefficients of a compatible
system lie in every subfield `kp` of `Ω` that contains every level field. No hypothesis on the
system is needed. -/
theorem infCoeff_mem_of_le (φ : CompatibleSystem Ω p N0) {kp : Subfield Ω}
    (hkp : ∀ s, powFixedSubfield Ω p (N0 * p ^ s) ≤ kp) (a b : PrimeToPNat p) (m : ℕ) :
    φ.infCoeff a b m ∈ kp := by
  rw [infCoeff]
  split_ifs with h
  · obtain ⟨s, hs⟩ := h.choose_spec.exists
    exact hs ▸ hkp s (φ.coeff_mem s a b _)
  · exact zero_mem kp

/-- For an algebraically closed field `Ω`, `N0 ≠ 0` and an eventually admissible compatible system
`φ`, the limit coefficient `φ.infCoeff a b m` vanishes when `(b : ℕ) < a * p ^ m`
([Abrashkin 2010, §3.3][Abrashkin2010]). -/
theorem EventuallyAdmissible.infCoeff_eq_zero_of_lt {φ : CompatibleSystem Ω p N0}
    (h : φ.EventuallyAdmissible) {a b : PrimeToPNat p} {m : ℕ} (hab : (b : ℕ) < a * p ^ m) :
    φ.infCoeff a b m = 0 := by
  obtain ⟨s, hs, hB, hms⟩ := ((h.eventually_coeff_eq_infCoeff a b m).and
    ((h (a + b + 1)).and (eventually_ge_atTop m))).exists
  rw [← hs]
  exact admissibleBelow_iff.1 hB a b (by omega) (by omega) m
    (lt_of_le_of_lt hms (lt_mul_pow p N0 s)) hab

/-- For an algebraically closed field `Ω`, `N0 ≠ 0` and an eventually admissible compatible system
`φ`, the array of the limit coefficients is triangular: `φ.infCoeff a b m` vanishes when
`(b : ℕ) < a`. -/
theorem EventuallyAdmissible.infCoeff_eq_zero_of_gt {φ : CompatibleSystem Ω p N0}
    (h : φ.EventuallyAdmissible) {a b : PrimeToPNat p} {m : ℕ} (hba : (b : ℕ) < a) :
    φ.infCoeff a b m = 0 :=
  h.infCoeff_eq_zero_of_lt (hba.trans_le (Nat.le_mul_of_pos_right _ (pow_pos hp.out.pos m)))

/-- For an algebraically closed field `Ω`, `N0 ≠ 0` and a special compatible system `φ`, the
diagonal limit coefficients `φ.infCoeff a a 0` do not vanish. This is where the injectivity of the
maps of the system and their compatibility with the pole filtration are used. -/
theorem IsSpecial.infCoeff_self_ne_zero {φ : CompatibleSystem Ω p N0} (h : φ.IsSpecial)
    (a : PrimeToPNat p) : φ.infCoeff a a 0 ≠ 0 := by
  obtain ⟨s, hs, hB⟩ := ((h.1.eventually_coeff_eq_infCoeff a a 0).and (h.1 (a + 1))).exists
  rw [← hs, Nat.cast_zero, neg_zero]
  let := ZMod.algebra (powFixedSubfield Ω p (N0 * p ^ s)) p
  have hne := IsAdmissibleBelow.artinSchreierCoeff_self_ne_zero hB (h.2 s).2 (h.2 s).1
    (Nat.lt_succ_self a)
  exact fun h0 ↦ hne (Subtype.ext h0)

/-! ## The projection formula -/

/-- The projection formula. For an algebraically closed field `Ω`, `N0 ≠ 0` and an eventually
admissible compatible system `φ`, the coefficient of `φ` of level `s` and indices `a`, `b`, `n` is
the sum of the limit coefficients `φ.infCoeff a b m` over the `m ≤ b` such that the class of
`-(m : ℤ)` modulo `N0 * p ^ s` is `n`. So the array of every level is determined by the limit
coefficients ([Abrashkin 2010, Prop. 3.3][Abrashkin2010]). -/
theorem EventuallyAdmissible.coeff_eq_sum_infCoeff {φ : CompatibleSystem Ω p N0}
    (h : φ.EventuallyAdmissible) (s : ℕ) (a b : PrimeToPNat p) (n : ZMod (N0 * p ^ s)) :
    φ.coeff s a b n = ∑ m ∈ (Finset.range (b + 1)).filter
      (fun m : ℕ ↦ -(m : ZMod (N0 * p ^ s)) = n), φ.infCoeff a b m := by
  -- a level `s' ≥ s` where `φ` is admissible below `(a : ℕ) + b + 1`, with `(b : ℕ) < N0 * p ^ s'`,
  -- where the coefficients of index the class of `-(m : ℤ)` are the limit coefficients for `m ≤ b`
  obtain ⟨s', hss', hB, hbs', hinf⟩ := ((eventually_ge_atTop s).and ((h (a + b + 1)).and
    ((eventually_ge_atTop (b : ℕ)).and ((eventually_all_finset (Finset.range (b + 1))).2
      fun m _ ↦ h.eventually_coeff_eq_infCoeff a b m)))).exists
  have hbN : (b : ℕ) < N0 * p ^ s' := lt_of_le_of_lt hbs' (lt_mul_pow p N0 s')
  rw [φ.coeff_eq_sum_of_le hss']
  symm
  refine Finset.sum_bij_ne_zero (fun m _ _ ↦ -(m : ZMod (N0 * p ^ s'))) (fun m hm _ ↦ ?_)
    (fun m₁ hm₁ _ m₂ hm₂ _ h12 ↦ ?_) (fun n' hn' hne ↦ ?_) fun m hm _ ↦ ?_
  · rw [Finset.mem_filter] at hm ⊢
    exact ⟨Finset.mem_univ _, (levelRed_neg_natCast p N0 hss' m).trans hm.2⟩
  · have h1 := Finset.mem_range_succ_iff.1 (Finset.mem_filter.1 hm₁).1
    have h2 := Finset.mem_range_succ_iff.1 (Finset.mem_filter.1 hm₂).1
    have := congrArg ZMod.val (neg_inj.1 h12)
    rwa [ZMod.val_cast_of_lt (h1.trans_lt hbN), ZMod.val_cast_of_lt (h2.trans_lt hbN)] at this
  · have hn'' : -(((-n').val : ℕ) : ZMod (N0 * p ^ s')) = n' := by
      rw [ZMod.natCast_zmod_val, neg_neg]
    -- the terms whose index is the class of `-(m : ℤ)` with `(b : ℕ) < m` vanish
    have hmb : (-n').val ≤ b := by
      by_contra hlt
      refine hne ?_
      have h0 := admissibleBelow_iff.1 hB a b (by omega) (by omega) (-n').val (ZMod.val_lt _)
        ((not_le.1 hlt).trans ((Nat.lt_pow_self hp.out.one_lt).trans_le
          (Nat.le_mul_of_pos_left _ a.coe_pos)))
      rwa [hn''] at h0
    have hmem : (-n').val ∈ (Finset.range (b + 1)).filter
        (fun m : ℕ ↦ -(m : ZMod (N0 * p ^ s)) = n) := by
      rw [Finset.mem_filter, Finset.mem_range_succ_iff, ← levelRed_neg_natCast p N0 hss', hn'']
      exact ⟨hmb, (Finset.mem_filter.1 hn').2⟩
    refine ⟨(-n').val, hmem, ?_, hn''⟩
    rwa [← hinf _ (Finset.mem_filter.1 hmem).1, hn'']
  · exact (hinf m (Finset.mem_filter.1 hm).1).symm

/-- Let `Ω` be algebraically closed, `N0 ≠ 0`, and let `φ` be an eventually admissible compatible
system. At every level `s` with `m < N0 * p ^ s` and `(b : ℕ) < a * p ^ (N0 * p ^ s)`, the
coefficient of `φ` of indices `a`, `b` and the class of `-(m : ℤ)` is the limit coefficient
`φ.infCoeff a b m`. No admissibility at the level `s` itself is assumed. This is the statement of
the paper that the coefficient does not depend on the level, with the hypothesis `m < N0 * p ^ s`
that the paper omits ([Abrashkin 2010, Prop. 3.3][Abrashkin2010]). -/
theorem EventuallyAdmissible.coeff_neg_eq_infCoeff {φ : CompatibleSystem Ω p N0}
    (h : φ.EventuallyAdmissible) {s : ℕ} (a b : PrimeToPNat p) {m : ℕ} (hm : m < N0 * p ^ s)
    (hb : (b : ℕ) < a * p ^ (N0 * p ^ s)) :
    φ.coeff s a b (-(m : ZMod (N0 * p ^ s))) = φ.infCoeff a b m := by
  rw [h.coeff_eq_sum_infCoeff]
  refine Finset.sum_eq_single m (fun m' hm' hne ↦ ?_) fun hnot ↦ ?_
  · -- another `m'` with the same class is at least `N0 * p ^ s`
    have h1 : (m' : ZMod (N0 * p ^ s)) = m := neg_inj.1 (Finset.mem_filter.1 hm').2
    have h2 : N0 * p ^ s ≤ m' := by
      by_contra hlt
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (not_le.1 hlt), Nat.mod_eq_of_lt hm] at h1
      exact hne h1
    exact h.infCoeff_eq_zero_of_lt
      (hb.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.out.pos h2)))
  · have hbm : (b : ℕ) < m := by
      by_contra hle
      exact hnot (Finset.mem_filter.2 ⟨Finset.mem_range_succ_iff.2 (not_lt.1 hle), rfl⟩)
    exact h.infCoeff_eq_zero_of_lt (hbm.trans ((Nat.lt_pow_self hp.out.one_lt).trans_le
      (Nat.le_mul_of_pos_left _ a.coe_pos)))

/-! ## Composites and the identity -/

/-- For an algebraically closed field `Ω` and `N0 ≠ 0`, the composite `φ.comp ψ` of two eventually
admissible compatible systems is eventually admissible, when every endomorphism of `ψ` preserves the
pole filtration. -/
theorem EventuallyAdmissible.comp {φ ψ : CompatibleSystem Ω p N0} (hφ : φ.EventuallyAdmissible)
    (hψ : ψ.EventuallyAdmissible) (hψ' : ∀ s, MapsPoleFiltration p (ψ.toLinearMap s)) :
    (φ.comp ψ).EventuallyAdmissible := fun B ↦ by
  filter_upwards [hφ B, hψ B] with s h₁ h₂
  let := ZMod.algebra (powFixedSubfield Ω p (N0 * p ^ s)) p
  exact IsAdmissibleBelow.comp h₁ h₂ (hψ' s)

/-- For an algebraically closed field `Ω` and `N0 ≠ 0`, the composite of two special compatible
systems is special ([Abrashkin 2010, §3.3][Abrashkin2010]). -/
theorem IsSpecial.comp {φ ψ : CompatibleSystem Ω p N0} (hφ : φ.IsSpecial) (hψ : ψ.IsSpecial) :
    (φ.comp ψ).IsSpecial :=
  ⟨hφ.1.comp hψ.1 fun s ↦ (hψ.2 s).2, fun s ↦
    ⟨(hφ.2 s).1.comp (hψ.2 s).1, (hφ.2 s).2.comp (hψ.2 s).2⟩⟩

/-- For an algebraically closed field `Ω` and `N0 ≠ 0`, the identity system is special. -/
theorem isSpecial_id : (CompatibleSystem.id : CompatibleSystem Ω p N0).IsSpecial :=
  ⟨fun B ↦ Eventually.of_forall fun s ↦ by
      let := ZMod.algebra (powFixedSubfield Ω p (N0 * p ^ s)) p
      exact (isAdmissible_id p (natCard_powFixedSubfield p (N0 * p ^ s))).isAdmissibleBelow B,
    fun _ ↦ ⟨Function.injective_id, mapsPoleFiltration_id p⟩⟩

/-! ## The array of the limit coefficients -/

section Infinity

variable (kp : Subfield Ω) (hkp : ∀ s, powFixedSubfield Ω p (N0 * p ^ s) ≤ kp)

/-- The column array of the limit coefficients of a compatible system `φ`, over a subfield `kp` of
an algebraically closed field `Ω` that contains every level field, for `N0 ≠ 0`: its entry at `b`
and `(a, m)` is `φ.infCoeff a b m` when `(a : ℕ) * p ^ m ≤ b`, and `0` otherwise. For an eventually
admissible system the other limit coefficients vanish, and this is the array of the coefficients
$\alpha^\infty_{a, b, -m}$ by which the paper describes a special admissible system
([Abrashkin 2010, §3.4][Abrashkin2010]). -/
def infArray (φ : CompatibleSystem Ω p N0) : ColArray p kp := fun b ↦
  Finsupp.onFinset (PrimeToPNat.finsetLE p b ×ˢ Finset.range (b + 1))
    (fun am ↦ if (am.1 : ℕ) * p ^ am.2 ≤ b then
      ⟨φ.infCoeff am.1 b am.2, φ.infCoeff_mem_of_le hkp am.1 b am.2⟩ else 0)
    fun am ham ↦ by
      have hle : (am.1 : ℕ) * p ^ am.2 ≤ b := by
        by_contra hlt
        exact ham (ite_eq_right hlt)
      exact Finset.mem_product.2 ⟨PrimeToPNat.mem_finsetLE.2
        ((Nat.le_mul_of_pos_right _ (pow_pos hp.out.pos _)).trans hle), Finset.mem_range_succ_iff.2
        ((Nat.lt_pow_self hp.out.one_lt).le.trans
          ((Nat.le_mul_of_pos_left _ am.1.coe_pos).trans hle))⟩

/-- For an algebraically closed field `Ω`, `N0 ≠ 0` and a subfield `kp` of `Ω` that contains every
level field, the entry of `φ.infArray kp hkp` at `b` and `(a, m)` is `φ.infCoeff a b m`, as an
element of `kp`, when `(a : ℕ) * p ^ m ≤ b`, and `0` otherwise. -/
theorem infArray_apply (φ : CompatibleSystem Ω p N0) (a b : PrimeToPNat p) (m : ℕ) :
    φ.infArray kp hkp b (a, m) = if (a : ℕ) * p ^ m ≤ b then
      ⟨φ.infCoeff a b m, φ.infCoeff_mem_of_le hkp a b m⟩ else 0 :=
  rfl

/-- For an algebraically closed field `Ω`, `N0 ≠ 0` and a subfield `kp` of `Ω` that contains every
level field, the entries of `φ.infArray kp hkp` at `b` and `(a, m)` vanish unless
`(a : ℕ) * p ^ m ≤ b`. No hypothesis on the compatible system `φ` is needed. -/
theorem mul_pow_le_of_infArray_ne_zero (φ : CompatibleSystem Ω p N0) (b a : PrimeToPNat p) (m : ℕ)
    (h : φ.infArray kp hkp b (a, m) ≠ 0) : (a : ℕ) * p ^ m ≤ b := by
  by_contra hlt
  exact h ((φ.infArray_apply kp hkp a b m).trans (ite_eq_right hlt))

/-- For an algebraically closed field `Ω`, `N0 ≠ 0`, a subfield `kp` of `Ω` that contains every
level field and an eventually admissible compatible system `φ`, every entry of `φ.infArray kp hkp`
is a limit coefficient: the entry at `b` and `(a, m)` is `φ.infCoeff a b m`, in `Ω`. -/
theorem coe_infArray_apply {φ : CompatibleSystem Ω p N0} (h : φ.EventuallyAdmissible)
    (a b : PrimeToPNat p) (m : ℕ) : (φ.infArray kp hkp b (a, m) : Ω) = φ.infCoeff a b m := by
  rw [infArray_apply]
  split_ifs with hle
  · rfl
  · rw [ZeroMemClass.coe_zero, h.infCoeff_eq_zero_of_lt (not_le.1 hle)]

/-- For an algebraically closed field `Ω`, `N0 ≠ 0`, a perfect subfield `kp` of `Ω` that contains
every level field and a special compatible system `φ`, the array `φ.infArray kp hkp` of the limit
coefficients is special: its entries at `b` and `(a, m)` vanish unless `(a : ℕ) * p ^ m ≤ b`, and
its diagonal entries do not vanish. This is the description of a special admissible system by its
limit coefficients `φ.infCoeff a b m`, the $\alpha^\infty_{a, b, -m}$ of the paper, for a system
whose levels satisfy the condition on the coefficients
([Abrashkin 2010, Prop. 3.3][Abrashkin2010]). -/
theorem IsSpecial.isSpecialArray_infArray [PerfectRing kp p] {φ : CompatibleSystem Ω p N0}
    (h : φ.IsSpecial) : IsSpecialArray p (φ.infArray kp hkp) :=
  ⟨φ.mul_pow_le_of_infArray_ne_zero kp hkp, fun b h0 ↦ h.infCoeff_self_ne_zero b <| by
    rw [← coe_infArray_apply kp hkp h.1, h0, ZeroMemClass.coe_zero]⟩

end Infinity

end CompatibleSystem

end LocalFieldReconstruction
