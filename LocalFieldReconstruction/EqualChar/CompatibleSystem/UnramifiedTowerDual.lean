module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.ArtinSchreier.PoleFiltration
public import LocalFieldReconstruction.LocalField.ConstantField
public import LocalFieldReconstruction.EqualChar.ArtinSchreier.Array

/-!
# The unramified tower of a Laurent series field, on the Artin–Schreier side

Let `Ω` be an algebraically closed field of characteristic `p`, and let `N0` be a positive integer.
For `s : ℕ`, the subfield `powFixedSubfield Ω p (N0 * p ^ s)` of `Ω` is the field with
`p ^ (N0 * p ^ s)` elements. It is the field of constants of the unramified extension of degree
`p ^ s` of a field of Laurent series over the field with `p ^ N0` elements, the *level* `s` of the
tower of the unramified `p`-extensions of that field ([Abrashkin 2010, §3][Abrashkin2010]). This
file sets up the objects attached to the levels on the Artin–Schreier side, where the abelianized
inertia group modulo `p` of the maximal `p`-extension of a field of Laurent series is the dual of
the quotient of that field by the sum of the image of the Artin–Schreier map and the power series.

The quotient of level `s` is `levelSpace Ω p N0 s`. The inclusions of the level fields induce
injective maps `levelIncl p N0 h` between these quotients, the transposes of the connecting
morphisms of the paper, and maps `levelToInf p N0 kp hkp s` to the quotient over any perfect
subfield `kp` of `Ω` that contains every level field. A `ZMod p`-linear endomorphism `φ` of the
quotient of level `s` has an array of coefficients `levelCoeff p N0 φ a b n`, with `n` in
`ZMod (N0 * p ^ s)`, and the arrays of two endomorphisms of levels `s ≤ s'` that commute with
`levelIncl p N0 h` are related by the reduction `levelRed p N0 h` of the indices
([Abrashkin 2010, §3.1][Abrashkin2010]).

## Main definitions

* `LocalFieldReconstruction.levelSpace Ω p N0 s`: the quotient of the Laurent series over the level
  field of level `s` by the sum of the image of the Artin–Schreier map and the power series.
* `LocalFieldReconstruction.levelIncl p N0 h`: the map from the quotient of level `s` to that of
  level `s'`, for `h : s ≤ s'`.
* `LocalFieldReconstruction.levelToInf p N0 kp hkp s`: the map from the quotient of level `s` to the
  quotient over `kp`.
* `LocalFieldReconstruction.levelRed p N0 h`: the reduction from `ZMod (N0 * p ^ s')` to
  `ZMod (N0 * p ^ s)`, for `h : s ≤ s'`.
* `LocalFieldReconstruction.levelCoeff p N0 φ a b n`: the array of coefficients of an endomorphism
  `φ` of the quotient of level `s`.
* `LocalFieldReconstruction.levelGen p N0 kp hkp s a n`: the composite of the coordinate of index
  `a` on the quotient of level `s` with the power of the Frobenius of index `n`, with values in
  `kp`.

## Main statements

* `LocalFieldReconstruction.natCard_powFixedSubfield`: the subfield `powFixedSubfield Ω p N` of an
  algebraically closed field `Ω` of characteristic `p` has `p ^ N` elements, for `N ≠ 0`.
* `LocalFieldReconstruction.levelIncl_injective`, `LocalFieldReconstruction.levelIncl_trans`: the
  maps `levelIncl p N0 h` are injective and compose.
* `LocalFieldReconstruction.levelCoeff_spec`, `LocalFieldReconstruction.levelCoeff_eq_of_forall`:
  the expansion that defines the array of `φ`, and the uniqueness of its coefficients.
* `LocalFieldReconstruction.eq_zero_of_forall_sum_pow_pow`: the powers of the Frobenius of index
  `n : ZMod (N0 * p ^ s)` of the level field of level `s` are linearly independent over any field
  that contains it.
* `LocalFieldReconstruction.levelCoeff_eq_sum_of_comp`: each coefficient of the array of an
  endomorphism of level `s` is the sum, over a fiber of `levelRed p N0 h`, of the coefficients of
  the array of an endomorphism of level `s'` that restricts to it.
* `LocalFieldReconstruction.levelGen_comp_levelIncl`: the composite of
  `levelGen p N0 kp hkp s' a n'` with `levelIncl p N0 h` is
  `levelGen p N0 kp hkp s a (levelRed p N0 h n')` ([Abrashkin 2010, Prop. 1.3][Abrashkin2010]).

## Implementation notes

* The file never mentions the abelianized inertia groups modulo `p` of the levels. A continuous
  morphism between two of them is represented by its transpose, a `ZMod p`-linear map between the
  quotients of the Laurent series, and the connecting morphism from level `s + 1` to level `s` by
  the map `levelIncl p N0 (Nat.le_succ s)` in the other direction.
* The quotient `levelSpace Ω p N0 s` depends only on the level field. It serves every field
  isomorphic to the Laurent series over that field, once such an isomorphism is chosen; the
  isomorphisms themselves are not part of this file.
* All the level fields are subfields of one field `Ω`, and the coefficients of the arrays of
  different levels are compared in `Ω`, through the coercion. The field `Ω` is assumed algebraically
  closed only in `natCard_powFixedSubfield` and from `levelCoeff` on, where the number of elements
  of a level field matters.
* The perfect field `kp` is a parameter. In the applications it is the field of constants of the
  maximal `p`-extension, the union of the level fields; as a parameter it can be shared by two
  towers with different `N0`.
* The arguments `p` and `N0` are explicit in every declaration that depends on them, in this order
  and before the other arguments, and `kp` and `hkp` come right after them. The field `Ω` is
  implicit, except in `levelSpace Ω p N0 s`.
* A level field carries no instance of `Algebra (ZMod p)`, as in
  `LocalFieldReconstruction.EqualChar.ArtinSchreier.Array`: the definition of `levelCoeff` installs
  `ZMod.algebra` itself, and `LocalFieldReconstruction.levelCoeff_spec` and
  `LocalFieldReconstruction.levelCoeff_eq_of_forall` are the only statements that unfold it.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

open scoped LaurentSeries

namespace LocalFieldReconstruction

/-! ## The level fields -/

section LevelField

variable {F : Type*} [Field F] (p : ℕ) [hp : Fact p.Prime] [CharP F p]

open Polynomial in
/-- In a field `F` of characteristic `p`, the elements `x` with `x ^ p ^ N = x` are finitely many,
for `N ≠ 0`. -/
instance finite_powFixedSubfield (N : ℕ) [NeZero N] : Finite (powFixedSubfield F p N) := by
  have hfin : (powFixedSubfield F p N : Set F).Finite :=
    (rootSet_finite (X ^ p ^ N - X : F[X]) F).subset fun x hx ↦ mem_rootSet.2
      ⟨X_pow_sub_X_ne_zero (Nat.one_lt_pow (NeZero.ne N) hp.out.one_lt), by
        rw [map_sub, map_pow, aeval_X, mem_powFixedSubfield_iff.1 hx, sub_self]⟩
  exact hfin.to_subtype

/-- In an algebraically closed field `F` of characteristic `p`, the subfield of the elements `x`
with `x ^ p ^ N = x` has `p ^ N` elements, for `N ≠ 0`. -/
theorem natCard_powFixedSubfield [IsAlgClosed F] (N : ℕ) [NeZero N] :
    Nat.card (powFixedSubfield F p N) = p ^ N := by
  have h : (powFixedSubfield F p N : Set F) = {x | x ^ p ^ N = x} :=
    Set.ext fun _ ↦ mem_powFixedSubfield_iff
  refine (Nat.card_coe_set_eq (powFixedSubfield F p N : Set F)).trans ?_
  rw [h]
  exact ncard_setOf_pow_eq_self (Nat.one_lt_pow (NeZero.ne N) hp.out.one_lt)
    (dvd_pow_self p (NeZero.ne N))

variable (N0 : ℕ)

/-- The level fields increase with the level: for `s ≤ s'`, the elements of a field `F` of
characteristic `p` fixed by `x ↦ x ^ p ^ (N0 * p ^ s)` are fixed by `x ↦ x ^ p ^ (N0 * p ^ s')`
([Abrashkin 2010, §3][Abrashkin2010]). -/
theorem powFixedSubfield_mul_pow_le {s s' : ℕ} (h : s ≤ s') :
    powFixedSubfield F p (N0 * p ^ s) ≤ powFixedSubfield F p (N0 * p ^ s') :=
  powFixedSubfield_mono F p (mul_dvd_mul_left N0 (pow_dvd_pow p h))

/-- For `x` in the level field of level `s` of a field `F` of characteristic `p`, the power
`x ^ p ^ i` depends only on the class of `i` modulo `N0 * p ^ s`. -/
theorem pow_pow_eq_of_val_eq {s : ℕ} (x : powFixedSubfield F p (N0 * p ^ s)) {i j : ℕ}
    (h : (i : ZMod (N0 * p ^ s)) = j) : x ^ p ^ i = x ^ p ^ j := by
  have hx : x ^ p ^ (N0 * p ^ s) = x := Subtype.ext (mem_powFixedSubfield_iff.1 x.property)
  have key (i : ℕ) : x ^ p ^ i = x ^ p ^ (i % (N0 * p ^ s)) := by
    conv_lhs =>
      rw [← Nat.div_add_mod i (N0 * p ^ s), pow_add, pow_mul, pow_pow_mul_eq_self hx]
  rw [key i, key j, (ZMod.natCast_eq_natCast_iff' i j _).1 h]

/-- For `x` in the level field of level `s` of a field `F` of characteristic `p`, with `N0 ≠ 0`, the
power of `x` of exponent `p ^ (i : ZMod (N0 * p ^ s)).val` is `x ^ p ^ i`. -/
theorem pow_pow_val_cast [NeZero N0] {s : ℕ} (x : powFixedSubfield F p (N0 * p ^ s)) (i : ℕ) :
    x ^ p ^ (i : ZMod (N0 * p ^ s)).val = x ^ p ^ i :=
  pow_pow_eq_of_val_eq p N0 x (ZMod.natCast_zmod_val _)

end LevelField

/-! ## The reductions of the indices -/

section Reduction

variable (p N0 : ℕ)

/-- The reduction from `ZMod (N0 * p ^ s')` to `ZMod (N0 * p ^ s)`, for `s ≤ s'`. The arrays of
coefficients of level `s` are indexed by `ZMod (N0 * p ^ s)`, and the connecting morphism of the
paper from level `s'` to level `s` reduces the indices of the generators through this map
([Abrashkin 2010, §3.1][Abrashkin2010]). -/
def levelRed {s s' : ℕ} (h : s ≤ s') : ZMod (N0 * p ^ s') →+* ZMod (N0 * p ^ s) :=
  ZMod.castHom (mul_dvd_mul_left N0 (pow_dvd_pow p h)) _

/-- For `s ≤ s'`, the reduction `levelRed p N0 h` sends the class of a natural number to its
class. -/
theorem levelRed_natCast {s s' : ℕ} (h : s ≤ s') (m : ℕ) :
    levelRed p N0 h (m : ZMod (N0 * p ^ s')) = m :=
  map_natCast _ m

/-- For `s ≤ s'`, the reduction `levelRed p N0 h` sends the class of an integer to its class. -/
theorem levelRed_intCast {s s' : ℕ} (h : s ≤ s') (m : ℤ) :
    levelRed p N0 h (m : ZMod (N0 * p ^ s')) = m :=
  map_intCast _ m

/-- For `s ≤ s'` and a natural number `m`, the reduction `levelRed p N0 h` sends the class of
`-(m : ℤ)` to the class of `-(m : ℤ)`. -/
theorem levelRed_neg_natCast {s s' : ℕ} (h : s ≤ s') (m : ℕ) :
    levelRed p N0 h (-(m : ZMod (N0 * p ^ s'))) = -(m : ZMod (N0 * p ^ s)) := by
  rw [map_neg, map_natCast]

/-- The reductions compose: for `s ≤ s'` and `s' ≤ s''`, reducing from level `s''` to level `s'` and
then to level `s` is reducing from level `s''` to level `s`. -/
theorem levelRed_comp {s s' s'' : ℕ} (h₁ : s ≤ s') (h₂ : s' ≤ s'') :
    (levelRed p N0 h₁).comp (levelRed p N0 h₂) = levelRed p N0 (h₁.trans h₂) :=
  RingHom.ext_zmod _ _

variable [Fact p.Prime] [NeZero N0]

/-- For `p` prime, `N0 ≠ 0` and `s ≤ s'`, the representative `(levelRed p N0 h n).val` of the
reduction of `n` is the remainder of `n.val` modulo `N0 * p ^ s`. -/
theorem val_levelRed {s s' : ℕ} (h : s ≤ s') (n : ZMod (N0 * p ^ s')) :
    (levelRed p N0 h n).val = n.val % (N0 * p ^ s) := by
  rw [levelRed, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]

/-- Let `p` be prime, `N0 ≠ 0`, `s ≤ s'` and `m < N0 * p ^ s`. An index `n'` of level `s'` that
reduces to the class of `-(m : ℤ)` at level `s`, and is not the class of `-(m : ℤ)` at level `s'`,
has `N0 * p ^ s ≤ (-n').val`: the other points of the fiber of the reduction above the class of
`-(m : ℤ)` are far from `0`. -/
theorem le_val_neg_of_levelRed_eq {s s' : ℕ} (h : s ≤ s') {m : ℕ} (hm : m < N0 * p ^ s)
    {n' : ZMod (N0 * p ^ s')} (hn' : levelRed p N0 h n' = -(m : ZMod (N0 * p ^ s)))
    (hne : n' ≠ -(m : ZMod (N0 * p ^ s'))) : N0 * p ^ s ≤ (-n').val := by
  by_contra hlt
  have h1 : (levelRed p N0 h (-n')).val = m := by
    rw [map_neg, hn', neg_neg, ZMod.val_cast_of_lt hm]
  rw [val_levelRed, Nat.mod_eq_of_lt (not_le.1 hlt)] at h1
  refine hne ?_
  rw [← h1, ZMod.natCast_zmod_val, neg_neg]

end Reduction

/-! ## The quotients of the levels and the transposed connecting maps -/

section Level

variable {Ω : Type*} [Field Ω] (p : ℕ) [hp : Fact p.Prime] [CharP Ω p] (N0 : ℕ)

variable (Ω) in
/-- The quotient of the Laurent series over the level field `powFixedSubfield Ω p (N0 * p ^ s)` by
the sum of the image of the Artin–Schreier map and the power series. The unramified extension of
degree `p ^ s` of a field of Laurent series over the field with `p ^ N0` elements is a field of
Laurent series over the level field, and this quotient is the dual of the abelianized inertia group
modulo `p` of the maximal `p`-extension of that extension, the group $M_{K_s}$ of the paper
([Abrashkin 2010, §3.1][Abrashkin2010]). -/
abbrev levelSpace (s : ℕ) : Type _ :=
  ArtinSchreierPolarQuotient (powFixedSubfield Ω p (N0 * p ^ s))⸨X⸩ p
    (integralPart (powFixedSubfield Ω p (N0 * p ^ s)))

/-- The additive map from the quotient of level `s` to the quotient of level `s'`, for `s ≤ s'`,
induced by the inclusion of the level fields: it sends the class of a Laurent series to the class of
the same series. For `s' = s + 1` it is the transpose of the connecting morphism $j_s$ of the paper,
from the abelianized inertia group modulo `p` of level `s + 1` to that of level `s`
([Abrashkin 2010, §3.1][Abrashkin2010]). -/
def levelIncl {s s' : ℕ} (h : s ≤ s') : levelSpace Ω p N0 s →+ levelSpace Ω p N0 s' :=
  polarQuotientMap p (Subfield.inclusion (powFixedSubfield_mul_pow_le (F := Ω) p N0 h))

/-- For `s ≤ s'`, the map `levelIncl p N0 h` sends the class of a Laurent series `z` over the level
field of level `s` to the class of `z`, read over the level field of level `s'`. -/
@[simp]
theorem levelIncl_mk {s s' : ℕ} (h : s ≤ s') (z : (powFixedSubfield Ω p (N0 * p ^ s))⸨X⸩) :
    levelIncl p N0 h (ArtinSchreierPolarQuotient.mk p (integralPart _) z) =
      ArtinSchreierPolarQuotient.mk p (integralPart _) (HahnSeries.mapRingHom
        (Subfield.inclusion (powFixedSubfield_mul_pow_le (F := Ω) p N0 h)) z) :=
  rfl

variable [NeZero N0]

/-- For `N0 ≠ 0` and `s ≤ s'`, the map `levelIncl p N0 h` preserves the coordinates: the coordinate
of index `a` of the image of `v` and that of `v` are the same element of `Ω`. -/
@[simp]
theorem polarQuotientCoord_levelIncl {s s' : ℕ} (h : s ≤ s') (a : PrimeToPNat p)
    (v : levelSpace Ω p N0 s) :
    ((polarQuotientCoord p a (levelIncl p N0 h v) : powFixedSubfield Ω p (N0 * p ^ s')) : Ω) =
      (polarQuotientCoord p a v : powFixedSubfield Ω p (N0 * p ^ s)) := by
  rw [polarQuotientCoord_apply, levelIncl, polarQuotientEquiv_symm_polarQuotientMap,
    Finsupp.mapRange_apply]
  rfl

/-- For `N0 ≠ 0` and `s ≤ s'`, the map `levelIncl p N0 h` sends the class of the monomial
`HahnSeries.single (-(b : ℤ)) x` to the class of the same monomial, with `x` read in the level field
of level `s'`. -/
@[simp]
theorem levelIncl_monomial {s s' : ℕ} (h : s ≤ s') (b : PrimeToPNat p)
    (x : powFixedSubfield Ω p (N0 * p ^ s)) :
    levelIncl p N0 h (polarQuotientMonomial p b x) = polarQuotientMonomial p b
      (Subfield.inclusion (powFixedSubfield_mul_pow_le (F := Ω) p N0 h) x) := by
  refine polarQuotientCoord_injective p fun a ↦ Subtype.ext ?_
  rw [polarQuotientCoord_levelIncl, polarQuotientCoord_monomial, polarQuotientCoord_monomial]
  split_ifs <;> rfl

/-- For `N0 ≠ 0` and `s ≤ s'`, the map `levelIncl p N0 h` is injective. -/
theorem levelIncl_injective {s s' : ℕ} (h : s ≤ s') :
    Function.Injective (levelIncl (Ω := Ω) p N0 h) :=
  polarQuotientMap_injective p _

/-- For `N0 ≠ 0`, the map `levelIncl p N0 (le_refl s)` from the quotient of level `s` to itself is
the identity. -/
theorem levelIncl_refl (s : ℕ) :
    levelIncl p N0 (le_refl s) = AddMonoidHom.id (levelSpace Ω p N0 s) := by
  refine AddMonoidHom.ext fun v ↦ polarQuotientCoord_injective p fun a ↦ Subtype.ext ?_
  rw [polarQuotientCoord_levelIncl, AddMonoidHom.id_apply]

/-- The maps between the quotients of the levels compose: for `N0 ≠ 0`, `s ≤ s'` and `s' ≤ s''`, the
map from level `s` to level `s''` is the composite of the maps from level `s` to level `s'` and from
level `s'` to level `s''`. -/
theorem levelIncl_trans {s s' s'' : ℕ} (h₁ : s ≤ s') (h₂ : s' ≤ s'') :
    levelIncl (Ω := Ω) p N0 (h₁.trans h₂) = (levelIncl p N0 h₂).comp (levelIncl p N0 h₁) := by
  refine AddMonoidHom.ext fun v ↦ polarQuotientCoord_injective p fun a ↦ Subtype.ext ?_
  rw [AddMonoidHom.comp_apply, polarQuotientCoord_levelIncl, polarQuotientCoord_levelIncl,
    polarQuotientCoord_levelIncl]

/-! ## The level at infinity -/

section Infinity

variable (kp : Subfield Ω) [PerfectRing kp p]
  (hkp : ∀ s, powFixedSubfield Ω p (N0 * p ^ s) ≤ kp)

/-- The additive map from the quotient of level `s` to the quotient of the Laurent series over a
subfield `kp` of `Ω` that contains every level field, induced by the inclusion of the level field in
`kp`: it sends the class of a Laurent series to the class of the same series. When `kp` is the union
of the level fields, it is the transpose of the projection from the inverse limit of the abelianized
inertia groups modulo `p` of the levels, the group $M_{K_{ur}}$ of the paper, to that of level `s`
([Abrashkin 2010, §3.1][Abrashkin2010]). -/
def levelToInf (s : ℕ) :
    levelSpace Ω p N0 s →+ ArtinSchreierPolarQuotient kp⸨X⸩ p (integralPart kp) :=
  polarQuotientMap p (Subfield.inclusion (hkp s))

omit [NeZero N0] [PerfectRing kp p] in
/-- For a subfield `kp` of `Ω` that contains every level field, the map `levelToInf p N0 kp hkp s`
sends the class of a Laurent series `z` over the level field of level `s` to the class of `z`, read
over `kp`. -/
@[simp]
theorem levelToInf_mk (s : ℕ) (z : (powFixedSubfield Ω p (N0 * p ^ s))⸨X⸩) :
    levelToInf p N0 kp hkp s (ArtinSchreierPolarQuotient.mk p (integralPart _) z) =
      ArtinSchreierPolarQuotient.mk p (integralPart kp)
        (HahnSeries.mapRingHom (Subfield.inclusion (hkp s)) z) :=
  rfl

/-- For `N0 ≠ 0` and a perfect subfield `kp` of `Ω` that contains every level field, the map
`levelToInf p N0 kp hkp s` preserves the coordinates: the coordinate of index `a` of the image of
`v` is that of `v`, read in `kp`. -/
@[simp]
theorem polarQuotientCoord_levelToInf (s : ℕ) (a : PrimeToPNat p) (v : levelSpace Ω p N0 s) :
    polarQuotientCoord p a (levelToInf p N0 kp hkp s v) =
      Subfield.inclusion (hkp s) (polarQuotientCoord p a v) := by
  rw [polarQuotientCoord_apply, levelToInf, polarQuotientEquiv_symm_polarQuotientMap,
    Finsupp.mapRange_apply]
  rfl

/-- For `N0 ≠ 0` and a perfect subfield `kp` of `Ω` that contains every level field, the map
`levelToInf p N0 kp hkp s` sends the class of the monomial `HahnSeries.single (-(b : ℤ)) x` to the
class of the same monomial, with `x` read in `kp`. -/
@[simp]
theorem levelToInf_monomial (s : ℕ) (b : PrimeToPNat p) (x : powFixedSubfield Ω p (N0 * p ^ s)) :
    levelToInf p N0 kp hkp s (polarQuotientMonomial p b x) =
      polarQuotientMonomial p b (Subfield.inclusion (hkp s) x) := by
  refine polarQuotientCoord_injective p fun a ↦ ?_
  rw [polarQuotientCoord_levelToInf, polarQuotientCoord_monomial, polarQuotientCoord_monomial]
  split_ifs
  · rfl
  · exact map_zero _

/-- For `N0 ≠ 0` and a perfect subfield `kp` of `Ω` that contains every level field, the map
`levelToInf p N0 kp hkp s` is injective. -/
theorem levelToInf_injective (s : ℕ) : Function.Injective (levelToInf p N0 kp hkp s) :=
  polarQuotientMap_injective p _

/-- For `N0 ≠ 0`, a perfect subfield `kp` of `Ω` that contains every level field and `s ≤ s'`, the
map from the quotient of level `s` to the quotient over `kp` is the composite of `levelIncl p N0 h`
with the map from the quotient of level `s'`. -/
theorem levelToInf_comp_levelIncl {s s' : ℕ} (h : s ≤ s') :
    (levelToInf p N0 kp hkp s').comp (levelIncl p N0 h) = levelToInf p N0 kp hkp s := by
  refine AddMonoidHom.ext fun v ↦ polarQuotientCoord_injective p fun a ↦ Subtype.ext ?_
  rw [AddMonoidHom.comp_apply, polarQuotientCoord_levelToInf, polarQuotientCoord_levelToInf]
  exact polarQuotientCoord_levelIncl p N0 h a v

/-- The additive map from the quotient of level `s` to a subfield `kp` of `Ω` that contains every
level field, for `N0 ≠ 0`, which sends a class to the `p ^ n.val`-th power of its coordinate of
index `a`. It is the free generator $D^{(s)}_{an}$ of the abelianized inertia group modulo `p` of
level `s`, with scalars extended to `kp`, as a linear form on the quotient of level `s`
([Abrashkin 2010, §3.1][Abrashkin2010]). -/
def levelGen (s : ℕ) (a : PrimeToPNat p) (n : ZMod (N0 * p ^ s)) : levelSpace Ω p N0 s →+ kp :=
  ((iterateFrobenius kp p n.val).comp (Subfield.inclusion (hkp s))).toAddMonoidHom.comp
    (polarQuotientCoord p a)

omit [PerfectRing kp p] in
/-- For `N0 ≠ 0` and a subfield `kp` of `Ω` that contains every level field,
`levelGen p N0 kp hkp s a n` sends `v` to the `p ^ n.val`-th power of its coordinate of index `a`,
read in `kp`. -/
theorem levelGen_apply (s : ℕ) (a : PrimeToPNat p) (n : ZMod (N0 * p ^ s))
    (v : levelSpace Ω p N0 s) :
    levelGen p N0 kp hkp s a n v =
      Subfield.inclusion (hkp s) (polarQuotientCoord p a v) ^ p ^ n.val :=
  rfl

omit [PerfectRing kp p] in
/-- For `N0 ≠ 0`, a subfield `kp` of `Ω` that contains every level field, `s ≤ s'` and an index `n'`
of level `s'`, the composite of `levelGen p N0 kp hkp s' a n'` with `levelIncl p N0 h` is
`levelGen p N0 kp hkp s a (levelRed p N0 h n')`: the connecting morphism of the paper sends the
generator of indices `a` and `n'` of level `s'` to the generator of level `s` of indices `a` and the
reduction of `n'` ([Abrashkin 2010, Prop. 1.3][Abrashkin2010]). -/
theorem levelGen_comp_levelIncl {s s' : ℕ} (h : s ≤ s') (a : PrimeToPNat p)
    (n' : ZMod (N0 * p ^ s')) :
    (levelGen p N0 kp hkp s' a n').comp (levelIncl p N0 h) =
      levelGen p N0 kp hkp s a (levelRed p N0 h n') := by
  refine AddMonoidHom.ext fun v ↦ Subtype.ext ?_
  rw [AddMonoidHom.comp_apply, levelGen_apply, levelGen_apply, val_levelRed,
    SubmonoidClass.coe_pow, SubmonoidClass.coe_pow]
  exact (congrArg (· ^ p ^ n'.val) (polarQuotientCoord_levelIncl p N0 h a v)).trans
    (congrArg Subtype.val (pow_pow_eq_of_val_eq p N0 (polarQuotientCoord p a v)
      (ZMod.natCast_mod n'.val (N0 * p ^ s)).symm))

end Infinity

/-! ## The arrays of coefficients of the levels -/

variable [IsAlgClosed Ω]

/-- The array of coefficients of a `ZMod p`-linear endomorphism `φ` of the quotient of level `s`,
for an algebraically closed field `Ω` and `N0 ≠ 0`: the coefficient of `fun y ↦ y ^ p ^ n.val` in
the expansion, in the powers of the Frobenius of the level field, of the map that sends `y` to the
coordinate of index `a` of `φ (polarQuotientMonomial p b y)`. It is
`LocalFieldReconstruction.artinSchreierCoeff` for the level field, which has `p ^ (N0 * p ^ s)`
elements. For the transpose `φ` of a continuous morphism f between the abelianized inertia groups
modulo `p` of level `s` of two fields, these are the coefficients $\alpha_{abn} (f)$ of the paper
([Abrashkin 2010, §§2.3, 3.1][Abrashkin2010]). -/
def levelCoeff {s : ℕ} (φ : levelSpace Ω p N0 s →ₗ[ZMod p] levelSpace Ω p N0 s)
    (a b : PrimeToPNat p) (n : ZMod (N0 * p ^ s)) : powFixedSubfield Ω p (N0 * p ^ s) :=
  letI := ZMod.algebra (powFixedSubfield Ω p (N0 * p ^ s)) p
  artinSchreierCoeff p (natCard_powFixedSubfield p (N0 * p ^ s)) φ a b n

/-- For an endomorphism `φ` of the quotient of level `s`, with `Ω` algebraically closed and
`N0 ≠ 0`, the coordinate of index `a` of the image under `φ` of the class of
`HahnSeries.single (-(b : ℤ)) y` is the sum of the `levelCoeff p N0 φ a b n * y ^ p ^ n.val` over
`n : ZMod (N0 * p ^ s)`. -/
theorem levelCoeff_spec {s : ℕ} (φ : levelSpace Ω p N0 s →ₗ[ZMod p] levelSpace Ω p N0 s)
    (a b : PrimeToPNat p) (y : powFixedSubfield Ω p (N0 * p ^ s)) :
    polarQuotientCoord p a (φ (polarQuotientMonomial p b y)) =
      ∑ n : ZMod (N0 * p ^ s), levelCoeff p N0 φ a b n * y ^ p ^ n.val := by
  let := ZMod.algebra (powFixedSubfield Ω p (N0 * p ^ s)) p
  exact polarQuotientCoord_apply_monomial p (natCard_powFixedSubfield p (N0 * p ^ s)) φ a b y

/-- The coefficients of the array of an endomorphism `φ` of the quotient of level `s` are unique,
for `Ω` algebraically closed and `N0 ≠ 0`: if the coordinate of index `a` of the image under `φ` of
the class of `HahnSeries.single (-(b : ℤ)) y` is the sum of the `c n * y ^ p ^ n.val` over
`n : ZMod (N0 * p ^ s)` for every `y` in the level field, then `levelCoeff p N0 φ a b n = c n`. -/
theorem levelCoeff_eq_of_forall {s : ℕ} {φ : levelSpace Ω p N0 s →ₗ[ZMod p] levelSpace Ω p N0 s}
    {a b : PrimeToPNat p} (c : ZMod (N0 * p ^ s) → powFixedSubfield Ω p (N0 * p ^ s))
    (h : ∀ y, polarQuotientCoord p a (φ (polarQuotientMonomial p b y)) =
      ∑ n, c n * y ^ p ^ n.val) (n : ZMod (N0 * p ^ s)) : levelCoeff p N0 φ a b n = c n := by
  let := ZMod.algebra (powFixedSubfield Ω p (N0 * p ^ s)) p
  exact artinSchreierCoeff_eq_of_forall p (natCard_powFixedSubfield p (N0 * p ^ s)) c h n

/-! ## Dedekind independence at a level -/

open Polynomial in
/-- In a finite field `k`, the powers of exponents `m < n` take different values at some element
when `n` is less than the number of elements of `k`. -/
private theorem exists_pow_ne_pow {k : Type*} [Field k] [Finite k] {m n : ℕ} (hmn : m < n)
    (hn : n < Nat.card k) : ∃ x : k, x ^ m ≠ x ^ n := by
  have := Fintype.ofFinite k
  by_contra hall
  have hdeg : (X ^ n - X ^ m : k[X]).natDegree = n := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rwa [natDegree_X_pow, natDegree_X_pow]),
      natDegree_X_pow]
  have hP : (X ^ n - X ^ m : k[X]) ≠ 0 := ne_zero_of_natDegree_gt (n := m) (by rwa [hdeg])
  have hroots : (Finset.univ : Finset k).val ⊆ (X ^ n - X ^ m : k[X]).roots := fun x _ ↦ by
    rw [mem_roots hP, IsRoot.def, eval_sub, eval_pow, eval_pow, eval_X, sub_eq_zero]
    exact (not_not.1 (not_exists.1 hall x)).symm
  have hcard := card_le_degree_of_subset_roots hroots
  rw [hdeg, Finset.card_univ, ← Nat.card_eq_fintype_card] at hcard
  exact hn.not_ge hcard

/-- For an algebraically closed field `Ω` and `N0 ≠ 0`, the powers of the Frobenius of index
`n : ZMod (N0 * p ^ s)` of the level field of level `s` are pairwise distinct maps. -/
theorem injective_pow_pow_val {s : ℕ} :
    Function.Injective fun (n : ZMod (N0 * p ^ s)) (x : powFixedSubfield Ω p (N0 * p ^ s)) ↦
      x ^ p ^ n.val := by
  intro m n hmn
  by_contra hne
  have key (i j : ZMod (N0 * p ^ s)) (hij : i.val < j.val) :
      ∃ x : powFixedSubfield Ω p (N0 * p ^ s), x ^ p ^ i.val ≠ x ^ p ^ j.val :=
    exists_pow_ne_pow (Nat.pow_lt_pow_right hp.out.one_lt hij) <| by
      rw [natCard_powFixedSubfield]
      exact Nat.pow_lt_pow_right hp.out.one_lt j.val_lt
  have hval : m.val ≠ n.val := fun hval ↦ hne (ZMod.val_injective _ hval)
  rcases hval.lt_or_gt with h | h
  · obtain ⟨x, hx⟩ := key m n h
    exact hx (congrFun hmn x)
  · obtain ⟨x, hx⟩ := key n m h
    exact hx (congrFun hmn x).symm

/-- **Dedekind's lemma** at a level: for an algebraically closed field `Ω`, `N0 ≠ 0` and a ring
homomorphism `ι` from the level field of level `s` to a field `L`, the maps
`fun x ↦ ι x ^ p ^ n.val`, for `n : ZMod (N0 * p ^ s)`, are linearly independent over `L`. If the
sum of the `c n * ι x ^ p ^ n.val` vanishes for every `x`, then `c = 0`. It makes the coefficients
of an expansion in the powers of the Frobenius unique, with coefficients in any field that contains
the level field. -/
theorem eq_zero_of_forall_sum_pow_pow {s : ℕ} {L : Type*} [Field L]
    (ι : powFixedSubfield Ω p (N0 * p ^ s) →+* L) (c : ZMod (N0 * p ^ s) → L)
    (h : ∀ x, ∑ n, c n * ι x ^ p ^ n.val = 0) : c = 0 := by
  let χ (n : ZMod (N0 * p ^ s)) : powFixedSubfield Ω p (N0 * p ^ s) →* L :=
    (powMonoidHom (p ^ n.val)).comp ι.toMonoidHom
  have hχ : Function.Injective χ := fun m n hmn ↦ injective_pow_pow_val p N0 <|
    funext fun x ↦ ι.injective <| by
      rw [map_pow, map_pow]
      exact DFunLike.congr_fun hmn x
  have hli := (linearIndependent_monoidHom (powFixedSubfield Ω p (N0 * p ^ s)) L).comp χ hχ
  refine funext fun n ↦ Fintype.linearIndependent_iff.1 hli c (funext fun x ↦ ?_) n
  rw [Finset.sum_apply]
  exact h x

/-! ## The compatibility of the arrays of two levels -/

/-- Let `Ω` be algebraically closed, `N0 ≠ 0` and `s ≤ s'`, and let `φ` and `φ'` be `ZMod p`-linear
endomorphisms of the quotients of level `s` and `s'` with
`φ' (levelIncl p N0 h v) = levelIncl p N0 h (φ v)` for every `v`. Then the coefficient of index `n`
of the array of `φ` is the sum, in `Ω`, of the coefficients of index `n'` of the array of `φ'` over
the `n'` with `levelRed p N0 h n' = n`. The paper states this compatibility for the morphisms
induced by a change of uniformizer; it holds for every such pair
([Abrashkin 2010, §3.1][Abrashkin2010]). -/
theorem levelCoeff_eq_sum_of_comp {s s' : ℕ} (h : s ≤ s')
    (φ : levelSpace Ω p N0 s →ₗ[ZMod p] levelSpace Ω p N0 s)
    (φ' : levelSpace Ω p N0 s' →ₗ[ZMod p] levelSpace Ω p N0 s')
    (hφ : ∀ v, φ' (levelIncl p N0 h v) = levelIncl p N0 h (φ v)) (a b : PrimeToPNat p)
    (n : ZMod (N0 * p ^ s)) :
    (levelCoeff p N0 φ a b n : Ω) =
      ∑ n' ∈ Finset.univ.filter (fun n' ↦ levelRed p N0 h n' = n),
        (levelCoeff p N0 φ' a b n' : Ω) := by
  have key : (fun n ↦ ∑ n' ∈ Finset.univ.filter (fun n' ↦ levelRed p N0 h n' = n),
      (levelCoeff p N0 φ' a b n' : Ω) - (levelCoeff p N0 φ a b n : Ω)) = 0 := by
    refine eq_zero_of_forall_sum_pow_pow p N0 (powFixedSubfield Ω p (N0 * p ^ s)).subtype _
      fun y ↦ ?_
    have hy (n' : ZMod (N0 * p ^ s')) :
        (y : Ω) ^ p ^ n'.val = (y : Ω) ^ p ^ (levelRed p N0 h n').val :=
      congrArg Subtype.val (pow_pow_eq_of_val_eq p N0 y
        (by rw [val_levelRed, ZMod.natCast_mod]))
    have hsum : ∑ n', (levelCoeff p N0 φ' a b n' : Ω) * (y : Ω) ^ p ^ n'.val =
        ∑ n, (levelCoeff p N0 φ a b n : Ω) * (y : Ω) ^ p ^ n.val := by
      have := congrArg (fun v ↦ Subtype.val (polarQuotientCoord p a v))
        (hφ (polarQuotientMonomial p b y))
      simp only [polarQuotientCoord_levelIncl, levelIncl_monomial, levelCoeff_spec,
        AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow] at this
      exact this
    simp only [Subfield.coe_subtype, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [← hsum, sub_eq_zero, ← Finset.sum_fiberwise Finset.univ (levelRed p N0 h)]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun n' hn' ↦ ?_
    rw [hy, (Finset.mem_filter.1 hn').2]
  exact (sub_eq_zero.1 (congrFun key n)).symm

end Level

end LocalFieldReconstruction
