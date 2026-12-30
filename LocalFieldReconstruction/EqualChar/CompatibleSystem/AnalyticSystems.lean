module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.CompatibleSystem.SpecialSystems
public import LocalFieldReconstruction.EqualChar.CompatibleSystem.RestrictionCoeff
public import LocalFieldReconstruction.EqualChar.ArtinSchreier.AdmissibleNormalization

/-!
# Analytic systems and Frobenius systems on the levels of the unramified tower

Let `Ω` be an algebraically closed field of characteristic `p`, let `N0` be a positive integer, and
let `levelSpace Ω p N0 s` be the quotient attached to the level `s` of the tower of the unramified
`p`-extensions of a field of Laurent series over the field with `p ^ N0` elements. This file
constructs the compatible systems of endomorphisms of these quotients that come from field
isomorphisms of the levels, and determines which of them are special
([Abrashkin 2010, §3.5][Abrashkin2010]).

A formal coordinate `ψ` over the level field of level `0` is a formal coordinate over every level
field, and the automorphism of the field of Laurent series over the level field of level `s` that
fixes the constants and sends the variable to `ψ` acts on the abelianized inertia group modulo `p`
of that level. The transposes of these actions form the compatible system `analyticSystem ψ`. It is
the system $\eta^*_{K K'}$ of the paper, for the field isomorphism, the paper's $\eta$, that is the
identity on the residue field and sends the uniformizer of its source to the series `ψ` in the
uniformizer of its target. This system is special. Over a perfect subfield `kp` of `Ω` that contains
every level field, its limit map on the module of special coefficients is the restriction along the
compositional inverse of `ψ`, which the residue map `piInf p` intertwines with the action of this
isomorphism on the differentials. Its limit coefficients of index `0`, the coefficients of its
analytic part, are the analytic coefficients of `ψ`.

The powers of the automorphism that is the Frobenius on the constants and fixes the variable give
the compatible systems `frobeniusSystem n hn`, one for each family `n` of classes `n s` modulo
`N0 * p ^ s` such that the reduction of `n (s + 1)` is `n s` for every `s`: the endomorphism of
level `s` is `frobeniusDual p (n s).val`. Such a system is special if and only if every `n s` is
zero, and so is its composite with an analytic system. On the classes that come from a level, the
action of a family of special coefficients composed with `frobeniusDual p x` is the action of the
family shifted by `x`.

## Main definitions

* `LocalFieldReconstruction.CompatibleSystem.analyticSystem`: the compatible system of a formal
  coordinate over the level field of level `0`.
* `LocalFieldReconstruction.CompatibleSystem.frobeniusSystem`,
  `LocalFieldReconstruction.CompatibleSystem.frobeniusSystemNat`: the compatible system of the
  powers of the Frobenius of the constants, for a compatible family of exponents and for a natural
  number.

## Main statements

* `LocalFieldReconstruction.CompatibleSystem.isSpecial_analyticSystem`: an analytic system is
  special.
* `LocalFieldReconstruction.CompatibleSystem.specialMap_analyticSystem`,
  `LocalFieldReconstruction.CompatibleSystem.piInf_specialMap_analyticSystem`: the limit map of an
  analytic system is the restriction along the inverse coordinate, and the residue map intertwines
  it with the action of the coordinate on the differentials.
* `LocalFieldReconstruction.CompatibleSystem.infCoeff_analyticSystem_zero`: the limit coefficients
  of index `0` of an analytic system are the analytic coefficients of the coordinate.
* `LocalFieldReconstruction.CompatibleSystem.isSpecial_frobeniusSystem_iff`: a Frobenius system is
  special if and only if its exponents vanish.
* `LocalFieldReconstruction.CompatibleSystem.isSpecial_comp_frobeniusSystem_iff`: the composite of
  an analytic system and a Frobenius system is special if and only if the exponents vanish.
* `LocalFieldReconstruction.CompatibleSystem.evalPolar_twistInt_levelToInf`: on the classes that
  come from a level, `frobeniusDual p x` is the transpose of the shift `twistInt p (x : ℤ)` of the
  special coefficients.

## Implementation notes

* A system is a family of transposes, as in `LocalFieldReconstruction.CompatibleSystem`: the map of
  level `s` of `analyticSystem ψ` is `substDual p` of `ψ` read over the level field of level `s`,
  and that of `frobeniusSystem n hn` is `frobeniusDual p (n s).val`. Transposition reverses
  composites, so that `(analyticSystem ψ).comp (frobeniusSystem n hn)` is the system of the field
  isomorphisms of the levels that apply the isomorphism of coordinate `ψ` first and then a power of
  the Frobenius of the second field.
* The paper asserts that the system of the Frobenius is not admissible because its limit coincides
  with the Cartier operator and is therefore not linear over the residue field of the maximal
  `p`-extension. This reason is not correct. On the special coefficients over `kp` the limit of the
  `x`-th power is the shift `twistInt p (x : ℤ)`, which is `kp`-linear, by
  `LocalFieldReconstruction.CompatibleSystem.evalPolar_twistInt_levelToInf`. What fails is the
  admissibility of the levels: the coefficient of indices `1`, `1` and `-n s` of
  `frobeniusDual p (n s).val` is `1`, and admissibility below `2` at level `s` requires it to vanish
  when `n s ≠ 0`. This is the proof formalized here.
* The paper states the criterion for the composites for any compatible system of field isomorphisms
  of the levels, each written as an isomorphism that is the identity on the residue field followed
  by a power of the Frobenius. Here the first factors are the extensions to the levels of one
  isomorphism of level `0`. The compatibility of the system forces this, by a comparison of the
  images of the constants and of the uniformizer at two consecutive levels, which is not formalized.
* The paper deduces the criterion for the composites from the one for the Frobenius systems without
  an argument. The argument formalized here is that the special systems are closed under composition
  and under inverses.
* In the namespace `LocalFieldReconstruction.CompatibleSystem` the variables `Ω`, `p` and `N0` are
  implicit, and the subfield `kp` and the hypothesis `hkp` are explicit and come first, as in
  `LocalFieldReconstruction.CompatibleSystem.specialMap`. Nothing determines `Ω` in
  `frobeniusSystem n hn` but the expected type.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

open Filter
open scoped LaurentSeries PowerSeries

namespace LocalFieldReconstruction

namespace CompatibleSystem

/-- Applying a homomorphism of fields `g` to the coefficients commutes with the substitution of the
compositional inverse of a formal coordinate: for a formal coordinate `ψ` over `K` and homomorphisms
of fields `f` from `K` to `L` and `g` from `L` to `M` with composite `h`, the image under `g` of the
substitution of the inverse of `ψ` read over `L` is the substitution of the inverse of `ψ` read over
`M`. -/
private theorem mapRingHom_substAlgEquiv_inv_map {K L M : Type*} [Field K] [Field L] [Field M]
    (f : K →+* L) (g : L →+* M) (h : K →+* M) (hgf : g.comp f = h)
    (ψ : TauCeti.FormalCoordinate K) (z : L⸨X⸩) :
    HahnSeries.mapRingHom g
        ((TauCeti.LaurentSeries.substAlgEquiv (TauCeti.FormalCoordinate.map f ψ)⁻¹).toRingEquiv z) =
      (TauCeti.LaurentSeries.substAlgEquiv (TauCeti.FormalCoordinate.map h ψ)⁻¹).toRingEquiv
        (HahnSeries.mapRingHom g z) := by
  subst hgf
  rw [AlgEquiv.coe_toRingEquiv, AlgEquiv.coe_toRingEquiv,
    TauCeti.LaurentSeries.mapRingHom_substAlgEquiv, map_inv, TauCeti.FormalCoordinate.map_comp]

variable {Ω : Type*} [Field Ω] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p] {N0 : ℕ} [NeZero N0]

/-- For `N0 ≠ 0`, a perfect subfield `L` of `Ω` that contains the level field of level `s`, and
natural numbers `x`, `x'` with the same class modulo `N0 * p ^ s`, the inverse of the `x'`-th power
of the Frobenius of `L` sends an element `c` of the level field, read in `L`, to the image of `c`
under the inverse of the `x`-th power of the Frobenius of the level field. -/
private theorem iterateFrobeniusEquiv_symm_inclusion {s : ℕ} {L : Subfield Ω} [PerfectRing L p]
    (hL : powFixedSubfield Ω p (N0 * p ^ s) ≤ L) {x x' : ℕ}
    (h : (x' : ZMod (N0 * p ^ s)) = x) (c : powFixedSubfield Ω p (N0 * p ^ s)) :
    (iterateFrobeniusEquiv L p x').symm (Subfield.inclusion hL c) = Subfield.inclusion hL
      ((iterateFrobeniusEquiv (powFixedSubfield Ω p (N0 * p ^ s)) p x).symm c) := by
  -- a homomorphism of perfect rings commutes with the inverses of the powers of the Frobenius
  have hx : Subfield.inclusion hL ((iterateFrobeniusEquiv _ p x).symm c) =
      (iterateFrobeniusEquiv L p x).symm (Subfield.inclusion hL c) :=
    (iterateFrobeniusEquiv L p x).injective <| by
      rw [RingEquiv.apply_symm_apply, iterateFrobeniusEquiv_def, ← map_pow,
        ← iterateFrobeniusEquiv_def, RingEquiv.apply_symm_apply]
  rw [hx, ← frobeniusZPow_neg_natCast_eq, ← frobeniusZPow_neg_natCast_eq]
  exact frobeniusZPow_eq_of_pow_eq p (N := N0 * p ^ s)
    (Subtype.ext (mem_powFixedSubfield_iff.1 c.property))
    (by rw [Int.cast_neg, Int.cast_neg, Int.cast_natCast, Int.cast_natCast, h])

/-! ## Analytic systems -/

/-- The analytic system of a formal coordinate `ψ` over the level field of level `0`, for `N0 ≠ 0`:
the compatible system whose endomorphism of level `s` is `substDual p` of `ψ` read over the level
field of level `s`. This endomorphism is the transpose of the action, on the abelianized inertia
group modulo `p`, of the automorphism of the Laurent series over the level field of level `s` that
fixes the constants and sends the variable to `ψ`. It is the compatible system $\eta^*_{K K'}$ of
the paper, for the field isomorphism that is the identity on the residue field and sends the
uniformizer of its source to the series `ψ` in the uniformizer of its target, extended to the levels
([Abrashkin 2010, §3.5][Abrashkin2010]). -/
def analyticSystem (ψ : TauCeti.FormalCoordinate (powFixedSubfield Ω p (N0 * p ^ 0))) :
    CompatibleSystem Ω p N0 where
  toLinearMap s := (substDual p (TauCeti.FormalCoordinate.map
    (Subfield.inclusion (powFixedSubfield_mul_pow_le (F := Ω) p N0 (Nat.zero_le s))) ψ) :
      levelSpace Ω p N0 s ≃ₗ[ZMod p] levelSpace Ω p N0 s)
  map_levelIncl s v := ArtinSchreierPolarQuotient.induction_on p v fun z ↦ by
    rw [LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, levelIncl_mk, substDual,
      substDual, polarAut_mk,
      polarAut_mk, levelIncl_mk, mapRingHom_substAlgEquiv_inv_map _ _
        (Subfield.inclusion (powFixedSubfield_mul_pow_le p N0 (Nat.zero_le (s + 1)))) rfl]

/-- For `N0 ≠ 0`, the endomorphism of level `s` of `analyticSystem ψ` is `substDual p` of the formal
coordinate `ψ` read over the level field of level `s`. -/
@[simp]
theorem analyticSystem_toLinearMap
    (ψ : TauCeti.FormalCoordinate (powFixedSubfield Ω p (N0 * p ^ 0))) (s : ℕ) :
    (analyticSystem ψ).toLinearMap s = (substDual p (TauCeti.FormalCoordinate.map
      (Subfield.inclusion (powFixedSubfield_mul_pow_le (F := Ω) p N0 (Nat.zero_le s))) ψ) :
        levelSpace Ω p N0 s ≃ₗ[ZMod p] levelSpace Ω p N0 s) :=
  rfl

/-- For `N0 ≠ 0`, the analytic system of a product of formal coordinates over the level field of
level `0` is the composite of their analytic systems, in the same order. -/
theorem analyticSystem_mul
    (ψ₁ ψ₂ : TauCeti.FormalCoordinate (powFixedSubfield Ω p (N0 * p ^ 0))) :
    analyticSystem (ψ₁ * ψ₂) = (analyticSystem ψ₁).comp (analyticSystem ψ₂) :=
  CompatibleSystem.ext fun s ↦ by
    rw [comp_toLinearMap, analyticSystem_toLinearMap, map_mul, substDual_mul]
    rfl

/-- For an algebraically closed field `Ω`, `N0 ≠ 0` and a formal coordinate `ψ` over the level field
of level `0`, the analytic system of `ψ` is special: each of its maps is admissible, injective, and
preserves the pole filtration. The paper deduces this from the admissibility of the levels and its
characterization of the special admissible systems by their coefficients; this characterization
needs the two other properties as well ([Abrashkin 2010, §3.5][Abrashkin2010]). -/
theorem isSpecial_analyticSystem [IsAlgClosed Ω]
    (ψ : TauCeti.FormalCoordinate (powFixedSubfield Ω p (N0 * p ^ 0))) :
    (analyticSystem ψ).IsSpecial :=
  ⟨fun B ↦ Eventually.of_forall fun s ↦ by
      let := ZMod.algebra (powFixedSubfield Ω p (N0 * p ^ s)) p
      exact (isAdmissible_substDual p (natCard_powFixedSubfield p (N0 * p ^ s))
        _).isAdmissibleBelow B,
    fun _ ↦ ⟨LinearEquiv.injective _, mapsPoleFiltration_substDual p _⟩⟩

/-! ## The limit of an analytic system -/

section Infinity

variable [IsAlgClosed Ω] (kp : Subfield Ω) [PerfectRing kp p]
  (hkp : ∀ s, powFixedSubfield Ω p (N0 * p ^ s) ≤ kp)

/-- Let `Ω` be algebraically closed, `N0 ≠ 0`, let `kp` be a perfect subfield of `Ω` that contains
every level field, and let `ψ` be a formal coordinate over the level field of level `0`. The limit
map of the analytic system of `ψ` is the restriction along the compositional inverse of `ψ`, read
over `kp`. In the paper, this is the restriction of the limit of `analyticSystem ψ` to the module
that `SpecialCoeff p kp` models, which is the map induced by the change of uniformizer
([Abrashkin 2010, §3.5][Abrashkin2010]). -/
theorem specialMap_analyticSystem
    (ψ : TauCeti.FormalCoordinate (powFixedSubfield Ω p (N0 * p ^ 0))) :
    (analyticSystem ψ).specialMap kp hkp = restrictionCoeff p
      (TauCeti.FormalCoordinate.map (Subfield.inclusion (hkp 0)) ψ)⁻¹.toPowerSeries := by
  refine (specialMap_eq_of_forall kp hkp _ (isSpecial_analyticSystem ψ).1 fun D s v ↦ ?_).symm
  rw [evalPolar_restrictionCoeff p (TauCeti.FormalCoordinate.constantCoeff_toPowerSeries _)
    (TauCeti.FormalCoordinate.toPowerSeries_ne_zero _)]
  refine congrArg (evalPolar p D) (ArtinSchreierPolarQuotient.induction_on p v fun z ↦ ?_)
  rw [levelToInf_mk, polarSubst_mk, analyticSystem_toLinearMap, LinearEquiv.coe_toLinearMap,
    substDual,
    polarAut_mk, levelToInf_mk,
    mapRingHom_substAlgEquiv_inv_map _ _ (Subfield.inclusion (hkp 0)) rfl,
    AlgEquiv.coe_toRingEquiv, TauCeti.LaurentSeries.coe_substAlgEquiv]

/-- Let `Ω` be algebraically closed, `N0 ≠ 0`, let `kp` be a perfect subfield of `Ω` that contains
every level field, and let `ψ` be a formal coordinate over the level field of level `0`. The residue
map `piInf p` sends the image of a family `D` of special coefficients under the limit map of the
analytic system of `ψ` to the product of the power series `piInf p D`, in which `ψ` is substituted,
and of the derivative of `ψ`, where `ψ` is read over `kp`. This is the action on the differentials
of the field isomorphism that sends the uniformizer to `ψ`, which sends a series times the
differential of the old uniformizer to that series composed with `ψ`, times the derivative of `ψ`,
times the differential of the new uniformizer: the limit of `analyticSystem ψ` is the map that this
isomorphism induces on the differentials, the paper's $\Omega^1 (\eta)$
([Abrashkin 2010, §3.5][Abrashkin2010]). -/
theorem piInf_specialMap_analyticSystem
    (ψ : TauCeti.FormalCoordinate (powFixedSubfield Ω p (N0 * p ^ 0))) (D : SpecialCoeff p kp) :
    piInf p ((analyticSystem ψ).specialMap kp hkp D) =
      (piInf p D).subst
          (TauCeti.FormalCoordinate.map (Subfield.inclusion (hkp 0)) ψ).toPowerSeries *
        d⁄dX (TauCeti.FormalCoordinate.map (Subfield.inclusion (hkp 0)) ψ).toPowerSeries := by
  rw [specialMap_analyticSystem, piInf_restrictionCoeff_inv]

end Infinity

/-- For an algebraically closed field `Ω`, `N0 ≠ 0` and a formal coordinate `ψ` over the level field
of level `0`, the limit coefficient of indices `a`, `b` and `0` of the analytic system of `ψ` is the
analytic coefficient `analyticCoeff ψ.toPowerSeries a b`, an element of the level field of level
`0`. The limit coefficients of index `0` are the coefficients of the analytic part of a system, the
restriction of its limit to the exact differentials, and the analytic part of `analyticSystem ψ` is
the map that the field isomorphism that sends the uniformizer to `ψ` induces, the paper's $d (\eta)$
([Abrashkin 2010, §3.6][Abrashkin2010]). -/
theorem infCoeff_analyticSystem_zero [IsAlgClosed Ω]
    (ψ : TauCeti.FormalCoordinate (powFixedSubfield Ω p (N0 * p ^ 0))) (a b : PrimeToPNat p) :
    (analyticSystem ψ).infCoeff a b 0 =
      (analyticCoeff ψ.toPowerSeries a b : powFixedSubfield Ω p (N0 * p ^ 0)) := by
  -- at the level `(b : ℕ)`, the coefficient of index `0` is the limit coefficient
  have hlt : (b : ℕ) < a * p ^ (N0 * p ^ (b : ℕ)) :=
    (Nat.lt_pow_self hp.out.one_lt).trans_le ((Nat.pow_le_pow_right hp.out.pos
      ((Nat.lt_pow_self hp.out.one_lt).le.trans (Nat.le_mul_of_pos_left _ (NeZero.pos N0)))).trans
        (Nat.le_mul_of_pos_left _ a.coe_pos))
  have h := (isSpecial_analyticSystem ψ).1.coeff_neg_eq_infCoeff a b
    (NeZero.pos (N0 * p ^ (b : ℕ))) hlt
  rw [Nat.cast_zero, neg_zero] at h
  rw [← h]
  let := ZMod.algebra (powFixedSubfield Ω p (N0 * p ^ (b : ℕ))) p
  exact congrArg Subtype.val ((artinSchreierCoeff_substDual_zero p
    (natCard_powFixedSubfield p (N0 * p ^ (b : ℕ))) _ a b hlt).trans
      (analyticCoeff_formalCoordinate_map _ ψ a b))

/-! ## Frobenius systems -/

omit [Field Ω] hp [CharP Ω p] [NeZero N0] in
/-- A family `n` of classes `n s` modulo `N0 * p ^ s` such that the reduction of `n (s + 1)` is
`n s` for every `s` is compatible with all the reductions: for `s ≤ s'`, the reduction of `n s'` is
`n s`. -/
theorem levelRed_of_le {n : ∀ s, ZMod (N0 * p ^ s)}
    (hn : ∀ s, levelRed p N0 (Nat.le_succ s) (n (s + 1)) = n s) {s s' : ℕ} (h : s ≤ s') :
    levelRed p N0 h (n s') = n s := by
  induction s', h using Nat.le_induction with
  | base => exact DFunLike.congr_fun (RingHom.ext_zmod (levelRed p N0 le_rfl) (RingHom.id _)) (n s)
  | succ s' h ih => rw [← levelRed_comp p N0 h (Nat.le_succ s'), RingHom.comp_apply, hn, ih]

/-- The Frobenius system of a family `n` of classes `n s` modulo `N0 * p ^ s` such that the
reduction of `n (s + 1)` is `n s` for every `s`, for `N0 ≠ 0`: the compatible system whose
endomorphism of level `s` is `frobeniusDual p (n s).val`. This endomorphism is the transpose of the
action, on the abelianized inertia group modulo `p`, of the power of exponent `n s` of the
automorphism of the Laurent series over the level field of level `s` that is the Frobenius on the
constants and fixes the variable. It is the system of the power, of exponent the limit of the
classes `n s`, of the automorphism Fr(t) of the paper ([Abrashkin 2010, §3.5][Abrashkin2010]). -/
def frobeniusSystem (n : ∀ s, ZMod (N0 * p ^ s))
    (hn : ∀ s, levelRed p N0 (Nat.le_succ s) (n (s + 1)) = n s) : CompatibleSystem Ω p N0 where
  toLinearMap s :=
    (frobeniusDual p (n s).val : levelSpace Ω p N0 s ≃ₗ[ZMod p] levelSpace Ω p N0 s)
  map_levelIncl s v := by
    have hcast : (((n (s + 1)).val : ℕ) : ZMod (N0 * p ^ s)) = ((n s).val : ℕ) := by
      rw [← levelRed_natCast p N0 (Nat.le_succ s) (n (s + 1)).val, ZMod.natCast_zmod_val, hn,
        ZMod.natCast_zmod_val]
    -- the coordinates of the image of a class in the next level are those of the class
    have hc (a : PrimeToPNat p) (w : levelSpace Ω p N0 s) :
        polarQuotientCoord p a (levelIncl p N0 (Nat.le_succ s) w) =
          Subfield.inclusion (powFixedSubfield_mul_pow_le p N0 (Nat.le_succ s))
            (polarQuotientCoord p a w) :=
      Subtype.ext (polarQuotientCoord_levelIncl p N0 (Nat.le_succ s) a w)
    refine polarQuotientCoord_injective p fun a ↦ ?_
    rw [LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, polarQuotientCoord_frobeniusDual,
      hc, hc,
      iterateFrobeniusEquiv_symm_inclusion _ hcast, polarQuotientCoord_frobeniusDual]

/-- For `N0 ≠ 0`, the endomorphism of level `s` of `frobeniusSystem n hn` is
`frobeniusDual p (n s).val`. -/
@[simp]
theorem frobeniusSystem_toLinearMap (n : ∀ s, ZMod (N0 * p ^ s))
    (hn : ∀ s, levelRed p N0 (Nat.le_succ s) (n (s + 1)) = n s) (s : ℕ) :
    (frobeniusSystem (Ω := Ω) n hn).toLinearMap s =
      (frobeniusDual p (n s).val : levelSpace Ω p N0 s ≃ₗ[ZMod p] levelSpace Ω p N0 s) :=
  rfl

/-- For `N0 ≠ 0`, the Frobenius system of the family of the zero classes is the identity system. -/
theorem frobeniusSystem_zero :
    frobeniusSystem (Ω := Ω) (0 : ∀ s, ZMod (N0 * p ^ s)) (fun _ ↦ map_zero _) =
      CompatibleSystem.id :=
  CompatibleSystem.ext fun s ↦ by
    rw [frobeniusSystem_toLinearMap, Pi.zero_apply, ZMod.val_zero, frobeniusDual_zero,
      LinearEquiv.coe_toLinearMap_one, id_toLinearMap]

/-- For `N0 ≠ 0`, every Frobenius system is filtered: its maps are linear automorphisms that
preserve the pole filtration. -/
theorem isFiltered_frobeniusSystem (n : ∀ s, ZMod (N0 * p ^ s))
    (hn : ∀ s, levelRed p N0 (Nat.le_succ s) (n (s + 1)) = n s) :
    (frobeniusSystem (Ω := Ω) n hn).IsFiltered :=
  fun _ ↦ ⟨LinearEquiv.injective _, mapsPoleFiltration_frobeniusDual p _⟩

/-- For an algebraically closed field `Ω`, `N0 ≠ 0` and a family `n` of classes `n s` modulo
`N0 * p ^ s` such that the reduction of `n (s + 1)` is `n s` for every `s`, the Frobenius system of
`n` is special if and only if every `n s` is zero. The paper asserts that the system of the
automorphism Fr(t) is not admissible because its limit coincides with the Cartier operator and is
therefore not linear over the residue field of the maximal `p`-extension. This reason is not
correct: the limit acts on the special coefficients by a shift of the indices, which is linear. The
proof here is that the map of level `s` has the coefficient `1` at the indices `1`, `1` and `-n s`,
which admissibility below `2` at a large level `s` excludes when `n s ≠ 0`
([Abrashkin 2010, §3.5][Abrashkin2010]). -/
theorem isSpecial_frobeniusSystem_iff [IsAlgClosed Ω] {n : ∀ s, ZMod (N0 * p ^ s)}
    {hn : ∀ s, levelRed p N0 (Nat.le_succ s) (n (s + 1)) = n s} :
    (frobeniusSystem (Ω := Ω) n hn).IsSpecial ↔ ∀ s, n s = 0 := by
  refine ⟨fun h s ↦ ?_, fun h ↦ ?_⟩
  · -- a level `s' ≥ s` where the system is admissible below `2`
    obtain ⟨s', hs', hB⟩ := ((eventually_ge_atTop s).and (h.1 2)).exists
    rw [← levelRed_of_le hn hs']
    suffices h0 : n s' = 0 by rw [h0, map_zero]
    by_contra hx
    have h1 := admissibleBelow_iff.1 hB PrimeToPNat.one PrimeToPNat.one Nat.one_lt_two
      Nat.one_lt_two (n s').val (ZMod.val_lt _) (by
        rw [PrimeToPNat.coe_one, one_mul]
        exact Nat.one_lt_pow ((ZMod.val_ne_zero _).2 hx) hp.out.one_lt)
    rw [ZMod.natCast_zmod_val] at h1
    -- the coefficient of indices `1`, `1` and `-n s'` of `frobeniusDual p (n s').val` is `1`
    let := ZMod.algebra (powFixedSubfield Ω p (N0 * p ^ s')) p
    have h2 := artinSchreierCoeff_frobeniusDual p
      (natCard_powFixedSubfield (F := Ω) p (N0 * p ^ s')) (n s').val PrimeToPNat.one
      PrimeToPNat.one (-n s')
    rw [ite_eq_left ⟨rfl, by rw [ZMod.natCast_zmod_val]⟩] at h2
    exact one_ne_zero ((congrArg Subtype.val h2).symm.trans h1)
  · obtain rfl : n = 0 := funext h
    rw [frobeniusSystem_zero]
    exact isSpecial_id

/-- The Frobenius system of a natural number `x`, for `N0 ≠ 0`: the Frobenius system of the family
of the classes of `x`. It is the system of the `x`-th power of the automorphism that is the
Frobenius on the constants and fixes the variable, and for `x = 1` it is the system of the
automorphism Fr(t) of the paper ([Abrashkin 2010, §3.5][Abrashkin2010]). -/
def frobeniusSystemNat (x : ℕ) : CompatibleSystem Ω p N0 :=
  frobeniusSystem (fun s ↦ (x : ZMod (N0 * p ^ s))) fun _ ↦ map_natCast _ x

/-- For `N0 ≠ 0`, the endomorphism of level `s` of `frobeniusSystemNat x` is `frobeniusDual p` of
the representative of the class of `x` modulo `N0 * p ^ s`. -/
@[simp]
theorem frobeniusSystemNat_toLinearMap (x s : ℕ) :
    (frobeniusSystemNat (Ω := Ω) (p := p) (N0 := N0) x).toLinearMap s =
      (frobeniusDual p (x : ZMod (N0 * p ^ s)).val :
        levelSpace Ω p N0 s ≃ₗ[ZMod p] levelSpace Ω p N0 s) :=
  rfl

/-- For `N0 ≠ 0`, the Frobenius system of the natural number `0` is the identity system. -/
theorem frobeniusSystemNat_zero :
    (frobeniusSystemNat 0 : CompatibleSystem Ω p N0) = CompatibleSystem.id :=
  CompatibleSystem.ext fun s ↦ by
    rw [frobeniusSystemNat_toLinearMap, Nat.cast_zero, ZMod.val_zero, frobeniusDual_zero,
      LinearEquiv.coe_toLinearMap_one, id_toLinearMap]

/-! ## Twisted analytic systems -/

/-- Let `Ω` be algebraically closed, `N0 ≠ 0`, let `ψ` be a formal coordinate over the level field
of level `0`, and let `n` be a family of classes `n s` modulo `N0 * p ^ s` such that the reduction
of `n (s + 1)` is `n s` for every `s`. The composite of the analytic system of `ψ` and the Frobenius
system of `n` is special if and only if every `n s` is zero. This composite is the system of the
field isomorphisms of the levels that apply the isomorphism of coordinate `ψ` and then the power of
exponent `n s` of the Frobenius, and the statement is that such a system is special only when it
comes from isomorphisms that are the identity on the residue field. The paper allows the first
factors to be any such isomorphisms of the levels; here they are the extensions of one isomorphism
of level `0`, which the compatibility of the system forces. The proof is the one that the paper
indicates: the special systems are closed under composition and under inverses, so the composite is
special only if the Frobenius system is ([Abrashkin 2010, §3.5][Abrashkin2010]). -/
theorem isSpecial_comp_frobeniusSystem_iff [IsAlgClosed Ω]
    (ψ : TauCeti.FormalCoordinate (powFixedSubfield Ω p (N0 * p ^ 0)))
    (n : ∀ s, ZMod (N0 * p ^ s)) (hn : ∀ s, levelRed p N0 (Nat.le_succ s) (n (s + 1)) = n s) :
    ((analyticSystem ψ).comp (frobeniusSystem n hn)).IsSpecial ↔ ∀ s, n s = 0 := by
  have hψ := isSpecial_analyticSystem ψ
  refine ⟨fun h ↦ (isSpecial_frobeniusSystem_iff (Ω := Ω) (hn := hn)).1 ?_,
    fun h ↦ hψ.comp (isSpecial_frobeniusSystem_iff.2 h)⟩
  have key : ((analyticSystem ψ).symm hψ.2).comp
      ((analyticSystem ψ).comp (frobeniusSystem n hn)) = frobeniusSystem n hn :=
    CompatibleSystem.ext fun s ↦ LinearMap.ext fun _ ↦
      LinearEquiv.ofBijective_symm_apply_apply (h := hψ.2.bijective s) _ _
  exact key ▸ hψ.symm.comp h

/-! ## The shifts of the special coefficients at the levels -/

section Infinity

variable (kp : Subfield Ω) [PerfectRing kp p]
  (hkp : ∀ s, powFixedSubfield Ω p (N0 * p ^ s) ≤ kp)

/-- Let `N0 ≠ 0`, let `kp` be a perfect subfield of `Ω` that contains every level field, and let `D`
be a family of special coefficients over `kp`. The action of the shift `twistInt p (x : ℤ) D` of `D`
by a natural number `x` on a class that comes from the level `s` is the action of `D` on the image
of that class under `frobeniusDual p x`. So the limit of the system of the `x`-th power of the
Frobenius of the constants acts on the special coefficients by the shift by `x`, which is linear
over `kp`: it sends the generator `specialGen p a n` to `specialGen p a (n - x)`, as the Frobenius
does at each level ([Abrashkin 2010, Prop. 2.1][Abrashkin2010]). -/
theorem evalPolar_twistInt_levelToInf (x : ℕ) (D : SpecialCoeff p kp) (s : ℕ)
    (v : levelSpace Ω p N0 s) :
    evalPolar p (twistInt p (x : ℤ) D) (levelToInf p N0 kp hkp s v) =
      evalPolar p D (levelToInf p N0 kp hkp s (frobeniusDual p x v)) := by
  rw [eq_sum_polarQuotientMonomial p v ((polarQuotientEquiv p).symm v).support fun b hb ↦
    (polarQuotientCoord_apply p b v).trans (Finsupp.notMem_support_iff.1 hb)]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  -- the shift of the component of index `b` is a twisted shift with the constant `1`
  have htw : twistInt p (x : ℤ) D b = shiftTwist p 1 x (D b) := Finsupp.ext fun m ↦ by
    rw [twistInt_apply, shiftTwist_apply, map_one, one_mul]
  rw [frobeniusDual_monomial, levelToInf_monomial, levelToInf_monomial, evalPolar_monomial,
    evalPolar_monomial, htw, sigmaPoly_shiftTwist, one_mul, frobeniusZPow_neg_natCast_eq,
    iterateFrobeniusEquiv_symm_inclusion (hkp s) rfl]

end Infinity

end CompatibleSystem

end LocalFieldReconstruction
