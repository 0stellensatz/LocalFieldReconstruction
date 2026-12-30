module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.CompatibleSystem.LocallyAnalytic

/-!
# Compatible systems of Galois type and their Frobenius twist

The compatible system that an isomorphism of Galois groups defines on the unramified towers of two
local fields differs, at every level `s`, from the system of an isomorphism of the two levels by a
power of the Frobenius of the coefficients. The proof that this power is unique, that the twisted
system is special and analytic, and that it defines a formal coordinate, uses about the Galois
groups only what the results on one field give at each level: exactly one coefficient of indices
`1`, `1` is nonzero, and if it is the one of index `0` the level is admissible and analytic below
explicit bounds. This file isolates these outputs as the property `IsGaloisType` of a compatible
system, and builds the twist from them, for any filtered system with that property.

## Main definitions

* `LocalFieldReconstruction.CompatibleSystem.LevelSpec`: the outputs of the results on one field at
  the level `s` of a compatible system.
* `LocalFieldReconstruction.CompatibleSystem.IsGaloisType`: a filtered compatible system whose
  composites with the Frobenius systems of natural numbers satisfy `LevelSpec` at the levels `s`
  with `3 ≤ N0 * p ^ s`.
* `LocalFieldReconstruction.CompatibleSystem.IsGaloisType.twistIndex`: the index of the unique
  nonzero coefficient of indices `1`, `1` at the level `s`.
* `LocalFieldReconstruction.CompatibleSystem.IsGaloisType.twistedSystem`: the system composed with
  the Frobenius system of the family `twistIndex`.
* `LocalFieldReconstruction.CompatibleSystem.IsGaloisType.coordinate`: the formal coordinate whose
  analytic coefficients are the limit coefficients of index `0` of the twisted system.

## Main statements

* `LocalFieldReconstruction.CompatibleSystem.existsUnique_coeff_ne_zero_of_le`: uniqueness of a
  nonzero coefficient descends from a level to the lower ones.
* `LocalFieldReconstruction.CompatibleSystem.IsGaloisType.levelRed_twistIndex`: the indices are
  compatible.
* `LocalFieldReconstruction.CompatibleSystem.IsGaloisType.isSpecial_twistedSystem`,
  `LocalFieldReconstruction.CompatibleSystem.IsGaloisType.locallyAnalytic_twistedSystem`: the
  twisted system is special and locally analytic.
* `LocalFieldReconstruction.CompatibleSystem.IsGaloisType.infCoeff_twistedSystem_eq`,
  `LocalFieldReconstruction.CompatibleSystem.IsGaloisType.coordinate_unique`: the coordinate is the
  unique one with the limit coefficients of the twisted system as analytic coefficients.

## Implementation notes

* The paper obtains the uniqueness of the index at every level from its Prop. 5.6, which assumes
  `3 ≤ N0`; at the level `s` this is `3 ≤ N0 * p ^ s`, which fails at the first levels when
  `N0 * p ^ s ≤ 2`. Here uniqueness at those levels comes from the level `max s 2` through the
  compatibility of the arrays of two levels.
* `LevelSpec` asks for the outputs at the level `s` of every composite with `frobeniusSystemNat x`,
  because the twisted system is such a composite at each level, with `x` the representative of the
  index at that level.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

open Filter

namespace LocalFieldReconstruction

namespace CompatibleSystem

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p] {N0 : ℕ}
  [NeZero N0]

/-! ## Uniqueness of a nonzero coefficient descends along the levels -/

section Descent

variable (φ : CompatibleSystem Ω p N0)

/-- For an algebraically closed field `Ω`, `N0 ≠ 0` and `s ≤ s'`, if the coefficient of indices `a`,
`b`, `n'` of level `s'` of a compatible system `φ` is nonzero (`hn'`) and is the only nonzero one of
indices `a`, `b` at that level (`huniq`), then the coefficient of indices `a`, `b` and the reduction
of `n'` of level `s` is nonzero: it is the sum of the coefficients of level `s'` over the classes
that reduce to it, among which only the one of `n'` is nonzero. This is the congruence between the
indices of two levels ([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem coeff_levelRed_ne_zero {s s' : ℕ} (h : s ≤ s') {a b : PrimeToPNat p}
    {n' : ZMod (N0 * p ^ s')} (hn' : φ.coeff s' a b n' ≠ 0)
    (huniq : ∀ m, φ.coeff s' a b m ≠ 0 → m = n') :
    φ.coeff s a b (levelRed p N0 h n') ≠ 0 := by
  rw [φ.coeff_eq_sum_of_le h, Finset.sum_eq_single n' (fun m _ hm ↦ ?_) fun hn ↦ ?_]
  · exact hn'
  · by_contra hne
    exact hm (huniq m hne)
  · exact (hn (Finset.mem_filter.2 ⟨Finset.mem_univ n', rfl⟩)).elim

/-- For an algebraically closed field `Ω`, `N0 ≠ 0` and `s ≤ s'`, if exactly one coefficient of
indices `a`, `b` of level `s'` of a compatible system `φ` is nonzero (`hs'`), then exactly one
coefficient of indices `a`, `b` of level `s` is nonzero, at the reduction of the index of the first
one. -/
theorem existsUnique_coeff_ne_zero_of_le {s s' : ℕ} (h : s ≤ s') {a b : PrimeToPNat p}
    (hs' : ∃! n' : ZMod (N0 * p ^ s'), φ.coeff s' a b n' ≠ 0) :
    ∃! n : ZMod (N0 * p ^ s), φ.coeff s a b n ≠ 0 := by
  obtain ⟨n', hn', hu⟩ := hs'
  refine ⟨levelRed p N0 h n', φ.coeff_levelRed_ne_zero h hn' hu,
    fun n (hn : φ.coeff s a b n ≠ 0) ↦ ?_⟩
  rw [φ.coeff_eq_sum_of_le h] at hn
  obtain ⟨m, hm, hm0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [← (Finset.mem_filter.1 hm).2, hu m hm0]

end Descent

/-! ## Systems of Galois type -/

/-- The outputs of the paper's results on one field at the level `s` of a compatible system `L`:
exactly one coefficient of indices `1`, `1` of level `s` is nonzero, and if it is the one of index
`0`, then `L` is admissible below `p ^ (N0 * p ^ s - 2)` at the level `s` (Prop. 5.6), and there is
a formal coordinate over the level field whose analytic coefficients are the coefficients of index
`0` of level `s` at the indices `a ≤ b` with `b < p ^ (N0 * p ^ s - 3)` (Prop. 5.9)
([Abrashkin 2010, Props. 5.6 and 5.9][Abrashkin2010]). -/
def LevelSpec (L : CompatibleSystem Ω p N0) (s : ℕ) : Prop :=
  (∃! n : ZMod (N0 * p ^ s), L.coeff s PrimeToPNat.one PrimeToPNat.one n ≠ 0) ∧
    (L.coeff s PrimeToPNat.one PrimeToPNat.one 0 ≠ 0 →
      L.AdmissibleBelow s (p ^ (N0 * p ^ s - 2)) ∧
        ∃ ψ : TauCeti.FormalCoordinate (powFixedSubfield Ω p (N0 * p ^ s)),
          ∀ a b : PrimeToPNat p, (a : ℕ) ≤ b → (b : ℕ) < p ^ (N0 * p ^ s - 3) →
            L.coeff s a b 0 =
              ((analyticCoeff ψ.toPowerSeries a b : powFixedSubfield Ω p (N0 * p ^ s)) : Ω))

/-- `LevelSpec` at the level `s` depends only on the endomorphism of level `s`. -/
theorem LevelSpec.congr {L L' : CompatibleSystem Ω p N0} {s : ℕ}
    (h : L.toLinearMap s = L'.toLinearMap s) (hL : L.LevelSpec s) : L'.LevelSpec s := by
  have hc : ∀ a b n, L.coeff s a b n = L'.coeff s a b n := fun a b n ↦ by
    rw [coeff, coeff, h]
  have hA : ∀ B, L.AdmissibleBelow s B ↔ L'.AdmissibleBelow s B := fun B ↦ by
    simp only [admissibleBelow_iff, hc]
  simp only [LevelSpec, hc, hA] at hL
  exact hL

/-- A compatible system of Galois type: it is filtered, and at every level `s` with
`3 ≤ N0 * p ^ s`, its composite with the Frobenius system of every natural number `x` has the
outputs `LevelSpec` of the paper's results on one field. The system of an isomorphism of Galois
groups that respects the ramification filtrations is of this type, the composite with
`frobeniusSystemNat x` being, at the level `s`, the system of an automorphism of the Galois group of
the level ([Abrashkin 2010, §6][Abrashkin2010]). -/
structure IsGaloisType (G : CompatibleSystem Ω p N0) : Prop where
  isFiltered : G.IsFiltered
  levelSpec : ∀ s x : ℕ, 3 ≤ N0 * p ^ s → (G.comp (frobeniusSystemNat x)).LevelSpec s

/-- For `p` prime, `N0 ≠ 0` and `2 ≤ s`, `3 ≤ N0 * p ^ s`. -/
theorem three_le_mul_pow (p N0 : ℕ) [hp : Fact p.Prime] [NeZero N0] {s : ℕ}
    (hs : 2 ≤ s) : 3 ≤ N0 * p ^ s :=
  calc 3 ≤ 2 ^ 2 := by norm_num
    _ ≤ p ^ 2 := Nat.pow_le_pow_left hp.out.two_le 2
    _ ≤ p ^ s := Nat.pow_le_pow_right hp.out.pos hs
    _ ≤ N0 * p ^ s := Nat.le_mul_of_pos_left _ (NeZero.pos N0)

namespace IsGaloisType

variable {G : CompatibleSystem Ω p N0} (hG : G.IsGaloisType)
include hG

/-- For a system `G` of Galois type, exactly one coefficient of indices `1`, `1` of every level of
`G` is nonzero. At a level with `3 ≤ N0 * p ^ s` this is the output of the results on one field for
the composite with the Frobenius system of `0`, which is `G`; at the other levels it descends from
the level `max s 2` ([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem existsUnique_coeff_one_one (s : ℕ) :
    ∃! n : ZMod (N0 * p ^ s), G.coeff s PrimeToPNat.one PrimeToPNat.one n ≠ 0 := by
  refine G.existsUnique_coeff_ne_zero_of_le (le_max_left s 2)
    ((hG.levelSpec (max s 2) 0 (three_le_mul_pow p N0 (le_max_right s 2))).congr ?_).1
  rw [frobeniusSystemNat_zero, comp_toLinearMap, id_toLinearMap, LinearMap.comp_id]

/-- For a system `G` of Galois type, the index of the unique nonzero coefficient of indices `1`, `1`
of level `s` of `G`: the paper's index nₛ ([Abrashkin 2010, §6][Abrashkin2010]). -/
def twistIndex (s : ℕ) : ZMod (N0 * p ^ s) :=
  (hG.existsUnique_coeff_one_one s).exists.choose

/-- For a system `G` of Galois type, the coefficient of indices `1`, `1` and `hG.twistIndex s` of
level `s` of `G` is nonzero ([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem coeff_twistIndex_ne_zero (s : ℕ) :
    G.coeff s PrimeToPNat.one PrimeToPNat.one (hG.twistIndex s) ≠ 0 :=
  (hG.existsUnique_coeff_one_one s).exists.choose_spec

/-- For a system `G` of Galois type, the coefficients of indices `1`, `1` and
`n ≠ hG.twistIndex s` (`hn`) of level `s` of `G` vanish ([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem coeff_eq_zero_of_ne_twistIndex (s : ℕ) {n : ZMod (N0 * p ^ s)}
    (hn : n ≠ hG.twistIndex s) : G.coeff s PrimeToPNat.one PrimeToPNat.one n = 0 := by
  by_contra h
  exact hn ((hG.existsUnique_coeff_one_one s).unique h (hG.coeff_twistIndex_ne_zero s))

/-- For a system `G` of Galois type, the indices `hG.twistIndex s` are compatible: the reduction of
the index of level `s + 1` is the index of level `s`, the paper's congruence of nₛ₊₁ and nₛ modulo
`N0 * p ^ s` ([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem levelRed_twistIndex (s : ℕ) :
    levelRed p N0 (Nat.le_succ s) (hG.twistIndex (s + 1)) = hG.twistIndex s :=
  (hG.existsUnique_coeff_one_one s).unique
    (G.coeff_levelRed_ne_zero (Nat.le_succ s) (hG.coeff_twistIndex_ne_zero (s + 1)) fun _ hm ↦
      (hG.existsUnique_coeff_one_one (s + 1)).unique hm (hG.coeff_twistIndex_ne_zero (s + 1)))
    (hG.coeff_twistIndex_ne_zero s)

/-- For a system `G` of Galois type, `G` composed with the Frobenius system of the compatible family
`hG.twistIndex`: the paper's system $h_{K K'}$ ([Abrashkin 2010, §6][Abrashkin2010]). -/
def twistedSystem : CompatibleSystem Ω p N0 :=
  G.comp (frobeniusSystem hG.twistIndex hG.levelRed_twistIndex)

/-- For a system `G` of Galois type, the endomorphism of level `s` of `hG.twistedSystem` is the one
of the composite of `G` with the Frobenius system of the representative of `hG.twistIndex s`. -/
theorem twistedSystem_toLinearMap (s : ℕ) :
    hG.twistedSystem.toLinearMap s =
      (G.comp (frobeniusSystemNat (hG.twistIndex s).val)).toLinearMap s := by
  rw [twistedSystem, comp_toLinearMap, comp_toLinearMap, frobeniusSystem_toLinearMap,
    frobeniusSystemNat_toLinearMap, ZMod.natCast_zmod_val]

/-- For a system `G` of Galois type, the coefficient of indices `a`, `b`, `n` of level `s` of
`hG.twistedSystem` is the coefficient of indices `a`, `b`, `n + hG.twistIndex s` of level `s` of
`G` ([Abrashkin 2010, Prop. 2.1 and §6][Abrashkin2010]). -/
theorem coeff_twistedSystem (s : ℕ) (a b : PrimeToPNat p) (n : ZMod (N0 * p ^ s)) :
    hG.twistedSystem.coeff s a b n = G.coeff s a b (n + hG.twistIndex s) := by
  let := ZMod.algebra (powFixedSubfield Ω p (N0 * p ^ s)) p
  have h := artinSchreierCoeff_comp_frobeniusDual p (natCard_powFixedSubfield p (N0 * p ^ s))
    (G.toLinearMap s) (hG.twistIndex s).val a b n
  rw [ZMod.natCast_zmod_val] at h
  exact congrArg Subtype.val h

/-- For a system `G` of Galois type, the coefficient of indices `1`, `1`, `0` of every level of
`hG.twistedSystem` is nonzero ([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem coeff_twistedSystem_one_one_zero (s : ℕ) :
    hG.twistedSystem.coeff s PrimeToPNat.one PrimeToPNat.one 0 ≠ 0 := by
  rw [coeff_twistedSystem, zero_add]
  exact hG.coeff_twistIndex_ne_zero s

/-- For a system `G` of Galois type, `hG.twistedSystem` has the outputs `LevelSpec` at every level
`s` with `3 ≤ N0 * p ^ s` (`hs`). -/
theorem levelSpec_twistedSystem (s : ℕ) (hs : 3 ≤ N0 * p ^ s) :
    hG.twistedSystem.LevelSpec s :=
  (hG.levelSpec s _ hs).congr (hG.twistedSystem_toLinearMap s).symm

/-- For a system `G` of Galois type, at a level `s` with `3 ≤ N0 * p ^ s` (`hs`),
`hG.twistedSystem` is admissible below `p ^ (N0 * p ^ s - 2)`
([Abrashkin 2010, Prop. 5.6 and §6][Abrashkin2010]). -/
theorem admissibleBelow_twistedSystem (s : ℕ) (hs : 3 ≤ N0 * p ^ s) :
    hG.twistedSystem.AdmissibleBelow s (p ^ (N0 * p ^ s - 2)) :=
  ((hG.levelSpec_twistedSystem s hs).2 (hG.coeff_twistedSystem_one_one_zero s)).1

/-- For a system `G` of Galois type, `hG.twistedSystem` is eventually admissible: at every level `s`
with `3 ≤ N0 * p ^ s` it is admissible below `p ^ (N0 * p ^ s - 2)`, which tends to infinity with
`s` ([Abrashkin 2010, Prop. 5.6 and §6][Abrashkin2010]). -/
theorem eventuallyAdmissible_twistedSystem : hG.twistedSystem.EventuallyAdmissible := by
  refine EventuallyAdmissible.of_tendsto
    (fun s ↦ if 3 ≤ N0 * p ^ s then p ^ (N0 * p ^ s - 2) else 1)
    (tendsto_atTop.2 fun B ↦ eventually_atTop.2 ⟨B + 2, fun s hs ↦ ?_⟩) fun s ↦ ?_
  · have h1 : s < p ^ s := Nat.lt_pow_self hp.out.one_lt
    have h2 : p ^ s ≤ N0 * p ^ s := Nat.le_mul_of_pos_left _ (NeZero.pos N0)
    have h3 : N0 * p ^ s - 2 < p ^ (N0 * p ^ s - 2) := Nat.lt_pow_self hp.out.one_lt
    simp only [three_le_mul_pow p N0 (show 2 ≤ s by omega), ↓reduceIte]
    omega
  · split_ifs with h
    · exact hG.admissibleBelow_twistedSystem s h
    · refine admissibleBelow_iff.2 fun a _ ha ↦ ?_
      have := a.property.1
      omega

/-- For a system `G` of Galois type, `hG.twistedSystem` is injective and preserves the pole
filtration at every level, as `G` and the Frobenius systems do. -/
theorem isFiltered_twistedSystem : hG.twistedSystem.IsFiltered := fun s ↦
  ⟨(hG.isFiltered s).1.comp ((isFiltered_frobeniusSystem _ _) s).1,
    (hG.isFiltered s).2.comp ((isFiltered_frobeniusSystem _ _) s).2⟩

/-- For a system `G` of Galois type, `hG.twistedSystem` is special: eventually admissible and
filtered ([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem isSpecial_twistedSystem : hG.twistedSystem.IsSpecial :=
  ⟨hG.eventuallyAdmissible_twistedSystem, hG.isFiltered_twistedSystem⟩

/-- For a system `G` of Galois type, at a level `s` with `3 ≤ N0 * p ^ s` (`hs`), there is a formal
coordinate `ψ` over the level field whose analytic coefficients are the coefficients of index `0` of
level `s` of `hG.twistedSystem`, at the indices `a ≤ b` with `b < p ^ (N0 * p ^ s - 3)`
([Abrashkin 2010, Prop. 5.9 and §6][Abrashkin2010]). -/
theorem exists_coeff_twistedSystem_eq_analyticCoeff (s : ℕ) (hs : 3 ≤ N0 * p ^ s) :
    ∃ ψ : TauCeti.FormalCoordinate (powFixedSubfield Ω p (N0 * p ^ s)),
      ∀ a b : PrimeToPNat p, (a : ℕ) ≤ b → (b : ℕ) < p ^ (N0 * p ^ s - 3) →
        hG.twistedSystem.coeff s a b 0 =
          ((analyticCoeff ψ.toPowerSeries a b : powFixedSubfield Ω p (N0 * p ^ s)) : Ω) :=
  ((hG.levelSpec_twistedSystem s hs).2 (hG.coeff_twistedSystem_one_one_zero s)).2

/-- For a system `G` of Galois type, `hG.twistedSystem` is locally analytic. Below a given bound,
its limit coefficients of index `0` are its coefficients of index `0` at every large level. At a
large level the bound lies below the bound of `exists_coeff_twistedSystem_eq_analyticCoeff`, which
gives a formal coordinate over the level field whose analytic coefficients are these coefficients.
Where the second index is below the first, both vanish
([Abrashkin 2010, §3.6, Prop. 5.9 and §6][Abrashkin2010]). -/
theorem locallyAnalytic_twistedSystem : hG.twistedSystem.LocallyAnalytic := by
  intro B
  have hφ := hG.eventuallyAdmissible_twistedSystem
  have hcoeff : ∀ᶠ s in atTop, ∀ ab ∈ PrimeToPNat.finsetLE p B ×ˢ PrimeToPNat.finsetLE p B,
      hG.twistedSystem.coeff s ab.1 ab.2 0 = hG.twistedSystem.infCoeff ab.1 ab.2 0 :=
    (Filter.eventually_all_finset _).2 fun ab _ ↦ by
      simpa using hφ.eventually_coeff_eq_infCoeff ab.1 ab.2 0
  obtain ⟨s, hs, hsB⟩ := (hcoeff.and (eventually_ge_atTop (B + 3))).exists
  have h1 : s < p ^ s := Nat.lt_pow_self hp.out.one_lt
  have h2 : p ^ s ≤ N0 * p ^ s := Nat.le_mul_of_pos_left _ (NeZero.pos N0)
  have h3 : N0 * p ^ s - 3 < p ^ (N0 * p ^ s - 3) := Nat.lt_pow_self hp.out.one_lt
  obtain ⟨ψ, hψ⟩ := hG.exists_coeff_twistedSystem_eq_analyticCoeff s (by omega)
  refine ⟨s, ψ, fun a b hb ↦ ?_⟩
  rcases le_or_gt (a : ℕ) b with hab | hab
  · rw [← hs (a, b) (Finset.mem_product.2 ⟨PrimeToPNat.mem_finsetLE.2 (show (a : ℕ) ≤ B by omega),
      PrimeToPNat.mem_finsetLE.2 hb.le⟩)]
    exact hψ a b hab (by omega)
  · rw [hφ.infCoeff_eq_zero_of_gt hab, analyticCoeff_of_lt ψ.constantCoeff_toPowerSeries hab,
      ZeroMemClass.coe_zero]

/-- For a system `G` of Galois type, the formal coordinate over the level field of level `0` whose
analytic coefficients are the limit coefficients of index `0` of `hG.twistedSystem`: the paper's
coordinate of ηKK′ ([Abrashkin 2010, Prop. 3.4][Abrashkin2010]). -/
def coordinate : TauCeti.FormalCoordinate (powFixedSubfield Ω p (N0 * p ^ 0)) :=
  (hG.locallyAnalytic_twistedSystem.existsUnique_formalCoordinate
    hG.eventuallyAdmissible_twistedSystem).exists.choose

/-- For a system `G` of Galois type, the limit coefficient of indices `a`, `b` and `0` of
`hG.twistedSystem` is the analytic coefficient of indices `a`, `b` of `hG.coordinate`
([Abrashkin 2010, Prop. 3.4][Abrashkin2010]). -/
theorem infCoeff_twistedSystem_eq (a b : PrimeToPNat p) :
    hG.twistedSystem.infCoeff a b 0 =
      ((analyticCoeff hG.coordinate.toPowerSeries a b : powFixedSubfield Ω p (N0 * p ^ 0)) : Ω) :=
  (hG.locallyAnalytic_twistedSystem.existsUnique_formalCoordinate
    hG.eventuallyAdmissible_twistedSystem).exists.choose_spec a b

/-- For a system `G` of Galois type, a formal coordinate `ψ` whose analytic coefficients are the
limit coefficients of index `0` of `hG.twistedSystem` (`hψ`) is `hG.coordinate`. -/
theorem coordinate_unique {ψ : TauCeti.FormalCoordinate (powFixedSubfield Ω p (N0 * p ^ 0))}
    (hψ : ∀ a b : PrimeToPNat p, hG.twistedSystem.infCoeff a b 0 =
      ((analyticCoeff ψ.toPowerSeries a b : powFixedSubfield Ω p (N0 * p ^ 0)) : Ω)) :
    ψ = hG.coordinate :=
  (hG.locallyAnalytic_twistedSystem.existsUnique_formalCoordinate
    hG.eventuallyAdmissible_twistedSystem).unique hψ hG.infCoeff_twistedSystem_eq

end IsGaloisType

end CompatibleSystem

end LocalFieldReconstruction
