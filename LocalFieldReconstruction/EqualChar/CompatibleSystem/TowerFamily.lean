module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.CompatibleSystem.Chart
public import LocalFieldReconstruction.EqualChar.CompatibleSystem.Normalized

/-!
# Compatible systems of families of field isomorphisms of the levels

Let `E` be a nonarchimedean local field of characteristic `p`, and let `K`, `K'` and `K''` be finite
extensions of `E` in `AlgebraicClosure E` whose residue fields have `p ^ N0` elements, with
uniformizers `π`, `π'` and `π''`. A family `θ` of field isomorphisms of the levels
`unramifiedTower K p s` onto `unramifiedTower K' p s` that commutes with the inclusions of the
levels has a compatible system: the maps induced by the inverses of the `θ s` on the Artin–Schreier
quotients, read in the charts of the two towers. This file studies these systems: the system of a
composite family is the composite of the systems, the system of the identity family is the identity,
and the families of the level Frobenius and of the level isomorphisms have the Frobenius and the
analytic systems. These are the systems of the field isomorphisms of the paper
([Abrashkin 2010, §3.5][Abrashkin2010]).

## Main definitions

* `LocalFieldReconstruction.IsTowerFamily`: a family of field isomorphisms of the levels of two
  towers commutes with the inclusions of the levels.
* `LocalFieldReconstruction.towerSystem`: the compatible system of such a family.
* `LocalFieldReconstruction.levelFrobeniusFamily`: the level Frobenius of a compatible family of
  classes.

## Main statements

* `LocalFieldReconstruction.towerSystem_trans`: the system of a composite family is the composite
  of the systems.
* `LocalFieldReconstruction.towerSystem_refl`: the system of the identity family is the identity.
* `LocalFieldReconstruction.towerSystem_levelIso`,
  `LocalFieldReconstruction.towerSystem_levelFrobeniusFamily`: the systems of the level
  isomorphisms and of the level Frobenius of a compatible family of classes are the analytic and the
  Frobenius systems.

## Implementation notes

* As in `LocalFieldReconstruction.EqualChar.CompatibleSystem.Chart`, a field isomorphism enters
  through the map induced by its inverse, so that transposition reverses composites:
  the system of "first `θ`, then `θ'`" is the composite of the system of `θ` with that of `θ'`.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

open ValuativeRel IsLocalRing
open scoped LaurentSeries PowerSeries

namespace LocalFieldReconstruction

section Family

variable {E : Type*} [Field E] {p : ℕ} [Fact p.Prime]
  {K K' K'' : IntermediateField E (AlgebraicClosure E)} [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [ValuativeRel K'] [TopologicalSpace K']
  [IsNonarchimedeanLocalField K'] [ValuativeRel K''] [TopologicalSpace K'']
  [IsNonarchimedeanLocalField K'']

variable (p K K') in
/-- A family `θ` of field isomorphisms of `unramifiedTower K p s` onto `unramifiedTower K' p s`
commutes with the inclusions of the levels `s` and `s + 1`. -/
def IsTowerFamily (θ : ∀ s, unramifiedTower K p s ≃+* unramifiedTower K' p s) : Prop :=
  ∀ s y, (IntermediateField.inclusion (unramifiedTower_mono K' p (Nat.le_succ s))).toRingHom
      (θ s y) =
    θ (s + 1) ((IntermediateField.inclusion (unramifiedTower_mono K p (Nat.le_succ s))).toRingHom y)

/-- The family of the inverses of a family of field isomorphisms of the levels that commutes with
the inclusions commutes with the inclusions. -/
theorem IsTowerFamily.symm {θ : ∀ s, unramifiedTower K p s ≃+* unramifiedTower K' p s}
    (hθ : IsTowerFamily p K K' θ) : IsTowerFamily p K' K fun s ↦ (θ s).symm := fun s y ↦
  (θ (s + 1)).injective (by rw [RingEquiv.apply_symm_apply, ← hθ, RingEquiv.apply_symm_apply])

/-- The family of the composites "first `θ s`, then `θ' s`" of two families of field isomorphisms
of the levels that commute with the inclusions commutes with the inclusions. -/
theorem IsTowerFamily.trans {θ : ∀ s, unramifiedTower K p s ≃+* unramifiedTower K' p s}
    {θ' : ∀ s, unramifiedTower K' p s ≃+* unramifiedTower K'' p s} (hθ : IsTowerFamily p K K' θ)
    (hθ' : IsTowerFamily p K' K'' θ') : IsTowerFamily p K K'' fun s ↦ (θ s).trans (θ' s) :=
  fun s y ↦ by rw [RingEquiv.trans_apply, RingEquiv.trans_apply, hθ', hθ]

/-- A family of field isomorphisms of the levels that commutes with the inclusions of consecutive
levels commutes with the inclusions of all levels `s ≤ s'`. -/
theorem IsTowerFamily.inclusion_of_le {θ : ∀ s, unramifiedTower K p s ≃+* unramifiedTower K' p s}
    (hθ : IsTowerFamily p K K' θ) {s s' : ℕ} (h : s ≤ s') (y : unramifiedTower K p s) :
    (IntermediateField.inclusion (unramifiedTower_mono K' p h)).toRingHom (θ s y) =
      θ s' ((IntermediateField.inclusion (unramifiedTower_mono K p h)).toRingHom y) := by
  induction s', h using Nat.le_induction with
  | base => rfl
  | succ s' h ih =>
    have h' := hθ s' ((IntermediateField.inclusion (unramifiedTower_mono K p h)).toRingHom y)
    rw [← ih] at h'
    exact h'

variable (p K) in
/-- The family of the identities of the levels commutes with the inclusions. -/
theorem isTowerFamily_refl : IsTowerFamily p K K fun _ ↦ RingEquiv.refl _ := fun _ _ ↦ rfl

end Family

section Tower

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  {p : ℕ} [Fact p.Prime] [CharP E p]
  {K K' K'' : IntermediateField E (AlgebraicClosure E)} [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [ValuativeExtension E K] [FiniteDimensional E K]
  [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']
  [ValuativeExtension E K'] [FiniteDimensional E K']
  [ValuativeRel K''] [TopologicalSpace K''] [IsNonarchimedeanLocalField K'']
  [ValuativeExtension E K''] [FiniteDimensional E K'']
  {N0 : ℕ} (hN : Nat.card 𝓀[K] = p ^ N0) {π : 𝒪[K]} (hπ : Irreducible π)
  (hN' : Nat.card 𝓀[K'] = p ^ N0) {π' : 𝒪[K']} (hπ' : Irreducible π')
  (hN'' : Nat.card 𝓀[K''] = p ^ N0) {π'' : 𝒪[K'']} (hπ'' : Irreducible π'') [NeZero N0]

/-- The compatible system of a family `θ` of field isomorphisms of the levels of the towers of `K`
and `K'` that commutes with the inclusions (`hθ`): the maps induced by the inverses of the `θ s` on
the Artin–Schreier quotients, read in the charts of the two towers in `π` and `π'`. It is the
compatible system that the paper attaches to a compatible family of field isomorphisms
([Abrashkin 2010, §3.5][Abrashkin2010]). -/
def towerSystem (θ : ∀ s, unramifiedTower K p s ≃+* unramifiedTower K' p s)
    (hθ : IsTowerFamily p K K' θ) : CompatibleSystem (AlgebraicClosure E) p N0 :=
  CompatibleSystem.ofUnramifiedTower hN hπ hN' hπ'
    (fun s ↦ ArtinSchreierQuotient.map p (θ s).symm.toRingHom)
    (fun _ ↦ polarConj_map_symm_cond p _ _ _)
    (fun s ↦ ArtinSchreierQuotient.map_symm_comp_map p _ _ _ _ (hθ s))

/-- The endomorphism of level `s` of `towerSystem hN hπ hN' hπ' θ hθ` is `polarConj p` of the map
induced by the inverse of `θ s`, for the charts of the two towers at the level `s`. -/
theorem towerSystem_toLinearMap (θ : ∀ s, unramifiedTower K p s ≃+* unramifiedTower K' p s)
    (hθ : IsTowerFamily p K K' θ) (s : ℕ) :
    (towerSystem hN hπ hN' hπ' θ hθ).toLinearMap s =
      polarConj p (unramifiedTowerChart hN hπ s) (unramifiedTowerChart hN' hπ' s)
        (ArtinSchreierQuotient.map p (θ s).symm.toRingHom) (polarConj_map_symm_cond p _ _ _) :=
  rfl

/-- The system of `towerSystem` depends only on the family. -/
theorem towerSystem_congr {θ θ' : ∀ s, unramifiedTower K p s ≃+* unramifiedTower K' p s}
    (hθ : IsTowerFamily p K K' θ) (hθ' : IsTowerFamily p K K' θ') (h : θ = θ') :
    towerSystem hN hπ hN' hπ' θ hθ = towerSystem hN hπ hN' hπ' θ' hθ' := by
  subst h
  rfl

/-- The compatible system of the family of the composites "first `θ s`, then `θ' s`" is the
composite of the system of `θ` with that of `θ'`: transposition reverses composites. -/
theorem towerSystem_trans {θ : ∀ s, unramifiedTower K p s ≃+* unramifiedTower K' p s}
    {θ' : ∀ s, unramifiedTower K' p s ≃+* unramifiedTower K'' p s} (hθ : IsTowerFamily p K K' θ)
    (hθ' : IsTowerFamily p K' K'' θ') :
    towerSystem hN hπ hN'' hπ'' (fun s ↦ (θ s).trans (θ' s)) (hθ.trans hθ') =
      (towerSystem hN hπ hN' hπ' θ hθ).comp (towerSystem hN' hπ' hN'' hπ'' θ' hθ') :=
  CompatibleSystem.ext fun s ↦ by
    rw [CompatibleSystem.comp_toLinearMap, towerSystem_toLinearMap, towerSystem_toLinearMap,
      towerSystem_toLinearMap, polarConj_comp]
    congr 1
    rw [← ArtinSchreierQuotient.map_comp]
    rfl

/-- The compatible system of the family of the identities of the levels is the identity. -/
theorem towerSystem_refl :
    towerSystem hN hπ hN hπ (fun _ ↦ RingEquiv.refl _) (isTowerFamily_refl p K) =
      CompatibleSystem.id :=
  CompatibleSystem.ext fun s ↦ by
    rw [towerSystem_toLinearMap]
    have h : (RingEquiv.refl (unramifiedTower K p s)).symm.toRingHom = RingHom.id _ := rfl
    simp only [h, ArtinSchreierQuotient.map_id]
    exact polarConj_id p _

omit [NeZero N0] in
/-- The family of the level isomorphisms `levelIso hN hπ hN' hπ' ψ s` commutes with the
inclusions. -/
theorem isTowerFamily_levelIso
    (ψ : TauCeti.FormalCoordinate (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ 0))) :
    IsTowerFamily p K K' (levelIso hN hπ hN' hπ' ψ) := fun s y ↦
  levelIso_inclusion hN hπ hN' hπ' ψ (Nat.le_succ s) y

/-- The compatible system of the level isomorphisms of a formal coordinate `ψ` is the analytic
system of `ψ`. -/
theorem towerSystem_levelIso
    (ψ : TauCeti.FormalCoordinate (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ 0))) :
    towerSystem hN hπ hN' hπ' (levelIso hN hπ hN' hπ' ψ) (isTowerFamily_levelIso hN hπ hN' hπ' ψ) =
      CompatibleSystem.analyticSystem ψ :=
  CompatibleSystem.ext fun s ↦ by
    rw [towerSystem_toLinearMap, polarConj_levelIso, CompatibleSystem.analyticSystem_toLinearMap]

/-- The level Frobenius of a family `n` of classes `n s` modulo `N0 * p ^ s`: at the level `s`, the
power of exponent `(n s).val` of the level Frobenius. -/
def levelFrobeniusFamily (n : ∀ s, ZMod (N0 * p ^ s)) (s : ℕ) :
    unramifiedTower K p s ≃+* unramifiedTower K p s :=
  levelFrobenius hN hπ s (n s).val

/-- The level Frobenius of `x` at the level `s` depends only on the class of `x` modulo
`N0 * p ^ s`. -/
theorem levelFrobenius_val_cast (s x : ℕ) :
    levelFrobenius hN hπ s (x : ZMod (N0 * p ^ s)).val = levelFrobenius hN hπ s x := by
  rw [levelFrobenius, levelFrobenius, iterateFrobeniusEquiv_val_cast]

/-- For a compatible family `n` of classes, the level Frobenius of `n` commutes with the
inclusions. -/
theorem isTowerFamily_levelFrobeniusFamily {n : ∀ s, ZMod (N0 * p ^ s)}
    (hn : ∀ s, levelRed p N0 (Nat.le_succ s) (n (s + 1)) = n s) :
    IsTowerFamily p K K (levelFrobeniusFamily hN hπ n) := fun s y ↦ by
  have h : levelFrobenius hN hπ s (n s).val = levelFrobenius hN hπ s (n (s + 1)).val := by
    rw [← levelFrobenius_val_cast hN hπ s (n (s + 1)).val, ← hn s,
      ← levelRed_natCast p N0 (Nat.le_succ s) (n (s + 1)).val, ZMod.natCast_zmod_val]
  rw [levelFrobeniusFamily, levelFrobeniusFamily, h]
  exact levelFrobenius_inclusion hN hπ (Nat.le_succ s) _ y

/-- For a compatible family `n` of classes, the compatible system of the level Frobenius of `n` is
the Frobenius system of `n`. -/
theorem towerSystem_levelFrobeniusFamily {n : ∀ s, ZMod (N0 * p ^ s)}
    (hn : ∀ s, levelRed p N0 (Nat.le_succ s) (n (s + 1)) = n s) :
    towerSystem hN hπ hN hπ (levelFrobeniusFamily hN hπ n)
        (isTowerFamily_levelFrobeniusFamily hN hπ hn) =
      CompatibleSystem.frobeniusSystem n hn :=
  CompatibleSystem.ext fun s ↦ by
    rw [towerSystem_toLinearMap, levelFrobeniusFamily, polarConj_levelFrobenius,
      CompatibleSystem.frobeniusSystem_toLinearMap]

end Tower

end LocalFieldReconstruction
