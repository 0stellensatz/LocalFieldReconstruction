module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.CompatibleSystem.AnalyticSystems
public import LocalFieldReconstruction.EqualChar.CompatibleSystem.UnramifiedTower

/-!
# Compatible systems of the unramified towers read in their charts

Let `E` be a nonarchimedean local field of characteristic `p`, and let `K` and `K'` be finite
extensions of `E` in `AlgebraicClosure E` whose residue fields have `p ^ N0` elements, with
uniformizers `π` and `π'`. At every level `s`, the charts `unramifiedTowerChart hN hπ s` and
`unramifiedTowerChart hN' hπ' s` identify `unramifiedTower K p s` and `unramifiedTower K' p s` with
the Laurent series over the same level field `powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s)`
([Abrashkin 2010, §3][Abrashkin2010]). Read in these charts by `polarConj`, a linear map from the
Artin–Schreier quotient of `unramifiedTower K' p s` to that of `unramifiedTower K p s` becomes an
endomorphism of `levelSpace (AlgebraicClosure E) p N0 s`. This file shows that such maps form a
compatible system when they commute with the inclusions of the levels, because the charts and the
inclusions form commutative squares and `polarConj` commutes with the base change of the
coefficients.

It then reads two families of field isomorphisms of the levels in the charts. The level Frobenius
`levelFrobenius hN hπ s x` is the automorphism of `unramifiedTower K p s` that raises the constants
to the power `p ^ x` and fixes `π`, and the level isomorphism `levelIso hN hπ hN' hπ' ψ s` is the
isomorphism onto `unramifiedTower K' p s` that is the identity on the constants and sends `π` to the
series `ψ` in `π'`. Their compatible systems are the Frobenius systems and the analytic systems,
which are the systems of the automorphisms Fr(t) and of the isomorphisms η of the paper
([Abrashkin 2010, §3.5][Abrashkin2010]).

## Main definitions

* `LocalFieldReconstruction.CompatibleSystem.ofPolarConj`: the compatible system of a family of maps
  between the Artin–Schreier quotients of two families of fields, read through charts.
* `LocalFieldReconstruction.CompatibleSystem.ofUnramifiedTower`: the same for the levels of the
  unramified towers of `K` and `K'` and their charts.
* `LocalFieldReconstruction.levelFrobenius`: the automorphism of a level that is the `x`-th power of
  the Frobenius on the constants and fixes the uniformizer.
* `LocalFieldReconstruction.levelIso`: the isomorphism of the levels of `K` and `K'` that is the
  identity on the constants and sends the uniformizer of `K` to a series in that of `K'`.

## Main statements

* `LocalFieldReconstruction.polarQuotientMap_polarConj`: the maps read through charts commute with
  the base change of the coefficients.
* `LocalFieldReconstruction.inclusion_unramifiedTowerChart`: the charts of the levels commute with
  the inclusions of the levels.
* `LocalFieldReconstruction.polarConj_levelFrobenius`,
  `LocalFieldReconstruction.ofUnramifiedTower_levelFrobenius`: the maps of the level Frobenius are
  `frobeniusDual p x`, and their system is the Frobenius system of `x`.
* `LocalFieldReconstruction.polarConj_levelIso`,
  `LocalFieldReconstruction.ofUnramifiedTower_levelIso`: the maps of the level isomorphisms are
  `substDual p` of `ψ` read at the level, and their system is the analytic system of `ψ`.
* `LocalFieldReconstruction.polarConj_levelIso_trans_levelFrobenius`,
  `LocalFieldReconstruction.ofUnramifiedTower_levelIso_trans_levelFrobenius`: the same for a level
  isomorphism followed by the level Frobenius of `K'`.
* `LocalFieldReconstruction.frobeniusDual_val_cast`: `frobeniusDual p x` on a level depends only on
  the class of `x` modulo `N0 * p ^ s`.

## Implementation notes

* A morphism of the abelianized inertia groups modulo `p` from the level of `K` to that of `K'` is
  represented by its transpose, a linear map `g s` from the Artin–Schreier quotient of
  `unramifiedTower K' p s` to that of `unramifiedTower K p s`, so that the compatibility of the
  morphisms with the connecting morphisms becomes the hypothesis `hgi`, the commutation of the `g s`
  with the maps induced by the inclusions of the levels. The file takes the `g s` as data and does
  not mention Galois groups.
* A field isomorphism `f` of `unramifiedTower K p s` onto `unramifiedTower K' p s` enters through
  the map `ArtinSchreierQuotient.map p f.symm.toRingHom` induced by its inverse, the transpose of
  its action on the abelianized inertia groups. Transposition reverses composites, so that the
  system of `levelIso hN hπ hN' hπ' ψ s` followed by `levelFrobenius hN' hπ' s x` is the composite,
  by `LocalFieldReconstruction.CompatibleSystem.comp`, of the analytic system of `ψ` with the
  Frobenius system of `x`.
* The uniformizers `π` and `π'` are fixed once for all levels, as in the paper, and the formal
  coordinate `ψ` is taken over the level field of level `0` and read over every level through the
  inclusions of the level fields. The paper writes the isomorphisms of a compatible system of field
  isomorphisms as η_s followed by a power of exponent n_s of the Frobenius, with the η_s identities
  on the residue fields; here the η_s are the extensions of one isomorphism of level `0` and the
  exponent is one natural number, the case that the analytic and Frobenius systems cover.
* The charts carry Tau Ceti's structures of local fields on the levels in their definitions, so no
  such structure appears in the statements, and the inclusions of the levels are
  `IntermediateField.inclusion (unramifiedTower_mono K p h)` as ring homomorphisms.
* The commutative square `LocalFieldReconstruction.inclusion_unramifiedTowerChart` concerns the
  charts alone and does not mention compatible systems, so it lives in the namespace
  `LocalFieldReconstruction`, beside `unramifiedTowerChart` and
  `coe_unramifiedTowerChart_mapRingHom`, and not in `LocalFieldReconstruction.CompatibleSystem` with
  `LocalFieldReconstruction.CompatibleSystem.ofPolarConj` and
  `LocalFieldReconstruction.CompatibleSystem.ofUnramifiedTower`.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

open ValuativeRel IsLocalRing
open scoped LaurentSeries PowerSeries

namespace LocalFieldReconstruction

/-! ## Transported maps and the base change of the coefficients -/

section Natural

variable (p : ℕ) [Fact p.Prime] {k₁ k₂ : Type*} [Field k₁] [Field k₂] [CharP k₁ p] [CharP k₂ p]
  {F₁ F₁' F₂ F₂' : Type*} [Field F₁] [Field F₁'] [Field F₂] [Field F₂'] [CharP F₁ p] [CharP F₁' p]
  [CharP F₂ p] [CharP F₂' p]

/-- Let `k₁` and `k₂` be fields of characteristic `p`, `ι` a ring homomorphism from `k₁` to `k₂`,
and `F₁`, `F₁'`, `F₂`, `F₂'` fields of characteristic `p`, with ring isomorphisms `e₁`, `e₁'` from
the Laurent series over `k₁` onto `F₁`, `F₁'` and `e₂`, `e₂'` from the Laurent series over `k₂` onto
`F₂`, `F₂'`. Let `i` from `F₁` to `F₂` and `i'` from `F₁'` to `F₂'` be ring homomorphisms that the
charts carry to the base change `HahnSeries.mapRingHom ι` of the coefficients (`hi` and `hi'`), and
let `g₁` and `g₂` be linear maps of Artin–Schreier quotients that satisfy the hypothesis of
`polarConj` (`hg₁` and `hg₂`) and commute with the maps induced by `i'` and `i` (`hgi`). Then the
base change `polarQuotientMap p ι` of the coefficients carries `polarConj p e₁ e₁' g₁ hg₁` to
`polarConj p e₂ e₂' g₂ hg₂`: the transported maps commute with the base change when the fields and
the charts form commutative squares. -/
theorem polarQuotientMap_polarConj (ι : k₁ →+* k₂) (e₁ : k₁⸨X⸩ ≃+* F₁) (e₁' : k₁⸨X⸩ ≃+* F₁')
    (e₂ : k₂⸨X⸩ ≃+* F₂) (e₂' : k₂⸨X⸩ ≃+* F₂') (i : F₁ →+* F₂) (i' : F₁' →+* F₂')
    (hi : ∀ z, i (e₁ z) = e₂ (HahnSeries.mapRingHom ι z))
    (hi' : ∀ z, i' (e₁' z) = e₂' (HahnSeries.mapRingHom ι z))
    (g₁ : ArtinSchreierQuotient F₁' p →ₗ[ZMod p] ArtinSchreierQuotient F₁ p)
    (hg₁ : ∀ z ∈ integralPart k₁, ∃ z' ∈ integralPart k₁,
      g₁ (ArtinSchreierQuotient.mk p (e₁' z)) = ArtinSchreierQuotient.mk p (e₁ z'))
    (g₂ : ArtinSchreierQuotient F₂' p →ₗ[ZMod p] ArtinSchreierQuotient F₂ p)
    (hg₂ : ∀ z ∈ integralPart k₂, ∃ z' ∈ integralPart k₂,
      g₂ (ArtinSchreierQuotient.mk p (e₂' z)) = ArtinSchreierQuotient.mk p (e₂ z'))
    (hgi : g₂ ∘ₗ ArtinSchreierQuotient.map p i' = ArtinSchreierQuotient.map p i ∘ₗ g₁)
    (v : ArtinSchreierPolarQuotient k₁⸨X⸩ p (integralPart k₁)) :
    polarQuotientMap p ι (polarConj p e₁ e₁' g₁ hg₁ v) =
      polarConj p e₂ e₂' g₂ hg₂ (polarQuotientMap p ι v) := by
  refine ArtinSchreierPolarQuotient.induction_on p v fun z ↦ ?_
  obtain ⟨w, hw⟩ := ArtinSchreierQuotient.mk_surjective p
    ((ArtinSchreierQuotient.mapEquiv p e₁).symm (g₁ (ArtinSchreierQuotient.mk p (e₁' z))))
  have h₁ : g₁ (ArtinSchreierQuotient.mk p (e₁' z)) = ArtinSchreierQuotient.mk p (e₁ w) :=
    (LinearEquiv.symm_apply_eq _).1 hw.symm
  have h₂ : g₂ (ArtinSchreierQuotient.mk p (e₂' (HahnSeries.mapRingHom ι z))) =
      ArtinSchreierQuotient.mk p (e₂ (HahnSeries.mapRingHom ι w)) := by
    rw [← hi', ← ArtinSchreierQuotient.map_mk p i', ← LinearMap.comp_apply, hgi,
      LinearMap.comp_apply, h₁, ArtinSchreierQuotient.map_mk, hi]
  rw [polarConj_mk, ← hw, ArtinSchreierQuotient.toPolar_mk, polarQuotientMap_mk,
    polarQuotientMap_mk, polarConj_mk, h₂,
    (LinearEquiv.symm_apply_eq _).2 (ArtinSchreierQuotient.mapEquiv_mk p e₂ _).symm,
    ArtinSchreierQuotient.toPolar_mk]

omit [CharP k₁ p] [CharP k₂ p] in
/-- Let `F₁`, `F₁'`, `F₂`, `F₂'` be fields of characteristic `p`, `f` a ring isomorphism from `F₁`
onto `F₁'`, `f'` one from `F₂` onto `F₂'`, and `i` from `F₁` to `F₂` and `i'` from `F₁'` to `F₂'`
ring homomorphisms with `∀ y, i' (f y) = f' (i y)` (`h`). Then the maps induced on the
Artin–Schreier quotients by the inverses of `f` and `f'` commute with the maps induced by `i` and
`i'`. For a family of field isomorphisms of the levels of two towers that commutes with the
inclusions of the levels, this is the compatibility of the induced maps. -/
theorem ArtinSchreierQuotient.map_symm_comp_map (i : F₁ →+* F₂) (i' : F₁' →+* F₂')
    (f : F₁ ≃+* F₁') (f' : F₂ ≃+* F₂') (h : ∀ y, i' (f y) = f' (i y)) :
    ArtinSchreierQuotient.map p f'.symm.toRingHom ∘ₗ ArtinSchreierQuotient.map p i' =
      ArtinSchreierQuotient.map p i ∘ₗ ArtinSchreierQuotient.map p f.symm.toRingHom := by
  rw [← ArtinSchreierQuotient.map_comp, ← ArtinSchreierQuotient.map_comp]
  exact congrArg (ArtinSchreierQuotient.map p) (RingHom.ext fun y ↦
    f'.symm_apply_eq.2 (by rw [RingHom.comp_apply, ← h, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, f.apply_symm_apply]))

end Natural

/-! ## Compatible systems from transported maps -/

namespace CompatibleSystem

section Level

variable {Ω : Type*} [Field Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p] {N0 : ℕ}
  {F F' : ℕ → Type*} [∀ s, Field (F s)] [∀ s, Field (F' s)] [∀ s, CharP (F s) p]
  [∀ s, CharP (F' s) p] (e : ∀ s, LaurentSeries (powFixedSubfield Ω p (N0 * p ^ s)) ≃+* F s)
  (e' : ∀ s, LaurentSeries (powFixedSubfield Ω p (N0 * p ^ s)) ≃+* F' s)
  (i : ∀ s, F s →+* F (s + 1)) (i' : ∀ s, F' s →+* F' (s + 1))
  (hi : ∀ s z, i s (e s z) = e (s + 1) (HahnSeries.mapRingHom
    (Subfield.inclusion (powFixedSubfield_mul_pow_le (F := Ω) p N0 (Nat.le_succ s))) z))
  (hi' : ∀ s z, i' s (e' s z) = e' (s + 1) (HahnSeries.mapRingHom
    (Subfield.inclusion (powFixedSubfield_mul_pow_le (F := Ω) p N0 (Nat.le_succ s))) z))
  (g : ∀ s, ArtinSchreierQuotient (F' s) p →ₗ[ZMod p] ArtinSchreierQuotient (F s) p)
  (hg : ∀ s, ∀ z ∈ integralPart (powFixedSubfield Ω p (N0 * p ^ s)),
    ∃ z' ∈ integralPart (powFixedSubfield Ω p (N0 * p ^ s)),
      g s (ArtinSchreierQuotient.mk p (e' s z)) = ArtinSchreierQuotient.mk p (e s z'))
  (hgi : ∀ s, g (s + 1) ∘ₗ ArtinSchreierQuotient.map p (i' s) =
    ArtinSchreierQuotient.map p (i s) ∘ₗ g s)

/-- The compatible system of a family of linear maps `g s` from the Artin–Schreier quotient of a
field `F' s` to that of a field `F s`, read through ring isomorphisms `e s` and `e' s` from the
Laurent series over the level field of level `s` onto `F s` and `F' s`, where `F s` and `F' s` are
fields of characteristic `p` and the level fields are those of a field `Ω` of characteristic `p`:
its endomorphism of level `s` is `polarConj p (e s) (e' s) (g s) (hg s)`. The hypotheses are that
the ring homomorphisms `i s` from `F s` to `F (s + 1)` and `i' s` from `F' s` to `F' (s + 1)` are
read in the charts as the inclusion of the level fields applied to the coefficients (`hi` and
`hi'`), that every `g s` satisfies the hypothesis of `polarConj` (`hg`), and that the `g s` commute
with the maps induced by the `i s` and the `i' s` (`hgi`). When the `g s` are the transposes of
morphisms of the abelianized inertia groups modulo `p` of the levels, `hgi` is the transpose of the
compatibility of these morphisms with the connecting morphisms
([Abrashkin 2010, §3.3][Abrashkin2010]). -/
def ofPolarConj : CompatibleSystem Ω p N0 where
  toLinearMap s := polarConj p (e s) (e' s) (g s) (hg s)
  map_levelIncl s v := (polarQuotientMap_polarConj p _ (e s) (e' s) (e (s + 1)) (e' (s + 1))
    (i s) (i' s) (hi s) (hi' s) (g s) (hg s) (g (s + 1)) (hg (s + 1)) (hgi s) v).symm

/-- For the data and hypotheses of `LocalFieldReconstruction.CompatibleSystem.ofPolarConj`, the
endomorphism of level `s` of `ofPolarConj e e' i i' hi hi' g hg hgi` is
`polarConj p (e s) (e' s) (g s) (hg s)`. -/
@[simp]
theorem ofPolarConj_toLinearMap (s : ℕ) :
    (ofPolarConj e e' i i' hi hi' g hg hgi).toLinearMap s = polarConj p (e s) (e' s) (g s) (hg s) :=
  rfl

/-- For the data and hypotheses of `LocalFieldReconstruction.CompatibleSystem.ofPolarConj`, the
system `ofPolarConj e e' i i' hi hi' g hg hgi` is a compatible system `φ` if and only if, for every
`s`, `polarConj p (e s) (e' s) (g s) (hg s)` is the endomorphism of level `s` of `φ`. -/
theorem ofPolarConj_eq_iff (φ : CompatibleSystem Ω p N0) :
    ofPolarConj e e' i i' hi hi' g hg hgi = φ ↔
      ∀ s, polarConj p (e s) (e' s) (g s) (hg s) = φ.toLinearMap s :=
  ⟨fun h ↦ h ▸ fun _ ↦ rfl, fun h ↦ CompatibleSystem.ext h⟩

end Level

end CompatibleSystem

/-! ## Powers of the Frobenius of the level fields -/

/-- A ring homomorphism `f` between perfect rings of characteristic `p`, applied to the
coefficients, commutes with the `x`-th power of the Frobenius applied to the coefficients. -/
private theorem mapRingHom_laurentSeriesCongr_iterateFrobeniusEquiv {p : ℕ} [Fact p.Prime]
    {k k' : Type*} [CommRing k] [CommRing k'] [CharP k p] [CharP k' p] [PerfectRing k p]
    [PerfectRing k' p] (f : k →+* k') (x : ℕ) (z : LaurentSeries k) :
    HahnSeries.mapRingHom f (laurentSeriesCongr (iterateFrobeniusEquiv k p x) z) =
      laurentSeriesCongr (iterateFrobeniusEquiv k' p x) (HahnSeries.mapRingHom f z) :=
  HahnSeries.ext <| funext fun n ↦ by
    rw [HahnSeries.coeff_mapRingHom, coeff_laurentSeriesCongr, coeff_laurentSeriesCongr,
      HahnSeries.coeff_mapRingHom, iterateFrobeniusEquiv_def, iterateFrobeniusEquiv_def, map_pow]

section LevelField

variable {Ω : Type*} [Field Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p] (N0 : ℕ) [NeZero N0]

/-- For `N0 ≠ 0` and a field `Ω` of characteristic `p`, the `x`-th power of the Frobenius of the
level field of level `s` depends only on the class of `x` modulo `N0 * p ^ s`: it is the power of
exponent `(x : ZMod (N0 * p ^ s)).val`, the representative of that class below `N0 * p ^ s`. -/
theorem iterateFrobeniusEquiv_val_cast {s : ℕ} (x : ℕ) :
    iterateFrobeniusEquiv (powFixedSubfield Ω p (N0 * p ^ s)) p (x : ZMod (N0 * p ^ s)).val =
      iterateFrobeniusEquiv (powFixedSubfield Ω p (N0 * p ^ s)) p x :=
  RingEquiv.ext fun c ↦ by
    rw [iterateFrobeniusEquiv_def, iterateFrobeniusEquiv_def, pow_pow_val_cast]

/-- For `N0 ≠ 0` and a field `Ω` of characteristic `p`, the map `frobeniusDual p x` on the quotient
of level `s` depends only on the class of `x` modulo `N0 * p ^ s`: it is `frobeniusDual p` of the
representative `(x : ZMod (N0 * p ^ s)).val` of that class. So the endomorphism of level `s` of the
Frobenius system `LocalFieldReconstruction.CompatibleSystem.frobeniusSystemNat` of `x` is
`frobeniusDual p x`. -/
theorem frobeniusDual_val_cast {s : ℕ} (x : ℕ) :
    (frobeniusDual p (x : ZMod (N0 * p ^ s)).val :
        levelSpace Ω p N0 s ≃ₗ[ZMod p] levelSpace Ω p N0 s) = frobeniusDual p x := by
  rw [frobeniusDual, frobeniusDual, iterateFrobeniusEquiv_val_cast]

end LevelField

/-! ## The unramified towers in their charts -/

section Tower

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  {p : ℕ} [Fact p.Prime] [CharP E p]
  {K K' : IntermediateField E (AlgebraicClosure E)} [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [ValuativeExtension E K] [FiniteDimensional E K]
  [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']
  [ValuativeExtension E K'] [FiniteDimensional E K']
  {N0 : ℕ} (hN : Nat.card 𝓀[K] = p ^ N0) {π : 𝒪[K]} (hπ : Irreducible π)
  (hN' : Nat.card 𝓀[K'] = p ^ N0) {π' : 𝒪[K']} (hπ' : Irreducible π')

/-- Let `K` be a local field finite over a local field `E` of characteristic `p`, in
`AlgebraicClosure E`, with a residue field of `p ^ N0` elements (`hN`) and a uniformizer `π` (`hπ`).
For `s ≤ s'`, the inclusion of `unramifiedTower K p s` in `unramifiedTower K p s'` is read in the
charts in `π` as the inclusion of the level fields applied to the coefficients: the charts of the
levels and the inclusions of the levels form commutative squares
([Abrashkin 2010, §3][Abrashkin2010]). -/
theorem inclusion_unramifiedTowerChart {s s' : ℕ} (h : s ≤ s')
    (z : LaurentSeries (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s))) :
    (IntermediateField.inclusion (unramifiedTower_mono K p h)).toRingHom
        (unramifiedTowerChart hN hπ s z) =
      unramifiedTowerChart hN hπ s' (HahnSeries.mapRingHom (Subfield.inclusion
        (powFixedSubfield_mul_pow_le (F := AlgebraicClosure E) p N0 h)) z) :=
  Subtype.ext ((IntermediateField.coe_inclusion _ _).trans
    (coe_unramifiedTowerChart_mapRingHom h z).symm)

/-- Let `K` and `K'` be local fields finite over a local field `E` of characteristic `p`, in
`AlgebraicClosure E`, with residue fields of `p ^ N0` elements (`hN`, `hN'`) and uniformizers `π`,
`π'` (`hπ`, `hπ'`). The compatible system of a family of linear maps `g s` from the Artin–Schreier
quotient of `unramifiedTower K' p s` to that of `unramifiedTower K p s`, read in the charts of the
two towers in `π` and `π'`: it is `LocalFieldReconstruction.CompatibleSystem.ofPolarConj` for these
charts and for the inclusions of the levels. The hypotheses are that each `g s` maps the class of
the image of a power series under the chart of `unramifiedTower K' p s` to the class of the image of
a power series under the chart of `unramifiedTower K p s` (`hg`), and that the `g s` commute with
the maps induced by the inclusions of the levels (`hgi`). For the transposes of a compatible family
of morphisms of the abelianized inertia groups modulo `p` of the levels, `hgi` is the transpose of
their compatibility with the connecting morphisms, and the system is the paper's compatible system
of these morphisms, read with the uniformizers `π` and `π'` fixed once for all levels
([Abrashkin 2010, §§3, 3.3][Abrashkin2010]). -/
def CompatibleSystem.ofUnramifiedTower
    (g : ∀ s, ArtinSchreierQuotient (unramifiedTower K' p s) p →ₗ[ZMod p]
      ArtinSchreierQuotient (unramifiedTower K p s) p)
    (hg : ∀ s, ∀ z ∈ integralPart (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s)),
      ∃ z' ∈ integralPart (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s)),
        g s (ArtinSchreierQuotient.mk p (unramifiedTowerChart hN' hπ' s z)) =
          ArtinSchreierQuotient.mk p (unramifiedTowerChart hN hπ s z'))
    (hgi : ∀ s, g (s + 1) ∘ₗ ArtinSchreierQuotient.map p
        (IntermediateField.inclusion (unramifiedTower_mono K' p (Nat.le_succ s))).toRingHom =
      ArtinSchreierQuotient.map p
        (IntermediateField.inclusion (unramifiedTower_mono K p (Nat.le_succ s))).toRingHom ∘ₗ g s) :
    CompatibleSystem (AlgebraicClosure E) p N0 :=
  ofPolarConj (fun s ↦ unramifiedTowerChart hN hπ s) (fun s ↦ unramifiedTowerChart hN' hπ' s)
    (fun s ↦ (IntermediateField.inclusion (unramifiedTower_mono K p (Nat.le_succ s))).toRingHom)
    (fun s ↦ (IntermediateField.inclusion (unramifiedTower_mono K' p (Nat.le_succ s))).toRingHom)
    (fun s ↦ inclusion_unramifiedTowerChart hN hπ (Nat.le_succ s))
    (fun s ↦ inclusion_unramifiedTowerChart hN' hπ' (Nat.le_succ s)) g hg hgi

/-- For the data and hypotheses of `LocalFieldReconstruction.CompatibleSystem.ofUnramifiedTower`,
the endomorphism of level `s` of the system is `polarConj p` of `g s` for the charts of the two
towers at the level `s`. -/
@[simp]
theorem CompatibleSystem.ofUnramifiedTower_toLinearMap
    (g : ∀ s, ArtinSchreierQuotient (unramifiedTower K' p s) p →ₗ[ZMod p]
      ArtinSchreierQuotient (unramifiedTower K p s) p)
    (hg : ∀ s, ∀ z ∈ integralPart (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s)),
      ∃ z' ∈ integralPart (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s)),
        g s (ArtinSchreierQuotient.mk p (unramifiedTowerChart hN' hπ' s z)) =
          ArtinSchreierQuotient.mk p (unramifiedTowerChart hN hπ s z'))
    (hgi : ∀ s, g (s + 1) ∘ₗ ArtinSchreierQuotient.map p
        (IntermediateField.inclusion (unramifiedTower_mono K' p (Nat.le_succ s))).toRingHom =
      ArtinSchreierQuotient.map p
        (IntermediateField.inclusion (unramifiedTower_mono K p (Nat.le_succ s))).toRingHom ∘ₗ g s)
    (s : ℕ) :
    (CompatibleSystem.ofUnramifiedTower hN hπ hN' hπ' g hg hgi).toLinearMap s =
      polarConj p (unramifiedTowerChart hN hπ s) (unramifiedTowerChart hN' hπ' s) (g s) (hg s) :=
  rfl

/-! ## The level Frobenius -/

variable [NeZero N0]

/-- Let `K` be a local field finite over a local field `E` of characteristic `p`, in
`AlgebraicClosure E`, with a residue field of `p ^ N0` elements (`hN`) and a uniformizer `π` (`hπ`).
Let `N0 ≠ 0`. The automorphism of `unramifiedTower K p s` that the chart in `π` turns into the
`x`-th power of the Frobenius of the level field applied to the coefficients. It raises the
constants of the level to the power `p ^ x` and fixes `π`: it is the restriction to the level of the
`x`-th power of the automorphism Fr(t) of the paper, for the uniformizer t = `π`
([Abrashkin 2010, §3.5][Abrashkin2010]). -/
def levelFrobenius (s x : ℕ) : unramifiedTower K p s ≃+* unramifiedTower K p s :=
  ((unramifiedTowerChart hN hπ s).symm.trans (laurentSeriesCongr
    (iterateFrobeniusEquiv (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s)) p x))).trans
      (unramifiedTowerChart hN hπ s)

/-- Let `K` be a local field finite over a local field `E` of characteristic `p`, in
`AlgebraicClosure E`, with a residue field of `p ^ N0` elements (`hN`) and a uniformizer `π` (`hπ`).
Let `N0 ≠ 0`. The automorphism `levelFrobenius hN hπ s x` sends the image under the chart of a
Laurent series `z` to the image of the series obtained from `z` by applying the `x`-th power of the
Frobenius to the coefficients. -/
theorem levelFrobenius_chart (s x : ℕ)
    (z : LaurentSeries (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s))) :
    levelFrobenius hN hπ s x (unramifiedTowerChart hN hπ s z) =
      unramifiedTowerChart hN hπ s (laurentSeriesCongr
        (iterateFrobeniusEquiv (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s)) p x) z) := by
  rw [levelFrobenius, RingEquiv.trans_apply, RingEquiv.trans_apply, RingEquiv.symm_apply_apply]

/-- Let `K` be a local field finite over a local field `E` of characteristic `p`, in
`AlgebraicClosure E`, with a residue field of `p ^ N0` elements (`hN`) and a uniformizer `π` (`hπ`).
Let `N0 ≠ 0`. The map induced on the Artin–Schreier quotient of `unramifiedTower K p s` by the
inverse of `levelFrobenius hN hπ s x`, read in the chart in `π`, is `frobeniusDual p x`. It is the
transpose of the action of the `x`-th power of Fr(t) on the abelianized inertia group modulo `p` of
the level ([Abrashkin 2010, §3.5][Abrashkin2010]). -/
theorem polarConj_levelFrobenius (s x : ℕ) :
    polarConj p (unramifiedTowerChart hN hπ s) (unramifiedTowerChart hN hπ s)
        (ArtinSchreierQuotient.map p (levelFrobenius hN hπ s x).symm.toRingHom)
        (polarConj_map_symm_cond p _ _ _) =
      (frobeniusDual p x : levelSpace (AlgebraicClosure E) p N0 s ≃ₗ[ZMod p]
        levelSpace (AlgebraicClosure E) p N0 s) := by
  rw [polarConj_map_symm]
  have h : ((unramifiedTowerChart hN hπ s).trans (levelFrobenius hN hπ s x)).trans
      (unramifiedTowerChart hN hπ s).symm = laurentSeriesCongr
        (iterateFrobeniusEquiv (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s)) p x) :=
    RingEquiv.ext fun z ↦ by
      rw [RingEquiv.trans_apply, RingEquiv.trans_apply, levelFrobenius_chart,
        RingEquiv.symm_apply_apply]
  rw [h]
  rfl

/-- Let `K` be a local field finite over a local field `E` of characteristic `p`, in
`AlgebraicClosure E`, with a residue field of `p ^ N0` elements (`hN`) and a uniformizer `π` (`hπ`).
Let `N0 ≠ 0`. For `s ≤ s'`, the inclusion of `unramifiedTower K p s` in `unramifiedTower K p s'`
commutes with `levelFrobenius hN hπ s x` and `levelFrobenius hN hπ s' x`: these automorphisms are
the restrictions to the levels of one automorphism Fr(t) of the union of the levels
([Abrashkin 2010, §3.5][Abrashkin2010]). -/
theorem levelFrobenius_inclusion {s s' : ℕ} (h : s ≤ s') (x : ℕ) (y : unramifiedTower K p s) :
    (IntermediateField.inclusion (unramifiedTower_mono K p h)).toRingHom
        (levelFrobenius hN hπ s x y) =
      levelFrobenius hN hπ s' x
        ((IntermediateField.inclusion (unramifiedTower_mono K p h)).toRingHom y) := by
  obtain ⟨z, rfl⟩ := (unramifiedTowerChart hN hπ s).surjective y
  rw [levelFrobenius_chart, inclusion_unramifiedTowerChart hN hπ h,
    inclusion_unramifiedTowerChart hN hπ h, levelFrobenius_chart,
    mapRingHom_laurentSeriesCongr_iterateFrobeniusEquiv]

/-- Let `K` be a local field finite over a local field `E` of characteristic `p`, in
`AlgebraicClosure E`, with a residue field of `p ^ N0` elements (`hN`) and a uniformizer `π` (`hπ`).
Let `N0 ≠ 0`. For `s ≤ s'`, the inclusion of `unramifiedTower K p s` in `unramifiedTower K p s'`
commutes with the inverses of `levelFrobenius hN hπ s x` and `levelFrobenius hN hπ s' x`. -/
theorem levelFrobenius_symm_inclusion {s s' : ℕ} (h : s ≤ s') (x : ℕ)
    (y : unramifiedTower K p s) :
    (IntermediateField.inclusion (unramifiedTower_mono K p h)).toRingHom
        ((levelFrobenius hN hπ s x).symm y) =
      (levelFrobenius hN hπ s' x).symm
        ((IntermediateField.inclusion (unramifiedTower_mono K p h)).toRingHom y) := by
  refine (levelFrobenius hN hπ s' x).injective ?_
  rw [RingEquiv.apply_symm_apply, ← levelFrobenius_inclusion hN hπ h, RingEquiv.apply_symm_apply]

/-- Let `K` be a local field finite over a local field `E` of characteristic `p`, in
`AlgebraicClosure E`, with a residue field of `p ^ N0` elements (`hN`) and a uniformizer `π` (`hπ`).
Let `N0 ≠ 0`. The compatible system of the maps induced on the Artin–Schreier quotients by the
inverses of the automorphisms `levelFrobenius hN hπ s x`, with the chart in `π` on both sides, is
the Frobenius system `LocalFieldReconstruction.CompatibleSystem.frobeniusSystemNat` of `x`: the
system of the `x`-th power of the automorphism Fr(t) of the paper is the Frobenius system of `x`
([Abrashkin 2010, §3.5][Abrashkin2010]). -/
theorem ofUnramifiedTower_levelFrobenius (x : ℕ) :
    CompatibleSystem.ofUnramifiedTower hN hπ hN hπ
        (fun s ↦ ArtinSchreierQuotient.map p (levelFrobenius hN hπ s x).symm.toRingHom)
        (fun _ ↦ polarConj_map_symm_cond p _ _ _)
        (fun s ↦ ArtinSchreierQuotient.map_symm_comp_map p _ _ _ _
          (levelFrobenius_inclusion hN hπ (Nat.le_succ s) x)) =
      CompatibleSystem.frobeniusSystemNat x :=
  CompatibleSystem.ext fun s ↦ by
    rw [CompatibleSystem.ofUnramifiedTower_toLinearMap, polarConj_levelFrobenius,
      CompatibleSystem.frobeniusSystemNat_toLinearMap, frobeniusDual_val_cast]

/-! ## The level isomorphisms -/

variable (ψ : TauCeti.FormalCoordinate (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ 0)))

/-- Let `K` and `K'` be local fields finite over a local field `E` of characteristic `p`, in
`AlgebraicClosure E`, with residue fields of `p ^ N0` elements (`hN`, `hN'`) and uniformizers `π`,
`π'` (`hπ`, `hπ'`). Let `ψ` be a formal coordinate over the level field of level `0`. The
isomorphism of `unramifiedTower K p s` onto `unramifiedTower K' p s` that the charts in `π` and `π'`
turn into the substitution of `ψ`, read over the level field of level `s`. It is the identity on the
constants of the level and sends `π` to the series `ψ` in `π'`: it is the extension to the level `s`
of the isomorphism of `K` onto `K'` that is the identity on the residue field and sends the
uniformizer t = `π` to ψ(t′), for t′ = `π'`, the isomorphism η of the paper and its extension η_s.
For `s = 0` it is η itself, through the equality of `unramifiedTower K p 0` and `K`
([Abrashkin 2010, §3.5][Abrashkin2010]). -/
def levelIso (s : ℕ) : unramifiedTower K p s ≃+* unramifiedTower K' p s :=
  ((unramifiedTowerChart hN hπ s).symm.trans
    (TauCeti.LaurentSeries.substAlgEquiv (TauCeti.FormalCoordinate.map (Subfield.inclusion
      (powFixedSubfield_mul_pow_le (F := AlgebraicClosure E) p N0 (Nat.zero_le s)))
        ψ)).toRingEquiv).trans (unramifiedTowerChart hN' hπ' s)

omit [NeZero N0] in
/-- Let `K` and `K'` be local fields finite over a local field `E` of characteristic `p`, in
`AlgebraicClosure E`, with residue fields of `p ^ N0` elements (`hN`, `hN'`) and uniformizers `π`,
`π'` (`hπ`, `hπ'`). Let `ψ` be a formal coordinate over the level field of level `0`. The
isomorphism `levelIso hN hπ hN' hπ' ψ s` sends the image under the chart of `unramifiedTower K p s`
of a Laurent series `z` to the image under the chart of `unramifiedTower K' p s` of the substitution
into `z` of `ψ` read over the level field of level `s`. -/
theorem levelIso_chart (s : ℕ)
    (z : LaurentSeries (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s))) :
    levelIso hN hπ hN' hπ' ψ s (unramifiedTowerChart hN hπ s z) =
      unramifiedTowerChart hN' hπ' s (TauCeti.LaurentSeries.substAlgEquiv
        (TauCeti.FormalCoordinate.map (Subfield.inclusion
          (powFixedSubfield_mul_pow_le (F := AlgebraicClosure E) p N0 (Nat.zero_le s))) ψ) z) := by
  rw [levelIso, RingEquiv.trans_apply, RingEquiv.trans_apply, RingEquiv.symm_apply_apply,
    AlgEquiv.coe_toRingEquiv]

/-- Let `K` and `K'` be local fields finite over a local field `E` of characteristic `p`, in
`AlgebraicClosure E`, with residue fields of `p ^ N0` elements (`hN`, `hN'`) and uniformizers `π`,
`π'` (`hπ`, `hπ'`). Let `N0 ≠ 0`. Let `ψ` be a formal coordinate over the level field of level `0`.
The map induced on the Artin–Schreier quotients by the inverse of `levelIso hN hπ hN' hπ' ψ s`, read
in the charts in `π` and `π'`, is `substDual p` of `ψ` read over the level field of level `s`. It is
the transpose of the action of the isomorphism η_s of the levels on the abelianized inertia groups
modulo `p` ([Abrashkin 2010, §3.5][Abrashkin2010]). -/
theorem polarConj_levelIso (s : ℕ) :
    polarConj p (unramifiedTowerChart hN hπ s) (unramifiedTowerChart hN' hπ' s)
        (ArtinSchreierQuotient.map p (levelIso hN hπ hN' hπ' ψ s).symm.toRingHom)
        (polarConj_map_symm_cond p _ _ _) =
      (substDual p (TauCeti.FormalCoordinate.map (Subfield.inclusion
          (powFixedSubfield_mul_pow_le (F := AlgebraicClosure E) p N0 (Nat.zero_le s))) ψ) :
        levelSpace (AlgebraicClosure E) p N0 s ≃ₗ[ZMod p]
          levelSpace (AlgebraicClosure E) p N0 s) := by
  rw [polarConj_map_symm]
  have h : ((unramifiedTowerChart hN hπ s).trans (levelIso hN hπ hN' hπ' ψ s)).trans
      (unramifiedTowerChart hN' hπ' s).symm = (TauCeti.LaurentSeries.substAlgEquiv
        (TauCeti.FormalCoordinate.map (Subfield.inclusion
          (powFixedSubfield_mul_pow_le (F := AlgebraicClosure E) p N0 (Nat.zero_le s)))
            ψ)).toRingEquiv :=
    RingEquiv.ext fun z ↦ by
      rw [RingEquiv.trans_apply, RingEquiv.trans_apply, levelIso_chart,
        RingEquiv.symm_apply_apply, AlgEquiv.coe_toRingEquiv]
  rw [h, polarAut_substAlgEquiv_symm]

omit [NeZero N0] in
/-- Let `K` and `K'` be local fields finite over a local field `E` of characteristic `p`, in
`AlgebraicClosure E`, with residue fields of `p ^ N0` elements (`hN`, `hN'`) and uniformizers `π`,
`π'` (`hπ`, `hπ'`). Let `ψ` be a formal coordinate over the level field of level `0`. For `s ≤ s'`,
the inclusions of the levels commute with `levelIso hN hπ hN' hπ' ψ s` and
`levelIso hN hπ hN' hπ' ψ s'`: these isomorphisms are the restrictions to the levels of one
isomorphism of the unions of the levels, the natural extension of η in the paper
([Abrashkin 2010, §3.5][Abrashkin2010]). -/
theorem levelIso_inclusion {s s' : ℕ} (h : s ≤ s') (y : unramifiedTower K p s) :
    (IntermediateField.inclusion (unramifiedTower_mono K' p h)).toRingHom
        (levelIso hN hπ hN' hπ' ψ s y) =
      levelIso hN hπ hN' hπ' ψ s'
        ((IntermediateField.inclusion (unramifiedTower_mono K p h)).toRingHom y) := by
  obtain ⟨z, rfl⟩ := (unramifiedTowerChart hN hπ s).surjective y
  -- the level field of level `0` is included in that of level `s'` through that of level `s`
  have hι : (Subfield.inclusion
        (powFixedSubfield_mul_pow_le (F := AlgebraicClosure E) p N0 h)).comp
      (Subfield.inclusion
        (powFixedSubfield_mul_pow_le (F := AlgebraicClosure E) p N0 (Nat.zero_le s))) =
      Subfield.inclusion
        (powFixedSubfield_mul_pow_le (F := AlgebraicClosure E) p N0 (Nat.zero_le s')) :=
    RingHom.ext fun _ ↦ rfl
  rw [levelIso_chart, inclusion_unramifiedTowerChart hN' hπ' h,
    inclusion_unramifiedTowerChart hN hπ h, levelIso_chart,
    TauCeti.LaurentSeries.mapRingHom_substAlgEquiv, ← TauCeti.FormalCoordinate.map_comp, hι]

omit [NeZero N0] in
/-- Let `K` and `K'` be local fields finite over a local field `E` of characteristic `p`, in
`AlgebraicClosure E`, with residue fields of `p ^ N0` elements (`hN`, `hN'`) and uniformizers `π`,
`π'` (`hπ`, `hπ'`). Let `ψ` be a formal coordinate over the level field of level `0`. For `s ≤ s'`,
the inclusions of the levels commute with the inverses of `levelIso hN hπ hN' hπ' ψ s` and
`levelIso hN hπ hN' hπ' ψ s'`. -/
theorem levelIso_symm_inclusion {s s' : ℕ} (h : s ≤ s') (y : unramifiedTower K' p s) :
    (IntermediateField.inclusion (unramifiedTower_mono K p h)).toRingHom
        ((levelIso hN hπ hN' hπ' ψ s).symm y) =
      (levelIso hN hπ hN' hπ' ψ s').symm
        ((IntermediateField.inclusion (unramifiedTower_mono K' p h)).toRingHom y) := by
  refine (levelIso hN hπ hN' hπ' ψ s').injective ?_
  rw [RingEquiv.apply_symm_apply, ← levelIso_inclusion hN hπ hN' hπ' ψ h,
    RingEquiv.apply_symm_apply]

/-- Let `K` and `K'` be local fields finite over a local field `E` of characteristic `p`, in
`AlgebraicClosure E`, with residue fields of `p ^ N0` elements (`hN`, `hN'`) and uniformizers `π`,
`π'` (`hπ`, `hπ'`). Let `N0 ≠ 0`. Let `ψ` be a formal coordinate over the level field of level `0`.
The compatible system of the maps induced on the Artin–Schreier quotients by the inverses of the
isomorphisms `levelIso hN hπ hN' hπ' ψ s` is the analytic system of `ψ`: the compatible system that
the paper attaches to η is the system of the field isomorphisms η_s of the levels
([Abrashkin 2010, §3.5][Abrashkin2010]). -/
theorem ofUnramifiedTower_levelIso :
    CompatibleSystem.ofUnramifiedTower hN hπ hN' hπ'
        (fun s ↦ ArtinSchreierQuotient.map p (levelIso hN hπ hN' hπ' ψ s).symm.toRingHom)
        (fun _ ↦ polarConj_map_symm_cond p _ _ _)
        (fun s ↦ ArtinSchreierQuotient.map_symm_comp_map p _ _ _ _
          (levelIso_inclusion hN hπ hN' hπ' ψ (Nat.le_succ s))) =
      CompatibleSystem.analyticSystem ψ :=
  CompatibleSystem.ext fun s ↦ by
    rw [CompatibleSystem.ofUnramifiedTower_toLinearMap, polarConj_levelIso,
      CompatibleSystem.analyticSystem_toLinearMap]

/-- Let `K` and `K'` be local fields finite over a local field `E` of characteristic `p`, in
`AlgebraicClosure E`, with residue fields of `p ^ N0` elements (`hN`, `hN'`) and uniformizers `π`,
`π'` (`hπ`, `hπ'`). Let `N0 ≠ 0`. Let `ψ` be a formal coordinate over the level field of level `0`.
Let θ be the isomorphism `levelIso hN hπ hN' hπ' ψ s` followed by `levelFrobenius hN' hπ' s x`, the
`x`-th power of the Frobenius of `K'` at the level. The map induced on the Artin–Schreier quotients
by the inverse of θ, read in the charts in `π` and `π'`, is the product of `substDual p` of `ψ` read
over the level field of level `s` and of `frobeniusDual p x`. These are the isomorphisms θ_s of the
paper, which it writes as η_s followed by the power of exponent n_s of Fr(t′), here with the
exponent `x` ([Abrashkin 2010, §3.5][Abrashkin2010]). -/
theorem polarConj_levelIso_trans_levelFrobenius (s x : ℕ) :
    polarConj p (unramifiedTowerChart hN hπ s) (unramifiedTowerChart hN' hπ' s)
        (ArtinSchreierQuotient.map p
          ((levelIso hN hπ hN' hπ' ψ s).trans (levelFrobenius hN' hπ' s x)).symm.toRingHom)
        (polarConj_map_symm_cond p _ _ _) =
      (substDual p (TauCeti.FormalCoordinate.map (Subfield.inclusion
          (powFixedSubfield_mul_pow_le (F := AlgebraicClosure E) p N0 (Nat.zero_le s))) ψ) *
            frobeniusDual p x :
        levelSpace (AlgebraicClosure E) p N0 s ≃ₗ[ZMod p]
          levelSpace (AlgebraicClosure E) p N0 s) := by
  rw [polarConj_map_symm]
  have h : ((unramifiedTowerChart hN hπ s).trans
      ((levelIso hN hπ hN' hπ' ψ s).trans (levelFrobenius hN' hπ' s x))).trans
        (unramifiedTowerChart hN' hπ' s).symm = (TauCeti.LaurentSeries.substAlgEquiv
          (TauCeti.FormalCoordinate.map (Subfield.inclusion
            (powFixedSubfield_mul_pow_le (F := AlgebraicClosure E) p N0 (Nat.zero_le s)))
              ψ)).toRingEquiv.trans (laurentSeriesCongr (iterateFrobeniusEquiv
                (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s)) p x)) :=
    RingEquiv.ext fun z ↦ by
      rw [RingEquiv.trans_apply, RingEquiv.trans_apply, RingEquiv.trans_apply, levelIso_chart,
        levelFrobenius_chart, RingEquiv.symm_apply_apply, RingEquiv.trans_apply,
        AlgEquiv.coe_toRingEquiv]
  rw [h, polarAut_symm_substAlgEquiv_trans]

/-- Let `K` and `K'` be local fields finite over a local field `E` of characteristic `p`, in
`AlgebraicClosure E`, with residue fields of `p ^ N0` elements (`hN`, `hN'`) and uniformizers `π`,
`π'` (`hπ`, `hπ'`). Let `N0 ≠ 0`. Let `ψ` be a formal coordinate over the level field of level `0`.
The compatible system of the maps induced on the Artin–Schreier quotients by the inverses of the
isomorphisms `levelIso hN hπ hN' hπ' ψ s` followed by `levelFrobenius hN' hπ' s x` is the composite,
by `LocalFieldReconstruction.CompatibleSystem.comp`, of the analytic system of `ψ` with the
Frobenius system of `x`. By
`LocalFieldReconstruction.CompatibleSystem.isSpecial_comp_frobeniusSystem_iff`, it is special if and
only if the class of `x` modulo every `N0 * p ^ s` vanishes, as the paper states for the systems of
the isomorphisms θ_s ([Abrashkin 2010, §3.5][Abrashkin2010]). -/
theorem ofUnramifiedTower_levelIso_trans_levelFrobenius (x : ℕ) :
    CompatibleSystem.ofUnramifiedTower hN hπ hN' hπ'
        (fun s ↦ ArtinSchreierQuotient.map p
          ((levelIso hN hπ hN' hπ' ψ s).trans (levelFrobenius hN' hπ' s x)).symm.toRingHom)
        (fun _ ↦ polarConj_map_symm_cond p _ _ _)
        (fun s ↦ ArtinSchreierQuotient.map_symm_comp_map p _ _ _ _ fun y ↦ by
          rw [RingEquiv.trans_apply, RingEquiv.trans_apply,
            levelFrobenius_inclusion hN' hπ' (Nat.le_succ s),
            levelIso_inclusion hN hπ hN' hπ' ψ (Nat.le_succ s)]) =
      (CompatibleSystem.analyticSystem ψ).comp (CompatibleSystem.frobeniusSystemNat x) :=
  CompatibleSystem.ext fun s ↦ by
    rw [CompatibleSystem.ofUnramifiedTower_toLinearMap, polarConj_levelIso_trans_levelFrobenius,
      CompatibleSystem.comp_toLinearMap, CompatibleSystem.analyticSystem_toLinearMap,
      CompatibleSystem.frobeniusSystemNat_toLinearMap, frobeniusDual_val_cast,
      LinearEquiv.coe_toLinearMap_mul]
    rfl

end Tower

end LocalFieldReconstruction
