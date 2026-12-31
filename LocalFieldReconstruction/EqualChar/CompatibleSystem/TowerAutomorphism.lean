module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.CompatibleSystem.TowerFamily
public import LocalFieldReconstruction.EqualChar.Analytic.LaurentSeriesAutomorphism
public import LocalFieldReconstruction.EqualChar.ProP.InertiaConditionC

/-!
# The automorphism families of an unramified tower

Let `E` be a nonarchimedean local field of characteristic `p` and `K` a finite extension of `E` in
`AlgebraicClosure E` whose residue field has `p ^ N0` elements, with a uniformizer `π`. This file
shows that a family `ν` of ring automorphisms of the levels `unramifiedTower K p s` that commutes
with the inclusions of the levels is, at every level `s`, a power of the level Frobenius followed by
the level isomorphism of one formal coordinate `ψ` over the level field of level `0`; the exponents
form a compatible family of classes `n s` modulo `N0 * p ^ s`. Its compatible system is therefore
the Frobenius system of `n` composed with the analytic system of `ψ`, and it is normalized only for
the identity family. This is the rigidity of the field isomorphisms that the paper uses to identify
the field isomorphism attached to an isomorphism of Galois groups
([Abrashkin 2010, §3.5][Abrashkin2010]).

## Main statements

* `LocalFieldReconstruction.exists_eq_iterateFrobeniusEquiv`: every ring automorphism of a finite
  field of characteristic `p` is a power of the Frobenius.
* `LocalFieldReconstruction.eq_levelFrobeniusFamily_trans_levelIso`: the classification of the
  automorphism families of the tower.
* `LocalFieldReconstruction.towerSystem_eq_frobeniusSystem_comp`: their compatible systems.
* `LocalFieldReconstruction.eq_refl_of_isNormalized_towerSystem`: an automorphism family of the
  tower whose system is normalized is the identity.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

open ValuativeRel IsLocalRing HahnSeries
open scoped LaurentSeries PowerSeries

namespace LocalFieldReconstruction

/-! ## Automorphisms of finite fields -/

section FiniteField

variable {k : Type*} [Field k] [Finite k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]

/-- The `x`-th power of the Frobenius of a finite field `k` of characteristic `p` is the `x`-th
power of Mathlib's Frobenius automorphism of `k` over `ZMod p`. -/
private theorem coe_iterateFrobeniusEquiv_eq (x : ℕ) :
    letI := ZMod.algebra k p
    ⇑(iterateFrobeniusEquiv k p x) =
      ⇑(FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k ^ x) := by
  let := ZMod.algebra k p
  have := Fintype.ofFinite k
  funext c
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card,
    iterateFrobeniusEquiv_def]

/-- Every ring automorphism of a finite field `k` of characteristic `p` is a power of the
Frobenius. -/
theorem exists_eq_iterateFrobeniusEquiv (φ : k ≃+* k) :
    ∃ x : ℕ, φ = iterateFrobeniusEquiv k p x := by
  let := ZMod.algebra k p
  have := Fintype.ofFinite k
  let φ' : k ≃ₐ[ZMod p] k := AlgEquiv.ofCommutes φ fun x ↦
    congrArg (fun f : ZMod p →+* k ↦ f x) (Subsingleton.elim (φ.toRingHom.comp (algebraMap _ _))
      (algebraMap _ _))
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) k).2 φ'
  have hn' : FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k ^ (n : ℕ) = φ' := hn
  refine ⟨n.val, RingEquiv.ext fun c ↦ ?_⟩
  rw [coe_iterateFrobeniusEquiv_eq, hn']
  rfl

/-- Two powers of the Frobenius of a finite field `k` of characteristic `p` agree only if their
exponents are congruent modulo the degree of `k` over `ZMod p`. -/
theorem modEq_of_iterateFrobeniusEquiv_eq {a b : ℕ}
    (h : iterateFrobeniusEquiv k p a = iterateFrobeniusEquiv k p b) :
    letI := ZMod.algebra k p
    a ≡ b [MOD Module.finrank (ZMod p) k] := by
  let := ZMod.algebra k p
  have := Fintype.ofFinite k
  rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, ← pow_eq_pow_iff_modEq]
  exact AlgEquiv.ext fun c ↦ by
    rw [← coe_iterateFrobeniusEquiv_eq, ← coe_iterateFrobeniusEquiv_eq, h]

end FiniteField

section LevelField

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]

/-- Two powers of the Frobenius of the level field `powFixedSubfield Ω p M` agree only if their
exponents have the same class modulo `M`. -/
theorem natCast_eq_of_iterateFrobeniusEquiv_eq {M : ℕ} [NeZero M] {a b : ℕ}
    (h : iterateFrobeniusEquiv (powFixedSubfield Ω p M) p a =
      iterateFrobeniusEquiv (powFixedSubfield Ω p M) p b) :
    (a : ZMod M) = b := by
  let := ZMod.algebra (powFixedSubfield Ω p M) p
  have := Fintype.ofFinite (powFixedSubfield Ω p M)
  have hM : Module.finrank (ZMod p) (powFixedSubfield Ω p M) = M := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod p) (V := powFixedSubfield Ω p M)
    rw [ZMod.card, ← Nat.card_eq_fintype_card, natCard_powFixedSubfield] at h1
    exact (Nat.pow_right_injective hp.out.two_le h1).symm
  rw [ZMod.natCast_eq_natCast_iff, ← hM]
  exact modEq_of_iterateFrobeniusEquiv_eq p h

end LevelField

/-! ## Automorphisms of Laurent series over a finite field -/

section Laurent

variable {k : Type*} [Field k] [Finite k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]

variable (p) in
/-- The ring automorphism of a finite field `k` of characteristic `p` by which a ring automorphism
`ε` of `k⸨X⸩` acts on the constants. -/
def constAut (ε : k⸨X⸩ ≃+* k⸨X⸩) : k ≃+* k :=
  have hC : ∀ c, ε (C c) = C ((ε (C c)).coeff 0) := map_C_eq (p := p) ε
  let φ : k →+* k :=
    { toFun := fun c ↦ (ε (C c)).coeff 0
      map_one' := by simp
      map_mul' := fun a b ↦ C_injective (Γ := ℤ) (by
        rw [← hC (a * b), map_mul C, map_mul ε, map_mul C]
        exact congrArg₂ _ (hC a) (hC b))
      map_zero' := by simp
      map_add' := fun a b ↦ C_injective (Γ := ℤ) (by
        rw [← hC (a + b), map_add C, map_add ε, map_add C]
        exact congrArg₂ _ (hC a) (hC b)) }
  RingEquiv.ofBijective φ (Finite.injective_iff_bijective.1 φ.injective)

variable (p) in
/-- A ring automorphism `ε` of `k⸨X⸩` sends the constant `c` to the constant `constAut p ε c`. -/
theorem map_C_eq_constAut (ε : k⸨X⸩ ≃+* k⸨X⸩) (c : k) :
    ε (C c) = C (constAut p ε c) :=
  map_C_eq (p := p) ε c

/-- Two ring automorphisms of `k⸨X⸩` that agree on the constants and on the variable are equal. -/
theorem ringEquiv_ext_of_C_of_X {ε ε' : k⸨X⸩ ≃+* k⸨X⸩} (hC : ∀ c, ε (C c) = ε' (C c))
    (hX : ε (single 1 1) = ε' (single 1 1)) : ε = ε' := by
  have h := eq_refl_of_map_C_of_map_X (ε.trans ε'.symm)
    (fun c ↦ by rw [RingEquiv.trans_apply, hC, RingEquiv.symm_apply_apply])
    (by rw [RingEquiv.trans_apply, hX, RingEquiv.symm_apply_apply])
  exact RingEquiv.ext fun x ↦ (RingEquiv.symm_apply_eq ε').1 congr($h x)

end Laurent

/-- The base change of the coefficients sends the constant `c` to the constant of the image of
`c`. -/
theorem mapRingHom_C {k k' : Type*} [Field k] [Field k'] (f : k →+* k') (c : k) :
    HahnSeries.mapRingHom f (C c : k⸨X⸩) = C (f c) := by
  ext j
  rw [C_apply, C_apply, coeff_mapRingHom, coeff_single, coeff_single, apply_ite f, map_zero]

/-- The base change of the coefficients sends the variable to the variable. -/
theorem mapRingHom_single_one {k k' : Type*} [Field k] [Field k'] (f : k →+* k') :
    HahnSeries.mapRingHom f (single 1 1 : k⸨X⸩) = single 1 1 := by
  ext j
  rw [coeff_mapRingHom, coeff_single, coeff_single, apply_ite f, map_zero, map_one]

/-- The substitution of a formal coordinate `ψ` sends the variable to `ψ`. -/
theorem substAlgEquiv_single_one {k : Type*} [Field k] (ψ : TauCeti.FormalCoordinate k) :
    TauCeti.LaurentSeries.substAlgEquiv ψ (single 1 1) = (ψ.toPowerSeries : k⸨X⸩) := by
  rw [TauCeti.LaurentSeries.coe_substAlgEquiv, TauCeti.LaurentSeries.substAlgHom_single_one]

/-- The substitution of a formal coordinate fixes the constants. -/
theorem substAlgEquiv_C {k : Type*} [Field k] (ψ : TauCeti.FormalCoordinate k) (c : k) :
    TauCeti.LaurentSeries.substAlgEquiv ψ (C c) = C c := by
  rw [← mul_one (C c), HahnSeries.C_mul_eq_smul, map_smul, map_one]

/-- `laurentSeriesCongr e` is the base change of the coefficients along `e`. -/
theorem laurentSeriesCongr_eq_mapRingHom {k k' : Type*} [Field k] [Field k'] (e : k ≃+* k')
    (f : k⸨X⸩) : laurentSeriesCongr e f = HahnSeries.mapRingHom (e : k →+* k') f :=
  rfl

/-- `laurentSeriesCongr` of the identity is the identity. -/
theorem laurentSeriesCongr_refl_apply {k : Type*} [Field k] (f : k⸨X⸩) :
    laurentSeriesCongr (RingEquiv.refl k) f = f := by
  ext j
  rw [coeff_laurentSeriesCongr, RingEquiv.refl_apply]

/-! ## Automorphism families of the tower -/

section Tower

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  {p : ℕ} [hp : Fact p.Prime] [CharP E p]
  {K : IntermediateField E (AlgebraicClosure E)} [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [ValuativeExtension E K] [FiniteDimensional E K]
  {N0 : ℕ} [NeZero N0] (hN : Nat.card 𝓀[K] = p ^ N0) {π : 𝒪[K]} (hπ : Irreducible π)

/-- A ring automorphism `ν` of `unramifiedTower K p s` read in the chart in `π`: a ring automorphism
of the Laurent series over the level field of level `s`. -/
def levelChartAut {s : ℕ} (ν : unramifiedTower K p s ≃+* unramifiedTower K p s) :
    LaurentSeries (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s)) ≃+*
      LaurentSeries (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s)) :=
  ((unramifiedTowerChart hN hπ s).trans ν).trans (unramifiedTowerChart hN hπ s).symm

omit [NeZero N0] in
/-- The automorphism `ν` sends the image under the chart of `z` to the image under the chart of
`levelChartAut hN hπ ν z`. -/
theorem levelChartAut_chart {s : ℕ} (ν : unramifiedTower K p s ≃+* unramifiedTower K p s)
    (z : LaurentSeries (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s))) :
    ν (unramifiedTowerChart hN hπ s z) =
      unramifiedTowerChart hN hπ s (levelChartAut hN hπ ν z) := by
  rw [levelChartAut, RingEquiv.trans_apply, RingEquiv.trans_apply, RingEquiv.apply_symm_apply]

/-- An exponent of the power of the Frobenius by which `ν` acts on the constants of the level. -/
def levelExponent {s : ℕ} (ν : unramifiedTower K p s ≃+* unramifiedTower K p s) : ℕ :=
  (exists_eq_iterateFrobeniusEquiv p (constAut p (levelChartAut hN hπ ν))).choose

/-- The automorphism `ν` acts on the constants of the level by the power of exponent
`levelExponent hN hπ ν` of the Frobenius. -/
theorem constAut_levelChartAut {s : ℕ} (ν : unramifiedTower K p s ≃+* unramifiedTower K p s) :
    constAut p (levelChartAut hN hπ ν) =
      iterateFrobeniusEquiv _ p (levelExponent hN hπ ν) :=
  (exists_eq_iterateFrobeniusEquiv p (constAut p (levelChartAut hN hπ ν))).choose_spec

/-- The compatible family of the classes of the exponents of an automorphism family `ν`. -/
def levelExponentClass (ν : ∀ s, unramifiedTower K p s ≃+* unramifiedTower K p s) (s : ℕ) :
    ZMod (N0 * p ^ s) :=
  (levelExponent hN hπ (ν s) : ℕ)

/-- The formal coordinate of an automorphism family `ν` of the tower: that of the automorphism of
the level `0` read in the chart, after the inverse of its action on the constants. -/
def towerCoordinate (ν : ∀ s, unramifiedTower K p s ≃+* unramifiedTower K p s) :
    TauCeti.FormalCoordinate (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ 0)) :=
  coordOfRingEquiv ((laurentSeriesCongr (iterateFrobeniusEquiv _ p
    (levelExponent hN hπ (ν 0)))).symm.trans (levelChartAut hN hπ (ν 0)))

variable {ν : ∀ s, unramifiedTower K p s ≃+* unramifiedTower K p s} (hν : IsTowerFamily p K K ν)
include hν

omit [NeZero N0] in
/-- For an automorphism family `ν` of the tower, the automorphisms read in the charts commute with
the base change of the coefficients from the level `s` to a level `s' ≥ s`. -/
theorem levelChartAut_mapRingHom {s s' : ℕ} (h : s ≤ s')
    (z : LaurentSeries (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s))) :
    levelChartAut hN hπ (ν s') (HahnSeries.mapRingHom
        (Subfield.inclusion (powFixedSubfield_mul_pow_le (F := AlgebraicClosure E) p N0 h)) z) =
      HahnSeries.mapRingHom
        (Subfield.inclusion (powFixedSubfield_mul_pow_le (F := AlgebraicClosure E) p N0 h))
        (levelChartAut hN hπ (ν s) z) := by
  apply (unramifiedTowerChart hN hπ s').injective
  rw [← levelChartAut_chart, ← inclusion_unramifiedTowerChart hN hπ h,
    ← inclusion_unramifiedTowerChart hN hπ h, ← levelChartAut_chart, hν.inclusion_of_le h]

/-- For an automorphism family `ν` of the tower, the automorphisms of the level fields by which the
`ν s` act on the constants commute with the inclusions of the level fields. -/
theorem constAut_levelChartAut_inclusion {s s' : ℕ} (h : s ≤ s')
    (c : powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s)) :
    constAut p (levelChartAut hN hπ (ν s'))
        (Subfield.inclusion (powFixedSubfield_mul_pow_le (F := AlgebraicClosure E) p N0 h) c) =
      Subfield.inclusion (powFixedSubfield_mul_pow_le (F := AlgebraicClosure E) p N0 h)
        (constAut p (levelChartAut hN hπ (ν s)) c) := by
  apply C_injective (Γ := ℤ)
  rw [← map_C_eq_constAut, ← mapRingHom_C, levelChartAut_mapRingHom hN hπ hν h,
    map_C_eq_constAut p, mapRingHom_C]

/-- For an automorphism family `ν` of the tower, the exponents of the levels `s` and `s + 1` have
the same class modulo `N0 * p ^ s`. -/
theorem natCast_levelExponent_succ (s : ℕ) :
    ((levelExponent hN hπ (ν (s + 1)) : ℕ) : ZMod (N0 * p ^ s)) = levelExponent hN hπ (ν s) := by
  refine natCast_eq_of_iterateFrobeniusEquiv_eq (Ω := AlgebraicClosure E) (p := p)
    (RingEquiv.ext fun c ↦ Subtype.ext ?_)
  have h := congrArg Subtype.val (constAut_levelChartAut_inclusion hN hπ hν (Nat.le_succ s) c)
  rw [constAut_levelChartAut, constAut_levelChartAut] at h
  simp only [iterateFrobeniusEquiv_def, SubmonoidClass.coe_pow] at h ⊢
  exact h

/-- The classes of the exponents of an automorphism family form a compatible family. -/
theorem levelRed_levelExponentClass (s : ℕ) :
    levelRed p N0 (Nat.le_succ s) (levelExponentClass hN hπ ν (s + 1)) =
      levelExponentClass hN hπ ν s := by
  rw [levelExponentClass, levelExponentClass, levelRed_natCast, natCast_levelExponent_succ hN hπ hν]

/-- An automorphism family `ν` of the tower reads, at every level, in the chart as the power of the
Frobenius of exponent `levelExponent hN hπ (ν s)` on the coefficients followed by the substitution
of `towerCoordinate hN hπ ν` read over the level field of level `s`. -/
theorem levelChartAut_eq (s : ℕ) :
    levelChartAut hN hπ (ν s) = (laurentSeriesCongr (iterateFrobeniusEquiv _ p
      (levelExponent hN hπ (ν s)))).trans (TauCeti.LaurentSeries.substAlgEquiv
        (TauCeti.FormalCoordinate.map (Subfield.inclusion (powFixedSubfield_mul_pow_le
          (F := AlgebraicClosure E) p N0 (Nat.zero_le s)))
            (towerCoordinate hN hπ ν))).toRingEquiv := by
  refine ringEquiv_ext_of_C_of_X (fun c ↦ ?_) ?_
  · rw [map_C_eq_constAut p, constAut_levelChartAut, RingEquiv.trans_apply,
      laurentSeriesCongr_eq_mapRingHom, mapRingHom_C, AlgEquiv.coe_toRingEquiv, substAlgEquiv_C]
    rfl
  · have h0 : levelChartAut hN hπ (ν 0) (single 1 1) =
        ((towerCoordinate hN hπ ν).toPowerSeries : LaurentSeries _) := by
      rw [towerCoordinate, coe_coordOfRingEquiv, RingEquiv.trans_apply, laurentSeriesCongr_symm,
        laurentSeriesCongr_eq_mapRingHom, mapRingHom_single_one]
    rw [RingEquiv.trans_apply, laurentSeriesCongr_eq_mapRingHom, mapRingHom_single_one,
      AlgEquiv.coe_toRingEquiv,
      ← mapRingHom_single_one (Subfield.inclusion (powFixedSubfield_mul_pow_le
        (F := AlgebraicClosure E) p N0 (Nat.zero_le s))),
      levelChartAut_mapRingHom hN hπ hν (Nat.zero_le s), h0,
      ← TauCeti.LaurentSeries.mapRingHom_substAlgEquiv, substAlgEquiv_single_one]

/-- The classification of the automorphism families of the tower: an automorphism family `ν` is, at
every level `s`, the level Frobenius of the compatible family `levelExponentClass hN hπ ν` followed
by the level isomorphism of the formal coordinate `towerCoordinate hN hπ ν`. -/
theorem eq_levelFrobeniusFamily_trans_levelIso (s : ℕ) :
    ν s = (levelFrobeniusFamily hN hπ (levelExponentClass hN hπ ν) s).trans
      (levelIso hN hπ hN hπ (towerCoordinate hN hπ ν) s) := by
  refine RingEquiv.ext fun y ↦ ?_
  obtain ⟨z, rfl⟩ := (unramifiedTowerChart hN hπ s).surjective y
  rw [levelChartAut_chart, RingEquiv.trans_apply, levelFrobeniusFamily, levelExponentClass,
    levelFrobenius_val_cast, levelFrobenius_chart, levelIso_chart, levelChartAut_eq hN hπ hν,
    RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv]

/-- The compatible system of an automorphism family `ν` of the tower is the Frobenius system of
`levelExponentClass hN hπ ν` composed with the analytic system of `towerCoordinate hN hπ ν`. -/
theorem towerSystem_eq_frobeniusSystem_comp :
    towerSystem hN hπ hN hπ ν hν =
      (CompatibleSystem.frobeniusSystem (levelExponentClass hN hπ ν)
        (levelRed_levelExponentClass hN hπ hν)).comp
        (CompatibleSystem.analyticSystem (towerCoordinate hN hπ ν)) := by
  rw [towerSystem_congr hN hπ hN hπ hν
      (((isTowerFamily_levelFrobeniusFamily hN hπ (levelRed_levelExponentClass hN hπ hν)).trans
        (isTowerFamily_levelIso hN hπ hN hπ (towerCoordinate hN hπ ν))))
      (funext (eq_levelFrobeniusFamily_trans_levelIso hN hπ hν)),
    towerSystem_trans hN hπ hN hπ hN hπ
      (isTowerFamily_levelFrobeniusFamily hN hπ (levelRed_levelExponentClass hN hπ hν))
      (isTowerFamily_levelIso hN hπ hN hπ (towerCoordinate hN hπ ν)),
    towerSystem_levelFrobeniusFamily, towerSystem_levelIso]

/-- An automorphism family `ν` of the tower whose compatible system is normalized is the family of
the identities: its Frobenius classes vanish and its formal coordinate is the identity, by the
rigidity of the normalized systems ([Abrashkin 2010, §3.5][Abrashkin2010]). -/
theorem eq_refl_of_isNormalized_towerSystem
    (h : (towerSystem hN hπ hN hπ ν hν).IsNormalized) (s : ℕ) : ν s = RingEquiv.refl _ := by
  rw [towerSystem_eq_frobeniusSystem_comp, CompatibleSystem.frobeniusSystem_comp_analyticSystem]
    at h
  obtain ⟨hn, hψ⟩ := h.eq_one_of_analyticSystem_comp
  have h0 : (levelExponentClass hN hπ ν 0).val = 0 := by rw [hn 0, ZMod.val_zero]
  rw [h0, iterateFrobeniusEquiv_zero, RingEquiv.symm_refl] at hψ
  rw [RingEquiv.toRingHom_refl, TauCeti.FormalCoordinate.map_id, MonoidHom.id_apply] at hψ
  refine RingEquiv.ext fun y ↦ ?_
  obtain ⟨z, rfl⟩ := (unramifiedTowerChart hN hπ s).surjective y
  rw [eq_levelFrobeniusFamily_trans_levelIso hN hπ hν, RingEquiv.trans_apply,
    levelFrobeniusFamily, hn s, ZMod.val_zero, levelFrobenius_chart, iterateFrobeniusEquiv_zero,
    levelIso_chart, hψ, map_one, TauCeti.LaurentSeries.substAlgEquiv_one, AlgEquiv.one_apply,
    laurentSeriesCongr_refl_apply, RingEquiv.refl_apply]

end Tower

end LocalFieldReconstruction
