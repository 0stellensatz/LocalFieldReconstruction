module

public import Mathlib
public import TauCeti.FieldTheory.Galois.Abelian.Maximal
public import TauCeti.NumberTheory.LocalField.Herbrand.AbsoluteFiltration
public import TauCeti.NumberTheory.LocalField.Herbrand.HasseArf.Abelian

/-!
# The upper filtration of an abelian extension jumps only at integers

By the Hasse–Arf theorem (`TauCeti.LocalFieldsRamification.hasseArf`; stated in
[Serre 1979, Chap. IV, §3, p.76][Serre1979] and proved in Chap. V, §7 there), every upper
ramification break of a finite abelian extension `L` of a nonarchimedean local field `K` is an
integer. So the upper ramification group `Gal(L/K)^v` depends only on the integer `⌈v⌉`: it equals
`Gal(L/K)^n` whenever `n - 1 < v ≤ n`. Passing to the limit over the finite subextensions of the
maximal abelian extension, the image of the absolute upper ramification group `G_K^v` in the
topological abelianization of `G_K` equals the image of `G_K^n`.

## Main statements

* `LocalFieldReconstruction.upperRamificationGroup_eq_natCast_of_lt_of_le`: for a finite abelian
  extension and `n - 1 < v ≤ n`, the upper ramification groups at `v` and at `n` agree.
* `LocalFieldReconstruction.map_localAbsoluteUpperRamificationGroup_eq_natCast`: for
  `n - 1 < v ≤ n`, the absolute upper ramification groups at `v` and at `n` have the same image in
  the topological abelianization of the absolute Galois group.

## References

* [Serre1979] J.-P. Serre, *Local Fields*, translated by M. J. Greenberg, Graduate Texts in
  Mathematics **67**, Springer, New York (1979).
-/

@[expose] public section

open TauCeti TauCeti.LocalFieldsRamification

namespace LocalFieldReconstruction

section Finite

variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]
  [IsAbelianGalois K L]

/-- For a finite abelian extension `L` of `K` and `n - 1 < v ≤ n`, the upper ramification group
`Gal(L/K)^v` is `Gal(L/K)^n`. Otherwise the lower filtration, which reaches `Gal(L/K)^v` at
`⌈ψ(v)⌉`, would leave that value at a lower break `k`, and then `φ(k)` would be an upper break
strictly between `n - 1` and `n`, against `TauCeti.LocalFieldsRamification.hasseArf`. -/
theorem upperRamificationGroup_eq_natCast_of_lt_of_le {n : ℕ} {v : RamificationIndexDomain}
    (hv₁ : (n : ℝ) - 1 < v) (hv₂ : (v : ℝ) ≤ n) :
    upperRamificationGroup K L v =
      upperRamificationGroup K L ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩ := by
  have hle : upperRamificationGroup K L ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩ ≤
      upperRamificationGroup K L v :=
    upperRamificationGroup_antitone K L (Subtype.coe_le_coe.1 hv₂)
  by_contra hne
  set a : ℤ := ⌈(inverseHerbrand K L v : ℝ)⌉ with ha_def
  have hva : upperRamificationGroup K L v = lowerRamificationGroup K L a := by
    rw [upperRamificationGroup_def, lowerRamificationGroupReal_def]
  have hbot : lowerRamificationGroup K L a ≠ ⊥ := by
    intro h
    rw [hva, h] at hle hne
    exact hne (le_bot_iff.1 hle).symm
  obtain ⟨N, hN⟩ := exists_forall_lowerRamificationGroup_eq_bot K L
  classical
  obtain ⟨k, ⟨hak, hk⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun k ↦ a ≤ k ∧ lowerRamificationGroup K L k = lowerRamificationGroup K L a)
    ⟨N, fun z hz ↦ by
      by_contra h
      exact hbot (hz.2 ▸ hN z (by omega))⟩ ⟨a, le_rfl, rfl⟩
  have ha : (-1 : ℝ) ≤ (a : ℝ) :=
    (Set.mem_Ici.1 (inverseHerbrand K L v).property).trans (Int.le_ceil _)
  have hk₁ : (-1 : ℝ) ≤ (k : ℝ) := ha.trans (by exact_mod_cast hak)
  have hjump : LowerJump K L ⟨k, hk₁⟩ := by
    rw [lowerJump_intCast_iff]
    refine lt_of_le_of_ne (lowerRamificationGroup_antitone K L (by omega)) fun h ↦ ?_
    have := hmax (k + 1) ⟨by omega, h.trans hk⟩
    omega
  obtain ⟨z, hz⟩ := hasseArf K L ((upperJump_herbrand_iff K L _).2 hjump)
  have hzv : upperRamificationGroup K L (herbrand K L ⟨k, hk₁⟩) = upperRamificationGroup K L v := by
    rw [upperRamificationGroup_herbrand, lowerRamificationGroupReal_intCast, hk, hva]
  have hvz : (v : ℝ) ≤ z := by
    rw [← hz, ← herbrand_inverseHerbrand K L v]
    refine Subtype.coe_le_coe.2 ((herbrand_strictMono K L).monotone ?_)
    change (inverseHerbrand K L v : ℝ) ≤ k
    exact (Int.le_ceil _).trans (by exact_mod_cast hak)
  have hnz : (n : ℝ) ≤ z := by
    have : (n : ℤ) - 1 < z := by exact_mod_cast hv₁.trans_le hvz
    exact_mod_cast (show (n : ℤ) ≤ z by omega)
  refine hne (le_antisymm ?_ hle)
  rw [← hzv]
  exact upperRamificationGroup_antitone K L (Subtype.coe_le_coe.1 (hz ▸ hnz))

end Finite

section Absolute

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- For `n - 1 < v ≤ n`, the absolute upper ramification groups `G_K^v` and `G_K^n` have the
same image in the topological abelianization of `G_K`. Both images correspond, in the Galois group
of the maximal abelian extension, to the intersection of the preimages of the upper ramification
groups of its finite subextensions
(`TauCeti.map_restrictNormalHom_localAbsoluteUpperRamificationGroup_eq_iInf`), and these agree at
`v` and at `n` by `LocalFieldReconstruction.upperRamificationGroup_eq_natCast_of_lt_of_le`. -/
theorem map_localAbsoluteUpperRamificationGroup_eq_natCast {n : ℕ} {v : RamificationIndexDomain}
    (hv₁ : (n : ℝ) - 1 < v) (hv₂ : (v : ℝ) ≤ n) :
    (localAbsoluteUpperRamificationGroup K v).map
        (QuotientGroup.mk' (commutator (Field.absoluteGaloisGroup K)).topologicalClosure) =
      (localAbsoluteUpperRamificationGroup K ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩).map
        (QuotientGroup.mk' (commutator (Field.absoluteGaloisGroup K)).topologicalClosure) := by
  let e := topologicalAbelianizationEquivMaximalAbelianExtension K (AlgebraicClosure K)
  apply Subgroup.map_injective (f := e.toMonoidHom) e.injective
  have hcomp :
      e.toMonoidHom.comp
        (QuotientGroup.mk' (commutator (Field.absoluteGaloisGroup K)).topologicalClosure) =
        AlgEquiv.restrictNormalHom (maximalAbelianExtension K (AlgebraicClosure K)) :=
    MonoidHom.ext fun σ ↦ AlgEquiv.topologicalAbelianizationEquivMaximalAbelianExtension_mk σ
  have h (w : RamificationIndexDomain) :
      ((localAbsoluteUpperRamificationGroup K w).map
          (QuotientGroup.mk' (commutator (Field.absoluteGaloisGroup K)).topologicalClosure)).map
        e.toMonoidHom =
      ⨅ M : FiniteGaloisIntermediateField K (maximalAbelianExtension K (AlgebraicClosure K)),
        (finiteGaloisUpperRamificationGroup K (maximalAbelianExtension K (AlgebraicClosure K)) M
            w).comap (AlgEquiv.restrictNormalHom M.toIntermediateField) :=
    ((Subgroup.map_map _ _ _).trans
      (congrArg (fun f ↦ (localAbsoluteUpperRamificationGroup K w).map f) hcomp)).trans
      (map_restrictNormalHom_localAbsoluteUpperRamificationGroup_eq_iInf _ w)
  rw [h, h]
  refine iInf_congr fun M ↦ congrArg _ ?_
  let _ := finiteIntermediateFieldValuativeRel K _ M.toIntermediateField
  let _ := finiteIntermediateFieldTopology K _ M.toIntermediateField
  have := finiteIntermediateField_isNonarchimedeanLocalField K _ M.toIntermediateField
  have := finiteIntermediateField_valuativeExtension K _ M.toIntermediateField
  rw [finiteGaloisUpperRamificationGroup_def, finiteGaloisUpperRamificationGroup_def]
  exact upperRamificationGroup_eq_natCast_of_lt_of_le K M hv₁ hv₂

end Absolute

end LocalFieldReconstruction
