module

public import Mathlib
public import TauCeti.NumberTheory.LocalField.Herbrand.Basic

/-!
# The upper numbering is determined by the lower indices

Let `L` / `K` and `L'` / `K'` be finite Galois extensions of nonarchimedean local fields and
`e : (L ≃ₐ[K] L) ≃* (L' ≃ₐ[K'] L')` an isomorphism of their Galois groups, not assumed to come from
an isomorphism of fields. If `e` maps the lower ramification group of every index of `L` / `K` onto
the one of `L'` / `K'`, for instance if it preserves the lower index
`TauCeti.IsLocalRing.lowerIndex`, then the two extensions have the same Herbrand function and the
same inverse Herbrand function, and `e` maps the upper ramification group of every index onto the
one of the same index: the Herbrand function is built from the orders of the lower ramification
groups ([Serre 1979, Chap. IV, §3][Serre1979]). Tau Ceti proves this for the Galois groups of a
finite group acting on a local ring
(`TauCeti.IsLocalRing.herbrandFun_eq_of_ramificationGroup_eq_comap`); this file states it for the
Galois groups of local fields, as `TauCeti.LocalFieldsRamification.herbrand_eq_of_ringEquiv` states
it for an isomorphism of fields.

## Main statements

* `LocalFieldReconstruction.herbrand_eq_of_map_lowerRamificationGroup`,
  `LocalFieldReconstruction.inverseHerbrand_eq_of_map_lowerRamificationGroup`,
  `LocalFieldReconstruction.map_upperRamificationGroup_of_map_lowerRamificationGroup`: an
  isomorphism of Galois groups mapping lower ramification groups onto lower ones preserves the
  Herbrand functions and maps upper ramification groups onto upper ones.
* `LocalFieldReconstruction.map_lowerRamificationGroup_of_lowerIndex`, and
  `LocalFieldReconstruction.herbrand_eq_of_lowerIndex`,
  `LocalFieldReconstruction.inverseHerbrand_eq_of_lowerIndex`,
  `LocalFieldReconstruction.map_upperRamificationGroup_of_lowerIndex`: the same for an isomorphism
  preserving lower indices.

## References

* [Serre1979] J.-P. Serre, *Local Fields*, translated by M. J. Greenberg, Graduate Texts in
  Mathematics **67**, Springer, New York (1979).
-/

@[expose] public section

namespace LocalFieldReconstruction

open TauCeti TauCeti.LocalFieldsRamification ValuativeRel

variable {K L K' L' : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]
  [IsGalois K L] [Field K'] [ValuativeRel K'] [TopologicalSpace K']
  [IsNonarchimedeanLocalField K'] [Field L'] [ValuativeRel L'] [TopologicalSpace L']
  [IsNonarchimedeanLocalField L'] [Algebra K' L'] [ValuativeExtension K' L'] [Module.Finite K' L']
  [IsGalois K' L']

section Map

variable (e : (L ≃ₐ[K] L) ≃* (L' ≃ₐ[K'] L'))
  (he : ∀ i : ℤ, (lowerRamificationGroup K L i).map (e : (L ≃ₐ[K] L) →* (L' ≃ₐ[K'] L')) =
    lowerRamificationGroup K' L' i)
include he

omit [IsGalois K L] [IsGalois K' L'] in
/-- The comap form of the hypothesis, in which Tau Ceti states its transport lemmas. -/
theorem ramificationGroup_eq_comap_of_map_lowerRamificationGroup (i : ℤ) :
    IsLocalRing.ramificationGroup (L ≃ₐ[K] L) 𝒪[L] i =
      (IsLocalRing.ramificationGroup (L' ≃ₐ[K'] L') 𝒪[L'] i).comap
        (e : (L ≃ₐ[K] L) →* (L' ≃ₐ[K'] L')) := by
  rw [← lowerRamificationGroup_def, ← lowerRamificationGroup_def, ← he i,
    Subgroup.comap_map_eq_self_of_injective e.injective]

/-- An isomorphism of Galois groups mapping the lower ramification groups onto the lower ones
preserves the Herbrand function. -/
theorem herbrand_eq_of_map_lowerRamificationGroup : herbrand K L = herbrand K' L' := by
  funext u
  refine Subtype.ext ?_
  rw [coe_herbrand_eq_herbrandFun, coe_herbrand_eq_herbrandFun]
  exact IsLocalRing.herbrandFun_eq_of_ramificationGroup_eq_comap
    (φ := (e : (L ≃ₐ[K] L) →* (L' ≃ₐ[K'] L'))) e.bijective
    (ramificationGroup_eq_comap_of_map_lowerRamificationGroup e he) u

/-- An isomorphism of Galois groups mapping the lower ramification groups onto the lower ones
preserves the inverse Herbrand function. -/
theorem inverseHerbrand_eq_of_map_lowerRamificationGroup :
    inverseHerbrand K L = inverseHerbrand K' L' := by
  funext v
  refine Subtype.ext ?_
  rw [coe_inverseHerbrand_eq_inverseHerbrandFun, coe_inverseHerbrand_eq_inverseHerbrandFun]
  exact IsLocalRing.inverseHerbrandFun_eq_of_ramificationGroup_eq_comap
    (φ := (e : (L ≃ₐ[K] L) →* (L' ≃ₐ[K'] L'))) e.bijective
    (ramificationGroup_eq_comap_of_map_lowerRamificationGroup e he) v

/-- An isomorphism of Galois groups mapping the lower ramification groups onto the lower ones maps
the upper ramification groups onto the upper ones. -/
theorem map_upperRamificationGroup_of_map_lowerRamificationGroup (v : RamificationIndexDomain) :
    (upperRamificationGroup K L v).map (e : (L ≃ₐ[K] L) →* (L' ≃ₐ[K'] L')) =
      upperRamificationGroup K' L' v := by
  rw [upperRamificationGroup_eq_isLocalRing_upperRamificationGroup,
    upperRamificationGroup_eq_isLocalRing_upperRamificationGroup,
    IsLocalRing.upperRamificationGroup_eq_comap_of_ramificationGroup_eq_comap
      (φ := (e : (L ≃ₐ[K] L) →* (L' ≃ₐ[K'] L'))) e.bijective
      (ramificationGroup_eq_comap_of_map_lowerRamificationGroup e he),
    Subgroup.map_comap_eq_self_of_surjective e.surjective]

end Map

section LowerIndex

variable (e : (L ≃ₐ[K] L) ≃* (L' ≃ₐ[K'] L'))
  (he : ∀ σ, IsLocalRing.lowerIndex 𝒪[L'] (e σ) = IsLocalRing.lowerIndex 𝒪[L] σ)
include he

omit [IsGalois K L] [IsGalois K' L'] in
/-- An isomorphism of Galois groups preserving the lower index maps the lower ramification groups
onto the lower ones. -/
theorem map_lowerRamificationGroup_of_lowerIndex (i : ℤ) :
    (lowerRamificationGroup K L i).map (e : (L ≃ₐ[K] L) →* (L' ≃ₐ[K'] L')) =
      lowerRamificationGroup K' L' i := by
  have h : (lowerRamificationGroup K' L' i).comap (e : (L ≃ₐ[K] L) →* (L' ≃ₐ[K'] L')) =
      lowerRamificationGroup K L i := by
    ext σ
    rw [Subgroup.mem_comap, mem_lowerRamificationGroup_iff_le_lowerIndex,
      mem_lowerRamificationGroup_iff_le_lowerIndex, MonoidHom.coe_ofClass, he σ]
  rw [← h, Subgroup.map_comap_eq_self_of_surjective e.surjective]

/-- An isomorphism of Galois groups preserving the lower index preserves the Herbrand function. -/
theorem herbrand_eq_of_lowerIndex : herbrand K L = herbrand K' L' :=
  herbrand_eq_of_map_lowerRamificationGroup e (map_lowerRamificationGroup_of_lowerIndex e he)

/-- An isomorphism of Galois groups preserving the lower index preserves the inverse Herbrand
function. -/
theorem inverseHerbrand_eq_of_lowerIndex : inverseHerbrand K L = inverseHerbrand K' L' :=
  inverseHerbrand_eq_of_map_lowerRamificationGroup e
    (map_lowerRamificationGroup_of_lowerIndex e he)

/-- An isomorphism of Galois groups preserving the lower index maps the upper ramification groups
onto the upper ones. -/
theorem map_upperRamificationGroup_of_lowerIndex (v : RamificationIndexDomain) :
    (upperRamificationGroup K L v).map (e : (L ≃ₐ[K] L) →* (L' ≃ₐ[K'] L')) =
      upperRamificationGroup K' L' v :=
  map_upperRamificationGroup_of_map_lowerRamificationGroup e
    (map_lowerRamificationGroup_of_lowerIndex e he) v

end LowerIndex

end LocalFieldReconstruction
