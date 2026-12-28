module

public import Mathlib
public import TauCeti.NumberTheory.ClassFieldTheory.Local.ArtinMap
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Unramified
public import TauCeti.NumberTheory.ClassFieldTheory.LocalExistence.ArtinMap
public import TauCeti.NumberTheory.LocalField.Unramified.Coordinate
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Decomposition
public import TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter
public import LocalFieldReconstruction.LocalField.FieldIsomorphism
public import LocalFieldReconstruction.LocalField.PadicStructure
public import LocalFieldReconstruction.AbsoluteGaloisGroup.Restriction

/-!
# The cyclotomic character is preserved by isomorphisms of absolute Galois groups

Let `K₀`, `K₁` be nonarchimedean local fields of characteristic `0`, `p` a prime, and
`α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁` a topological isomorphism. Then
`α` preserves the `p`-adic cyclotomic character
(`LocalFieldReconstruction.MixedChar.cyclotomicCharacter_apply_eq`): no hypothesis on ramification
is needed, nor that `p` be the residue characteristic.

The proof reads the character modulo `p ^ n` off local class field theory. Let `F` be a finite
Galois extension of `K₀` containing a primitive `p ^ n`-th root of unity `ζ`, and `F'` the extension
of `K₁` corresponding to it under `α` (`LocalFieldReconstruction.correspondingField`), whose
absolute Galois group `α` identifies with that of `F` (`LocalFieldReconstruction.restrictEquiv`).

* The Artin symbol of `ζ` has order `p ^ n` in the abelianized absolute Galois group of `F`, the
  Artin map being injective in characteristic `0` (`TauCeti.ClassFieldTheory.injective_artinMap`).
  Its image in that of `F'` is again torsion, hence the Artin symbol of a root of unity `u` of
  `F'` (`LocalFieldReconstruction.MixedChar.exists_pow_eq_one_artinMap_eq`): its unramified
  coordinate vanishes, `TauCeti.zHat` being torsion free, so it comes from inertia, which is the
  image of the units.
* Conjugation by `τ` in `Field.absoluteGaloisGroup K₀` corresponds under the Artin map of `F` to
  the action of `τ` on `Fˣ` (`LocalFieldReconstruction.MixedChar.mk_eq_artinMap_restrictNormal`,
  from `TauCeti.ClassFieldTheory.artinMap_congr`), which raises `ζ` to the power given by the
  cyclotomic character of `τ`
  (`LocalFieldReconstruction.MixedChar.units_map_restrictNormal_eq_pow`). The same holds over `F'`
  for `α τ` and `u`.
* `α` intertwines the two conjugations, so the two powers agree on an element of order `p ^ n`
  (`LocalFieldReconstruction.MixedChar.toZModPow_cyclotomicCharacter_apply_eq`).

For finite extensions of `ℚ_[p]`, the character is the same read on `PadicAlgCl p` through
`LocalFieldReconstruction.padicGaloisEquiv`
(`LocalFieldReconstruction.MixedChar.cyclotomicCharacter_padicGaloisEquiv`), so that `α`, read
there, satisfies the hypothesis of `LocalFieldReconstruction.MixedChar.exists_ringEquiv_of_tilt`
(`LocalFieldReconstruction.MixedChar.cyclotomicCharacter_padicGaloisEquiv_trans`).

## Main statements

* `LocalFieldReconstruction.MixedChar.cyclotomicCharacter_apply_eq`: `α` preserves the cyclotomic
  character.
* `LocalFieldReconstruction.MixedChar.cyclotomicCharacter_padicGaloisEquiv`,
  `LocalFieldReconstruction.MixedChar.cyclotomicCharacter_padicGaloisEquiv_trans`: the same on
  `PadicAlgCl p`.
-/

@[expose] public section

namespace LocalFieldReconstruction.MixedChar

open TauCeti TauCeti.ClassFieldTheory

section Abelianization

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H]
  [TopologicalSpace H] [IsTopologicalGroup H]

/-- A continuous homomorphism maps the closure of the commutator subgroup into the closure of the
commutator subgroup. -/
theorem topologicalClosure_commutator_le_comap (f : G →* H) (hf : Continuous f) :
    (commutator G).topologicalClosure ≤ (commutator H).topologicalClosure.comap f := by
  refine Subgroup.topologicalClosure_minimal _ ?_
    ((Subgroup.isClosed_topologicalClosure _).preimage hf)
  rw [← Subgroup.map_le_iff_le_comap, commutator_def, Subgroup.map_commutator]
  exact (Subgroup.commutator_mono le_top le_top).trans (Subgroup.le_topologicalClosure _)

/-- A topological isomorphism `β` identifies two elements of the topological abelianization exactly
when their images do. -/
theorem mk_apply_eq_mk_apply_iff (β : G ≃ₜ* H) (x y : G) :
    ((β x : H) : TopologicalAbelianization H) = (β y : TopologicalAbelianization H) ↔
      (x : TopologicalAbelianization G) = (y : TopologicalAbelianization G) := by
  rw [QuotientGroup.eq, QuotientGroup.eq, ← map_inv, ← map_mul]
  refine ⟨fun h ↦ ?_, fun h ↦ topologicalClosure_commutator_le_comap (β : G →* H) β.continuous h⟩
  have := topologicalClosure_commutator_le_comap (β.symm : H →* G) β.symm.continuous h
  simpa using this

end Abelianization

section Torsion

variable (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [CharZero L]

/-- In characteristic `0`, a torsion element of the abelianized absolute Galois group is the Artin
symbol of a root of unity of the same order. -/
theorem exists_pow_eq_one_artinMap_eq {a : Field.absoluteGaloisGroupAbelianization L} {N : ℕ}
    (hN : N ≠ 0) (ha : a ^ N = 1) : ∃ u : Lˣ, u ^ N = 1 ∧ artinMap L u = a := by
  -- `a` has trivial unramified coordinate, `ℤ̂` being torsion free, so it comes from a unit
  have hpow : unramifiedCoordinate L a ^ N = 1 := by rw [← map_pow, ha, map_one]
  have hu : unramifiedCoordinate L a = 1 := (pow_eq_one_iff_left hN).mp hpow
  have hmem : a ∈ (unitFiltration L 0).map (artinMap L) := by
    rw [map_artinMap_unitFiltration_zero, ← ker_unramifiedCoordinate]
    exact hu
  obtain ⟨u, -, rfl⟩ := hmem
  exact ⟨u, injective_artinMap L (by rw [map_pow, map_one]; exact ha), rfl⟩

end Torsion

section RootsOfUnity

variable {K : Type*} [Field K] [CharZero K] (F : IntermediateField K (AlgebraicClosure K))
  [Normal K F] (p : ℕ) [Fact p.Prime]

/-- An automorphism `τ` of `AlgebraicClosure K` over `K` acts on a root of unity of order dividing
`p ^ n` in a normal subextension `F` as the power given by its cyclotomic character modulo
`p ^ n`. -/
theorem units_map_restrictNormal_eq_pow (τ : Field.absoluteGaloisGroup K) {n : ℕ} (ζ : Fˣ)
    (hζ : ζ ^ p ^ n = 1) :
    Units.map ((galoisAut τ).restrictNormal F).toRingEquiv.toMonoidHom ζ =
      ζ ^ ((cyclotomicCharacter (AlgebraicClosure K) p
        (galoisAut τ).toRingEquiv).val.toZModPow n).val := by
  have : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  have hζ' : ((ζ : F) : AlgebraicClosure K) ^ p ^ n = 1 := by
    rw [← IntermediateField.coe_pow, ← Units.val_pow_eq_pow_val, hζ, Units.val_one,
      IntermediateField.coe_one]
  refine Units.ext (Subtype.ext ?_)
  rw [Units.coe_map, Units.val_pow_eq_pow_val, IntermediateField.coe_pow]
  refine (AlgEquiv.restrictNormal_commutes (galoisAut τ) F ζ).trans ?_
  exact cyclotomicCharacter.spec p (galoisAut τ).toRingEquiv _ hζ'

end RootsOfUnity

section Conjugation

variable {K : Type} [Field K] (F : IntermediateField K (AlgebraicClosure K)) [Normal K F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Conjugation by `τ` on the absolute Galois group of a normal subextension `F` corresponds, under
the Artin map of `F`, to the action of `τ` on `Fˣ`. -/
theorem mk_eq_artinMap_restrictNormal (τ : Field.absoluteGaloisGroup K)
    {σ σ' : Field.absoluteGaloisGroup F}
    (h : absoluteGaloisGroupIncl F σ' * τ = τ * absoluteGaloisGroupIncl F σ) (y : Fˣ)
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization F) = artinMap F y) :
    (σ' : Field.absoluteGaloisGroupAbelianization F) =
      artinMap F (Units.map ((galoisAut τ).restrictNormal F).toRingEquiv.toMonoidHom y) := by
  set ι := algebraicClosureEquiv F
  set e : F ≃+* F := ((galoisAut τ).restrictNormal F).toRingEquiv
  -- `τ`, read in `AlgebraicClosure F`, extends `e` and conjugates `σ` to `σ'`
  let e' : AlgebraicClosure F ≃+* AlgebraicClosure F :=
    (ι.toRingEquiv.trans (galoisAut τ).toRingEquiv).trans ι.symm.toRingEquiv
  have he' (c : F) : e' (algebraMap F _ c) = algebraMap F _ (e c) := by
    change ι.symm (galoisAut τ (ι (algebraMap F _ c))) = _
    rw [AlgEquiv.commutes, ← ι.symm.commutes]
    congr 1
    exact (AlgEquiv.restrictNormal_commutes (galoisAut τ) F c).symm
  have hσσ' (w : AlgebraicClosure F) : e' (σ.toRingEquiv w) = σ'.toRingEquiv (e' w) := by
    apply ι.injective
    change ι (ι.symm (galoisAut τ (ι (galoisAut σ w)))) =
      ι (galoisAut σ' (ι.symm (galoisAut τ (ι w))))
    have h₁ := galoisAut_absoluteGaloisGroupIncl_apply F σ' (galoisAut τ (ι w))
    have h₂ := galoisAut_absoluteGaloisGroupIncl_apply F σ (ι w)
    rw [AlgEquiv.symm_apply_apply] at h₂
    rw [AlgEquiv.apply_symm_apply, ← h₁, ← h₂]
    exact congrArg (fun g ↦ galoisAut g (ι w)) h.symm
  exact artinMap_congr e (continuous_ringEquiv e) e' he' y σ σ' hσσ' hσ

end Conjugation

section Character

variable {K₀ K₁ : Type} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
  [IsNonarchimedeanLocalField K₀] [CharZero K₀] [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
  [IsNonarchimedeanLocalField K₁] [CharZero K₁] (p : ℕ) [hp : Fact p.Prime]
  (α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁)

/-- The cyclotomic characters of `τ` and of `α τ` agree modulo `p ^ n`. -/
theorem toZModPow_cyclotomicCharacter_apply_eq (n : ℕ) (τ : Field.absoluteGaloisGroup K₀) :
    (cyclotomicCharacter (AlgebraicClosure K₁) p
        (galoisAut (α τ)).toRingEquiv).val.toZModPow n =
      (cyclotomicCharacter (AlgebraicClosure K₀) p (galoisAut τ).toRingEquiv).val.toZModPow n := by
  have : CharZero (AlgebraicClosure K₀) :=
    charZero_of_injective_algebraMap (algebraMap K₀ (AlgebraicClosure K₀)).injective
  -- step 1: a finite Galois extension `F` of `K₀` containing a primitive `p ^ n`-th root of unity
  -- `ζ`, and the corresponding extension `F'` of `K₁`, with their structures of local fields
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure K₀) (p ^ n)
  let A := IntermediateField.adjoin K₀ {ζ₀}
  have : FiniteDimensional K₀ A :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ₀)
  let F := IntermediateField.normalClosure K₀ A (AlgebraicClosure K₀)
  have hζF : ζ₀ ∈ F :=
    IntermediateField.le_normalClosure A (IntermediateField.mem_adjoin_simple_self K₀ ζ₀)
  have : FiniteDimensional K₀ F := inferInstance
  have : IsGalois K₀ F := inferInstance
  let F' := correspondingField α F
  let := TauCeti.finiteIntermediateFieldValuativeRel K₀ (AlgebraicClosure K₀) F
  let := TauCeti.finiteIntermediateFieldTopology K₀ (AlgebraicClosure K₀) F
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField K₀ (AlgebraicClosure K₀) F
  let := TauCeti.finiteIntermediateFieldValuativeRel K₁ (AlgebraicClosure K₁) F'
  let := TauCeti.finiteIntermediateFieldTopology K₁ (AlgebraicClosure K₁) F'
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField K₁ (AlgebraicClosure K₁) F'
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K₀ F).injective
  have : CharZero F' := charZero_of_injective_algebraMap (algebraMap K₁ F').injective
  -- step 2: the Artin symbol `a` of `ζ`, a class of some `σ`, has order `p ^ n`
  have hζ : IsPrimitiveRoot (⟨ζ₀, hζF⟩ : F) (p ^ n) :=
    hζ₀.of_map_of_injective (f := F.val) Subtype.val_injective
  set ζ : Fˣ := (hζ.isUnit (pow_ne_zero n hp.out.ne_zero)).unit
  have hζu : IsPrimitiveRoot ζ (p ^ n) := IsPrimitiveRoot.coe_units_iff.mp hζ
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (artinMap F ζ)
  set β := restrictEquiv α F
  -- step 3: the class `b` of `β σ` is a torsion element, the Artin symbol of a root of unity `u`
  have hb : ((β σ : Field.absoluteGaloisGroup F') : Field.absoluteGaloisGroupAbelianization F') ^
      p ^ n = 1 := by
    rw [← QuotientGroup.mk_pow, ← map_pow, ← QuotientGroup.mk_one, ← map_one β,
      mk_apply_eq_mk_apply_iff, QuotientGroup.mk_pow]
    rw [hσ, ← map_pow, hζu.pow_eq_one, map_one, QuotientGroup.mk_one]
  obtain ⟨u, hu, hub⟩ := exists_pow_eq_one_artinMap_eq F' (pow_ne_zero n hp.out.ne_zero) hb
  -- step 4: the conjugate `σ'` of `σ` by `τ` has class `a ^ c₀`, for `c₀` the residue of the
  -- cyclotomic character of `τ`
  set c₀ := ((cyclotomicCharacter (AlgebraicClosure K₀) p
    (galoisAut τ).toRingEquiv).val.toZModPow n).val
  set c₁ := ((cyclotomicCharacter (AlgebraicClosure K₁) p
    (galoisAut (α τ)).toRingEquiv).val.toZModPow n).val
  have hmem : τ * absoluteGaloisGroupIncl F σ * τ⁻¹ ∈ F.fixingSubgroup := by
    have hfix : absoluteGaloisGroupIncl F σ ∈ F.fixingSubgroup :=
      (range_absoluteGaloisGroupIncl F).le ⟨σ, rfl⟩
    refine (IntermediateField.mem_fixingSubgroup_iff F
      (τ * absoluteGaloisGroupIncl F σ * τ⁻¹ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀)).2
      fun x hx ↦ ?_
    have hy : galoisAut τ⁻¹ x ∈ F := by
      have h : ((galoisAut τ⁻¹).restrictNormal F ⟨x, hx⟩ : AlgebraicClosure K₀) =
          galoisAut τ⁻¹ x := AlgEquiv.restrictNormal_commutes _ F ⟨x, hx⟩
      rw [← h]
      exact SetLike.coe_mem _
    have hσy : galoisAut (absoluteGaloisGroupIncl F σ) (galoisAut τ⁻¹ x) = galoisAut τ⁻¹ x :=
      (IntermediateField.mem_fixingSubgroup_iff F _).1 hfix _ hy
    change galoisAut τ (galoisAut (absoluteGaloisGroupIncl F σ) (galoisAut τ⁻¹ x)) = x
    rw [hσy]
    change galoisAut (τ * τ⁻¹) x = x
    rw [mul_inv_cancel]
    rfl
  obtain ⟨σ', hσ'⟩ := (range_absoluteGaloisGroupIncl F).ge hmem
  have h₀ : absoluteGaloisGroupIncl F σ' * τ = τ * absoluteGaloisGroupIncl F σ := by
    change (absoluteGaloisGroupIncl F).toMonoidHom σ' * τ = _
    rw [hσ', inv_mul_cancel_right]
  have hc₀ : (σ' : Field.absoluteGaloisGroupAbelianization F) =
      ((σ ^ c₀ : Field.absoluteGaloisGroup F) : Field.absoluteGaloisGroupAbelianization F) := by
    rw [mk_eq_artinMap_restrictNormal F τ h₀ ζ hσ,
      units_map_restrictNormal_eq_pow F p τ ζ hζu.pow_eq_one, map_pow, QuotientGroup.mk_pow, hσ]
  -- step 5: the conjugate `β σ'` of `β σ` by `α τ` has class `b ^ c₁`
  have h₁ : absoluteGaloisGroupIncl F' (β σ') * α τ = α τ * absoluteGaloisGroupIncl F' (β σ) := by
    rw [absoluteGaloisGroupIncl_restrictEquiv, absoluteGaloisGroupIncl_restrictEquiv, ← map_mul,
      ← map_mul, h₀]
  have hc₁ : ((β σ' : Field.absoluteGaloisGroup F') : Field.absoluteGaloisGroupAbelianization F') =
      ((β (σ ^ c₁) : Field.absoluteGaloisGroup F') :
        Field.absoluteGaloisGroupAbelianization F') := by
    rw [mk_eq_artinMap_restrictNormal F' (α τ) h₁ u hub.symm,
      units_map_restrictNormal_eq_pow F' p (α τ) u hu, map_pow, map_pow, QuotientGroup.mk_pow, hub]
  -- step 6: so `a ^ c₀ = a ^ c₁`, and `c₀ = c₁`
  have hc : ((σ ^ c₀ : Field.absoluteGaloisGroup F) : Field.absoluteGaloisGroupAbelianization F) =
      ((σ ^ c₁ : Field.absoluteGaloisGroup F) : Field.absoluteGaloisGroupAbelianization F) := by
    rw [← mk_apply_eq_mk_apply_iff β, ← hc₁, mk_apply_eq_mk_apply_iff β, hc₀]
  rw [QuotientGroup.mk_pow, QuotientGroup.mk_pow, hσ, ← map_pow, ← map_pow] at hc
  have hζc := hζu.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (injective_artinMap F hc)
  exact (ZMod.val_injective _ hζc).symm

/-- A topological isomorphism `α` between the absolute Galois groups of two local fields of
characteristic `0` preserves the `p`-adic cyclotomic character, for every prime `p`. -/
theorem cyclotomicCharacter_apply_eq (τ : Field.absoluteGaloisGroup K₀) :
    cyclotomicCharacter (AlgebraicClosure K₁) p (galoisAut (α τ)).toRingEquiv =
      cyclotomicCharacter (AlgebraicClosure K₀) p (galoisAut τ).toRingEquiv :=
  Units.ext (PadicInt.ext_of_toZModPow.mp fun n ↦ toZModPow_cyclotomicCharacter_apply_eq p α n τ)

end Character

section Padic

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {p : ℕ} [Fact p.Prime] [FinitePadicExtension K p]

/-- The cyclotomic character of `padicGaloisEquiv K p σ` on `PadicAlgCl p` is that of `σ` on
`AlgebraicClosure K`: the two automorphisms correspond under `algebraicClosurePadicEquiv K p`. -/
theorem cyclotomicCharacter_padicGaloisEquiv (σ : Field.absoluteGaloisGroup K) :
    cyclotomicCharacter (PadicAlgCl p) p (padicGaloisEquiv K p σ).toRingEquiv =
      cyclotomicCharacter (AlgebraicClosure K) p (galoisAut σ).toRingEquiv := by
  set ι := algebraicClosurePadicEquiv K p
  refine cyclotomicCharacter_eq_of_injective p (f := (ι.toRingEquiv : AlgebraicClosure K →+* _))
    ι.injective (fun _ t _ ↦ padicGaloisEquiv_apply_algebraicClosurePadicEquiv σ t)
    fun hB i ↦ ?_
  obtain ⟨ζ, hζ⟩ := hB i
  exact ⟨ι.symm ζ, hζ.map_of_injective ι.symm.injective⟩

end Padic

section PadicTransport

variable {K₀ K₁ : Type} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
  [IsNonarchimedeanLocalField K₀] [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
  [IsNonarchimedeanLocalField K₁] {p : ℕ} [Fact p.Prime] [FinitePadicExtension K₀ p]
  [FinitePadicExtension K₁ p]

/-- A topological isomorphism `α` between the absolute Galois groups of two finite extensions of
`ℚ_[p]`, read on `PadicAlgCl p` through `padicGaloisEquiv`, preserves the cyclotomic character:
the hypothesis of `LocalFieldReconstruction.MixedChar.exists_ringEquiv_of_tilt`. -/
theorem cyclotomicCharacter_padicGaloisEquiv_trans
    (α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁)
    (σ : PadicAlgCl p ≃ₐ[padicImage K₀ p] PadicAlgCl p) :
    cyclotomicCharacter (PadicAlgCl p) p
        (((padicGaloisEquiv K₀ p).symm.trans (α.trans (padicGaloisEquiv K₁ p))).toMulEquiv
          σ).toRingEquiv =
      cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv := by
  have : CharP K₀ 0 := ringChar.of_eq (ringChar_eq_zero_of_finitePadicExtension K₀ p)
  have : CharP K₁ 0 := ringChar.of_eq (ringChar_eq_zero_of_finitePadicExtension K₁ p)
  have : CharZero K₀ := CharP.charP_to_charZero K₀
  have : CharZero K₁ := CharP.charP_to_charZero K₁
  obtain ⟨τ, rfl⟩ := (padicGaloisEquiv K₀ p).surjective σ
  have h : ((padicGaloisEquiv K₀ p).symm.trans (α.trans (padicGaloisEquiv K₁ p))).toMulEquiv
      (padicGaloisEquiv K₀ p τ) = padicGaloisEquiv K₁ p (α τ) := by
    simp
  rw [h, cyclotomicCharacter_padicGaloisEquiv, cyclotomicCharacter_padicGaloisEquiv,
    cyclotomicCharacter_apply_eq]

end PadicTransport

end LocalFieldReconstruction.MixedChar
