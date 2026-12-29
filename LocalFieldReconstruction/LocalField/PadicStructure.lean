module

public import Mathlib
public import TauCeti.FieldTheory.KrullTopology
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
public import TauCeti.NumberTheory.LocalField.FiniteExtension.PadicRingHom
public import TauCeti.NumberTheory.LocalField.IntegerRing.Basic
public import TauCeti.RingTheory.WittVector.AdicLift
public import LocalFieldReconstruction.Basic

/-!
# Local fields of characteristic `0` as finite extensions of `ℚ_[p]`

Let `K` be a nonarchimedean local field with `ringChar K = 0` and `ringChar 𝓀[K] = p`. The prime
field `ZMod p` maps to the residue field `𝓀[K]`, and since `𝒪[K]` is complete for its maximal
ideal, which contains `p`, this map lifts to the Witt vectors `𝕎 (ZMod p)`, that is to `ℤ_[p]`
(`TauCeti.WittVector.adicLift`, `WittVector.equiv`). The resulting `padicIntHom K p h₀ : ℤ_[p] →+*
𝒪[K]` is injective into `K`, as a nonzero `p`-adic integer is a unit times a power of `p` and
`(p : K) ≠ 0`, so it extends to the fraction field: `padicHom K p hK h₀ : ℚ_[p] →+* K`. A `p`-adic
number `x` with `1 < ‖x‖` has inverse divisible by `p`, which `padicIntHom` sends into `𝓂[K]`, so
`padicHom` pulls the valuation of `K` back to one equivalent to that of `ℚ_[p]`, and `K` is a
valuative extension of `ℚ_[p]`. A valuative extension of nonarchimedean local fields is finite
(`TauCeti.finite_of_valuativeExtension`), so `K` is a `TauCeti.FinitePadicExtension K p`
(`finitePadicExtensionOfRingChar K p hK h₀`).

For `K` a finite extension of `ℚ_[p]`, an algebraic closure of `K` is one of `ℚ_[p]`, so it is
isomorphic over `ℚ_[p]` to `PadicAlgCl p` (`algebraicClosurePadicEquiv K p`). This embeds `K` into
`PadicAlgCl p` with image `padicImage K p`, a finite extension of `ℚ_[p]` inside `PadicAlgCl p`
isomorphic to `K` (`padicImageEquiv K p`), and conjugation by `algebraicClosurePadicEquiv K p`
identifies the absolute Galois group of `K` with the Galois group of `PadicAlgCl p` over
`padicImage K p`, as topological groups for the Krull topologies (`padicGaloisEquiv K p`). This is
the form in which Tau Ceti's results on `ℂ_[p]`, such as the Ax–Sen–Tate theorem
`PadicComplex.fixedPoints_algEquiv_eq_range`, apply to an abstract `K`.

## Main definitions

* `LocalFieldReconstruction.padicIntHom K p h₀`: the ring homomorphism `ℤ_[p] →+* 𝒪[K]`.
* `LocalFieldReconstruction.padicHom K p hK h₀`: its extension `ℚ_[p] →+* K`.
* `LocalFieldReconstruction.finitePadicExtensionOfRingChar K p hK h₀`: `K` as a
  `TauCeti.FinitePadicExtension K p`, with structure map `padicHom K p hK h₀`.
* `LocalFieldReconstruction.algebraicClosurePadicEquiv K p`: an isomorphism
  `AlgebraicClosure K ≃ₐ[ℚ_[p]] PadicAlgCl p`.
* `LocalFieldReconstruction.padicImage K p`: the image of `K` in `PadicAlgCl p`, and
  `LocalFieldReconstruction.padicImageEquiv K p : K ≃ₐ[ℚ_[p]] padicImage K p`.
* `LocalFieldReconstruction.padicGaloisEquiv K p`: the isomorphism of topological groups
  `Field.absoluteGaloisGroup K ≃ₜ* (PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p)`.

## Main statements

* `LocalFieldReconstruction.valuation_padicHom_le_one_iff`,
  `LocalFieldReconstruction.padicHom_vle_padicHom_iff`: `padicHom K p hK h₀` is compatible with the
  valuations.
* `LocalFieldReconstruction.algebraMap_eq_padicHom`: every `TauCeti.FinitePadicExtension K p`
  structure has structure map `padicHom K p hK h₀`.
* `LocalFieldReconstruction.padicGaloisEquiv_apply_algebraicClosurePadicEquiv`,
  `LocalFieldReconstruction.padicGaloisEquiv_symm_apply`: `padicGaloisEquiv K p` and its inverse
  are conjugation by `algebraicClosurePadicEquiv K p`.

## Implementation notes

* The `ℚ_[p]`-algebra structure on `K` is data, so it is a definition,
  `finitePadicExtensionOfRingChar`, activated with `letI` where needed, not a global instance; as
  `ℚ_[p] →+* K` has at most one element for a finite extension
  (`TauCeti.FinitePadicExtension.subsingleton_ringHom`), any other structure agrees with it
  (`algebraMap_eq_padicHom`). The second half of the file is stated under
  `[TauCeti.FinitePadicExtension K p]`, so that it applies to whichever structure is active.
* `𝒪[K]` is `𝓂[K]`-adically complete by a Mathlib instance stated for a uniform space on `K`;
  `isAdicComplete_maximalIdeal` restates it for the topology alone, and is a local instance here.
* Instance search for `Module.IsTorsionFree ℚ_[p] (AlgebraicClosure K)` (and so for
  `IsAlgClosure ℚ_[p] (AlgebraicClosure K)`) times out under `[TauCeti.FinitePadicExtension K p]`:
  `TauCeti.FinitePadicExtension.toAlgebra` sends the search for `Algebra ℚ_[p] (AlgebraicClosure K)`
  through `TauCeti.FinitePadicExtension (AlgebraicClosure K) p`. Both are given here as instances,
  `isTorsionFree_algebraicClosure` and `isAlgClosure_algebraicClosure`.
* An element of `Field.absoluteGaloisGroup K` is applied through `galoisAut`.
-/

@[expose] public section

open ValuativeRel IsLocalRing

namespace LocalFieldReconstruction

section Construction

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (p : ℕ) [hp : Fact p.Prime]

/-- The ring of integers of a nonarchimedean local field is complete for its maximal ideal. -/
theorem isAdicComplete_maximalIdeal : IsAdicComplete 𝓂[K] 𝒪[K] := by
  have : IsTopologicalAddGroup K := inferInstance
  let _ := IsTopologicalAddGroup.rightUniformSpace K
  have : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup
  infer_instance

attribute [local instance] isAdicComplete_maximalIdeal

/-- The map from the prime field `ZMod p` to the residue field `𝒪[K] ⧸ 𝓂[K]` of `K`, of
characteristic `p`. -/
noncomputable def residueZModHom (h₀ : ringChar 𝓀[K] = p) : ZMod p →+* 𝒪[K] ⧸ 𝓂[K] :=
  haveI : CharP (𝒪[K] ⧸ 𝓂[K]) p := ringChar.of_eq h₀
  ZMod.castHom (dvd_refl p) _

/-- The ring homomorphism `ℤ_[p] →+* 𝒪[K]` for `K` of residue characteristic `p`: the lift
`TauCeti.WittVector.adicLift` of `residueZModHom K p h₀` to `𝕎 (ZMod p)`, read through
`WittVector.equiv p : 𝕎 (ZMod p) ≃+* ℤ_[p]`. -/
noncomputable def padicIntHom (h₀ : ringChar 𝓀[K] = p) : ℤ_[p] →+* 𝒪[K] :=
  (TauCeti.WittVector.adicLift 𝓂[K] (residueZModHom K p h₀)).comp
    (WittVector.equiv p).symm.toRingHom

omit hp in
variable {K p} in
/-- The residue characteristic lies in the maximal ideal. -/
theorem natCast_mem_maximalIdeal (h₀ : ringChar 𝓀[K] = p) : (p : 𝒪[K]) ∈ 𝓂[K] := by
  have : CharP 𝓀[K] p := ringChar.of_eq h₀
  rw [← residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]

omit hp in
variable {K p} in
theorem valuation_natCast_lt_one (h₀ : ringChar 𝓀[K] = p) : valuation K (p : K) < 1 := by
  simpa using (valuation K).mem_maximalIdeal_iff.mp (natCast_mem_maximalIdeal h₀)

/-- In characteristic `0`, `padicIntHom K p h₀` is injective into `K`: a nonzero `p`-adic
integer is a unit times a power of `p`, and `(p : K) ≠ 0`. -/
theorem injective_padicIntHom (hK : ringChar K = 0) (h₀ : ringChar 𝓀[K] = p) :
    Function.Injective ((algebraMap 𝒪[K] K).comp (padicIntHom K p h₀)) := by
  have : CharP K 0 := ringChar.of_eq hK
  have : CharZero K := CharP.charP_to_charZero K
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  by_contra h0
  rw [PadicInt.unitCoeff_spec h0, map_mul, map_pow, map_natCast] at hx
  exact mul_ne_zero ((Units.isUnit _).map _).ne_zero
    (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)) hx

/-- The ring homomorphism `ℚ_[p] →+* K` for `K` of characteristic `0` and residue characteristic
`p`: the extension of `padicIntHom K p h₀` to the fraction field `ℚ_[p]` of `ℤ_[p]`. -/
noncomputable def padicHom (hK : ringChar K = 0) (h₀ : ringChar 𝓀[K] = p) : ℚ_[p] →+* K :=
  IsFractionRing.lift (injective_padicIntHom K p hK h₀)

variable {K p}

@[simp]
theorem padicHom_coe (hK : ringChar K = 0) (h₀ : ringChar 𝓀[K] = p) (x : ℤ_[p]) :
    padicHom K p hK h₀ x = padicIntHom K p h₀ x :=
  IsFractionRing.lift_algebraMap _ x

/-- `padicHom K p hK h₀ x` is integral exactly when `x` is a `p`-adic integer. -/
theorem valuation_padicHom_le_one_iff (hK : ringChar K = 0) (h₀ : ringChar 𝓀[K] = p)
    (x : ℚ_[p]) : valuation K (padicHom K p hK h₀ x) ≤ 1 ↔ ‖x‖ ≤ 1 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · -- otherwise `x⁻¹ = p * w` for a `p`-adic integer `w`, whose image has valuation `< 1`
    by_contra hlt
    rw [not_le] at hlt
    have hx0 : x ≠ 0 := by rintro rfl; norm_num at hlt
    have hinv : ‖x⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hlt
    obtain ⟨w, hw⟩ := (PadicInt.norm_lt_one_iff_dvd ⟨x⁻¹, hinv.le⟩).1 hinv
    have h1 : padicHom K p hK h₀ x⁻¹ = p * (padicIntHom K p h₀ w : K) := by
      have hw' : x⁻¹ = ((p * w : ℤ_[p]) : ℚ_[p]) := congrArg Subtype.val hw
      rw [hw', padicHom_coe, map_mul, map_natCast]
      simp
    have h2 : valuation K (padicHom K p hK h₀ x⁻¹) < 1 := by
      rw [h1, map_mul]
      exact mul_lt_one_of_lt_of_le (valuation_natCast_lt_one h₀)
        (padicIntHom K p h₀ w).property
    rw [map_inv₀, map_inv₀, inv_lt_one₀ (pos_iff_ne_zero.2 (by simpa using hx0))] at h2
    exact h2.not_ge hx
  · have := padicHom_coe hK h₀ ⟨x, hx⟩
    rw [show ((⟨x, hx⟩ : ℤ_[p]) : ℚ_[p]) = x from rfl] at this
    rw [this]
    exact (padicIntHom K p h₀ ⟨x, hx⟩).property

/-- The valuation of `K` pulled back along `padicHom K p hK h₀` is equivalent to the valuation of
`ℚ_[p]`. -/
theorem isEquiv_comap_padicHom (hK : ringChar K = 0) (h₀ : ringChar 𝓀[K] = p) :
    ((valuation K).comap (padicHom K p hK h₀)).IsEquiv (valuation ℚ_[p]) :=
  Valuation.isEquiv_of_val_le_one fun x ↦
    (valuation_padicHom_le_one_iff hK h₀ x).trans Padic.valuation_le_one_iff_norm_le_one.symm

theorem padicHom_vle_padicHom_iff (hK : ringChar K = 0) (h₀ : ringChar 𝓀[K] = p)
    (a b : ℚ_[p]) : padicHom K p hK h₀ a ≤ᵥ padicHom K p hK h₀ b ↔ a ≤ᵥ b := by
  rw [(valuation K).vle_iff_le, (valuation ℚ_[p]).vle_iff_le]
  exact isEquiv_comap_padicHom hK h₀ a b

variable (K p) in
/-- **A nonarchimedean local field of characteristic `0` and residue characteristic `p` is a finite
extension of `ℚ_[p]`**, through `padicHom K p hK h₀`. Use
`letI := finitePadicExtensionOfRingChar K p hK h₀` to activate it. -/
@[instance_reducible]
noncomputable def finitePadicExtensionOfRingChar (hK : ringChar K = 0)
    (h₀ : ringChar 𝓀[K] = p) : TauCeti.FinitePadicExtension K p :=
  letI := (padicHom K p hK h₀).toAlgebra
  haveI : ValuativeExtension ℚ_[p] K := ⟨fun {a b} ↦ padicHom_vle_padicHom_iff hK h₀ a b⟩
  { algebra := (padicHom K p hK h₀).toAlgebra
    toModuleFinite := TauCeti.finite_of_valuativeExtension ℚ_[p] K
    toValuativeExtension := this }

/-- The structure map of `finitePadicExtensionOfRingChar K p hK h₀` is `padicHom K p hK h₀`. -/
theorem algebraMap_finitePadicExtensionOfRingChar (hK : ringChar K = 0)
    (h₀ : ringChar 𝓀[K] = p) :
    letI := finitePadicExtensionOfRingChar K p hK h₀
    algebraMap ℚ_[p] K = padicHom K p hK h₀ :=
  rfl

/-- The structure map of any `TauCeti.FinitePadicExtension K p` structure is
`padicHom K p hK h₀`. -/
theorem algebraMap_eq_padicHom [TauCeti.FinitePadicExtension K p] (hK : ringChar K = 0)
    (h₀ : ringChar 𝓀[K] = p) : algebraMap ℚ_[p] K = padicHom K p hK h₀ :=
  Subsingleton.elim _ _

variable (K p)

/-- A finite extension of `ℚ_[p]` has characteristic `0`. -/
theorem ringChar_eq_zero_of_finitePadicExtension [TauCeti.FinitePadicExtension K p] :
    ringChar K = 0 :=
  have := TauCeti.FinitePadicExtension.charZero K p
  ringChar.eq_zero

/-- A finite extension of `ℚ_[p]` has residue characteristic `p`. -/
theorem ringChar_residueField_of_finitePadicExtension [TauCeti.FinitePadicExtension K p] :
    ringChar 𝓀[K] = p :=
  have := TauCeti.charP_residueField K p
  ringChar.eq 𝓀[K] p

end Construction

section Embedding

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (p : ℕ) [Fact p.Prime] [TauCeti.FinitePadicExtension K p]

instance isTorsionFree_algebraicClosure : Module.IsTorsionFree ℚ_[p] (AlgebraicClosure K) :=
  have : FaithfulSMul ℚ_[p] K :=
    (faithfulSMul_iff_algebraMap_injective ℚ_[p] K).2 (algebraMap ℚ_[p] K).injective
  .trans_faithfulSMul ℚ_[p] K (AlgebraicClosure K)

/-- An algebraic closure of a finite extension `K` of `ℚ_[p]` is an algebraic closure of
`ℚ_[p]`. -/
instance isAlgClosure_algebraicClosure : IsAlgClosure ℚ_[p] (AlgebraicClosure K) :=
  IsAlgClosure.ofAlgebraic ℚ_[p] K (AlgebraicClosure K)

/-- An isomorphism of `ℚ_[p]`-algebras from an algebraic closure of `K` onto `PadicAlgCl p`, the
two being algebraic closures of `ℚ_[p]`. -/
noncomputable def algebraicClosurePadicEquiv : AlgebraicClosure K ≃ₐ[ℚ_[p]] PadicAlgCl p :=
  IsAlgClosure.equivOfAlgebraic ℚ_[p] K (AlgebraicClosure K) (PadicAlgCl p)

/-- The embedding of `K` into `PadicAlgCl p` through `algebraicClosurePadicEquiv K p`. -/
noncomputable def padicEmbedding : K →ₐ[ℚ_[p]] PadicAlgCl p :=
  (algebraicClosurePadicEquiv K p).toAlgHom.comp
    (IsScalarTower.toAlgHom ℚ_[p] K (AlgebraicClosure K))

theorem padicEmbedding_apply (x : K) :
    padicEmbedding K p x =
      algebraicClosurePadicEquiv K p (algebraMap K (AlgebraicClosure K) x) :=
  rfl

/-- The image of `K` in `PadicAlgCl p` under `padicEmbedding K p`. -/
noncomputable def padicImage : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  (padicEmbedding K p).fieldRange

/-- `K` is isomorphic over `ℚ_[p]` to its image `padicImage K p` in `PadicAlgCl p`. -/
noncomputable def padicImageEquiv : K ≃ₐ[ℚ_[p]] padicImage K p :=
  AlgHom.equivFieldRange _

@[simp]
theorem coe_padicImageEquiv (x : K) :
    (padicImageEquiv K p x : PadicAlgCl p) =
      algebraicClosurePadicEquiv K p (algebraMap K (AlgebraicClosure K) x) :=
  rfl

/-- `algebraicClosurePadicEquiv K p` extends `padicImageEquiv K p`. -/
theorem algebraicClosurePadicEquiv_algebraMap (c : K) :
    (algebraicClosurePadicEquiv K p).toRingEquiv (algebraMap K (AlgebraicClosure K) c) =
      algebraMap (padicImage K p) (PadicAlgCl p) ((padicImageEquiv K p).toRingEquiv c) :=
  rfl

instance finiteDimensional_padicImage : FiniteDimensional ℚ_[p] (padicImage K p) :=
  (padicImageEquiv K p).toLinearEquiv.finiteDimensional

/-- The absolute Galois group of `K` is the Galois group of `PadicAlgCl p` over the image
`padicImage K p` of `K`, as a topological group: `σ` goes to its conjugate by
`algebraicClosurePadicEquiv K p` (`TauCeti`'s `RingEquiv.algAutCongrContinuousMulEquiv`). -/
noncomputable def padicGaloisEquiv :
    Field.absoluteGaloisGroup K ≃ₜ* (PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p) :=
  RingEquiv.algAutCongrContinuousMulEquiv (padicImageEquiv K p).toRingEquiv
    (algebraicClosurePadicEquiv K p).toRingEquiv (algebraicClosurePadicEquiv_algebraMap K p)

variable {K p}

theorem padicGaloisEquiv_apply (σ : Field.absoluteGaloisGroup K) (y : PadicAlgCl p) :
    padicGaloisEquiv K p σ y =
      algebraicClosurePadicEquiv K p (galoisAut σ ((algebraicClosurePadicEquiv K p).symm y)) :=
  (congrArg (· y) (RingEquiv.algAutCongrContinuousMulEquiv_apply _ _
    (algebraicClosurePadicEquiv_algebraMap K p) σ)).trans (RingEquiv.algAutCongr_apply _ _ _ σ y)

@[simp]
theorem padicGaloisEquiv_apply_algebraicClosurePadicEquiv (σ : Field.absoluteGaloisGroup K)
    (x : AlgebraicClosure K) :
    padicGaloisEquiv K p σ (algebraicClosurePadicEquiv K p x) =
      algebraicClosurePadicEquiv K p (galoisAut σ x) := by
  rw [padicGaloisEquiv_apply, AlgEquiv.symm_apply_apply]

@[simp]
theorem padicGaloisEquiv_symm_apply (τ : PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p)
    (x : AlgebraicClosure K) :
    galoisAut ((padicGaloisEquiv K p).symm τ) x =
      (algebraicClosurePadicEquiv K p).symm (τ (algebraicClosurePadicEquiv K p x)) := by
  have h := RingEquiv.algAutCongrContinuousMulEquiv_symm _ _
    (algebraicClosurePadicEquiv_algebraMap K p)
  have h' := RingEquiv.algAutCongrContinuousMulEquiv_apply _ _
    (RingEquiv.symm_apply_algebraMap_of_compat (algebraicClosurePadicEquiv_algebraMap K p)) τ
  exact (congrArg (fun f ↦ f τ x) h).trans
    ((congrArg (fun g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K ↦ g x) h').trans
      (RingEquiv.algAutCongr_apply _ _ _ τ x))

end Embedding

end LocalFieldReconstruction
