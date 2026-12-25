module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.RamificationIdeal.Auxiliary.Tower
public import LocalFieldReconstruction.Ramification.HerbrandExamples
public import LocalFieldReconstruction.Ramification.AbsoluteSubgroup
public import LocalFieldReconstruction.EqualChar.Reduction.Rigidity

/-!
# The twisted upper filtration of the auxiliary field

Let K be a local field of characteristic `p` with a uniformizer `π`, let `P : AuxData p` be
parameters, and let Ω = `AlgebraicClosure K`, with the tower K ⊂ K′ ⊂ K″ ⊂ M′ and the embedding ι₁
of the auxiliary field K₁ = `AuxField K π P` of
`LocalFieldReconstruction.EqualChar.RamificationIdeal.Auxiliary.Tower`. This file twists the
absolute Galois group of `K` into the subgroup Γ₁ = Gal(Ω/E₁) fixing the image E₁ of ι₁, and proves
the condition (H1) that relates the two upper filtrations through the parameter ψ* = `P.psiStar`.

The twist α̃ = `auxTwist π P` is an automorphism of the ring Ω extending α : K ≃+* K₁
(`LocalFieldReconstruction.auxEquiv`) followed by ι₁. Conjugation by it, σ ↦ α̃ σ α̃⁻¹, is an
injective endomorphism `auxTwistConj π P` of the absolute Galois group of `K` with image Γ₁, and
`auxUpper π P u` is the image of the upper ramification group of `K` of index `u`. The condition
(H1) is `auxUpper π P (psiStarRID P w hw) = localAbsoluteUpperRamificationGroup K w` for every `w`
with `hw : (P.rstar : ℝ) < w`: the twisted filtration of Γ₁ at ψ*(w) is the upper filtration of `K`
at `w` ([Abrashkin 2010, §4.3][Abrashkin2010]).

## Main definitions

* `LocalFieldReconstruction.upperFiltration F E v`: the upper ramification filtration of the
  automorphism group of an extension `E` of a local field `F`.
* `LocalFieldReconstruction.auxTwist π P`: the twist α̃, and
  `LocalFieldReconstruction.auxTwistRestrict π P`, its restriction K″ ≃+* M′.
* `LocalFieldReconstruction.auxTwistConj π P`: the conjugation by α̃.
* `LocalFieldReconstruction.auxGaloisGroup π P`: the subgroup Γ₁.
* `LocalFieldReconstruction.auxUpper π P`: the twisted filtration of Γ₁.
* `LocalFieldReconstruction.psiStarRID P w hw`: the index ψ*(w).

## Main statements

* `LocalFieldReconstruction.map_algAutCongr_upperFiltration`: the upper filtration is invariant
  under valuation-preserving isomorphisms.
* `LocalFieldReconstruction.auxTwist_algebraMap`, `LocalFieldReconstruction.auxTwist_uniformizer`,
  `LocalFieldReconstruction.auxTwist_teichmuller`: α̃ extends α, sends `π` to t₁ and fixes the
  Teichmüller representatives.
* `LocalFieldReconstruction.map_auxTwist_auxK''`: α̃ carries K″ onto M′.
* `LocalFieldReconstruction.auxTwistRestrict_vle_iff`: the restriction K″ ≃+* M′ respects the
  valuations.
* `LocalFieldReconstruction.range_auxTwistConj`, `LocalFieldReconstruction.mem_auxUpper_iff`,
  `LocalFieldReconstruction.auxTwistConj_mem_galoisStabilizer_iff`: the conjugation by α̃.
* `LocalFieldReconstruction.coe_inverseHerbrand_auxK''`,
  `LocalFieldReconstruction.coe_inverseHerbrand_auxM'`: the inverse Herbrand functions of K″ / `K`
  and M′ / K″.
* `LocalFieldReconstruction.auxUpper_psiStar`: the condition (H1), with the corollaries
  `LocalFieldReconstruction.localAbsoluteUpperRamificationGroup_le_auxGaloisGroup` and
  `LocalFieldReconstruction.comap_auxTwistConj_localAbsoluteUpperRamificationGroup`.

## Implementation notes

* The proof of (H1) is not the paper's: [Abrashkin 2010, §4.3][Abrashkin2010] uses Herbrand
  functions of non-Galois extensions. In Lean, K₁ is the intermediate field E₁ of Ω, which is not
  Galois over `K`, so its upper filtration would have to be computed inside Ω. That is avoided here.
  The field α̃⁻¹ (M′) is exactly K″ (`LocalFieldReconstruction.map_auxTwist_auxK''`), so (H1) needs
  only T4, `LocalFieldReconstruction.comap_restrictScalarsHom_upperFiltration`, for the Galois steps
  K″ / `K` (tamely ramified, inverse Herbrand function `u ↦ P.n * u`) and M′ / K″ (one lower break
  `P.m`, degree `P.q`), T7 for each, and one transport of the filtration of Ω over K″ to that over
  M′ along α̃. The index ψ*(w) satisfies `(P.n : ℝ) * P.psiStar w = P.m + P.q * (P.n * w - P.m)`;
  the chain is `LocalFieldReconstruction.auxUpper_eq_localAbsoluteUpperRamificationGroup`.
* The upper filtration of an automorphism group is `LocalFieldReconstruction.upperFiltration F E`,
  for any extension `E` of a local field `F`, not a subgroup of the absolute Galois group of `K`:
  for Ω over K″ and over M′ it is the filtration of `Ω ≃ₐ[auxK'' π P] Ω` and of
  `Ω ≃ₐ[extendScalars (auxK''_le_auxM' π P)] Ω`. M′ enters only as an extension of K″, with the
  local-field structure induced from that of K″, so that no comparison of two structures on M′ is
  needed. Statements about K″ and M′ take their structures as instance arguments, any structures
  extending those below; the proof of (H1) installs the induced ones,
  `TauCeti.finiteIntermediateFieldValuativeRel` and its companions.
* By T3, `TauCeti.mem_localAbsoluteUpperRamificationGroup_iff_of_vle_iff`, which accepts any ring
  isomorphism extending α, `auxUpper π P u` is the upper filtration of E₁ ≅ K₁. Nothing downstream
  uses that identification: `auxUpper π P` is the filtration of Γ₁ that the later files use.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

open ValuativeRel Polynomial TauCeti TauCeti.LocalFieldsRamification IntermediateField
open scoped IntermediateField

namespace LocalFieldReconstruction

/-! ## The upper filtration of an extension -/

section UpperFiltration

variable (F E : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field E] [Algebra F E]

/-- The upper ramification filtration of the automorphism group of an extension `E` of `F`: the
automorphisms whose restriction to every finite Galois intermediate field `N` of `E` / `F` lies in
`finiteGaloisUpperRamificationGroup F E N v`. For `E = AlgebraicClosure F` it is
`TauCeti.localAbsoluteUpperRamificationGroup F v`
(`LocalFieldReconstruction.upperFiltration_algebraicClosure`). -/
noncomputable def upperFiltration (v : RamificationIndexDomain) : Subgroup (E ≃ₐ[F] E) :=
  ⨅ N : FiniteGaloisIntermediateField F E,
    (finiteGaloisUpperRamificationGroup F E N v).comap
      (AlgEquiv.restrictNormalHom N : (E ≃ₐ[F] E) →* (N ≃ₐ[F] N))

/-- For the algebraic closure of `F`, `upperFiltration` is the absolute upper ramification
filtration `TauCeti.localAbsoluteUpperRamificationGroup F`. -/
theorem upperFiltration_algebraicClosure (v : RamificationIndexDomain) :
    upperFiltration F (AlgebraicClosure F) v = localAbsoluteUpperRamificationGroup F v :=
  (localAbsoluteUpperRamificationGroup_def F v).symm

variable {F E}

/-- If the upper ramification group of index `v` of a finite Galois intermediate field `L` of `E` /
`F` is trivial, `upperFiltration F E v` fixes `L`. -/
theorem upperFiltration_le_fixingSubgroup (L : IntermediateField F E) [FiniteDimensional F L]
    [IsGalois F L] {v : RamificationIndexDomain}
    (h : finiteGaloisUpperRamificationGroup F E ⟨L⟩ v = ⊥) :
    upperFiltration F E v ≤ L.fixingSubgroup := by
  intro σ hσ
  rw [upperFiltration, Subgroup.mem_iInf] at hσ
  have h1 := hσ ⟨L⟩
  rw [Subgroup.mem_comap, h, Subgroup.mem_bot] at h1
  rw [← IntermediateField.restrictNormalHom_ker L]
  exact h1

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The automorphisms of `E` over `F` that come from automorphisms over an intermediate field `L`
are those fixing `L`. -/
theorem range_restrictScalarsHom (L : IntermediateField F E) :
    (AlgEquiv.restrictScalarsHom (S := L) F : (E ≃ₐ[L] E) →* (E ≃ₐ[F] E)).range =
      L.fixingSubgroup := by
  ext σ
  refine ⟨?_, fun hσ ↦ ⟨AlgEquiv.ofCommutes (e := σ.toRingEquiv) fun c ↦ hσ c, ?_⟩⟩
  · rintro ⟨τ, rfl⟩ c
    exact τ.commutes c
  · exact AlgEquiv.ext fun _ ↦ rfl

/-- The upper filtration of `E` over `F` meets the automorphisms over a finite Galois extension `L`
of `F` in `E` in the upper filtration of `E` over `L`, reindexed by the inverse Herbrand function of
`L` / `F`: this is
`LocalFieldReconstruction.comap_restrictScalarsHom_iInf_finiteGaloisUpperRamificationGroup`. -/
theorem comap_restrictScalarsHom_upperFiltration (L : Type*) [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L]
    [Module.Finite F L] [IsGalois F L] [Algebra L E] [IsScalarTower F L E] [Normal F E]
    (v : RamificationIndexDomain) :
    (upperFiltration F E v).comap
        (AlgEquiv.restrictScalarsHom (S := L) F : (E ≃ₐ[L] E) →* (E ≃ₐ[F] E)) =
      upperFiltration L E (inverseHerbrand F L v) :=
  comap_restrictScalarsHom_iInf_finiteGaloisUpperRamificationGroup F L v

variable {F' E' : Type*} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] [Field E'] [Algebra F' E']

/-- Conjugation along a valuation-preserving isomorphism `e : F ≃+* F'`, extended to
`e' : E ≃+* E'`, carries `upperFiltration F E v` into `upperFiltration F' E' v`. -/
private theorem algAutCongr_mem_upperFiltration (e : F ≃+* F')
    (he : ∀ a b : F, e a ≤ᵥ e b ↔ a ≤ᵥ b) (e' : E ≃+* E')
    (he' : ∀ c : F, e' (algebraMap F E c) = algebraMap F' E' (e c))
    {v : RamificationIndexDomain} {σ : E ≃ₐ[F] E} (hσ : σ ∈ upperFiltration F E v) :
    e.algAutCongr e' he' σ ∈ upperFiltration F' E' v := by
  rw [upperFiltration, Subgroup.mem_iInf] at hσ ⊢
  intro M'
  -- the intermediate field `M` of `E` / `F` corresponding to `M'`
  let M : IntermediateField F E :=
    { M'.toIntermediateField.toSubfield.comap e'.toRingHom with
      algebraMap_mem' := fun c ↦ Subfield.mem_comap.2 <| by
        rw [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, he']
        exact M'.toIntermediateField.algebraMap_mem (e c) }
  let eM : M ≃+* M' := e'.restrict M M'.toIntermediateField fun _ ↦ Iff.rfl
  have heM (c : F) : eM (algebraMap F M c) = algebraMap F' M' (e c) := Subtype.ext (he' c)
  have hcomp :
      (algebraMap F M).comp e.symm.toRingHom = eM.symm.toRingHom.comp (algebraMap F' M') :=
    RingHom.ext fun c' ↦ by
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      exact (eM.symm_apply_eq.2 (by rw [heM, e.apply_symm_apply])).symm
  have : Module.Finite F M := Module.Finite.of_equiv_equiv e.symm eM.symm hcomp
  have : IsGalois F M := IsGalois.of_equiv_equiv (f := e.symm) (g := eM.symm) hcomp
  let _ := finiteIntermediateFieldValuativeRel F E M
  let _ := finiteIntermediateFieldTopology F E M
  have := finiteIntermediateField_isNonarchimedeanLocalField F E M
  have := finiteIntermediateField_valuativeExtension F E M
  let _ := finiteIntermediateFieldValuativeRel F' E' M'.toIntermediateField
  let _ := finiteIntermediateFieldTopology F' E' M'.toIntermediateField
  have := finiteIntermediateField_isNonarchimedeanLocalField F' E' M'.toIntermediateField
  have := finiteIntermediateField_valuativeExtension F' E' M'.toIntermediateField
  have hσM := hσ ⟨M⟩
  rw [Subgroup.mem_comap, finiteGaloisUpperRamificationGroup_def,
    ← comap_algAutCongr_upperRamificationGroup_of_vle_iff e he eM heM v,
    Subgroup.mem_comap] at hσM
  rw [Subgroup.mem_comap, finiteGaloisUpperRamificationGroup_def]
  convert hσM using 1
  refine AlgEquiv.ext fun y' ↦ Subtype.ext ?_
  have hy : (eM (AlgEquiv.restrictNormal σ M (eM.symm y')) : E') = e' (σ (eM.symm y' : E)) :=
    congrArg e' (AlgEquiv.restrictNormal_commutes σ M (eM.symm y'))
  have hsymm : (eM.symm y' : E) = e'.symm (y' : E') := rfl
  have happly : ((e.algAutCongr eM heM (AlgEquiv.restrictNormal σ M) y' : M') : E') =
      (eM (AlgEquiv.restrictNormal σ M (eM.symm y')) : E') :=
    congrArg Subtype.val (RingEquiv.algAutCongr_apply e eM heM (AlgEquiv.restrictNormal σ M) y')
  simp only [MonoidHom.coe_ofClass, AlgEquiv.restrictNormalHom_apply]
  exact (RingEquiv.algAutCongr_apply e e' he' σ y').trans (hy.symm.trans happly.symm)

/-- The upper filtration is invariant under isomorphisms: conjugation along a valuation-preserving
isomorphism `e : F ≃+* F'`, extended to any isomorphism `e' : E ≃+* E'`, carries
`upperFiltration F E v` onto `upperFiltration F' E' v`. At each finite Galois level this is
`TauCeti.LocalFieldsRamification.comap_algAutCongr_upperRamificationGroup_of_vle_iff`. -/
theorem map_algAutCongr_upperFiltration (e : F ≃+* F') (he : ∀ a b : F, e a ≤ᵥ e b ↔ a ≤ᵥ b)
    (e' : E ≃+* E') (he' : ∀ c : F, e' (algebraMap F E c) = algebraMap F' E' (e c))
    (v : RamificationIndexDomain) :
    (upperFiltration F E v).map (e.algAutCongr e' he' : (E ≃ₐ[F] E) →* (E' ≃ₐ[F'] E')) =
      upperFiltration F' E' v := by
  refine le_antisymm (Subgroup.map_le_iff_le_comap.2 fun σ hσ ↦
    algAutCongr_mem_upperFiltration e he e' he' hσ) fun σ' hσ' ↦ ?_
  have hvle (a' b' : F') : e.symm a' ≤ᵥ e.symm b' ↔ a' ≤ᵥ b' := by
    rw [← he, e.apply_symm_apply, e.apply_symm_apply]
  have he'_symm (c' : F') : e'.symm (algebraMap F' E' c') = algebraMap F E (e.symm c') :=
    e'.symm_apply_eq.2 (by rw [he', e.apply_symm_apply])
  refine ⟨(e.algAutCongr e' he').symm σ', ?_, MulEquiv.apply_symm_apply _ _⟩
  rw [RingEquiv.algAutCongr_symm]
  exact algAutCongr_mem_upperFiltration e.symm hvle e'.symm he'_symm hσ'

end UpperFiltration

/-! ## The parameter ψ* -/

section PsiStar

variable {p : ℕ} [Fact p.Prime]

/-- The value `P.psiStar w` of the parameter ψ* at `w`, for `(P.rstar : ℝ) < w`, as an element of
`RamificationIndexDomain`. -/
noncomputable def psiStarRID (P : AuxData p) (w : RamificationIndexDomain)
    (hw : (P.rstar : ℝ) < w) : RamificationIndexDomain :=
  ⟨P.psiStar w, Set.mem_Ici.2 (by
    have h0 : (0 : ℝ) < P.rstar := by exact_mod_cast P.rstar_pos
    linarith [P.lt_psiStar hw])⟩

/-- The value of `psiStarRID P w hw` is `P.psiStar w`. -/
@[simp]
theorem coe_psiStarRID (P : AuxData p) (w : RamificationIndexDomain) (hw : (P.rstar : ℝ) < w) :
    (psiStarRID P w hw : ℝ) = P.psiStar w :=
  rfl

end PsiStar

/-! ## The twist -/

section Twist

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {p : ℕ} [Fact p.Prime] [CharP K p] (π : 𝒪[K]) [Fact (Irreducible π)] (P : AuxData p)

local notation "Ω" => AlgebraicClosure K

/-- The isomorphism α : `K ≃+* AuxField K π P` of `LocalFieldReconstruction.auxEquiv`, followed by
the embedding ι₁ = `auxEmbedding π P` onto its image E₁. -/
noncomputable def auxBaseEquiv : K ≃+* (auxEmbedding π P).fieldRange :=
  (auxEquiv π P).trans (AlgEquiv.ofInjectiveField (auxEmbedding π P)).toRingEquiv

/-- The isomorphism `auxBaseEquiv π P` sends `c` to ι₁ (α c). -/
theorem coe_auxBaseEquiv (c : K) :
    (auxBaseEquiv π P c : Ω) = auxEmbedding π P (auxEquiv π P c) :=
  rfl

/-- The algebraic closure of `K` is an algebraic closure of the image E₁ of ι₁. -/
instance isAlgClosure_fieldRange_auxEmbedding :
    IsAlgClosure (auxEmbedding π P).fieldRange (AlgebraicClosure K) :=
  ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K) _⟩

/-- The twist α̃ : `Ω ≃+* Ω`, an isomorphism of algebraic closures extending
`auxBaseEquiv π P : K ≃+* E₁` (`IsAlgClosure.equivOfEquiv`). -/
noncomputable def auxTwist : AlgebraicClosure K ≃+* AlgebraicClosure K :=
  IsAlgClosure.equivOfEquiv (AlgebraicClosure K) (AlgebraicClosure K) (auxBaseEquiv π P)

/-- The twist extends `auxBaseEquiv π P`, in the form taken by `RingEquiv.algAutCongr`. -/
theorem auxTwist_algebraMap_eq (c : K) :
    auxTwist π P (algebraMap K Ω c) =
      algebraMap (auxEmbedding π P).fieldRange Ω (auxBaseEquiv π P c) :=
  IsAlgClosure.equivOfEquiv_algebraMap _ _ _ c

/-- The twist sends `c ∈ K` to ι₁ (α c). -/
theorem auxTwist_algebraMap (c : K) :
    auxTwist π P (algebraMap K Ω c) = auxEmbedding π P (auxEquiv π P c) :=
  auxTwist_algebraMap_eq π P c

/-- The twist sends `π` to the image t₁ = `auxUniformizer π P` of the uniformizer of the auxiliary
field. -/
theorem auxTwist_uniformizer : auxTwist π P (algebraMap K Ω (π : K)) = auxUniformizer π P := by
  rw [auxTwist_algebraMap, auxEmbedding_auxEquiv_uniformizer]

/-- The twist fixes the Teichmüller representatives: α and the algebra map `K → AuxField K π P` both
send the Teichmüller representative of `c` to the constant `c`. -/
theorem auxTwist_teichmuller (c : 𝓀[K]) :
    auxTwist π P (algebraMap K Ω (teichmullerRingHom K p c : K)) =
      algebraMap K Ω (teichmullerRingHom K p c : K) := by
  rw [auxTwist_algebraMap, auxEquiv_teichmuller, ← algebraMap_auxField_teichmuller,
    AlgHom.commutes]

/-- The inverse of the twist sends ι₁ x to the image in `Ω` of α⁻¹ x. -/
theorem auxTwist_symm_auxEmbedding (x : AuxField K π P) :
    (auxTwist π P).symm (auxEmbedding π P x) = algebraMap K Ω ((auxEquiv π P).symm x) := by
  rw [RingEquiv.symm_apply_eq, auxTwist_algebraMap, RingEquiv.apply_symm_apply]

/-! ### The twist of K″ is M′ -/

omit [CharP K p] in
/-- An element of `Ω` fixed by the power map `x ↦ x ^ (Nat.card 𝓀[K] ^ (P.Nstar * (p - 1)))` lies in
`auxK' K P`. -/
private theorem mem_auxK'_of_pow_card_eq_self {x : Ω}
    (hx : x ^ Nat.card 𝓀[K] ^ (P.Nstar * (p - 1)) = x) : x ∈ auxK' K P := by
  rw [auxK']
  refine rootSet_subset_unramifiedExtension K Ω _ ?_
  rw [mem_rootSet, map_sub, map_pow, aeval_X, sub_eq_zero]
  exact ⟨X_pow_sub_X_ne_zero (Nat.one_lt_pow (auxK'_degree_ne_zero P) Finite.one_lt_card), hx⟩

omit [Fact p.Prime] [CharP K p] in
/-- An intermediate field containing the elements of `Ω` fixed by the power map
`x ↦ x ^ (Nat.card 𝓀[K] ^ (P.Nstar * (p - 1)))` contains `auxK' K P`. -/
private theorem auxK'_le_of_forall {T : IntermediateField K Ω}
    (h : ∀ x : Ω, x ^ Nat.card 𝓀[K] ^ (P.Nstar * (p - 1)) = x → x ∈ T) : auxK' K P ≤ T := by
  rw [auxK', unramifiedExtension_le_iff]
  intro x hx
  rw [mem_rootSet, map_sub, map_pow, aeval_X, sub_eq_zero] at hx
  exact h x hx.2

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- An element of a subfield whose `a`-th and `b`-th powers lie in it, for coprime `a` and `b`. -/
private theorem mem_of_pow_mem_of_pow_mem {S : Type*} [SetLike S Ω] [SubfieldClass S Ω] {T : S}
    {x : Ω} {a b : ℕ} (hab : Nat.Coprime a b) (ha : x ^ a ∈ T) (hb : x ^ b ∈ T) : x ∈ T := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact zero_mem T
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hab
  have h : x = (x ^ a) ^ u * (x ^ b) ^ v := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hx, mul_comm (a : ℤ),
      mul_comm (b : ℤ), huv, zpow_one]
  rw [h]
  exact mul_mem (zpow_mem ha u) (zpow_mem hb v)

/-- The twist α̃ carries K″ = `auxK'' π P` onto M′ = `auxM' π P`. Write t₁ for `auxUniformizer π P`,
U for `auxU π P`, u0 for `auxU0 π P`, m for `P.m` and n for `P.n`. The proof rests on the identities
t₁ ^ m * U ^ n = 1 and u0 ^ n = π, and on m and n being coprime.

* α̃ maps `K` into E₁ ⊆ M′, and permutes the roots of X ^ Q - X, Q the number of elements of the
  residue field of K′ = `auxK' K P`, which generate K′ over `K`.
* α̃ u0 lies in M′: its n-th power is α̃ π = t₁, and U * (α̃ u0) ^ m is an n-th root of unity, so
  lies in K′; as m and n are coprime, α̃ u0 is a product of powers of (α̃ u0) ^ m and (α̃ u0) ^ n.
* Conversely M′ = K′(U), and α̃⁻¹ U lies in K″: (α̃⁻¹ U * u0 ^ m) ^ n is α̃⁻¹ (U ^ n * t₁ ^ m) = 1,
  so α̃⁻¹ U * u0 ^ m is an n-th root of unity, which lies in K′. -/
theorem map_auxTwist_auxK'' :
    (auxK'' π P).toSubfield.map (auxTwist π P : Ω →+* Ω) = (auxM' π P).toSubfield := by
  have hm := auxUniformizer_pow_mul_auxU_pow π P
  have hU : auxU π P ≠ 0 := by
    rintro h
    rw [h, zero_pow P.n_pos.ne', mul_zero] at hm
    exact zero_ne_one hm
  apply le_antisymm
  · rw [Subfield.map_le_iff_le_comap]
    let T : IntermediateField K Ω :=
      ((auxM' π P).toSubfield.comap (auxTwist π P : Ω →+* Ω)).toIntermediateField fun c ↦ by
        change auxTwist π P (algebraMap K Ω c) ∈ auxM' π P
        rw [auxTwist_algebraMap]
        exact range_auxEmbedding_le π P ⟨_, rfl⟩
    have hT (x : Ω) : x ∈ T ↔ auxTwist π P x ∈ auxM' π P := Iff.rfl
    suffices h : auxK'' π P ≤ T from fun x hx ↦ (hT x).1 (h hx)
    refine sup_le (auxK'_le_of_forall P fun x hx ↦ (hT x).2 ?_)
      (adjoin_simple_le_iff.2 ((hT _).2 ?_))
    · exact auxK''_le_auxM' π P (auxK'_le_auxK'' π P
        (mem_auxK'_of_pow_card_eq_self P (by rw [← map_pow, hx])))
    · -- the image of u0
      have hxn : auxTwist π P (auxU0 π P) ^ P.n = auxUniformizer π P := by
        rw [← map_pow, auxU0_pow, auxTwist_uniformizer]
      have ht : auxUniformizer π P ∈ auxM' π P := range_auxEmbedding_le π P ⟨_, rfl⟩
      have hζ : (auxU π P * auxTwist π P (auxU0 π P) ^ P.m) ^ P.n = 1 := by
        rw [mul_pow, ← pow_mul, mul_comm P.m P.n, pow_mul, hxn, mul_comm]
        exact hm
      have hxm : auxTwist π P (auxU0 π P) ^ P.m ∈ auxM' π P := by
        rw [← inv_mul_cancel_left₀ hU (auxTwist π P (auxU0 π P) ^ P.m)]
        exact mul_mem (inv_mem (auxU_mem_auxM' π P))
          (auxK''_le_auxM' π P (auxK'_le_auxK'' π P (mem_auxK'_of_pow_eq_one hζ)))
      exact mem_of_pow_mem_of_pow_mem P.coprime_m_n hxm (hxn ▸ ht)
  · intro y hy
    let T : IntermediateField K Ω :=
      ((auxK'' π P).toSubfield.comap ((auxTwist π P).symm : Ω →+* Ω)).toIntermediateField
        fun c ↦ by
          change (auxTwist π P).symm (algebraMap K Ω c) ∈ auxK'' π P
          rw [← (auxEmbedding π P).commutes c, auxTwist_symm_auxEmbedding]
          exact (auxK'' π P).algebraMap_mem _
    have hT (x : Ω) : x ∈ T ↔ (auxTwist π P).symm x ∈ auxK'' π P := Iff.rfl
    have hle : auxM' π P ≤ T := by
      rw [auxM'_eq_sup]
      refine sup_le (auxK'_le_of_forall P fun x hx ↦ (hT x).2 ?_)
        (adjoin_simple_le_iff.2 ((hT _).2 ?_))
      · exact auxK'_le_auxK'' π P (mem_auxK'_of_pow_card_eq_self P (by rw [← map_pow, hx]))
      · -- the preimage of U
        have ht : (auxTwist π P).symm (auxUniformizer π P) = algebraMap K Ω (π : K) := by
          rw [RingEquiv.symm_apply_eq, auxTwist_uniformizer]
        have hζ : ((auxTwist π P).symm (auxU π P) * auxU0 π P ^ P.m) ^ P.n = 1 := by
          rw [mul_pow, ← pow_mul, mul_comm P.m P.n, pow_mul, auxU0_pow, ← ht, ← map_pow, ← map_pow,
            ← map_mul, mul_comm (auxU π P ^ P.n), hm, map_one]
        rw [← mul_inv_cancel_right₀ (pow_ne_zero P.m (auxU0_ne_zero π P))
          ((auxTwist π P).symm (auxU π P))]
        exact mul_mem (auxK'_le_auxK'' π P (mem_auxK'_of_pow_eq_one hζ))
          (inv_mem (pow_mem (auxU0_mem_auxK'' π P) _))
    exact ⟨(auxTwist π P).symm y, (hT y).1 (hle hy), (auxTwist π P).apply_symm_apply y⟩

/-- An element of `Ω` lies in K″ if and only if its image by the twist lies in M′. -/
theorem auxTwist_mem_auxM'_iff {x : Ω} : auxTwist π P x ∈ auxM' π P ↔ x ∈ auxK'' π P := by
  rw [← IntermediateField.mem_toSubfield (auxM' π P), ← map_auxTwist_auxK'', Subfield.mem_map]
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ (auxTwist π P).injective hxy ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- The restriction of the twist α̃ to an isomorphism from K″ onto M′, the latter as an extension of
K″. -/
noncomputable def auxTwistRestrict : auxK'' π P ≃+* extendScalars (auxK''_le_auxM' π P) :=
  (auxTwist π P).restrict (auxK'' π P) (extendScalars (auxK''_le_auxM' π P))
    fun _ ↦ (auxTwist_mem_auxM'_iff π P).symm

/-- The restriction `auxTwistRestrict π P` acts as the twist. -/
theorem coe_auxTwistRestrict (x : auxK'' π P) :
    (auxTwistRestrict π P x : Ω) = auxTwist π P x :=
  rfl

/-- The restriction `auxTwistRestrict π P` respects the valuations, for any valuation on K″
extending that of `K` and any valuation on M′ extending that of K″. Both sides of the isomorphism
extend the valuation of `K`, through α and ι₁ for M′, which respect the valuations
(`LocalFieldReconstruction.auxEquiv_vle_iff`), and the extension to an algebraic extension is unique
(`RingHom.map_vle_map_iff_of_vle_iff`). -/
theorem auxTwistRestrict_vle_iff [ValuativeRel (auxK'' π P)] [ValuativeExtension K (auxK'' π P)]
    [ValuativeRel (extendScalars (auxK''_le_auxM' π P))]
    [ValuativeExtension (auxK'' π P) (extendScalars (auxK''_le_auxM' π P))] (a b : auxK'' π P) :
    auxTwistRestrict π P a ≤ᵥ auxTwistRestrict π P b ↔ a ≤ᵥ b := by
  have : ValuativeExtension K (extendScalars (auxK''_le_auxM' π P)) :=
    ValuativeExtension.trans K (auxK'' π P) _
  -- ι₁ respects the valuations of the auxiliary field and of M′
  let ι : AuxField K π P →+* extendScalars (auxK''_le_auxM' π P) :=
    (auxEmbedding π P).toRingHom.codRestrict _ fun x ↦ range_auxEmbedding_le π P ⟨x, rfl⟩
  have hι : ∀ x y, ι x ≤ᵥ ι y ↔ x ≤ᵥ y :=
    RingHom.map_vle_map_iff_of_vle_iff ι (RingHom.id K) (fun _ _ ↦ Iff.rfl)
      fun c ↦ Subtype.ext ((auxEmbedding π P).commutes c)
  have h (c : K) : (auxTwistRestrict π P).toRingHom.comp (algebraMap K (auxK'' π P)) c =
      ι (auxEquiv π P c) :=
    Subtype.ext (auxTwist_algebraMap π P c)
  refine RingHom.map_vle_map_iff_of_vle_iff (auxTwistRestrict π P).toRingHom
    ((auxTwistRestrict π P).toRingHom.comp (algebraMap K (auxK'' π P))) (fun c d ↦ ?_)
    (fun _ ↦ rfl) a b
  rw [h, h, hι, auxEquiv_vle_iff]

/-! ### The conjugation by the twist -/

/-- Conjugation σ ↦ α̃ σ α̃⁻¹ by the twist, an injective endomorphism of the absolute Galois group
of `K`. It is well defined because α̃ σ α̃⁻¹ fixes α̃ (`K`) = E₁, which contains `K`. -/
noncomputable def auxTwistConj : Field.absoluteGaloisGroup K →* Field.absoluteGaloisGroup K :=
  (AlgEquiv.restrictScalarsHom (S := (auxEmbedding π P).fieldRange) K).comp
    ((auxBaseEquiv π P).algAutCongr (auxTwist π P) (auxTwist_algebraMap_eq π P)).toMonoidHom

/-- The conjugate `auxTwistConj π P σ` acts as α̃ σ α̃⁻¹. -/
theorem auxTwistConj_apply (σ : Field.absoluteGaloisGroup K) (x : Ω) :
    galoisAut (auxTwistConj π P σ) x = auxTwist π P (galoisAut σ ((auxTwist π P).symm x)) := by
  exact RingEquiv.algAutCongr_apply (auxBaseEquiv π P) (auxTwist π P) (auxTwist_algebraMap_eq π P)
    σ x

/-- The conjugate `auxTwistConj π P σ` sends α̃ x to α̃ (σ x). -/
theorem auxTwistConj_apply_auxTwist (σ : Field.absoluteGaloisGroup K) (x : Ω) :
    galoisAut (auxTwistConj π P σ) (auxTwist π P x) = auxTwist π P (galoisAut σ x) := by
  rw [auxTwistConj_apply, RingEquiv.symm_apply_apply]

/-- The conjugation by the twist is injective. -/
theorem auxTwistConj_injective : Function.Injective (auxTwistConj π P) :=
  (AlgEquiv.restrictScalarsHom_injective K).comp (MulEquiv.injective _)

/-- The subgroup Γ₁ = Gal(Ω/E₁) of the absolute Galois group of `K` fixing the image E₁ of the
auxiliary field. -/
noncomputable def auxGaloisGroup : Subgroup (Field.absoluteGaloisGroup K) :=
  ((auxEmbedding π P).fieldRange.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup K))

/-- The image of the conjugation by the twist is Γ₁. -/
theorem range_auxTwistConj : (auxTwistConj π P).range = auxGaloisGroup π P := by
  have h : (auxTwistConj π P).range =
      (AlgEquiv.restrictScalarsHom (S := (auxEmbedding π P).fieldRange) K :
        (Ω ≃ₐ[(auxEmbedding π P).fieldRange] Ω) →* (Ω ≃ₐ[K] Ω)).range := by
    ext σ
    refine ⟨fun ⟨τ, hτ⟩ ↦ ⟨_, hτ⟩, fun ⟨τ, hτ⟩ ↦ ⟨((auxBaseEquiv π P).algAutCongr (auxTwist π P)
      (auxTwist_algebraMap_eq π P)).symm τ, ?_⟩⟩
    rw [← hτ]
    exact congrArg (AlgEquiv.restrictScalarsHom K) (MulEquiv.apply_symm_apply _ τ)
  rw [h, range_restrictScalarsHom]
  rfl

/-- The conjugate `auxTwistConj π P σ` fixes α̃ y if and only if `σ` fixes `y`. -/
theorem auxTwistConj_mem_galoisStabilizer_iff (y : Ω) {σ : Field.absoluteGaloisGroup K} :
    auxTwistConj π P σ ∈ galoisStabilizer (auxTwist π P y) ↔ σ ∈ galoisStabilizer y := by
  rw [mem_galoisStabilizer, mem_galoisStabilizer, auxTwistConj_apply, RingEquiv.symm_apply_apply,
    (auxTwist π P).injective.eq_iff]

/-- The conjugation by the twist, on the automorphisms over K″, is the conjugation along
`auxTwistRestrict π P`, with values in the automorphisms over M′. -/
theorem auxTwistConj_restrictScalarsHom (τ : Ω ≃ₐ[auxK'' π P] Ω) :
    auxTwistConj π P (AlgEquiv.restrictScalarsHom (S := auxK'' π P) K τ) =
      AlgEquiv.restrictScalarsHom (S := auxK'' π P) K
        (AlgEquiv.restrictScalarsHom (S := extendScalars (auxK''_le_auxM' π P)) (auxK'' π P)
          ((auxTwistRestrict π P).algAutCongr (auxTwist π P) (fun _ ↦ rfl) τ)) := by
  exact AlgEquiv.ext fun x ↦ (auxTwistConj_apply π P _ x).trans
    (RingEquiv.algAutCongr_apply (auxTwistRestrict π P) (auxTwist π P) (fun _ ↦ rfl) τ
      x).symm

/-! ### The filtration of Γ₁ -/

/-- The filtration of Γ₁ transported from that of `K` by the twist:
`auxUpper π P u = α̃ (TauCeti.localAbsoluteUpperRamificationGroup K u) α̃⁻¹`. -/
noncomputable def auxUpper (u : RamificationIndexDomain) : Subgroup (Field.absoluteGaloisGroup K) :=
  (localAbsoluteUpperRamificationGroup K u).map (auxTwistConj π P)

/-- The filtration `auxUpper π P` lies in Γ₁. -/
theorem auxUpper_le_auxGaloisGroup (u : RamificationIndexDomain) :
    auxUpper π P u ≤ auxGaloisGroup π P :=
  range_auxTwistConj π P ▸ Subgroup.map_le_range _ _

/-- The filtration `auxUpper π P` is decreasing. -/
theorem auxUpper_antitone : Antitone (auxUpper π P) :=
  fun _ _ h ↦ Subgroup.map_mono (localAbsoluteUpperRamificationGroup_antitone K h)

/-- The conjugate `auxTwistConj π P σ` lies in `auxUpper π P u` if and only if `σ` lies in the upper
ramification group of `K` of index `u`. -/
theorem mem_auxUpper_iff {u : RamificationIndexDomain} {σ : Field.absoluteGaloisGroup K} :
    auxTwistConj π P σ ∈ auxUpper π P u ↔ σ ∈ localAbsoluteUpperRamificationGroup K u :=
  Subgroup.mem_map_iff_mem (auxTwistConj_injective π P)

/-! ### The Herbrand functions of the tower -/

section Herbrand

variable [ValuativeRel (auxK'' π P)] [TopologicalSpace (auxK'' π P)]
  [IsNonarchimedeanLocalField (auxK'' π P)] [ValuativeExtension K (auxK'' π P)]

/-- The inverse Herbrand function of the tamely ramified extension K″ / `K`, of ramification index
`P.n`, is `u ↦ P.n * u` for `0 ≤ (u : ℝ)`. -/
theorem coe_inverseHerbrand_auxK'' {u : RamificationIndexDomain} (hu : 0 ≤ (u : ℝ)) :
    (inverseHerbrand K (auxK'' π P) u : ℝ) = P.n * u := by
  rw [coe_inverseHerbrand_of_isTamelyRamified (isTamelyRamified_auxK'' π P) hu,
    ramificationIndex_auxK'']

/-- The upper ramification groups of K″ / `K` of positive index are trivial. -/
theorem upperRamificationGroup_auxK''_eq_bot {u : RamificationIndexDomain} (hu : 0 < (u : ℝ)) :
    upperRamificationGroup K (auxK'' π P) u = ⊥ :=
  upperRamificationGroup_eq_bot_of_isTamelyRamified (isTamelyRamified_auxK'' π P) hu

variable [ValuativeRel (extendScalars (auxK''_le_auxM' π P))]
  [TopologicalSpace (extendScalars (auxK''_le_auxM' π P))]
  [IsNonarchimedeanLocalField (extendScalars (auxK''_le_auxM' π P))]
  [ValuativeExtension (auxK'' π P) (extendScalars (auxK''_le_auxM' π P))]

/-- The inverse Herbrand function of M′ / K″, an extension of degree `P.q` with a single lower break
`P.m`, is `y ↦ P.m + P.q * (y - P.m)` for `(P.m : ℝ) ≤ y`. -/
theorem coe_inverseHerbrand_auxM' {y : RamificationIndexDomain} (hy : (P.m : ℝ) ≤ y) :
    (inverseHerbrand (auxK'' π P) (extendScalars (auxK''_le_auxM' π P)) y : ℝ) =
      P.m + P.q * (y - P.m) := by
  rw [coe_inverseHerbrand_of_forall_lowerIndex_eq_of_ge (lowerIndex_auxM' π P) hy,
    finrank_auxM'_auxK'']

/-- The upper ramification groups of M′ / K″ of index greater than `P.m` are trivial. -/
theorem upperRamificationGroup_auxM'_eq_bot {y : RamificationIndexDomain} (hy : (P.m : ℝ) < y) :
    upperRamificationGroup (auxK'' π P) (extendScalars (auxK''_le_auxM' π P)) y = ⊥ :=
  upperRamificationGroup_eq_bot_of_forall_lowerIndex_eq (lowerIndex_auxM' π P) hy

/-! ### The filtration through the tower -/

omit [ValuativeRel (extendScalars (auxK''_le_auxM' π P))]
  [TopologicalSpace (extendScalars (auxK''_le_auxM' π P))]
  [IsNonarchimedeanLocalField (extendScalars (auxK''_le_auxM' π P))]
  [ValuativeExtension (auxK'' π P) (extendScalars (auxK''_le_auxM' π P))] in
/-- For `0 < (u : ℝ)`, the upper ramification group of `K` of index `u` is the image of the upper
filtration of `Ω` over K″ of index `x`, where `(x : ℝ) = P.n * u`. This is T4 (the absolute subgroup
theorem `LocalFieldReconstruction.comap_restrictScalarsHom_upperFiltration`) with the inverse
Herbrand function `u ↦ P.n * u` of K″ / `K`, and T7 for K″, which is tamely ramified over `K`:
`LocalFieldReconstruction.localAbsoluteUpperRamificationGroup_le_fixingSubgroup_of_isTamelyRamified`
shows that the group fixes K″. -/
theorem localAbsoluteUpperRamificationGroup_eq_map_upperFiltration_auxK''
    {u x : RamificationIndexDomain} (hu : 0 < (u : ℝ)) (hx : (x : ℝ) = P.n * u) :
    localAbsoluteUpperRamificationGroup K u =
      (upperFiltration (auxK'' π P) Ω x).map (AlgEquiv.restrictScalarsHom (S := auxK'' π P) K) := by
  have hinv : inverseHerbrand K (auxK'' π P) u = x :=
    Subtype.ext (by rw [coe_inverseHerbrand_auxK'' π P hu.le, hx])
  have h := comap_restrictScalarsHom_upperFiltration (F := K) (E := Ω) (auxK'' π P) u
  rw [hinv] at h
  rw [← h, Subgroup.map_comap_eq, range_restrictScalarsHom, upperFiltration_algebraicClosure]
  exact (inf_eq_right.2 (localAbsoluteUpperRamificationGroup_le_fixingSubgroup_of_isTamelyRamified
    (isTamelyRamified_auxK'' π P) hu)).symm

/-- For `(P.m : ℝ) < y`, the upper filtration of `Ω` over K″ of index `y` is the image of the upper
filtration of `Ω` over M′ of index `x`, where `(x : ℝ) = P.m + P.q * (y - P.m)`: by T4 with the
inverse Herbrand function of M′ / K″, and T7, as the upper ramification group of M′ / K″ of index
`y` is trivial. -/
theorem upperFiltration_auxK''_eq_map {y x : RamificationIndexDomain} (hy : (P.m : ℝ) < y)
    (hx : (x : ℝ) = P.m + P.q * (y - P.m)) :
    upperFiltration (auxK'' π P) Ω y =
      (upperFiltration (extendScalars (auxK''_le_auxM' π P)) Ω x).map
        (AlgEquiv.restrictScalarsHom (S := extendScalars (auxK''_le_auxM' π P)) (auxK'' π P)) := by
  have : Normal (auxK'' π P) Ω := Normal.tower_top_of_normal K _ _
  have hinv : inverseHerbrand (auxK'' π P) (extendScalars (auxK''_le_auxM' π P)) y = x :=
    Subtype.ext (by rw [coe_inverseHerbrand_auxM' π P hy.le, hx])
  have h := comap_restrictScalarsHom_upperFiltration (F := auxK'' π P) (E := Ω)
    (extendScalars (auxK''_le_auxM' π P)) y
  rw [hinv] at h
  rw [← h, Subgroup.map_comap_eq, range_restrictScalarsHom]
  refine (inf_eq_right.2 (upperFiltration_le_fixingSubgroup _ ?_)).symm
  rw [finiteGaloisUpperRamificationGroup_eq (auxK'' π P) Ω (extendScalars (auxK''_le_auxM' π P)) y]
  exact upperRamificationGroup_auxM'_eq_bot π P hy

/-- The twist α̃ carries the upper filtration of `Ω` over K″ onto that over M′: conjugation along
the valuation-preserving isomorphism `auxTwistRestrict π P`
(`LocalFieldReconstruction.map_algAutCongr_upperFiltration`). -/
theorem map_algAutCongr_upperFiltration_auxK'' (x : RamificationIndexDomain) :
    (upperFiltration (auxK'' π P) Ω x).map
        ((auxTwistRestrict π P).algAutCongr (auxTwist π P) (fun _ ↦ rfl) :
          (Ω ≃ₐ[auxK'' π P] Ω) →* (Ω ≃ₐ[extendScalars (auxK''_le_auxM' π P)] Ω)) =
      upperFiltration (extendScalars (auxK''_le_auxM' π P)) Ω x :=
  map_algAutCongr_upperFiltration _ (auxTwistRestrict_vle_iff π P) _ _ x

/-- The chain behind (H1): if `(P.n : ℝ) * z = P.m + P.q * (P.n * w - P.m)` with `0 < (z : ℝ)`,
`0 < (w : ℝ)` and `(P.m : ℝ) < P.n * w`, then `auxUpper π P z` is the upper ramification group of
`K` of index `w`. The indices `x` and `y` stand for `(P.n : ℝ) * z` and `(P.n : ℝ) * w`. -/
theorem auxUpper_eq_localAbsoluteUpperRamificationGroup {z w x y : RamificationIndexDomain}
    (hz : 0 < (z : ℝ)) (hw : 0 < (w : ℝ)) (hx : (x : ℝ) = P.n * z) (hy : (y : ℝ) = P.n * w)
    (hmy : (P.m : ℝ) < y) (hxy : (x : ℝ) = P.m + P.q * (y - P.m)) :
    auxUpper π P z = localAbsoluteUpperRamificationGroup K w := by
  let r₁ : (Ω ≃ₐ[auxK'' π P] Ω) →* Field.absoluteGaloisGroup K :=
    AlgEquiv.restrictScalarsHom (S := auxK'' π P) K
  let r₂ : (Ω ≃ₐ[extendScalars (auxK''_le_auxM' π P)] Ω) →* (Ω ≃ₐ[auxK'' π P] Ω) :=
    AlgEquiv.restrictScalarsHom (S := extendScalars (auxK''_le_auxM' π P)) (auxK'' π P)
  let c : (Ω ≃ₐ[auxK'' π P] Ω) →* (Ω ≃ₐ[extendScalars (auxK''_le_auxM' π P)] Ω) :=
    ((auxTwistRestrict π P).algAutCongr (auxTwist π P) (fun _ ↦ rfl)).toMonoidHom
  have hc : (auxTwistConj π P).comp r₁ = r₁.comp (r₂.comp c) :=
    MonoidHom.ext fun τ ↦ auxTwistConj_restrictScalarsHom π P τ
  calc auxUpper π P z
      = ((upperFiltration (auxK'' π P) Ω x).map r₁).map (auxTwistConj π P) :=
        congrArg (Subgroup.map (auxTwistConj π P))
          (localAbsoluteUpperRamificationGroup_eq_map_upperFiltration_auxK'' π P hz hx)
    _ = (upperFiltration (auxK'' π P) Ω x).map ((auxTwistConj π P).comp r₁) :=
        Subgroup.map_map _ _ _
    _ = (((upperFiltration (auxK'' π P) Ω x).map c).map r₂).map r₁ := by
        rw [hc, Subgroup.map_map, Subgroup.map_map, MonoidHom.comp_assoc]
    _ = ((upperFiltration (extendScalars (auxK''_le_auxM' π P)) Ω x).map r₂).map r₁ := by
        rw [← map_algAutCongr_upperFiltration_auxK'' π P x]
        rfl
    _ = (upperFiltration (auxK'' π P) Ω y).map r₁ := by
        rw [upperFiltration_auxK''_eq_map π P hmy hxy]
    _ = localAbsoluteUpperRamificationGroup K w :=
        (localAbsoluteUpperRamificationGroup_eq_map_upperFiltration_auxK'' π P hw hy).symm

end Herbrand

/-! ### The condition (H1) -/

/-- The condition (H1): for `(P.rstar : ℝ) < w`, the twisted filtration of Γ₁ at ψ*(w) is the upper
ramification group of `K` of index `w`. The index ψ*(w) satisfies
`(P.n : ℝ) * P.psiStar w = P.m + P.q * (P.n * w - P.m)`, and the proof is the chain

* `auxUpper π P (psiStarRID P w hw)` is the conjugate of the upper filtration of `Ω` over K″ of
  index `P.n * P.psiStar w`;
* the twist carries it to the upper filtration over M′ of index `P.n * P.psiStar w`;
* this is the upper filtration over K″ of index `(P.n : ℝ) * w`, which is the upper ramification
  group of `K` of index `w`.

The proof is not the paper's, which uses the Herbrand function of the non-Galois extension K₁ / `K`
([Abrashkin 2010, §4.3][Abrashkin2010]). -/
theorem auxUpper_psiStar {w : RamificationIndexDomain} (hw : (P.rstar : ℝ) < w) :
    auxUpper π P (psiStarRID P w hw) = localAbsoluteUpperRamificationGroup K w := by
  -- the local-field structures induced on K″ from `K` and on M′ from K″
  let _ := finiteIntermediateFieldValuativeRel K Ω (auxK'' π P)
  let _ := finiteIntermediateFieldTopology K Ω (auxK'' π P)
  have := finiteIntermediateField_isNonarchimedeanLocalField K Ω (auxK'' π P)
  have := finiteIntermediateField_valuativeExtension K Ω (auxK'' π P)
  let _ := finiteIntermediateFieldValuativeRel (auxK'' π P) Ω (extendScalars (auxK''_le_auxM' π P))
  let _ := finiteIntermediateFieldTopology (auxK'' π P) Ω (extendScalars (auxK''_le_auxM' π P))
  have := finiteIntermediateField_isNonarchimedeanLocalField (auxK'' π P) Ω
    (extendScalars (auxK''_le_auxM' π P))
  have := finiteIntermediateField_valuativeExtension (auxK'' π P) Ω
    (extendScalars (auxK''_le_auxM' π P))
  have hn : (0 : ℝ) < P.n := by exact_mod_cast P.n_pos
  have hrm : (P.n : ℝ) * P.rstar = P.m := by
    rw [AuxData.rstar]
    push_cast
    field_simp
  have hw0 : (0 : ℝ) < w := (by exact_mod_cast P.rstar_pos : (0 : ℝ) < P.rstar).trans hw
  have hz0 : (0 : ℝ) < (psiStarRID P w hw : ℝ) := hw0.trans (P.lt_psiStar hw)
  let x : RamificationIndexDomain := ⟨P.n * P.psiStar w, Set.mem_Ici.2 (by
    have : (0 : ℝ) < P.n * P.psiStar w := mul_pos hn hz0
    linarith)⟩
  let y : RamificationIndexDomain := ⟨P.n * w, Set.mem_Ici.2 (by
    have : (0 : ℝ) < P.n * w := mul_pos hn hw0
    linarith)⟩
  have hy : (P.m : ℝ) < y := by
    change (P.m : ℝ) < P.n * w
    rw [← hrm]
    exact mul_lt_mul_of_pos_left hw hn
  have hxy : (x : ℝ) = P.m + P.q * ((y : ℝ) - P.m) := by
    change (P.n : ℝ) * P.psiStar w = P.m + P.q * (P.n * w - P.m)
    rw [← hrm, AuxData.psiStar]
    ring
  exact auxUpper_eq_localAbsoluteUpperRamificationGroup π P hz0 hw0 (x := x) (y := y) rfl rfl hy
    hxy

/-- For `(P.rstar : ℝ) < w`, the upper ramification group of `K` of index `w` lies in Γ₁. -/
theorem localAbsoluteUpperRamificationGroup_le_auxGaloisGroup {w : RamificationIndexDomain}
    (hw : (P.rstar : ℝ) < w) : localAbsoluteUpperRamificationGroup K w ≤ auxGaloisGroup π P :=
  auxUpper_psiStar π P hw ▸ auxUpper_le_auxGaloisGroup π P _

/-- The inverse form of (H1): for `(P.rstar : ℝ) < w`, the preimage under the conjugation by the
twist of the upper ramification group of `K` of index `w` is that of index ψ*(w). -/
theorem comap_auxTwistConj_localAbsoluteUpperRamificationGroup {w : RamificationIndexDomain}
    (hw : (P.rstar : ℝ) < w) :
    (localAbsoluteUpperRamificationGroup K w).comap (auxTwistConj π P) =
      localAbsoluteUpperRamificationGroup K (psiStarRID P w hw) := by
  rw [← auxUpper_psiStar π P hw, auxUpper,
    Subgroup.comap_map_eq_self_of_injective (auxTwistConj_injective π P)]

end Twist

end LocalFieldReconstruction
