module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.RamificationIdeal.Auxiliary.Lifting
public import LocalFieldReconstruction.EqualChar.Magnus.Continuity

/-!
# The criterion for the ramification ideals through the auxiliary field

Let `K` be a nonarchimedean local field of characteristic `p` with uniformizer `π`, let `P` be the
parameters of the auxiliary field K₁ = `AuxField K π P`, let `M` be a natural number, and let `d` be
Magnus data of `K`, with the solution f = `magnusSolutionK d` of the Frobenius equation. An element
`τ` of the absolute Galois group of `K` multiplies f on the left by its constant h(τ) =
`magnusConstant (map_magnusLetterElt d) (isMagnusSolution_magnusSolutionK d) τ`, a series over
`ℤ_[p]`. Let `𝔦` be a two-sided ideal of Abrashkin's algebra A = `magnusAlgebra p N0` containing the
level ideal `magnusLevelIdeal C (M + 1) 3`. The word series over the coefficient ring O′ =
`auxCoeff π P M` of the auxiliary field reduce modulo `𝔦` into R =
`(magnusAlgebra p N0 ⧸ 𝔦) ⊗[ℤ] auxCoeff π P M` through `levelExtend`, and an element `τ` of the
subgroup Γ₁ = `auxGaloisGroup π P` acts on R through `lTensorHom (auxAction π P M τ hτ)`.

This file proves Abrashkin's criterion for the ramification ideal A^(v0) = `ramificationIdeal d v0`
in terms of the auxiliary field ([Abrashkin 2010, Prop. 4.5][Abrashkin2010]), in stabilizer form.
For a series `c` over `ℤ_[p]` with constant coefficient `1`, the element X^c = `auxX π P M d c` is
defined by (σ^M f)(1 + X^c) = c σ^(M+N*) f₁, that is

`auxFrobF π P M d * (1 + auxX π P M d c) = WordSeries.map (padicToO p M) c * auxTwistF π P M d`.

For `v0` above the corner point `P.rstar`, `ramificationIdeal d v0 ≤ 𝔦` holds if and only if every
element of the twisted upper ramification group `auxUpper π P (psiStarRID P v0 hv0)` of Γ₁, of index
ψ*(v0) = `P.psiStar v0`, fixes the class of X^c in R. The paper states it in the finite algebra B,
the quotient of A by `magnusLevelIdeal C (M + 1) 3`: the image B^(v0) of A^(v0) in B is the minimal
element among the two-sided ideals I of B for which the field of definition of X modulo I has
largest upper ramification number less than ψ*(v0) over K₁
([Abrashkin 2010, Prop. 4.5][Abrashkin2010]). A two-sided ideal I of B is the image of exactly one
`𝔦` as above, and contains B^(v0) if and only if `ramificationIdeal d v0 ≤ 𝔦`.

## Main definitions

* `LocalFieldReconstruction.auxX π P M d c`: the element X^c.

## Main statements

* `LocalFieldReconstruction.mem_magnusKer_iff_magnusConstant`: `τ` lies in `magnusKer` of an ideal
  if and only if its constant is congruent to `1` modulo it.
* `LocalFieldReconstruction.ramificationIdeal_le_iff_le_magnusKer`: an ideal containing a level
  ideal contains `ramificationIdeal d v` if and only if the upper ramification group of index `v`
  lies in its `magnusKer`.
* `LocalFieldReconstruction.exists_finiteGalois_fixingSubgroup_le_magnusKer`,
  `LocalFieldReconstruction.exists_localAbsoluteUpperRamificationGroup_le_magnusKer`: `magnusKer` of
  an ideal containing a level ideal contains the fixing subgroup of a finite Galois extension of
  `K`, and an upper ramification group of `K`.
* `LocalFieldReconstruction.levelExtend_map_auxAction`: the reduction to R commutes with the action
  of Γ₁.
* `LocalFieldReconstruction.lTensorHom_auxAction_levelExtend_auxFrobF_eq_iff`,
  `LocalFieldReconstruction.lTensorHom_auxAction_levelExtend_auxTwistF_eq_iff`: an element `τ` of Γ₁
  fixes the class of σ^M f in R if and only if h(τ) is congruent to `1` modulo `𝔦`, and the
  conjugate `auxTwistConj π P τ` fixes that of σ^(M+N*) f₁ if and only if h(τ) is.
* `LocalFieldReconstruction.auxFrobF_mul_one_add_auxX`, `LocalFieldReconstruction.auxX_equation`,
  `LocalFieldReconstruction.one_add_auxX_mul`: the definition of X^c, the equation (σ^M e)(1 + σ
  X^c) = (1 + X^c)(σ^(M+N*) e₁), and the change of `c`.
* `LocalFieldReconstruction.lTensorHom_auxAction_levelExtend_auxX_eq_iff`: the conjugate
  `auxTwistConj π P τ` fixes the class of X^c in R if and only if c h(τ) − h(τ₁) c lies in `𝔦`,
  where τ₁ = `auxTwistConj π P τ`.
* `LocalFieldReconstruction.ramificationIdeal_le_iff_auxUpper`: the criterion
  ([Abrashkin 2010, Prop. 4.5][Abrashkin2010]), with the corollaries
  `LocalFieldReconstruction.ramificationIdeal_le_of_forall_fixed` and
  `LocalFieldReconstruction.not_ramificationIdeal_le_of`.

## Implementation notes

* The paper defines X by (σ^M f)(1 + X) = σ^(M+N*) f₁ ([Abrashkin 2010, §4.3.3][Abrashkin2010]),
  which is `auxX π P M d 1`. Here f₁ is replaced by c f₁ for any series `c` over `ℤ_[p]` with
  constant coefficient `1`. Since `c` has coefficients in `ℤ_[p]`, c f₁ is again a solution of σ F =
  F e₁, and an element of Γ₁ fixes it modulo a two-sided ideal if and only if it fixes f₁, so the
  criterion holds for every such solution. This freedom is needed: the class of X modulo A^(v0) + J²
  carries a constant that the paper omits, and the computation of A^(v0) removes it by the choice of
  `c` (`LocalFieldReconstruction.one_add_auxX_mul` changes `c`).
* The images of f under the iterates of the Frobenius have the same constants h(τ) as f
  (`LocalFieldReconstruction.map_auxAction_auxFrobF`), which the paper uses for σ^M f
  ([Abrashkin 2010, §4.3.3][Abrashkin2010]). No stabilizer subgroups are formed: the stabilizers of
  the classes of σ^M f, σ^(M+N*) f₁ and X^c are described through the constants in A, and the whole
  comparison is the condition that c h(τ) − h(τ₁) c lie in `𝔦`, where τ₁ = `auxTwistConj π P τ`
  (`LocalFieldReconstruction.lTensorHom_auxAction_levelExtend_auxX_eq_iff`). Two of the congruences
  h(τ) ≡ 1, h(τ₁) ≡ 1 and c h(τ) ≡ h(τ₁) c modulo `𝔦` give the third, `c` being a unit of A.
* The proof of the criterion is not the paper's, which uses Herbrand functions of the non-Galois
  extensions of `K` generated by f₁ and X modulo I ([Abrashkin 2010, pp.30–31][Abrashkin2010]). It
  uses the condition (H1), `LocalFieldReconstruction.auxUpper_psiStar`, at `v0` and at every
  `w ≥ v0`. If the upper ramification group of index ψ*(w) lies in `magnusKer` of `𝔦`, so does that
  of index `w`. With ε = (q − 1)(v0 − r*) > 0, ψ*(w) ≥ w + ε for `w ≥ v0`, and the indices `w` whose
  upper ramification group lies in `magnusKer` of `𝔦` form an up-closed set, which contains some
  index (`LocalFieldReconstruction.exists_localAbsoluteUpperRamificationGroup_le_magnusKer`). A
  descent in steps of ε then reaches `v0`; no infimum of real numbers is taken.
* The ideal `𝔦` contains an open level ideal, so it is open and closed, and its `magnusKer` is open.
  An open subgroup of the absolute Galois group contains the fixing subgroup of a finite normal
  extension E; as `K` may be imperfect, the finite Galois extension is E ∩ K^sep, which has the same
  fixing subgroup.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

open ValuativeRel
open scoped TensorProduct

namespace LocalFieldReconstruction

open TauCeti (WordSeries localAbsoluteUpperRamificationGroup
  localAbsoluteUpperRamificationGroup_antitone)
open TauCeti.LocalFieldsRamification (RamificationIndexDomain)

/-! ## The kernels through the constants -/

section MagnusKer

variable {p : ℕ} [Fact p.Prime] {G ι Ω : Type*} [Group G] [Field Ω] [CharP Ω p]
  [MulSemiringAction G Ω] {e : ι → WittVector p Ω} {f : WordSeries ι (WittVector p Ω)}
  (he : ∀ (τ : G) (x : ι), WittVector.map (MulSemiringAction.toRingHom G Ω τ) (e x) = e x)
  (hf : IsMagnusSolution e f)

/-- `τ` lies in `magnusKer he hf 𝔍` if and only if its constant `magnusConstant he hf τ` is
congruent to `1` modulo `𝔍`: the image of `τ` under the embedding is the constant of `τ⁻¹`, and
`magnusKer he hf 𝔍` is stable under inversion. -/
theorem mem_magnusKer_iff_magnusConstant {𝔍 : Ideal (WordSeries ι ℤ_[p])} {τ : G} :
    τ ∈ magnusKer he hf 𝔍 ↔ magnusConstant he hf τ - 1 ∈ 𝔍 := by
  rw [mem_magnusKer_iff, ← coe_magnusEmbedding_inv_sub_one_mem_iff, coe_magnusEmbedding, inv_inv]

end MagnusKer

/-! ## Reductions of series over `ℤ_[p]` -/

section Reduction

/-- A word series with constant coefficient `1` is a unit. -/
private theorem isUnit_of_constantCoeff_eq_one {ι R : Type*} [Ring R] {f : WordSeries ι R}
    (hf : WordSeries.constantCoeff f = 1) : IsUnit f :=
  (WordSeries.unitOfConstantCoeffEqOne f hf).isUnit

/-- Let `Φ` be a ring endomorphism of `W` and `L : W →+* R` a ring homomorphism. If
`F * (1 + X) = m * T`, where `Φ` multiplies `F` and `T` on the left by `a` and `b` and fixes `m`,
and `L F`, `L T` and `L a` are units, then `L` identifies `Φ X` and `X` if and only if
`L m * L b = L a * L m`. -/
private theorem map_eq_iff_of_mul_eq {W R : Type*} [Ring W] [Ring R] (Φ : W →+* W) (L : W →+* R)
    {F T X m a b : W} (hFX : F * (1 + X) = m * T) (hΦF : Φ F = a * F) (hΦT : Φ T = b * T)
    (hΦm : Φ m = m) (hF : IsUnit (L F)) (hT : IsUnit (L T)) (ha : IsUnit (L a)) :
    L (Φ X) = L X ↔ L m * L b = L a * L m := by
  have e1 : L (Φ (1 + X)) = L (1 + X) ↔ L (Φ X) = L X := by
    simp only [map_add, map_one, add_right_inj]
  have e2 : L a * L F * L (Φ (1 + X)) = L m * L b * L T := by
    rw [← map_mul L a F, ← hΦF, ← map_mul L, ← map_mul Φ, hFX, map_mul Φ, hΦm, hΦT, map_mul L,
      map_mul L, mul_assoc]
  have e3 : L a * L F * L (1 + X) = L a * L m * L T := by
    rw [mul_assoc, ← map_mul L F, hFX, map_mul L, mul_assoc]
  rw [← e1]
  refine (ha.mul hF).mul_right_inj.symm.trans ?_
  rw [e2, e3, hT.mul_left_inj]

variable {p : ℕ} [Fact p.Prime] {ι : Type*} {S : Set ι} {M : ℕ} {O : Type*} [CommRing O]
  [CharP O (p ^ (M + 1))]

/-- The coefficientwise map of a ring endomorphism of `O` fixes the series over `ℤ_[p]`. -/
private theorem map_map_padicToO (φ : O →+* O) (a : WordSeries ι ℤ_[p]) :
    WordSeries.map φ (WordSeries.map (padicToO p M) a) = WordSeries.map (padicToO p M) a :=
  WordSeries.ext fun w ↦ by
    rw [WordSeries.coeff_map, WordSeries.coeff_map]
    exact RingHom.congr_fun (eq_padicToO p M (φ.comp (padicToO p M))) _

variable {𝔦 : Ideal (WordSeries ι ℤ_[p])} [𝔦.IsTwoSided] (hS : S.Finite)
  (h𝔦 : WordSeries.levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3 ≤ 𝔦)
  (hinj : Function.Injective fun n : WordSeries ι ℤ_[p] ⧸ 𝔦 ↦ n ⊗ₜ[ℤ] (1 : O))

include hinj in
/-- Two series over `ℤ_[p]` have the same reduction if and only if they are congruent modulo `𝔦`. -/
private theorem levelExtend_map_padicToO_eq_iff (a b : WordSeries ι ℤ_[p]) :
    levelExtend hS h𝔦 (WordSeries.map (padicToO p M) a : WordSeries ι O) =
        levelExtend hS h𝔦 (WordSeries.map (padicToO p M) b) ↔ a - b ∈ 𝔦 := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub, levelExtend_map_padicToO_eq_zero_iff hS h𝔦 hinj]

include hinj in
/-- A series over `ℤ_[p]` reduces to `1` if and only if it is congruent to `1` modulo `𝔦`. -/
private theorem levelExtend_map_padicToO_eq_one_iff (a : WordSeries ι ℤ_[p]) :
    levelExtend hS h𝔦 (WordSeries.map (padicToO p M) a : WordSeries ι O) = 1 ↔ a - 1 ∈ 𝔦 := by
  rw [← levelExtend_map_padicToO_eq_iff hS h𝔦 hinj a 1, map_one, map_one]

include hinj in
/-- If a ring endomorphism `φ` of `O` multiplies a series `F` with constant coefficient `1` on the
left by a series `a` over `ℤ_[p]`, then `lTensorHom φ` fixes the reduction of `F` if and only if `a`
is congruent to `1` modulo `𝔦`. -/
private theorem lTensorHom_levelExtend_eq_iff_of_map_eq {φ : O →+* O} {F : WordSeries ι O}
    (hF : WordSeries.constantCoeff F = 1) {a : WordSeries ι ℤ_[p]}
    (h : WordSeries.map φ F = WordSeries.map (padicToO p M) a * F) :
    lTensorHom φ (levelExtend hS h𝔦 F) = levelExtend hS h𝔦 F ↔ a - 1 ∈ 𝔦 := by
  have hu : IsUnit (levelExtend hS h𝔦 F) := (isUnit_of_constantCoeff_eq_one hF).map _
  rw [levelExtend_map, h, map_mul, hu.mul_eq_right, levelExtend_map_padicToO_eq_one_iff hS h𝔦 hinj]

end Reduction

/-! ## The ramification ideals and the kernels -/

section Ramification

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {p : ℕ} [Fact p.Prime] [CharP K p] {N0 : ℕ} (d : MagnusData K p N0) {C M n : ℕ}
  {𝔦 : Ideal (magnusAlgebra p N0)}

/-- A two-sided ideal `𝔦` of Abrashkin's algebra containing a level ideal contains
`ramificationIdeal d v` if and only if the upper ramification group of `K` of index `v` lies in
`magnusKer` of `𝔦`, the stabilizer of f modulo `𝔦` ([Abrashkin 2010, §4.3.3][Abrashkin2010]): the
ideal `𝔦` is closed (`LocalFieldReconstruction.isClosed_of_magnusLevelIdeal_le`), and
`ramificationIdeal d v` is the least closed two-sided ideal containing the images minus `1` of that
group ([Abrashkin 2010, §4.1][Abrashkin2010]). -/
theorem ramificationIdeal_le_iff_le_magnusKer [𝔦.IsTwoSided] (h𝔦 : magnusLevelIdeal C M n ≤ 𝔦)
    {v : RamificationIndexDomain} :
    ramificationIdeal d v ≤ 𝔦 ↔ localAbsoluteUpperRamificationGroup K v ≤
      magnusKer (map_magnusLetterElt d) (isMagnusSolution_magnusSolutionK d) 𝔦 := by
  rw [ramificationIdeal_eq_galois, galoisMagnusEmbedding]
  exact magnusIdeal_le_iff_le_magnusKer _ _ _ (isClosed_of_magnusLevelIdeal_le h𝔦)

open scoped TauCeti.WordSeries.WithPiTopology in
/-- For an ideal `𝔦` of Abrashkin's algebra containing a level ideal, `magnusKer` of `𝔦` contains
the fixing subgroup of a finite Galois extension of `K`: it is open, since `𝔦` is, and an open
subgroup contains the fixing subgroup of a finite normal extension E, which is that of the finite
Galois extension E ∩ K^sep. -/
theorem exists_finiteGalois_fixingSubgroup_le_magnusKer (h𝔦 : magnusLevelIdeal C M n ≤ 𝔦) :
    ∃ E : FiniteGaloisIntermediateField K (AlgebraicClosure K),
      (E.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup K)) ≤
        magnusKer (map_magnusLetterElt d) (isMagnusSolution_magnusSolutionK d) 𝔦 := by
  have h𝔦' : IsOpen (𝔦 : Set (magnusAlgebra p N0)) :=
    AddSubgroup.isOpen_mono (H₁ := (magnusLevelIdeal C M n).toAddSubgroup)
      (H₂ := 𝔦.toAddSubgroup) h𝔦 (isOpen_magnusLevelIdeal C M n)
  have hopen := isOpen_magnusKer (map_magnusLetterElt d) (isMagnusSolution_magnusSolutionK d)
    (isOpen_stabilizer_coeff_coeff_magnusSolutionK d) h𝔦'
  obtain ⟨E, _, _, hE⟩ := (krullTopology_mem_nhds_one_iff_of_normal K (AlgebraicClosure K)
    _).1 (hopen.mem_nhds (Subgroup.one_mem _))
  have : Module.Finite K ↥(E ⊓ separableClosure K (AlgebraicClosure K)) :=
    Module.Finite.of_injective
      (IntermediateField.inclusion (inf_le_left : E ⊓ separableClosure K (AlgebraicClosure K) ≤
        E)).toLinearMap
      (IntermediateField.inclusion (inf_le_left : E ⊓ separableClosure K (AlgebraicClosure K) ≤
        E)).injective
  have : Algebra.IsSeparable K ↥(E ⊓ separableClosure K (AlgebraicClosure K)) :=
    (le_separableClosure_iff K _ _).1 inf_le_right
  have : IsGalois K ↥(E ⊓ separableClosure K (AlgebraicClosure K)) := ⟨⟩
  exact ⟨⟨E ⊓ separableClosure K (AlgebraicClosure K)⟩, fun τ hτ ↦
    hE ((IntermediateField.fixingSubgroup_inf_separableClosure E).le hτ)⟩

/-- For an ideal `𝔦` of Abrashkin's algebra containing a level ideal, `magnusKer` of `𝔦` contains an
upper ramification group of `K` of nonnegative index: it contains the fixing subgroup of a finite
Galois extension E, whose upper ramification groups vanish from some integer index on
(`TauCeti.LocalFieldsRamification.exists_forall_upperRamificationGroup_natCast_eq_bot`), and the
upper ramification groups of `K` of such an index fix E
(`LocalFieldReconstruction.localAbsoluteUpperRamificationGroup_le_fixingSubgroup`). -/
theorem exists_localAbsoluteUpperRamificationGroup_le_magnusKer
    (h𝔦 : magnusLevelIdeal C M n ≤ 𝔦) :
    ∃ w : RamificationIndexDomain, 0 ≤ (w : ℝ) ∧ localAbsoluteUpperRamificationGroup K w ≤
      magnusKer (map_magnusLetterElt d) (isMagnusSolution_magnusSolutionK d) 𝔦 := by
  obtain ⟨E, hE⟩ := exists_finiteGalois_fixingSubgroup_le_magnusKer d h𝔦
  -- the local-field structure induced on E from `K`
  let _ := TauCeti.finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) E.toIntermediateField
  let _ := TauCeti.finiteIntermediateFieldTopology K (AlgebraicClosure K) E.toIntermediateField
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K)
    E.toIntermediateField
  have := TauCeti.finiteIntermediateField_valuativeExtension K (AlgebraicClosure K)
    E.toIntermediateField
  obtain ⟨N, hN⟩ :=
    TauCeti.LocalFieldsRamification.exists_forall_upperRamificationGroup_natCast_eq_bot K
      E.toIntermediateField
  refine ⟨_, ?_, (localAbsoluteUpperRamificationGroup_le_fixingSubgroup (hN N le_rfl)).trans hE⟩
  exact Nat.cast_nonneg N

end Ramification

/-! ## The element X^c and its stabilizer -/

section Stabilizer

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {p : ℕ} [Fact p.Prime] [CharP K p] (π : 𝒪[K]) [Fact (Irreducible π)] (P : AuxData p) {M : ℕ}
  {N0 : ℕ} (d : MagnusData K p N0)

variable (M) in
/-- The element X^c of the word series over O′ attached to a series `c` over `ℤ_[p]`: (σ^M f)⁻¹ c
σ^(M+N*) f₁ − 1, where σ^M f = `auxFrobF π P M d` and σ^(M+N*) f₁ = `auxTwistF π P M d`, so that
(σ^M f)(1 + X^c) = c σ^(M+N*) f₁ (`LocalFieldReconstruction.auxFrobF_mul_one_add_auxX`). For `c = 1`
it is the paper's X ([Abrashkin 2010, §4.3.3][Abrashkin2010]). -/
def auxX (c : magnusAlgebra p N0) : WordSeries (MagnusLetter p N0) (auxCoeff π P M) :=
  (↑(WordSeries.unitOfConstantCoeffEqOne (auxFrobF π P M d) (constantCoeff_auxFrobF π P d))⁻¹ :
      WordSeries (MagnusLetter p N0) (auxCoeff π P M)) *
    WordSeries.map (padicToO p M) c * auxTwistF π P M d - 1

/-- The defining equation of X^c: (σ^M f)(1 + X^c) = c σ^(M+N*) f₁
([Abrashkin 2010, §4.3.3][Abrashkin2010]). -/
theorem auxFrobF_mul_one_add_auxX (c : magnusAlgebra p N0) :
    auxFrobF π P M d * (1 + auxX π P M d c) =
      WordSeries.map (padicToO p M) c * auxTwistF π P M d := by
  have hu : auxFrobF π P M d *
      (↑(WordSeries.unitOfConstantCoeffEqOne (auxFrobF π P M d) (constantCoeff_auxFrobF π P d))⁻¹ :
        WordSeries (MagnusLetter p N0) (auxCoeff π P M)) = 1 :=
    (WordSeries.unitOfConstantCoeffEqOne (auxFrobF π P M d) (constantCoeff_auxFrobF π P d)).mul_inv
  rw [auxX, add_sub_cancel, ← mul_assoc, ← mul_assoc, hu, one_mul]

/-- For `c` with constant coefficient `1`, the constant coefficient of X^c is `0`. -/
theorem constantCoeff_auxX {c : magnusAlgebra p N0} (hc : WordSeries.constantCoeff c = 1) :
    WordSeries.constantCoeff (auxX π P M d c) = 0 := by
  have h := congrArg WordSeries.constantCoeff (auxFrobF_mul_one_add_auxX π P (M := M) d c)
  rw [map_mul, map_mul, constantCoeff_auxFrobF, one_mul, map_add, map_one,
    WordSeries.constantCoeff_map, hc, map_one, constantCoeff_auxTwistF, one_mul] at h
  exact add_eq_left.1 h

/-- The equation of X^c: (σ^M e)(1 + σ X^c) = (1 + X^c)(σ^(M+N*) e₁), where σ is the Frobenius
`auxFrob π P M` of O′, σ^M e = `auxFrobE π P M d` and σ^(M+N*) e₁ = `auxTwistE π P M d`. It follows
from the Frobenius equations of σ^M f and σ^(M+N*) f₁, as σ fixes `c`
([Abrashkin 2010, §4.3.3][Abrashkin2010]). -/
theorem auxX_equation (c : magnusAlgebra p N0) :
    auxFrobE π P M d * (1 + WordSeries.map (auxFrob π P M) (auxX π P M d c)) =
      (1 + auxX π P M d c) * auxTwistE π P M d := by
  have h := congrArg (WordSeries.map (auxFrob π P M)) (auxFrobF_mul_one_add_auxX π P d c)
  rw [map_mul, map_mul, auxFrob_auxFrobF, auxFrob_auxTwistF, map_map_padicToO, map_add, map_one,
    ← mul_assoc, ← auxFrobF_mul_one_add_auxX π P d c, mul_assoc, mul_assoc] at h
  exact (isUnit_of_constantCoeff_eq_one (constantCoeff_auxFrobF π P d)).mul_left_cancel h

/-- Changing `c` to `c * c'`: 1 + X^(c c') = ((σ^M f)⁻¹ c σ^M f)(1 + X^(c')). -/
theorem one_add_auxX_mul (c c' : magnusAlgebra p N0) :
    1 + auxX π P M d (c * c') =
      (↑(WordSeries.unitOfConstantCoeffEqOne (auxFrobF π P M d) (constantCoeff_auxFrobF π P d))⁻¹ :
          WordSeries (MagnusLetter p N0) (auxCoeff π P M)) *
        WordSeries.map (padicToO p M) c * auxFrobF π P M d * (1 + auxX π P M d c') := by
  rw [mul_assoc _ (auxFrobF π P M d), auxFrobF_mul_one_add_auxX, auxX, add_sub_cancel, map_mul]
  simp only [mul_assoc]

variable {C : ℕ} {𝔦 : Ideal (magnusAlgebra p N0)} [𝔦.IsTwoSided]
  (h𝔦 : magnusLevelIdeal C (M + 1) 3 ≤ 𝔦)

/-- The reduction to `(magnusAlgebra p N0 ⧸ 𝔦) ⊗[ℤ] auxCoeff π P M` commutes with the action of an
element `τ` of Γ₁: it sends the image of a series under `τ` to the image of its reduction under
`lTensorHom (auxAction π P M τ hτ)`. -/
theorem levelExtend_map_auxAction {τ : Field.absoluteGaloisGroup K} (hτ : τ ∈ auxGaloisGroup π P)
    (g : WordSeries (MagnusLetter p N0) (auxCoeff π P M)) :
    levelExtend (finite_levelLetters C) h𝔦 (WordSeries.map (auxAction π P M τ hτ) g) =
      lTensorHom (auxAction π P M τ hτ) (levelExtend (finite_levelLetters C) h𝔦 g) :=
  (levelExtend_map (finite_levelLetters C) h𝔦 _ g).symm

/-- An element `τ` of Γ₁ fixes the class of σ^M f = `auxFrobF π P M d` in
`(magnusAlgebra p N0 ⧸ 𝔦) ⊗[ℤ] auxCoeff π P M` if and only if its constant h(τ) is congruent to `1`
modulo `𝔦`: `τ` multiplies σ^M f on the left by h(τ), and σ^M f is a unit. -/
theorem lTensorHom_auxAction_levelExtend_auxFrobF_eq_iff {τ : Field.absoluteGaloisGroup K}
    (hτ : τ ∈ auxGaloisGroup π P) :
    lTensorHom (auxAction π P M τ hτ) (levelExtend (finite_levelLetters C) h𝔦 (auxFrobF π P M d)) =
        levelExtend (finite_levelLetters C) h𝔦 (auxFrobF π P M d) ↔
      magnusConstant (map_magnusLetterElt d) (isMagnusSolution_magnusSolutionK d) τ - 1 ∈ 𝔦 :=
  lTensorHom_levelExtend_eq_iff_of_map_eq (finite_levelLetters C) h𝔦
    (auxCoeff_tmul_one_injective π P h𝔦) (constantCoeff_auxFrobF π P d)
    (map_auxAction_auxFrobF π P d hτ)

/-- The conjugate `auxTwistConj π P τ` of an element `τ` of the absolute Galois group fixes the
class of σ^(M+N*) f₁ = `auxTwistF π P M d` in `(magnusAlgebra p N0 ⧸ 𝔦) ⊗[ℤ] auxCoeff π P M` if and
only if the constant h(τ) is congruent to `1` modulo `𝔦`. -/
theorem lTensorHom_auxAction_levelExtend_auxTwistF_eq_iff (τ : Field.absoluteGaloisGroup K)
    (hτ : auxTwistConj π P τ ∈ auxGaloisGroup π P) :
    lTensorHom (auxAction π P M (auxTwistConj π P τ) hτ)
        (levelExtend (finite_levelLetters C) h𝔦 (auxTwistF π P M d)) =
        levelExtend (finite_levelLetters C) h𝔦 (auxTwistF π P M d) ↔
      magnusConstant (map_magnusLetterElt d) (isMagnusSolution_magnusSolutionK d) τ - 1 ∈ 𝔦 :=
  lTensorHom_levelExtend_eq_iff_of_map_eq (finite_levelLetters C) h𝔦
    (auxCoeff_tmul_one_injective π P h𝔦) (constantCoeff_auxTwistF π P d)
    (map_auxAction_auxTwistF π P d τ hτ)

/-- The conjugate `auxTwistConj π P τ` of an element `τ` of the absolute Galois group fixes the
class of X^c in `(magnusAlgebra p N0 ⧸ 𝔦) ⊗[ℤ] auxCoeff π P M` if and only if c h(τ) − h(τ₁) c lies
in `𝔦`, where τ₁ = `auxTwistConj π P τ` and h is the constant of f. Indeed τ₁ multiplies σ^M f on
the left by h(τ₁) and σ^(M+N*) f₁ by h(τ), and fixes `c`; σ^M f and σ^(M+N*) f₁ are units, and the
series over `ℤ_[p]` reduce injectively modulo `𝔦`. -/
theorem lTensorHom_auxAction_levelExtend_auxX_eq_iff (c : magnusAlgebra p N0)
    (τ : Field.absoluteGaloisGroup K) (hτ : auxTwistConj π P τ ∈ auxGaloisGroup π P) :
    lTensorHom (auxAction π P M (auxTwistConj π P τ) hτ)
        (levelExtend (finite_levelLetters C) h𝔦 (auxX π P M d c)) =
        levelExtend (finite_levelLetters C) h𝔦 (auxX π P M d c) ↔
      c * magnusConstant (map_magnusLetterElt d) (isMagnusSolution_magnusSolutionK d) τ -
        magnusConstant (map_magnusLetterElt d) (isMagnusSolution_magnusSolutionK d)
          (auxTwistConj π P τ) * c ∈ 𝔦 := by
  have hh : WordSeries.constantCoeff (WordSeries.map (padicToO p M)
      (magnusConstant (map_magnusLetterElt d) (isMagnusSolution_magnusSolutionK d)
        (auxTwistConj π P τ)) : WordSeries (MagnusLetter p N0) (auxCoeff π P M)) = 1 := by
    rw [WordSeries.constantCoeff_map, constantCoeff_magnusConstant, map_one]
  rw [← levelExtend_map_auxAction π P h𝔦 hτ, map_eq_iff_of_mul_eq _ _
    (auxFrobF_mul_one_add_auxX π P d c)
    (map_auxAction_auxFrobF π P d hτ) (map_auxAction_auxTwistF π P d τ hτ) (map_map_padicToO _ c)
    ((isUnit_of_constantCoeff_eq_one (constantCoeff_auxFrobF π P d)).map _)
    ((isUnit_of_constantCoeff_eq_one (constantCoeff_auxTwistF π P d)).map _)
    ((isUnit_of_constantCoeff_eq_one hh).map _), ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact levelExtend_map_padicToO_eq_iff (finite_levelLetters C) h𝔦
    (auxCoeff_tmul_one_injective π P h𝔦) _ _

/-! ## The criterion -/

/-- If `x * c` lies in a two-sided ideal and `c` is a unit, then `x` lies in it. -/
private theorem mem_of_mul_mem {A : Type*} [Ring A] {I : Ideal A} [I.IsTwoSided] {x c : A}
    (hc : IsUnit c) (h : x * c ∈ I) : x ∈ I := by
  obtain ⟨u, rfl⟩ := hc
  simpa only [mul_assoc, Units.mul_inv, mul_one] using I.mul_mem_right (↑u⁻¹ : A) h

/-- The direction (⇒) of the criterion: if the upper ramification group of `K` of index `v0` lies in
`magnusKer` of `𝔦`, then every element of `auxUpper π P (psiStarRID P v0 hv0)` fixes the class of
X^c. -/
private theorem lTensorHom_auxAction_levelExtend_auxX_eq_of_le (c : magnusAlgebra p N0)
    {v0 : RamificationIndexDomain} (hv0 : (P.rstar : ℝ) < v0)
    (h : localAbsoluteUpperRamificationGroup K v0 ≤
      magnusKer (map_magnusLetterElt d) (isMagnusSolution_magnusSolutionK d) 𝔦)
    {τ : Field.absoluteGaloisGroup K} (hτ : τ ∈ auxUpper π P (psiStarRID P v0 hv0)) :
    lTensorHom (auxAction π P M τ (auxUpper_le_auxGaloisGroup π P _ hτ))
        (levelExtend (finite_levelLetters C) h𝔦 (auxX π P M d c)) =
      levelExtend (finite_levelLetters C) h𝔦 (auxX π P M d c) := by
  have hτ₀ : τ ∈ localAbsoluteUpperRamificationGroup K v0 := by
    rwa [← auxUpper_psiStar π P hv0]
  obtain ⟨τ', hτ', rfl⟩ := Subgroup.mem_map.1 hτ
  have hτ'₀ : τ' ∈ localAbsoluteUpperRamificationGroup K v0 :=
    localAbsoluteUpperRamificationGroup_antitone K
      (Subtype.coe_le_coe.1 (by rw [coe_psiStarRID]; exact (P.lt_psiStar hv0).le)) hτ'
  have ha := (mem_magnusKer_iff_magnusConstant _ _).1 (h hτ₀)
  have hb := (mem_magnusKer_iff_magnusConstant _ _).1 (h hτ'₀)
  refine (lTensorHom_auxAction_levelExtend_auxX_eq_iff π P d h𝔦 c τ' _).2 ?_
  convert sub_mem (Ideal.mul_mem_left 𝔦 c hb) (Ideal.mul_mem_right c 𝔦 ha) using 1
  noncomm_ring

/-- The step of the direction (⇐) of the criterion: if every element of
`auxUpper π P (psiStarRID P v0 hv0)` fixes the class of X^c, then for `w ≥ v0`, the upper
ramification group of `K` of index `w` lies in `magnusKer` of `𝔦` as soon as that of index ψ*(w)
does. An element `σ` of index `w` is the conjugate of an element `τ` of index ψ*(w), by (H1) at `w`,
so that h(τ) ≡ 1; and it lies in `auxUpper π P (psiStarRID P v0 hv0)`, by (H1) at `v0`, so that c
h(τ) ≡ h(σ) c. Hence h(σ) c ≡ c, and h(σ) ≡ 1 since `c` is a unit. -/
private theorem le_magnusKer_of_le_magnusKer_psiStar {c : magnusAlgebra p N0}
    (hc : WordSeries.constantCoeff c = 1) {v0 : RamificationIndexDomain}
    (hv0 : (P.rstar : ℝ) < v0)
    (hfix : ∀ τ (hτ : τ ∈ auxUpper π P (psiStarRID P v0 hv0)),
      lTensorHom (auxAction π P M τ (auxUpper_le_auxGaloisGroup π P _ hτ))
          (levelExtend (finite_levelLetters C) h𝔦 (auxX π P M d c)) =
        levelExtend (finite_levelLetters C) h𝔦 (auxX π P M d c))
    {w : RamificationIndexDomain} (hw : (v0 : ℝ) ≤ w)
    (h : localAbsoluteUpperRamificationGroup K (psiStarRID P w (hv0.trans_le hw)) ≤
      magnusKer (map_magnusLetterElt d) (isMagnusSolution_magnusSolutionK d) 𝔦) :
    localAbsoluteUpperRamificationGroup K w ≤
      magnusKer (map_magnusLetterElt d) (isMagnusSolution_magnusSolutionK d) 𝔦 := by
  intro σ hσ
  have hσ₀ : σ ∈ auxUpper π P (psiStarRID P v0 hv0) := by
    rw [auxUpper_psiStar π P hv0]
    exact localAbsoluteUpperRamificationGroup_antitone K (Subtype.coe_le_coe.1 hw) hσ
  rw [← auxUpper_psiStar π P (hv0.trans_le hw)] at hσ
  obtain ⟨τ, hτ, rfl⟩ := Subgroup.mem_map.1 hσ
  have hb := (mem_magnusKer_iff_magnusConstant _ _).1 (h hτ)
  have ha := (lTensorHom_auxAction_levelExtend_auxX_eq_iff π P d h𝔦 c τ _).1 (hfix _ hσ₀)
  rw [mem_magnusKer_iff_magnusConstant]
  refine mem_of_mul_mem (isUnit_of_constantCoeff_eq_one hc) ?_
  convert sub_mem (Ideal.mul_mem_left 𝔦 c hb) ha using 1
  noncomm_ring

/-- The criterion for the ramification ideals through the auxiliary field, in stabilizer form: for
`v0` above the corner point `P.rstar` and a series `c` over `ℤ_[p]` with constant coefficient `1`,
the ideal `𝔦` contains `ramificationIdeal d v0` if and only if every element of the twisted upper
ramification group `auxUpper π P (psiStarRID P v0 hv0)` of Γ₁, of index ψ*(v0), fixes the class of
X^c = `auxX π P M d c` in `(magnusAlgebra p N0 ⧸ 𝔦) ⊗[ℤ] auxCoeff π P M`
([Abrashkin 2010, Prop. 4.5][Abrashkin2010]). -/
theorem ramificationIdeal_le_iff_auxUpper {c : magnusAlgebra p N0}
    (hc : WordSeries.constantCoeff c = 1) {v0 : RamificationIndexDomain}
    (hv0 : (P.rstar : ℝ) < v0) :
    ramificationIdeal d v0 ≤ 𝔦 ↔
      ∀ τ (hτ : τ ∈ auxUpper π P (psiStarRID P v0 hv0)),
        lTensorHom (auxAction π P M τ (auxUpper_le_auxGaloisGroup π P _ hτ))
            (levelExtend (finite_levelLetters C) h𝔦 (auxX π P M d c)) =
          levelExtend (finite_levelLetters C) h𝔦 (auxX π P M d c) := by
  rw [ramificationIdeal_le_iff_le_magnusKer d h𝔦]
  refine ⟨fun h τ hτ ↦ lTensorHom_auxAction_levelExtend_auxX_eq_of_le π P d h𝔦 c hv0 h hτ,
    fun hfix ↦ ?_⟩
  -- the descent in steps of ε = (q − 1)(v0 − r*)
  have hq : (0 : ℝ) < (P.q : ℝ) - 1 := by
    have := P.one_lt_q
    rw [sub_pos]
    exact_mod_cast this
  have hε : 0 < ((P.q : ℝ) - 1) * ((v0 : ℝ) - P.rstar) := mul_pos hq (sub_pos.2 hv0)
  have step : ∀ x : ℝ, (v0 : ℝ) ≤ x →
      (∀ w : RamificationIndexDomain, x + ((P.q : ℝ) - 1) * ((v0 : ℝ) - P.rstar) ≤ w →
        localAbsoluteUpperRamificationGroup K w ≤
          magnusKer (map_magnusLetterElt d) (isMagnusSolution_magnusSolutionK d) 𝔦) →
      ∀ w : RamificationIndexDomain, x ≤ w → localAbsoluteUpperRamificationGroup K w ≤
        magnusKer (map_magnusLetterElt d) (isMagnusSolution_magnusSolutionK d) 𝔦 := by
    intro x hx hS w hw
    have hvw : (v0 : ℝ) ≤ w := hx.trans hw
    refine le_magnusKer_of_le_magnusKer_psiStar π P d h𝔦 hc hv0 hfix hvw (hS _ ?_)
    have h1 : ((P.q : ℝ) - 1) * ((v0 : ℝ) - P.rstar) ≤ ((P.q : ℝ) - 1) * ((w : ℝ) - P.rstar) :=
      mul_le_mul_of_nonneg_left (by linarith) hq.le
    rw [coe_psiStarRID]
    linarith [P.psiStar_sub_self w]
  have ind : ∀ j : ℕ,
      (∀ w : RamificationIndexDomain, (v0 : ℝ) + j * (((P.q : ℝ) - 1) * ((v0 : ℝ) - P.rstar)) ≤ w →
        localAbsoluteUpperRamificationGroup K w ≤
          magnusKer (map_magnusLetterElt d) (isMagnusSolution_magnusSolutionK d) 𝔦) →
      localAbsoluteUpperRamificationGroup K v0 ≤
        magnusKer (map_magnusLetterElt d) (isMagnusSolution_magnusSolutionK d) 𝔦 := by
    intro j
    induction j with
    | zero => exact fun h ↦ h v0 (by simp)
    | succ j ih =>
      refine fun h ↦ ih (step _ (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hε.le))
        fun w hw ↦ h w ?_)
      push_cast
      linarith
  obtain ⟨s0, -, hs0⟩ := exists_localAbsoluteUpperRamificationGroup_le_magnusKer d h𝔦
  refine ind ⌈((s0 : ℝ) - v0) / (((P.q : ℝ) - 1) * ((v0 : ℝ) - P.rstar))⌉₊ fun w hw ↦
    (localAbsoluteUpperRamificationGroup_antitone K (Subtype.coe_le_coe.1 ?_)).trans hs0
  have h1 := (div_le_iff₀ hε).1
    (Nat.le_ceil (((s0 : ℝ) - v0) / (((P.q : ℝ) - 1) * ((v0 : ℝ) - P.rstar))))
  linarith

/-- If every element of Γ₁ fixes the class of X^c, then `𝔦` contains `ramificationIdeal d v0`. -/
theorem ramificationIdeal_le_of_forall_fixed {c : magnusAlgebra p N0}
    (hc : WordSeries.constantCoeff c = 1) {v0 : RamificationIndexDomain}
    (hv0 : (P.rstar : ℝ) < v0)
    (hfix : ∀ τ (hτ : τ ∈ auxGaloisGroup π P),
      lTensorHom (auxAction π P M τ hτ) (levelExtend (finite_levelLetters C) h𝔦 (auxX π P M d c)) =
        levelExtend (finite_levelLetters C) h𝔦 (auxX π P M d c)) :
    ramificationIdeal d v0 ≤ 𝔦 :=
  (ramificationIdeal_le_iff_auxUpper π P d h𝔦 hc hv0).2 fun τ _ ↦ hfix τ _

/-- If the conjugate `auxTwistConj π P τ` of an element `τ` of the upper ramification group of `K`
of index ψ*(v0) does not fix the class of X^c, then `𝔦` does not contain
`ramificationIdeal d v0`. -/
theorem not_ramificationIdeal_le_of {c : magnusAlgebra p N0} {v0 : RamificationIndexDomain}
    (hv0 : (P.rstar : ℝ) < v0) {τ : Field.absoluteGaloisGroup K}
    (hτ : τ ∈ localAbsoluteUpperRamificationGroup K (psiStarRID P v0 hv0))
    (hne : lTensorHom (auxAction π P M (auxTwistConj π P τ)
          (auxUpper_le_auxGaloisGroup π P _ ((mem_auxUpper_iff π P).2 hτ)))
        (levelExtend (finite_levelLetters C) h𝔦 (auxX π P M d c)) ≠
      levelExtend (finite_levelLetters C) h𝔦 (auxX π P M d c)) :
    ¬ramificationIdeal d v0 ≤ 𝔦 := fun h ↦
  hne (lTensorHom_auxAction_levelExtend_auxX_eq_of_le π P d h𝔦 c hv0
    ((ramificationIdeal_le_iff_le_magnusKer d h𝔦).1 h) ((mem_auxUpper_iff π P).2 hτ))

end Stabilizer

end LocalFieldReconstruction
