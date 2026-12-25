module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.RamificationIdeal.Auxiliary.Filtration
public import LocalFieldReconstruction.EqualChar.Lifting.LaurentSeries
public import LocalFieldReconstruction.EqualChar.Lifting.Descent
public import LocalFieldReconstruction.EqualChar.Magnus.QuotientCoefficients
public import LocalFieldReconstruction.EqualChar.Magnus.LocalField
public import LocalFieldReconstruction.EqualChar.Magnus.DGenerators

/-!
# The lift to the auxiliary field

Let `K` be a nonarchimedean local field of characteristic `p` with uniformizer `π`, let `P` be the
data of the auxiliary field `AuxField K π P` ([Abrashkin 2010, §4.3][Abrashkin2010]), with its
embedding ι₁ = `auxEmbedding π P` into `AlgebraicClosure K` and the image t₁ = `auxUniformizer π P`
of its uniformizer, and let `M` be a natural number. This file builds the coefficient ring O′ of the
auxiliary field, the lifting modulo `p ^ (M + 1)` of the separable closure of `K` with respect to t₁
([Abrashkin 2010, §1.1][Abrashkin2010]), with its Frobenius and the action of the subgroup Γ₁ =
`auxGaloisGroup π P` fixing the image E₁ of the auxiliary field. It maps the Laurent series in t₁
over the Witt vectors of the residue field into O′, proves Lemma 4.4 of the paper
([Abrashkin 2010, §4.3, Lem. 4.4][Abrashkin2010]), and builds over O′ the four word series that the
paper writes σ^M f, σ^(M+N*) f₁, σ^M e and σ^(M+N*) e₁ ([Abrashkin 2010, §4.3][Abrashkin2010]), with
their Frobenius equations and their behaviour under Γ₁.

Here f = `magnusSolutionK d` and e = `magnusElement (magnusLetterElt d)` are the solution and the
element of the Frobenius equation for Magnus data `d` of `K` (Theorem B uses `traceMagnusData π hN`,
defined here), and f₁ and e₁ are their images under `WittVector.map` of the twist α̃ =
`auxTwist π P`. The series `auxFrobF π P M d` and `auxFrobE π P M d` are the classes of the images
of f and e under the `M`-th iterate of the coefficientwise Frobenius `coeffFrobenius`, and
`auxTwistF π P M d` and `auxTwistE π P M d` are those of f₁ and e₁ under its `(M + P.Nstar)`-th
iterate. The elements of Γ₁ multiply `auxFrobF π P M d` on the left by the reduction of the constant
of f, and the conjugate by α̃ of an element `τ` of the absolute Galois group multiplies
`auxTwistF π P M d` on the left by the reduction of the constant of f at `τ`; Γ₁ fixes
`auxFrobE π P M d` and `auxTwistE π P M d`. The coefficients of these two at the letters are given
through the map `auxLaurent` from the Laurent series and the map λ = `auxConst` from the Witt
vectors of the residue field.

## Main definitions

* `LocalFieldReconstruction.traceMagnusData π hN`: the Magnus data of `K` with the basis
  `traceBasis hN` and the Witt vector `traceOne` of trace `1`.
* `LocalFieldReconstruction.auxSep K`: the separable closure of `K` in `AlgebraicClosure K`.
* `LocalFieldReconstruction.auxCoeff π P M`: the coefficient ring O′.
* `LocalFieldReconstruction.auxCoeffMk π P M x hx`: the class in O′ of an element of the lifting.
* `LocalFieldReconstruction.auxFrob π P M`, `LocalFieldReconstruction.auxAction π P M τ hτ`: the
  Frobenius of O′ and the action of an element `τ` of Γ₁ on it.
* `LocalFieldReconstruction.auxWordSeries π P M g hg`: the word series over O′ of the classes of the
  coefficients of a word series `g` with coefficients in the lifting.
* `LocalFieldReconstruction.auxLaurentHom π P`: the embedding φ₁ of the Laurent series over the
  residue field, through the auxiliary field.
* `LocalFieldReconstruction.auxLaurent π P M`, `LocalFieldReconstruction.auxConst π P M`: the maps
  from the Laurent series over the Witt vectors of the residue field and from those Witt vectors to
  O′.
* `LocalFieldReconstruction.auxPhiLift k P`, `LocalFieldReconstruction.auxInvPowLift k P a`: the
  Laurent series x̃ over the Witt vectors of `k` that lifts the series `auxPhi k P`, and the inverse
  of its `a`-th power.
* `LocalFieldReconstruction.auxFrobF`, `LocalFieldReconstruction.auxTwistF`,
  `LocalFieldReconstruction.auxFrobE`, `LocalFieldReconstruction.auxTwistE`: the series σ^M f,
  σ^(M+N*) f₁, σ^M e and σ^(M+N*) e₁ over O′.

## Main statements

* `LocalFieldReconstruction.isPBasis_auxSep`,
  `LocalFieldReconstruction.auxSep_exists_artinSchreier`,
  `LocalFieldReconstruction.map_auxTwist_auxSep`: t₁ is a `p`-basis of the separable closure, every
  element of it is `z ^ p - z` for some `z` in it, and the twist α̃ maps it onto itself.
* `LocalFieldReconstruction.auxAction_one`, `LocalFieldReconstruction.auxAction_mul`,
  `LocalFieldReconstruction.auxAction_auxFrob`,
  `LocalFieldReconstruction.auxAction_auxCoeffMk_of_mem`: the action of Γ₁ on O′ is an action,
  commutes with the Frobenius, and fixes the class of every element of the lifting of E₁.
* `LocalFieldReconstruction.auxCoeff_tmul_one_injective`,
  `LocalFieldReconstruction.auxCoeff_lTensor_fixed`,
  `LocalFieldReconstruction.auxAction_eq_of_auxFrob_eq`: the Witt–Artin–Schreier sequence of O′,
  after tensoring with a quotient of the word series `WordSeries ι ℤ_[p]`, and the fixedness under
  Γ₁ of the elements of O′ fixed by the Frobenius.
* `LocalFieldReconstruction.iterate_frobenius_mem_auxLifting`: for `M ≤ j`, the `j`-th iterate of
  the Frobenius maps the Witt vectors with coordinates in the separable closure into the lifting.
* `LocalFieldReconstruction.auxFrob_auxLaurent`, `LocalFieldReconstruction.auxAction_auxLaurent`,
  `LocalFieldReconstruction.auxLaurent_single`, `LocalFieldReconstruction.auxLaurent_C`: the map
  from the Laurent series commutes with the Frobenius, its image is fixed by Γ₁, and it sends `X` to
  the class of the Teichmüller representative of t₁ and is λ on the constants.
* `LocalFieldReconstruction.auxInvPowLift_mul_auxPhiLift_pow`: `auxInvPowLift k P a` is the inverse
  of the `a`-th power of x̃.
* `LocalFieldReconstruction.auxCoeffMk_teichmuller_pow`,
  `LocalFieldReconstruction.auxLaurent_auxPhiLift_pow`,
  `LocalFieldReconstruction.auxLaurent_auxInvPowLift_pow`: Lemma 4.4
  ([Abrashkin 2010, §4.3, Lem. 4.4][Abrashkin2010]). The class in O′ of the `p ^ M`-th power of the
  Teichmüller representative of the image under φ₁ of the reduction of a Laurent series `f` is
  `auxLaurent π P M (f ^ p ^ M)`; for x̃, whose reduction φ₁ sends to the image of `π`, and for the
  inverse of its `a`-th power, this is the paper's form.
* `LocalFieldReconstruction.auxFrob_auxFrobF`, `LocalFieldReconstruction.auxFrob_auxTwistF`: the
  Frobenius equations of σ^M f and σ^(M+N*) f₁ over O′.
* `LocalFieldReconstruction.map_auxAction_auxFrobF`,
  `LocalFieldReconstruction.map_auxAction_auxTwistF`,
  `LocalFieldReconstruction.map_auxAction_auxFrobE`,
  `LocalFieldReconstruction.map_auxAction_auxTwistE`: the action of Γ₁ on the four series.
* `LocalFieldReconstruction.coeff_auxFrobE_mk`, `LocalFieldReconstruction.coeff_auxTwistE_mk`,
  `LocalFieldReconstruction.coeff_auxFrobE_zero`, `LocalFieldReconstruction.coeff_auxTwistE_zero`,
  `LocalFieldReconstruction.coeff_auxFrobE_of_two_le`,
  `LocalFieldReconstruction.coeff_auxTwistE_of_two_le`: the coefficients of σ^M e and σ^(M+N*) e₁
  over O′ at the letters and at the words of length at least `2`.

## Implementation notes

* Every element lives in `AlgebraicClosure K`. The field whose lifting is O′ is the separable
  closure `auxSep K`, not the whole algebraic closure: the algebraic closure is not separable over
  `K`, so t₁ is not a `p`-basis of it, while the separable closure has t₁ as a `p`-basis and
  contains a root of every Artin–Schreier polynomial over it.
* There is no twisted inclusion of liftings: the `M`-th iterate of the Frobenius maps the Witt
  vectors with coordinates in a field `L` into those with coordinates in the `p ^ M`-th powers of
  `L`, which lie in the lifting modulo `p ^ (M + 1)` of every field containing `L`, with respect to
  every element (`iterate_frobenius_mem_auxLifting`). So σ^M f and σ^(M+N*) f₁ have their
  coefficients in O′ directly, although f and f₁ do not, and nothing here needs f or f₁ there.
* Classes in O′ are written `auxCoeffMk π P M x hx`, with the proof of membership in the lifting as
  an argument; `auxCoeffMk_congr` changes the element along an equation, whatever the proofs. The
  word series over O′ are built the same way by `auxWordSeries`.
* The map `auxLaurent π P M` is `laurentSeriesLift` of φ₁ followed by the class in O′, rather than
  `laurentSeriesLiftQuot` followed by a change of the field and of the element: φ₁ sends `X` to t₁
  only up to an equation.
* Lemma 4.4 is stated for every Laurent series `f` (`auxCoeffMk_teichmuller_pow`), and in the
  paper's form for the powers of x̃ = `auxPhiLift 𝓀[K] P` (`auxLaurent_auxPhiLift_pow`) and of the
  inverse `auxInvPowLift 𝓀[K] P a` of its `a`-th power (`auxLaurent_auxInvPowLift_pow`). The paper's
  negative powers of x̃ cannot be written with `zpow`: x̃ is a unit, but the Laurent series over the
  Witt vectors of the residue field do not form a field. They are written through
  `auxInvPowLift 𝓀[K] P a`, the inverse of the `a`-th power of x̃
  (`auxInvPowLift_mul_auxPhiLift_pow`), whose reduction φ₁ sends to the `a`-th power of the inverse
  of the image of `π` (`auxLaurentHom_auxInvPowLift`) and whose `p ^ M`-th power `auxInvPowLift_pow`
  expands.
* The Magnus data are any `d : MagnusData K p N0`; the letter formulas `coeff_auxFrobE_mk` and
  `coeff_auxTwistE_mk` assume that the uniformizer `d.π` is `π`, which holds by `rfl` for
  `traceMagnusData π hN`, the data Theorem B uses.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

open ValuativeRel
open WittVector (teichmuller)
open scoped LaurentSeries TensorProduct

namespace LocalFieldReconstruction

open TauCeti (WordSeries)
open LocalFieldReconstruction.WittVector (wittSubring mem_wittSubring_iff wittSubring_mono wittKer)

/-! ## The Magnus data of the trace basis -/

section TraceData

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {p : ℕ} [Fact p.Prime] [CharP K p] {N0 : ℕ} (π : 𝒪[K]) [Fact (Irreducible π)]
  (hN : Nat.card 𝓀[K] = p ^ N0)

/-- The Magnus data of `K` used for Theorem B: the uniformizer `π`, the `ℤ_[p]`-basis
`traceBasisBasis hN` of the Witt vectors of the residue field, whose vectors are `traceBasis hN`,
and the Witt vector `traceOne` of trace `1` ([Abrashkin 2010, §1.3][Abrashkin2010]). -/
def traceMagnusData : MagnusData K p N0 where
  π := π
  hπ := Fact.out
  hN := hN
  α := traceBasisBasis hN
  α₀ := traceOne
  hα₀ := trace_traceOne hN

/-- The uniformizer of `traceMagnusData π hN` is `π`. -/
@[simp]
theorem traceMagnusData_π : (traceMagnusData π hN).π = π :=
  rfl

/-- The basis of `traceMagnusData π hN` is `traceBasis hN`. -/
@[simp]
theorem coe_traceMagnusData_α : ⇑(traceMagnusData π hN).α = traceBasis hN :=
  coe_traceBasisBasis hN

/-- The Witt vector of trace `1` of `traceMagnusData π hN` is `traceOne`. -/
@[simp]
theorem traceMagnusData_α₀ : (traceMagnusData π hN).α₀ = traceOne :=
  rfl

end TraceData

/-! ## The separable closure -/

section Sep

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {p : ℕ} [Fact p.Prime] [CharP K p] (π : 𝒪[K]) [Fact (Irreducible π)] (P : AuxData p)

local notation "Ω" => AlgebraicClosure K

variable (K) in
/-- The separable closure of `K` in `AlgebraicClosure K`, as a subfield: the field whose lifting is
the coefficient ring of the auxiliary field. -/
abbrev auxSep : Subfield (AlgebraicClosure K) :=
  (separableClosure K (AlgebraicClosure K)).toSubfield

/-- The embedding ι₁ of the auxiliary field takes its values in the separable closure: the auxiliary
field is separable over `K`. -/
theorem auxEmbedding_mem_auxSep (x : AuxField K π P) : auxEmbedding π P x ∈ auxSep K :=
  (map_mem_separableClosure_iff (auxEmbedding π P)).2
    (mem_separableClosure_iff.2 (Algebra.IsSeparable.isSeparable K x))

/-- The image t₁ of the uniformizer of the auxiliary field lies in the separable closure. -/
theorem auxUniformizer_mem_auxSep : auxUniformizer π P ∈ auxSep K :=
  auxEmbedding_mem_auxSep π P _

/-- The image t₁ of the uniformizer of the auxiliary field is a `p`-basis of the separable closure
of `K`, which is the separable closure of the auxiliary field
([Abrashkin 2010, §1.1][Abrashkin2010]). -/
theorem isPBasis_auxSep : IsPBasis p (auxSep K) (auxUniformizer π P) := by
  let _ : Algebra (AuxField K π P) Ω := (auxEmbedding π P).toRingHom.toAlgebra
  have : IsScalarTower K (AuxField K π P) Ω :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((auxEmbedding π P).commutes c).symm
  have h := IsPBasis.of_isSeparable (p := p) (separableClosure (AuxField K π P) Ω)
    (exists_eq_sum_pow_mul_auxFieldUniformizer_pow π P) (pow_ne_auxFieldUniformizer π P)
  rw [auxSep, separableClosure.eq_restrictScalars_of_isSeparable K (AuxField K π P) Ω]
  exact h

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- Every element `y` of the separable closure is `z ^ p - z` for some `z` in it:
`AlgebraicClosure K` contains such a `z`, and `z` is separable over `K` because `z ^ p - z` is. -/
theorem auxSep_exists_artinSchreier : ∀ y ∈ auxSep K, ∃ z ∈ auxSep K, z ^ p - z = y := by
  intro y hy
  obtain ⟨z, hz⟩ := exists_pow_sub_eq p y
  exact ⟨z, mem_separableClosure_of_pow_sub_self_mem p (hz ▸ hy), hz⟩

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Fact p.Prime]
  [CharP K p] in
/-- The maximal `p`-extension of `K` lies in the separable closure. -/
theorem maximalPExtension_le_auxSep : (maximalPExtension K p).toSubfield ≤ auxSep K :=
  fun _ hx ↦ maximalPExtension_le_separableClosure K p hx

/-- The twist α̃ maps the separable closure of `K` into itself: it maps it onto the separable
closure of the image E₁ of the auxiliary field, which is the same field as E₁ is separable over
`K`. -/
theorem auxTwist_mem_auxSep {x : Ω} (hx : x ∈ auxSep K) : auxTwist π P x ∈ auxSep K := by
  have : Algebra.IsSeparable K (auxEmbedding π P).fieldRange :=
    Algebra.IsSeparable.of_algHom K _ (AlgEquiv.ofInjectiveField (auxEmbedding π P)).symm.toAlgHom
  rw [auxSep,
    separableClosure.eq_restrictScalars_of_isSeparable K (auxEmbedding π P).fieldRange Ω]
  have hsep : (minpoly K x).Separable := mem_separableClosure_iff.1 hx
  have hcomp : (algebraMap (auxEmbedding π P).fieldRange Ω).comp (auxBaseEquiv π P : K →+* _) =
      (auxTwist π P : Ω →+* Ω).comp (algebraMap K Ω) :=
    RingHom.ext fun c ↦ (auxTwist_algebraMap_eq π P c).symm
  have hroot : Polynomial.aeval (auxTwist π P x)
      ((minpoly K x).map (auxBaseEquiv π P : K →+* (auxEmbedding π P).fieldRange)) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
    have h := Polynomial.hom_eval₂ (minpoly K x) (algebraMap K Ω) (auxTwist π P : Ω →+* Ω) x
    rw [RingHom.coe_coe] at h
    rw [← h, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  exact mem_separableClosure_iff.2 ((hsep.map).of_dvd (minpoly.dvd _ _ hroot))

/-- The twist α̃ maps the separable closure of `K` onto itself: the separable closure of `K` is the
separable closure of the image E₁ of the auxiliary field, which α̃ maps `K` onto. -/
theorem map_auxTwist_auxSep : (auxSep K).map (auxTwist π P : Ω →+* Ω) = auxSep K := by
  refine le_antisymm (fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ auxTwist_mem_auxSep π P hx) fun y hy ↦ ?_
  refine ⟨(auxTwist π P).symm y, ?_, (auxTwist π P).apply_symm_apply y⟩
  have : Algebra.IsSeparable K (auxEmbedding π P).fieldRange :=
    Algebra.IsSeparable.of_algHom K _ (AlgEquiv.ofInjectiveField (auxEmbedding π P)).symm.toAlgHom
  rw [auxSep,
    separableClosure.eq_restrictScalars_of_isSeparable K (auxEmbedding π P).fieldRange Ω] at hy
  have hsep : (minpoly (auxEmbedding π P).fieldRange y).Separable := mem_separableClosure_iff.1 hy
  have hcomp : (algebraMap K Ω).comp
      ((auxBaseEquiv π P).symm : (auxEmbedding π P).fieldRange →+* K) =
      ((auxTwist π P).symm : Ω →+* Ω).comp (algebraMap (auxEmbedding π P).fieldRange Ω) :=
    RingHom.ext fun c ↦ ((auxTwist π P).symm_apply_eq.2 (by
      rw [RingHom.comp_apply, auxTwist_algebraMap_eq, RingHom.coe_coe,
        RingEquiv.apply_symm_apply])).symm
  have hroot : Polynomial.aeval ((auxTwist π P).symm y)
      ((minpoly (auxEmbedding π P).fieldRange y).map
        ((auxBaseEquiv π P).symm : (auxEmbedding π P).fieldRange →+* K)) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
    have h := Polynomial.hom_eval₂ (minpoly (auxEmbedding π P).fieldRange y)
      (algebraMap (auxEmbedding π P).fieldRange Ω) ((auxTwist π P).symm : Ω →+* Ω) y
    rw [RingHom.coe_coe] at h
    rw [← h, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  exact mem_separableClosure_iff.2 ((hsep.map).of_dvd (minpoly.dvd _ _ hroot))

end Sep

/-! ## The coefficient ring O′ -/

section Coeff

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {p : ℕ} [Fact p.Prime] [CharP K p] (π : 𝒪[K]) [Fact (Irreducible π)] (P : AuxData p) {M : ℕ}

local notation "Ω" => AlgebraicClosure K

variable (M) in
/-- The coefficient ring O′ of the auxiliary field: the lifting modulo `p ^ (M + 1)` of the
separable closure of `K` with respect to t₁ = `auxUniformizer π P`
([Abrashkin 2010, §1.1][Abrashkin2010]). -/
abbrev auxCoeff : Type _ :=
  liftingQuot p (auxSep K) (auxUniformizer π P) (M + 1)

variable (M) in
/-- The class in O′ of an element `x` of the lifting. -/
def auxCoeffMk (x : WittVector p Ω)
    (hx : x ∈ lifting p (auxSep K) (auxUniformizer π P) (M + 1)) : auxCoeff π P M :=
  liftingQuotMk p (auxSep K) (auxUniformizer π P) (M + 1) ⟨x, hx⟩

/-- `auxCoeffMk` depends only on the element, not on the proof of its membership. -/
theorem auxCoeffMk_congr {x y : WittVector p Ω} (h : x = y)
    (hx : x ∈ lifting p (auxSep K) (auxUniformizer π P) (M + 1))
    (hy : y ∈ lifting p (auxSep K) (auxUniformizer π P) (M + 1)) :
    auxCoeffMk π P M x hx = auxCoeffMk π P M y hy := by
  subst h
  rfl

/-- Two elements of the lifting have the same class in O′ if and only if they are congruent modulo
`wittKer p Ω (M + 1)`. -/
theorem auxCoeffMk_eq_iff {x y : WittVector p Ω}
    (hx : x ∈ lifting p (auxSep K) (auxUniformizer π P) (M + 1))
    (hy : y ∈ lifting p (auxSep K) (auxUniformizer π P) (M + 1)) :
    auxCoeffMk π P M x hx = auxCoeffMk π P M y hy ↔ x - y ∈ wittKer p Ω (M + 1) :=
  liftingQuotMk_eq_iff

variable (M) in
/-- The Frobenius of O′. -/
def auxFrob : auxCoeff π P M →+* auxCoeff π P M :=
  liftingQuotFrobenius p (auxSep K) (auxUniformizer π P) (M + 1)

/-- The Frobenius of O′ sends the class of `x` to the class of `WittVector.frobenius x`. -/
theorem auxFrob_auxCoeffMk {x : WittVector p Ω}
    (hx : x ∈ lifting p (auxSep K) (auxUniformizer π P) (M + 1)) :
    auxFrob π P M (auxCoeffMk π P M x hx) =
      auxCoeffMk π P M (WittVector.frobenius x) (frobenius_mem_lifting hx) :=
  rfl

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The absolute Galois group of `K` maps the separable closure into itself. -/
theorem map_auxSep_le (τ : Field.absoluteGaloisGroup K) :
    (auxSep K).map (MulSemiringAction.toRingHom _ Ω τ) ≤ auxSep K := by
  rintro _ ⟨x, hx, rfl⟩
  exact (map_mem_separableClosure_iff (galoisAut τ : Ω →ₐ[K] Ω)).2 hx

/-- The elements of Γ₁ = `auxGaloisGroup π P` fix the image of the auxiliary field. -/
theorem smul_auxEmbedding {τ : Field.absoluteGaloisGroup K} (hτ : τ ∈ auxGaloisGroup π P)
    (x : AuxField K π P) : τ • auxEmbedding π P x = auxEmbedding π P x :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ _ ⟨x, rfl⟩

/-- The elements of Γ₁ = `auxGaloisGroup π P` fix t₁. -/
theorem smul_auxUniformizer {τ : Field.absoluteGaloisGroup K} (hτ : τ ∈ auxGaloisGroup π P) :
    τ • auxUniformizer π P = auxUniformizer π P :=
  smul_auxEmbedding π P hτ _

/-- The elements of Γ₁ = `auxGaloisGroup π P` map the lifting into itself. -/
theorem map_mem_auxLifting {τ : Field.absoluteGaloisGroup K} (hτ : τ ∈ auxGaloisGroup π P)
    {x : WittVector p Ω} (hx : x ∈ lifting p (auxSep K) (auxUniformizer π P) (M + 1)) :
    WittVector.map (MulSemiringAction.toRingHom _ Ω τ) x ∈
      lifting p (auxSep K) (auxUniformizer π P) (M + 1) :=
  map_mem_lifting_of_map_le (map_auxSep_le τ) (smul_auxUniformizer π P hτ) hx

variable (M) in
/-- The action on O′ of an element `τ` of Γ₁ = `auxGaloisGroup π P`, through `WittVector.map`: `τ`
maps the separable closure into itself and fixes t₁. -/
def auxAction (τ : Field.absoluteGaloisGroup K) (hτ : τ ∈ auxGaloisGroup π P) :
    auxCoeff π P M →+* auxCoeff π P M :=
  liftingQuotRingHom (MulSemiringAction.toRingHom _ Ω τ) (map_auxSep_le τ)
    (smul_auxUniformizer π P hτ)

/-- The action of `τ` on O′ sends the class of `x` to the class of the image of `x` under `τ`. -/
theorem auxAction_auxCoeffMk {τ : Field.absoluteGaloisGroup K} (hτ : τ ∈ auxGaloisGroup π P)
    {x : WittVector p Ω} (hx : x ∈ lifting p (auxSep K) (auxUniformizer π P) (M + 1)) :
    auxAction π P M τ hτ (auxCoeffMk π P M x hx) =
      auxCoeffMk π P M (WittVector.map (MulSemiringAction.toRingHom _ Ω τ) x)
        (map_mem_auxLifting π P hτ hx) :=
  rfl

/-- The identity of Γ₁ acts on O′ as the identity. -/
theorem auxAction_one : auxAction π P M 1 (one_mem _) = RingHom.id (auxCoeff π P M) := by
  refine RingHom.ext fun y ↦ ?_
  obtain ⟨⟨x, hx⟩, rfl⟩ := liftingQuotMk_surjective p (auxSep K) (auxUniformizer π P) (M + 1) y
  refine (auxAction_auxCoeffMk π P (one_mem _) hx).trans (auxCoeffMk_congr π P ?_ _ _)
  ext n
  rw [WittVector.map_coeff, MulSemiringAction.toRingHom_apply, one_smul]

/-- The action of Γ₁ on O′ is multiplicative. -/
theorem auxAction_mul {σ τ : Field.absoluteGaloisGroup K} (hσ : σ ∈ auxGaloisGroup π P)
    (hτ : τ ∈ auxGaloisGroup π P) :
    auxAction π P M (σ * τ) (mul_mem hσ hτ) =
      (auxAction π P M σ hσ).comp (auxAction π P M τ hτ) := by
  refine RingHom.ext fun y ↦ ?_
  obtain ⟨⟨x, hx⟩, rfl⟩ := liftingQuotMk_surjective p (auxSep K) (auxUniformizer π P) (M + 1) y
  have h := auxAction_auxCoeffMk π P hσ (map_mem_auxLifting π P hτ hx)
  refine (auxAction_auxCoeffMk π P (mul_mem hσ hτ) hx).trans (Eq.trans ?_ h.symm)
  refine auxCoeffMk_congr π P ?_ _ _
  ext n
  simp only [WittVector.map_coeff, MulSemiringAction.toRingHom_apply, mul_smul]

/-- The action of Γ₁ on O′ commutes with the Frobenius. -/
theorem auxAction_auxFrob {τ : Field.absoluteGaloisGroup K} (hτ : τ ∈ auxGaloisGroup π P)
    (y : auxCoeff π P M) :
    auxAction π P M τ hτ (auxFrob π P M y) = auxFrob π P M (auxAction π P M τ hτ y) :=
  liftingQuotRingHom_liftingQuotFrobenius _ _ _ y

/-- An element of Γ₁ fixes the class in O′ of an element of the lifting of the image E₁ of the
auxiliary field: it fixes E₁ pointwise, and t₁ ([Abrashkin 2010, §1.1][Abrashkin2010]). -/
theorem auxAction_auxCoeffMk_of_mem {τ : Field.absoluteGaloisGroup K}
    (hτ : τ ∈ auxGaloisGroup π P) {x : WittVector p Ω}
    (hE : x ∈ lifting p (auxEmbedding π P).fieldRange.toSubfield (auxUniformizer π P) (M + 1))
    (hx : x ∈ lifting p (auxSep K) (auxUniformizer π P) (M + 1)) :
    auxAction π P M τ hτ (auxCoeffMk π P M x hx) = auxCoeffMk π P M x hx := by
  refine (auxAction_auxCoeffMk π P hτ hx).trans ((auxCoeffMk_eq_iff π P _ _).2 ?_)
  refine map_sub_self_mem_wittKer_of_mem_lifting (fun y hy ↦ ?_) (smul_auxUniformizer π P hτ) hE
  obtain ⟨z, rfl⟩ := hy
  exact smul_auxEmbedding π P hτ z

/-! ### The Witt–Artin–Schreier sequence of O′ -/

variable {ι : Type*} {S : Set ι} {𝔦 : Ideal (WordSeries ι ℤ_[p])} [𝔦.IsTwoSided]

/-- The map `n ↦ n ⊗ₜ 1` from a quotient of A containing the level ideal to
`(WordSeries ι ℤ_[p] ⧸ 𝔦) ⊗[ℤ] auxCoeff π P M` is injective
([Abrashkin 2010, §1.1][Abrashkin2010]). -/
theorem auxCoeff_tmul_one_injective
    (h𝔦 : WordSeries.levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3 ≤ 𝔦) :
    Function.Injective fun n : WordSeries ι ℤ_[p] ⧸ 𝔦 ↦ n ⊗ₜ[ℤ] (1 : auxCoeff π P M) :=
  tmul_one_injective _ (pow_smul_eq_zero_of_le h𝔦)

/-- On `(WordSeries ι ℤ_[p] ⧸ 𝔦) ⊗[ℤ] auxCoeff π P M`, an element fixed by the Frobenius is `n ⊗ₜ 1`
for some `n` ([Abrashkin 2010, §1.1][Abrashkin2010]). -/
theorem auxCoeff_lTensor_fixed (x : (WordSeries ι ℤ_[p] ⧸ 𝔦) ⊗[ℤ] auxCoeff π P M)
    (hx : lTensorHom (auxFrob π P M) x = x) : ∃ n : WordSeries ι ℤ_[p] ⧸ 𝔦, x = n ⊗ₜ[ℤ] 1 := by
  have h (y : (WordSeries ι ℤ_[p] ⧸ 𝔦) ⊗[ℤ] auxCoeff π P M) :
      (wittArtinSchreier p (auxSep K) (auxUniformizer π P) (M + 1)).toIntLinearMap.lTensor _ y =
        lTensorHom (auxFrob π P M) y - y := by
    induction y using TensorProduct.inductionOn with
    | tmul n o =>
      rw [LinearMap.lTensor_tmul, lTensorHom_tmul, AddMonoidHom.coe_toIntLinearMap,
        wittArtinSchreier_apply, TensorProduct.tmul_sub]
      rfl
    | add y z hy hz =>
      rw [map_add, map_add, hy, hz]
      abel
  refine (lTensor_wittArtinSchreier_eq_zero_iff (isPBasis_auxSep π P) auxSep_exists_artinSchreier
    _).1 ?_
  rw [h, hx, sub_self]

/-- The elements of O′ fixed by the Frobenius are the integers, so Γ₁ fixes them
([Abrashkin 2010, §1.1][Abrashkin2010]). -/
theorem auxAction_eq_of_auxFrob_eq {τ : Field.absoluteGaloisGroup K} (hτ : τ ∈ auxGaloisGroup π P)
    {y : auxCoeff π P M} (hy : auxFrob π P M y = y) : auxAction π P M τ hτ y = y := by
  have h : wittArtinSchreier p (auxSep K) (auxUniformizer π P) (M + 1) y = 0 := by
    rw [wittArtinSchreier_apply]
    exact sub_eq_zero.2 hy
  obtain ⟨n, rfl⟩ := wittArtinSchreier_eq_zero_iff.1 h
  exact map_intCast _ n

/-- On `(WordSeries ι ℤ_[p] ⧸ 𝔦) ⊗[ℤ] auxCoeff π P M`, Γ₁ fixes the elements fixed by the
Frobenius. -/
theorem lTensorHom_auxAction_eq_of_lTensorHom_auxFrob_eq {τ : Field.absoluteGaloisGroup K}
    (hτ : τ ∈ auxGaloisGroup π P) {x : (WordSeries ι ℤ_[p] ⧸ 𝔦) ⊗[ℤ] auxCoeff π P M}
    (hx : lTensorHom (auxFrob π P M) x = x) : lTensorHom (auxAction π P M τ hτ) x = x := by
  obtain ⟨n, rfl⟩ := auxCoeff_lTensor_fixed π P x hx
  rw [lTensorHom_tmul, map_one]

end Coeff

/-! ## Elements of the lifting -/

section Mem

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {p : ℕ} [Fact p.Prime] [CharP K p] (π : 𝒪[K]) [Fact (Irreducible π)] (P : AuxData p) {M : ℕ}

local notation "Ω" => AlgebraicClosure K

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The image of a `p`-adic integer in the Witt vectors of `AlgebraicClosure K` has its coordinates
in every subfield: they lie in the prime field. -/
theorem algebraMap_padicInt_mem_wittSubring (E : Subfield Ω) (c : ℤ_[p]) :
    algebraMap ℤ_[p] (WittVector p Ω) c ∈ wittSubring p E := by
  refine mem_wittSubring_iff.2 fun n ↦ ?_
  rw [LocalFieldReconstruction.WittVector.algebraMap_apply, WittVector.map_coeff,
    ZMod.castHom_apply, ZMod.cast_eq_val]
  exact natCast_mem E _

/-- The image of a `p`-adic integer lies in the lifting. -/
theorem algebraMap_padicInt_mem_auxLifting (c : ℤ_[p]) :
    algebraMap ℤ_[p] (WittVector p Ω) c ∈ lifting p (auxSep K) (auxUniformizer π P) (M + 1) :=
  wittSubring_le_lifting (algebraMap_padicInt_mem_wittSubring _ c)

/-- For `M ≤ j`, the `j`-th iterate of the Frobenius maps the Witt vectors with coordinates in the
separable closure into the lifting: the coordinates of the image are `p ^ j`-th powers, and the
lifting contains the Witt vectors whose coordinates are `p ^ M`-th powers, whatever the element `t₁`
([Abrashkin 2010, §1.1][Abrashkin2010]). -/
theorem iterate_frobenius_mem_auxLifting {x : WittVector p Ω} (hx : x ∈ wittSubring p (auxSep K))
    {j : ℕ} (hj : M ≤ j) :
    WittVector.frobenius^[j] x ∈ lifting p (auxSep K) (auxUniformizer π P) (M + 1) := by
  refine wittSubring_le_lifting (mem_wittSubring_iff.2 fun n ↦ ?_)
  rw [Nat.add_sub_cancel, _root_.WittVector.iterate_frobenius_coeff]
  exact powLevel_antitone _ hj (pow_mem_powLevel (mem_wittSubring_iff.1 hx n) j)

omit [Fact (Irreducible π)] in
/-- The coordinates of the coefficients of the solution `magnusSolutionK d` lie in the separable
closure. -/
theorem coeff_magnusSolutionK_mem_wittSubring {N0 : ℕ} (d : MagnusData K p N0)
    (w : FreeMonoid (MagnusLetter p N0)) :
    WordSeries.coeff w (magnusSolutionK d) ∈ wittSubring p (auxSep K) :=
  wittSubring_mono maximalPExtension_le_auxSep
    (absLifting_le_wittSubring (IntermediateField.algebraMap_mem _ _)
      (coeff_magnusSolutionK_mem d w))

omit [Fact (Irreducible π)] in
/-- The coordinates of the coefficients of `magnusElement (magnusLetterElt d)` lie in the separable
closure. -/
theorem coeff_magnusElement_mem_wittSubring {N0 : ℕ} (d : MagnusData K p N0)
    (w : FreeMonoid (MagnusLetter p N0)) :
    WordSeries.coeff w (magnusElement (magnusLetterElt d)) ∈ wittSubring p (auxSep K) := by
  rw [magnusElement, WordSeries.coeff_mk]
  split
  · exact one_mem _
  · refine wittSubring_mono (fun _ hy ↦ ?_) (magnusLetterElt_mem_wittSubring d _)
    obtain ⟨c, rfl⟩ := RingHom.mem_fieldRange.1 hy
    exact IntermediateField.algebraMap_mem _ c
  · exact zero_mem _

/-- The twist α̃ maps the Witt vectors with coordinates in the separable closure into themselves. -/
theorem map_auxTwist_mem_wittSubring {x : WittVector p Ω} (hx : x ∈ wittSubring p (auxSep K)) :
    WittVector.map (auxTwist π P : Ω →+* Ω) x ∈ wittSubring p (auxSep K) :=
  mem_wittSubring_iff.2 fun n ↦ by
    rw [WittVector.map_coeff]
    exact auxTwist_mem_auxSep π P (mem_wittSubring_iff.1 hx n)

end Mem

/-! ## Word series over O′ -/

section Series

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {p : ℕ} [Fact p.Prime] [CharP K p] (π : 𝒪[K]) [Fact (Irreducible π)] (P : AuxData p) {M : ℕ}
  {ι : Type*}

local notation "Ω" => AlgebraicClosure K

variable (M) in
/-- The word series over O′ whose coefficients are the classes of those of a word series `g` over
the Witt vectors with coefficients in the lifting. -/
def auxWordSeries (g : WordSeries ι (WittVector p Ω))
    (hg : ∀ w, WordSeries.coeff w g ∈ lifting p (auxSep K) (auxUniformizer π P) (M + 1)) :
    WordSeries ι (auxCoeff π P M) :=
  WordSeries.mk fun w ↦ auxCoeffMk π P M (WordSeries.coeff w g) (hg w)

/-- The coefficients of `auxWordSeries π P M g hg` are the classes of those of `g`. -/
@[simp]
theorem coeff_auxWordSeries {g : WordSeries ι (WittVector p Ω)}
    (hg : ∀ w, WordSeries.coeff w g ∈ lifting p (auxSep K) (auxUniformizer π P) (M + 1))
    (w : FreeMonoid ι) :
    WordSeries.coeff w (auxWordSeries π P M g hg) =
      auxCoeffMk π P M (WordSeries.coeff w g) (hg w) :=
  WordSeries.coeff_mk _ w

/-- `auxWordSeries` depends only on the series, not on the proofs of membership. -/
theorem auxWordSeries_congr {g g' : WordSeries ι (WittVector p Ω)} (h : g = g')
    (hg : ∀ w, WordSeries.coeff w g ∈ lifting p (auxSep K) (auxUniformizer π P) (M + 1)) :
    auxWordSeries π P M g hg = auxWordSeries π P M g' (h ▸ hg) := by
  subst h
  rfl

/-- `auxWordSeries` is multiplicative. -/
theorem auxWordSeries_mul {g h : WordSeries ι (WittVector p Ω)}
    (hg : ∀ w, WordSeries.coeff w g ∈ lifting p (auxSep K) (auxUniformizer π P) (M + 1))
    (hh : ∀ w, WordSeries.coeff w h ∈ lifting p (auxSep K) (auxUniformizer π P) (M + 1))
    (hgh : ∀ w, WordSeries.coeff w (g * h) ∈ lifting p (auxSep K) (auxUniformizer π P) (M + 1)) :
    auxWordSeries π P M (g * h) hgh = auxWordSeries π P M g hg * auxWordSeries π P M h hh := by
  let S := lifting p (auxSep K) (auxUniformizer π P) (M + 1)
  let lift (g : WordSeries ι (WittVector p Ω)) (hg : ∀ w, WordSeries.coeff w g ∈ S) :
      WordSeries ι S :=
    WordSeries.mk fun w ↦ ⟨WordSeries.coeff w g, hg w⟩
  have hlift (g : WordSeries ι (WittVector p Ω)) (hg : ∀ w, WordSeries.coeff w g ∈ S) :
      WordSeries.map S.subtype (lift g hg) = g :=
    WordSeries.ext fun w ↦ by rw [WordSeries.coeff_map, WordSeries.coeff_mk]; rfl
  have hmk (g : WordSeries ι (WittVector p Ω)) (hg : ∀ w, WordSeries.coeff w g ∈ S) :
      auxWordSeries π P M g hg =
        WordSeries.map (liftingQuotMk p (auxSep K) (auxUniformizer π P) (M + 1)) (lift g hg) :=
    WordSeries.ext fun w ↦ by
      rw [coeff_auxWordSeries, WordSeries.coeff_map, WordSeries.coeff_mk]
      rfl
  have h : lift (g * h) hgh = lift g hg * lift h hh :=
    WordSeries.map_injective S.subtype Subtype.val_injective
      (by rw [map_mul, hlift, hlift, hlift])
  rw [hmk, hmk, hmk, h, map_mul]

/-- The coefficients of the image under the coefficientwise Frobenius of a series with coefficients
in the lifting lie in the lifting. -/
theorem coeff_coeffFrobenius_mem_auxLifting {g : WordSeries ι (WittVector p Ω)}
    (hg : ∀ w, WordSeries.coeff w g ∈ lifting p (auxSep K) (auxUniformizer π P) (M + 1))
    (w : FreeMonoid ι) :
    WordSeries.coeff w (coeffFrobenius ι Ω g) ∈
      lifting p (auxSep K) (auxUniformizer π P) (M + 1) := by
  rw [coeff_coeffFrobenius]
  exact frobenius_mem_lifting (hg w)

/-- The Frobenius of O′, applied to the coefficients of `auxWordSeries π P M g hg`, gives the series
of the image of `g` under the coefficientwise Frobenius. -/
theorem map_auxFrob_auxWordSeries {g : WordSeries ι (WittVector p Ω)}
    (hg : ∀ w, WordSeries.coeff w g ∈ lifting p (auxSep K) (auxUniformizer π P) (M + 1)) :
    WordSeries.map (auxFrob π P M) (auxWordSeries π P M g hg) =
      auxWordSeries π P M (coeffFrobenius ι Ω g) (coeff_coeffFrobenius_mem_auxLifting π P hg) :=
  WordSeries.ext fun w ↦ by
    rw [WordSeries.coeff_map, coeff_auxWordSeries, coeff_auxWordSeries]
    exact auxCoeffMk_congr π P (coeff_coeffFrobenius w g).symm _ _

/-- The coefficients of the image under an element of Γ₁ of a series with coefficients in the
lifting lie in the lifting. -/
theorem coeff_wordSeriesAction_mem_auxLifting {τ : Field.absoluteGaloisGroup K}
    (hτ : τ ∈ auxGaloisGroup π P) {g : WordSeries ι (WittVector p Ω)}
    (hg : ∀ w, WordSeries.coeff w g ∈ lifting p (auxSep K) (auxUniformizer π P) (M + 1))
    (w : FreeMonoid ι) :
    WordSeries.coeff w (wordSeriesAction (Field.absoluteGaloisGroup K) ι τ g) ∈
      lifting p (auxSep K) (auxUniformizer π P) (M + 1) := by
  rw [coeff_wordSeriesAction]
  exact map_mem_auxLifting π P hτ (hg w)

/-- The action of an element of Γ₁ on O′, applied to the coefficients of `auxWordSeries π P M g hg`,
gives the series of the image of `g`. -/
theorem map_auxAction_auxWordSeries {τ : Field.absoluteGaloisGroup K}
    (hτ : τ ∈ auxGaloisGroup π P) {g : WordSeries ι (WittVector p Ω)}
    (hg : ∀ w, WordSeries.coeff w g ∈ lifting p (auxSep K) (auxUniformizer π P) (M + 1)) :
    WordSeries.map (auxAction π P M τ hτ) (auxWordSeries π P M g hg) =
      auxWordSeries π P M (wordSeriesAction (Field.absoluteGaloisGroup K) ι τ g)
        (coeff_wordSeriesAction_mem_auxLifting π P hτ hg) :=
  WordSeries.ext fun w ↦ by
    rw [WordSeries.coeff_map, coeff_auxWordSeries, coeff_auxWordSeries]
    exact auxCoeffMk_congr π P (coeff_wordSeriesAction τ g w).symm _ _

/-- The series over O′ of the extension of coefficients of a series `c` over `ℤ_[p]` is the image of
`c` under the reduction `padicToO`. -/
theorem auxWordSeries_extendCoeff (c : WordSeries ι ℤ_[p])
    (hc : ∀ w, WordSeries.coeff w (extendCoeff ι (WittVector p Ω) c) ∈
      lifting p (auxSep K) (auxUniformizer π P) (M + 1)) :
    auxWordSeries π P M (extendCoeff ι (WittVector p Ω) c) hc =
      WordSeries.map (padicToO p M) c := by
  let φ : ℤ_[p] →+* auxCoeff π P M :=
    (liftingQuotMk p (auxSep K) (auxUniformizer π P) (M + 1)).comp
      ((algebraMap ℤ_[p] (WittVector p Ω)).codRestrict _ (algebraMap_padicInt_mem_auxLifting π P))
  refine WordSeries.ext fun w ↦ ?_
  rw [coeff_auxWordSeries, WordSeries.coeff_map, ← eq_padicToO p M φ]
  exact auxCoeffMk_congr π P (coeff_extendCoeff w c) _ _

/-- For `M ≤ j`, the coefficients of the image under the `j`-th iterate of the coefficientwise
Frobenius of a series with coefficients in the Witt vectors of the separable closure lie in the
lifting. -/
theorem coeff_iterate_coeffFrobenius_mem_auxLifting {g : WordSeries ι (WittVector p Ω)}
    (hg : ∀ w, WordSeries.coeff w g ∈ wittSubring p (auxSep K)) {j : ℕ} (hj : M ≤ j)
    (w : FreeMonoid ι) :
    WordSeries.coeff w ((coeffFrobenius ι Ω)^[j] g) ∈
      lifting p (auxSep K) (auxUniformizer π P) (M + 1) := by
  rw [coeff_iterate_coeffFrobenius]
  exact iterate_frobenius_mem_auxLifting π P (hg w) hj

/-- The class of `1` in O′ is `1`. -/
theorem auxCoeffMk_one
    (h : (1 : WittVector p Ω) ∈ lifting p (auxSep K) (auxUniformizer π P) (M + 1)) :
    auxCoeffMk π P M 1 h = 1 :=
  map_one (liftingQuotMk p (auxSep K) (auxUniformizer π P) (M + 1))

/-- The class of `0` in O′ is `0`. -/
theorem auxCoeffMk_zero
    (h : (0 : WittVector p Ω) ∈ lifting p (auxSep K) (auxUniformizer π P) (M + 1)) :
    auxCoeffMk π P M 0 h = 0 :=
  map_zero (liftingQuotMk p (auxSep K) (auxUniformizer π P) (M + 1))

/-- `auxCoeffMk` is multiplicative. -/
theorem auxCoeffMk_mul {x y : WittVector p Ω}
    (hx : x ∈ lifting p (auxSep K) (auxUniformizer π P) (M + 1))
    (hy : y ∈ lifting p (auxSep K) (auxUniformizer π P) (M + 1))
    (hxy : x * y ∈ lifting p (auxSep K) (auxUniformizer π P) (M + 1)) :
    auxCoeffMk π P M (x * y) hxy = auxCoeffMk π P M x hx * auxCoeffMk π P M y hy := by
  have h : (⟨x * y, hxy⟩ : lifting p (auxSep K) (auxUniformizer π P) (M + 1)) =
      ⟨x, hx⟩ * ⟨y, hy⟩ := by
    apply Subtype.ext
    rw [Subring.coe_mul]
  rw [auxCoeffMk, h, map_mul]
  rfl

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The action of an element of the absolute Galois group commutes with the iterates of the
coefficientwise Frobenius. -/
theorem wordSeriesAction_iterate_coeffFrobenius_comm (τ : Field.absoluteGaloisGroup K) (n : ℕ)
    (F : WordSeries ι (WittVector p Ω)) :
    wordSeriesAction (Field.absoluteGaloisGroup K) ι τ ((coeffFrobenius ι Ω)^[n] F) =
      (coeffFrobenius ι Ω)^[n] (wordSeriesAction (Field.absoluteGaloisGroup K) ι τ F) :=
  Function.Semiconj.iterate_right (wordSeriesAction_coeffFrobenius τ) n F

/-- The constant coefficient of a series `(coeffFrobenius ι Ω)^[j] g` with `g` of constant
coefficient `1`, over O′, is `1`. -/
theorem constantCoeff_auxWordSeries_iterate {g : WordSeries ι (WittVector p Ω)}
    (h1 : WordSeries.constantCoeff g = 1) {j : ℕ}
    (hg : ∀ w, WordSeries.coeff w ((coeffFrobenius ι Ω)^[j] g) ∈
      lifting p (auxSep K) (auxUniformizer π P) (M + 1)) :
    WordSeries.constantCoeff (auxWordSeries π P M ((coeffFrobenius ι Ω)^[j] g) hg) = 1 := by
  rw [WordSeries.constantCoeff_apply, coeff_auxWordSeries]
  refine (auxCoeffMk_congr π P ?_ _ (one_mem _)).trans (auxCoeffMk_one π P _)
  rw [coeff_iterate_coeffFrobenius, ← WordSeries.constantCoeff_apply, h1]
  exact Function.iterate_fixed (map_one _) j

end Series

/-! ## The four series -/

section Solution

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {p : ℕ} [Fact p.Prime] [CharP K p] (π : 𝒪[K]) [Fact (Irreducible π)] (P : AuxData p) {M : ℕ}
  {N0 : ℕ} (d : MagnusData K p N0)

local notation "Ω" => AlgebraicClosure K

/-- The coordinates of the coefficients of the twist f₁ of the solution `magnusSolutionK d` lie in
the separable closure. -/
theorem coeff_map_auxTwist_magnusSolutionK_mem (w : FreeMonoid (MagnusLetter p N0)) :
    WordSeries.coeff w (WordSeries.map (WittVector.map (auxTwist π P : Ω →+* Ω))
      (magnusSolutionK d)) ∈ wittSubring p (auxSep K) := by
  rw [WordSeries.coeff_map]
  exact map_auxTwist_mem_wittSubring π P (coeff_magnusSolutionK_mem_wittSubring d w)

/-- The coordinates of the coefficients of the twist e₁ of `magnusElement (magnusLetterElt d)` lie
in the separable closure. -/
theorem coeff_map_auxTwist_magnusElement_mem (w : FreeMonoid (MagnusLetter p N0)) :
    WordSeries.coeff w (WordSeries.map (WittVector.map (auxTwist π P : Ω →+* Ω))
      (magnusElement (magnusLetterElt d))) ∈ wittSubring p (auxSep K) := by
  rw [WordSeries.coeff_map]
  exact map_auxTwist_mem_wittSubring π P (coeff_magnusElement_mem_wittSubring d w)

variable (M) in
/-- The image of the solution f = `magnusSolutionK d` under the `M`-th iterate of the
coefficientwise Frobenius, as a word series over O′: the paper's σ^M f. -/
def auxFrobF : WordSeries (MagnusLetter p N0) (auxCoeff π P M) :=
  auxWordSeries π P M ((coeffFrobenius _ Ω)^[M] (magnusSolutionK d))
    (coeff_iterate_coeffFrobenius_mem_auxLifting π P
      (coeff_magnusSolutionK_mem_wittSubring d) le_rfl)

variable (M) in
/-- The image of the element e = `magnusElement (magnusLetterElt d)` under the `M`-th iterate of the
coefficientwise Frobenius, as a word series over O′: the paper's σ^M e. -/
def auxFrobE : WordSeries (MagnusLetter p N0) (auxCoeff π P M) :=
  auxWordSeries π P M ((coeffFrobenius _ Ω)^[M] (magnusElement (magnusLetterElt d)))
    (coeff_iterate_coeffFrobenius_mem_auxLifting π P
      (coeff_magnusElement_mem_wittSubring d) le_rfl)

variable (M) in
/-- The image of the twist f₁ by α̃ of the solution f = `magnusSolutionK d` under the
`(M + P.Nstar)`-th iterate of the coefficientwise Frobenius, as a word series over O′: the paper's
σ^(M+N*) f₁ ([Abrashkin 2010, §4.3][Abrashkin2010]). -/
def auxTwistF : WordSeries (MagnusLetter p N0) (auxCoeff π P M) :=
  auxWordSeries π P M ((coeffFrobenius _ Ω)^[M + P.Nstar]
      (WordSeries.map (WittVector.map (auxTwist π P : Ω →+* Ω)) (magnusSolutionK d)))
    (coeff_iterate_coeffFrobenius_mem_auxLifting π P
      (coeff_map_auxTwist_magnusSolutionK_mem π P d) (Nat.le_add_right _ _))

variable (M) in
/-- The image of the twist e₁ by α̃ of e = `magnusElement (magnusLetterElt d)` under the
`(M + P.Nstar)`-th iterate of the coefficientwise Frobenius, as a word series over O′: the paper's
σ^(M+N*) e₁ ([Abrashkin 2010, §4.3][Abrashkin2010]). -/
def auxTwistE : WordSeries (MagnusLetter p N0) (auxCoeff π P M) :=
  auxWordSeries π P M ((coeffFrobenius _ Ω)^[M + P.Nstar]
      (WordSeries.map (WittVector.map (auxTwist π P : Ω →+* Ω))
        (magnusElement (magnusLetterElt d))))
    (coeff_iterate_coeffFrobenius_mem_auxLifting π P
      (coeff_map_auxTwist_magnusElement_mem π P d) (Nat.le_add_right _ _))

/-- The constant coefficient of `auxFrobF π P M d` is `1`. -/
theorem constantCoeff_auxFrobF : WordSeries.constantCoeff (auxFrobF π P M d) = 1 :=
  constantCoeff_auxWordSeries_iterate π P
    (isMagnusSolution_magnusSolutionK d).constantCoeff_eq_one _

/-- The constant coefficient of `auxTwistF π P M d` is `1`. -/
theorem constantCoeff_auxTwistF : WordSeries.constantCoeff (auxTwistF π P M d) = 1 :=
  constantCoeff_auxWordSeries_iterate π P (by
    rw [WordSeries.constantCoeff_map, (isMagnusSolution_magnusSolutionK d).constantCoeff_eq_one,
      map_one]) _

/-- The constant coefficient of `auxFrobE π P M d` is `1`. -/
theorem constantCoeff_auxFrobE : WordSeries.constantCoeff (auxFrobE π P M d) = 1 :=
  constantCoeff_auxWordSeries_iterate π P (constantCoeff_magnusElement _) _

/-- The constant coefficient of `auxTwistE π P M d` is `1`. -/
theorem constantCoeff_auxTwistE : WordSeries.constantCoeff (auxTwistE π P M d) = 1 :=
  constantCoeff_auxWordSeries_iterate π P (by
    rw [WordSeries.constantCoeff_map, constantCoeff_magnusElement, map_one]) _

/-- The Frobenius equation of `auxFrobF π P M d`: the Frobenius of O′ multiplies it on the right by
`auxFrobE π P M d`. -/
theorem auxFrob_auxFrobF :
    WordSeries.map (auxFrob π P M) (auxFrobF π P M d) = auxFrobF π P M d * auxFrobE π P M d := by
  have h : coeffFrobenius _ Ω ((coeffFrobenius _ Ω)^[M] (magnusSolutionK d)) =
      (coeffFrobenius _ Ω)^[M] (magnusSolutionK d) *
        (coeffFrobenius _ Ω)^[M] (magnusElement (magnusLetterElt d)) := by
    rw [← Function.iterate_succ_apply' (coeffFrobenius _ Ω), Function.iterate_succ_apply,
      (isMagnusSolution_magnusSolutionK d).coeffFrobenius_eq, iterate_map_mul]
  rw [auxFrobF, auxFrobE, map_auxFrob_auxWordSeries, auxWordSeries_congr π P h]
  exact auxWordSeries_mul π P _ _ _

/-- The Frobenius equation of `auxTwistF π P M d`: the Frobenius of O′ multiplies it on the right by
`auxTwistE π P M d` ([Abrashkin 2010, §4.3][Abrashkin2010]). -/
theorem auxFrob_auxTwistF :
    WordSeries.map (auxFrob π P M) (auxTwistF π P M d) = auxTwistF π P M d * auxTwistE π P M d := by
  have h : coeffFrobenius _ Ω ((coeffFrobenius _ Ω)^[M + P.Nstar]
        (WordSeries.map (WittVector.map (auxTwist π P : Ω →+* Ω)) (magnusSolutionK d))) =
      (coeffFrobenius _ Ω)^[M + P.Nstar]
          (WordSeries.map (WittVector.map (auxTwist π P : Ω →+* Ω)) (magnusSolutionK d)) *
        (coeffFrobenius _ Ω)^[M + P.Nstar]
          (WordSeries.map (WittVector.map (auxTwist π P : Ω →+* Ω))
            (magnusElement (magnusLetterElt d))) := by
    rw [← Function.iterate_succ_apply' (coeffFrobenius _ Ω), Function.iterate_succ_apply,
      ← map_wittMap_coeffFrobenius, (isMagnusSolution_magnusSolutionK d).coeffFrobenius_eq,
      map_mul, iterate_map_mul]
  rw [auxTwistF, auxTwistE, map_auxFrob_auxWordSeries, auxWordSeries_congr π P h]
  exact auxWordSeries_mul π P _ _ _

/-! ### The action of Γ₁ -/

/-- The elements of Γ₁ act on `auxFrobF π P M d` by multiplication on the left by the reduction of
the constant `magnusConstant` of the solution f. -/
theorem map_auxAction_auxFrobF {τ : Field.absoluteGaloisGroup K} (hτ : τ ∈ auxGaloisGroup π P) :
    WordSeries.map (auxAction π P M τ hτ) (auxFrobF π P M d) =
      WordSeries.map (padicToO p M)
          (magnusConstant (map_magnusLetterElt d) (isMagnusSolution_magnusSolutionK d) τ) *
        auxFrobF π P M d := by
  rw [auxFrobF, map_auxAction_auxWordSeries, auxWordSeries_congr π P
    (wordSeriesAction_iterate_coeffFrobenius (map_magnusLetterElt d)
      (isMagnusSolution_magnusSolutionK d) τ M),
    auxWordSeries_mul π P (fun w ↦ by
      rw [coeff_extendCoeff]
      exact algebraMap_padicInt_mem_auxLifting π P _), auxWordSeries_extendCoeff]

/-- The conjugate by the twist α̃ of an element `τ` of the absolute Galois group acts on the twists
by α̃ of word series as `τ` acts on the series. -/
theorem wordSeriesAction_auxTwistConj_map (τ : Field.absoluteGaloisGroup K)
    (F : WordSeries (MagnusLetter p N0) (WittVector p Ω)) :
    wordSeriesAction (Field.absoluteGaloisGroup K) _ (auxTwistConj π P τ)
        (WordSeries.map (WittVector.map (auxTwist π P : Ω →+* Ω)) F) =
      WordSeries.map (WittVector.map (auxTwist π P : Ω →+* Ω))
        (wordSeriesAction (Field.absoluteGaloisGroup K) _ τ F) := by
  refine WordSeries.ext fun w ↦ WittVector.ext fun n ↦ ?_
  simp only [coeff_wordSeriesAction, WordSeries.coeff_map, WittVector.map_coeff,
    MulSemiringAction.toRingHom_apply, absoluteGaloisGroup_smul_def, RingHom.coe_coe,
    auxTwistConj_apply_auxTwist]

/-- The element `auxTwistConj π P τ` of Γ₁ acts on `auxTwistF π P M d` by multiplication on the left
by the reduction of the constant `magnusConstant` of the solution f at `τ`
([Abrashkin 2010, §4.3][Abrashkin2010]). -/
theorem map_auxAction_auxTwistF (τ : Field.absoluteGaloisGroup K)
    (hτ : auxTwistConj π P τ ∈ auxGaloisGroup π P) :
    WordSeries.map (auxAction π P M (auxTwistConj π P τ) hτ) (auxTwistF π P M d) =
      WordSeries.map (padicToO p M)
          (magnusConstant (map_magnusLetterElt d) (isMagnusSolution_magnusSolutionK d) τ) *
        auxTwistF π P M d := by
  set c := magnusConstant (map_magnusLetterElt d) (isMagnusSolution_magnusSolutionK d) τ
  have h : wordSeriesAction (Field.absoluteGaloisGroup K) _ (auxTwistConj π P τ)
        ((coeffFrobenius _ Ω)^[M + P.Nstar]
          (WordSeries.map (WittVector.map (auxTwist π P : Ω →+* Ω)) (magnusSolutionK d))) =
      extendCoeff _ (WittVector p Ω) c * (coeffFrobenius _ Ω)^[M + P.Nstar]
          (WordSeries.map (WittVector.map (auxTwist π P : Ω →+* Ω)) (magnusSolutionK d)) := by
    rw [wordSeriesAction_iterate_coeffFrobenius_comm, wordSeriesAction_auxTwistConj_map,
      wordSeriesAction_apply_eq_mul (map_magnusLetterElt d) (isMagnusSolution_magnusSolutionK d),
      map_mul, map_wittMap_extendCoeff, iterate_map_mul,
      Function.iterate_fixed (coeffFrobenius_extendCoeff c)]
  rw [auxTwistF, map_auxAction_auxWordSeries, auxWordSeries_congr π P h,
    auxWordSeries_mul π P (fun w ↦ by
      rw [coeff_extendCoeff]
      exact algebraMap_padicInt_mem_auxLifting π P _), auxWordSeries_extendCoeff]

/-- The elements of Γ₁ fix `auxFrobE π P M d`. -/
theorem map_auxAction_auxFrobE {τ : Field.absoluteGaloisGroup K} (hτ : τ ∈ auxGaloisGroup π P) :
    WordSeries.map (auxAction π P M τ hτ) (auxFrobE π P M d) = auxFrobE π P M d := by
  rw [auxFrobE, map_auxAction_auxWordSeries]
  exact auxWordSeries_congr π P (by rw [wordSeriesAction_iterate_coeffFrobenius_comm,
    wordSeriesAction_magnusElement (map_magnusLetterElt d)]) _

/-- The elements of Γ₁ fix `auxTwistE π P M d`: Γ₁ consists of the conjugates by the twist α̃, and
the absolute Galois group fixes e. -/
theorem map_auxAction_auxTwistE {τ : Field.absoluteGaloisGroup K} (hτ : τ ∈ auxGaloisGroup π P) :
    WordSeries.map (auxAction π P M τ hτ) (auxTwistE π P M d) = auxTwistE π P M d := by
  have hτ' : τ ∈ (auxTwistConj π P).range := (range_auxTwistConj π P).symm ▸ hτ
  obtain ⟨τ, rfl⟩ := hτ'
  rw [auxTwistE, map_auxAction_auxWordSeries]
  exact auxWordSeries_congr π P (by rw [wordSeriesAction_iterate_coeffFrobenius_comm,
    wordSeriesAction_auxTwistConj_map, wordSeriesAction_magnusElement (map_magnusLetterElt d)]) _

end Solution

/-! ## The Laurent series in t₁ -/

section Laurent

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {p : ℕ} [Fact p.Prime] [CharP K p] (π : 𝒪[K]) [Fact (Irreducible π)] (P : AuxData p) {M : ℕ}

local notation "Ω" => AlgebraicClosure K

/-- The embedding φ₁ of the Laurent series over the residue field into `AlgebraicClosure K`: the
identification `toAuxField π P` with the auxiliary field followed by ι₁ = `auxEmbedding π P`. -/
def auxLaurentHom : 𝓀[K]⸨X⸩ →+* Ω :=
  (auxEmbedding π P).toRingHom.comp (toAuxField π P).toRingHom

/-- φ₁ is ι₁ after `toAuxField π P`. -/
theorem auxLaurentHom_apply (f : 𝓀[K]⸨X⸩) :
    auxLaurentHom π P f = auxEmbedding π P (toAuxField π P f) :=
  rfl

/-- φ₁ sends the variable to t₁. -/
theorem auxLaurentHom_single_one :
    auxLaurentHom π P (HahnSeries.single 1 1) = auxUniformizer π P := by
  rw [auxLaurentHom_apply, auxUniformizer, coe_auxFieldUniformizer]

/-- φ₁ sends the constant `c` to the image of its Teichmüller representative. -/
theorem auxLaurentHom_C (c : 𝓀[K]) :
    auxLaurentHom π P (HahnSeries.C c) = teichmullerToClosure K p c := by
  rw [auxLaurentHom_apply, ← algebraMap_auxField_teichmuller, AlgHom.commutes,
    teichmullerToClosure_apply]

/-- φ₁ sends the series `auxPhi 𝓀[K] P` to the image of `π`. -/
theorem auxLaurentHom_auxPhi :
    auxLaurentHom π P (auxPhi 𝓀[K] P) = algebraMap K Ω (π : K) := by
  rw [auxLaurentHom_apply, ← algebraMap_auxField_uniformizer, AlgHom.commutes]

/-- The values of φ₁ lie in the separable closure. -/
theorem auxLaurentHom_mem_auxSep (f : 𝓀[K]⸨X⸩) : auxLaurentHom π P f ∈ auxSep K :=
  auxEmbedding_mem_auxSep π P _

/-- The image of φ₁ lies in the separable closure. -/
theorem fieldRange_auxLaurentHom_le : (auxLaurentHom π P).fieldRange ≤ auxSep K := fun _ hy ↦ by
  obtain ⟨x, rfl⟩ := RingHom.mem_fieldRange.1 hy
  exact auxLaurentHom_mem_auxSep π P x

/-- The image of a Laurent series over the Witt vectors of the residue field under
`laurentSeriesLift p (auxLaurentHom π P)` lies in the lifting
([Abrashkin 2010, §1.1][Abrashkin2010]). -/
theorem laurentSeriesLift_mem_auxLifting (f : (WittVector p 𝓀[K])⸨X⸩) :
    laurentSeriesLift p (auxLaurentHom π P) f ∈
      lifting p (auxSep K) (auxUniformizer π P) (M + 1) := by
  have h := laurentSeriesLift_mem_lifting (auxLaurentHom π P) f (M + 1)
  rw [auxLaurentHom_single_one] at h
  refine lifting_mono (fun y hy ↦ ?_) h
  obtain ⟨x, rfl⟩ := RingHom.mem_fieldRange.1 hy
  exact auxLaurentHom_mem_auxSep π P x

variable (M) in
/-- The ring homomorphism from the Laurent series over the Witt vectors of the residue field to O′
that sends the variable to the class of the Teichmüller representative of t₁ and is `auxConst π P M`
on the constants ([Abrashkin 2010, §1.1][Abrashkin2010]). -/
def auxLaurent : (WittVector p 𝓀[K])⸨X⸩ →+* auxCoeff π P M :=
  (liftingQuotMk p (auxSep K) (auxUniformizer π P) (M + 1)).comp
    ((laurentSeriesLift p (auxLaurentHom π P)).codRestrict _
      (laurentSeriesLift_mem_auxLifting π P))

/-- `auxLaurent π P M f` is the class of `laurentSeriesLift p (auxLaurentHom π P) f`. -/
theorem auxLaurent_apply (f : (WittVector p 𝓀[K])⸨X⸩) :
    auxLaurent π P M f =
      auxCoeffMk π P M (laurentSeriesLift p (auxLaurentHom π P) f)
        (laurentSeriesLift_mem_auxLifting π P f) :=
  rfl

/-- The Frobenius of O′ acts on `auxLaurent π P M` as `laurentFrobenius` on the Laurent series. -/
theorem auxFrob_auxLaurent (f : (WittVector p 𝓀[K])⸨X⸩) :
    auxFrob π P M (auxLaurent π P M f) = auxLaurent π P M (laurentFrobenius p 𝓀[K] f) :=
  auxCoeffMk_congr π P (frobenius_laurentSeriesLift _ f) _ _

/-- The elements of Γ₁ fix the image of `auxLaurent π P M`. -/
theorem auxAction_auxLaurent {τ : Field.absoluteGaloisGroup K} (hτ : τ ∈ auxGaloisGroup π P)
    (f : (WittVector p 𝓀[K])⸨X⸩) :
    auxAction π P M τ hτ (auxLaurent π P M f) = auxLaurent π P M f :=
  auxCoeffMk_congr π P
    (map_laurentSeriesLift_of_forall _ (fun _ ↦ smul_auxEmbedding π P hτ _) f) _ _

/-- `auxLaurent π P M` sends the monomial `X ^ n` to the class of the Teichmüller representative of
`t₁ ^ n`. -/
theorem auxLaurent_single (n : ℤ) :
    auxLaurent π P M (HahnSeries.single n 1) =
      auxCoeffMk π P M (teichmuller p (auxUniformizer π P ^ n))
        (teichmuller_zpow_mem_lifting (auxUniformizer_mem_auxSep π P) n) := by
  refine (auxLaurent_apply π P _).trans (auxCoeffMk_congr π P ?_ _ _)
  rw [laurentSeriesLift_single_one, RatFunc.single_zpow, map_zpow₀, auxLaurentHom_single_one]

/-- The image of a Witt vector over the residue field under `WittVector.map` of the Teichmüller
representatives lies in the lifting. -/
theorem map_teichmullerToClosure_mem_auxLifting (y : WittVector p 𝓀[K]) :
    WittVector.map (teichmullerToClosure K p) y ∈
      lifting p (auxSep K) (auxUniformizer π P) (M + 1) := by
  refine wittSubring_le_lifting ?_
  rw [Nat.add_sub_cancel]
  refine mem_wittSubring_iff.2 fun n ↦ mem_powLevel_iff.2
    ⟨teichmullerToClosure K p ((iterateFrobeniusEquiv 𝓀[K] p M).symm (y.coeff n)),
      IntermediateField.algebraMap_mem _ _, ?_⟩
  rw [← map_pow, ← iterateFrobeniusEquiv_def, RingEquiv.apply_symm_apply, WittVector.map_coeff]

variable (M) in
/-- The ring homomorphism λ from the Witt vectors of the residue field to O′: the class of the image
under `WittVector.map` of the Teichmüller representatives. -/
def auxConst : WittVector p 𝓀[K] →+* auxCoeff π P M :=
  (liftingQuotMk p (auxSep K) (auxUniformizer π P) (M + 1)).comp
    ((WittVector.map (teichmullerToClosure K p)).codRestrict _
      (map_teichmullerToClosure_mem_auxLifting π P))

/-- `auxConst π P M y` is the class of `WittVector.map (teichmullerToClosure K p) y`. -/
theorem auxConst_apply (y : WittVector p 𝓀[K]) :
    auxConst π P M y =
      auxCoeffMk π P M (WittVector.map (teichmullerToClosure K p) y)
        (map_teichmullerToClosure_mem_auxLifting π P y) :=
  rfl

/-- `auxLaurent π P M` is `auxConst π P M` on the constants. -/
theorem auxLaurent_C (w : WittVector p 𝓀[K]) :
    auxLaurent π P M (HahnSeries.C w) = auxConst π P M w := by
  refine (auxLaurent_apply π P _).trans (auxCoeffMk_congr π P ?_ _ _)
  rw [laurentSeriesLift_C]
  exact congrArg (WittVector.map · w) (RingHom.ext (auxLaurentHom_C π P))

/-- The Frobenius of O′ acts on λ as the Frobenius of the Witt vectors of the residue field. -/
theorem auxFrob_auxConst (y : WittVector p 𝓀[K]) :
    auxFrob π P M (auxConst π P M y) = auxConst π P M (WittVector.frobenius y) := by
  rw [← auxLaurent_C, auxFrob_auxLaurent, laurentFrobenius_C, auxLaurent_C]

/-- The elements of Γ₁ fix the image of λ. -/
theorem auxAction_auxConst {τ : Field.absoluteGaloisGroup K} (hτ : τ ∈ auxGaloisGroup π P)
    (y : WittVector p 𝓀[K]) : auxAction π P M τ hτ (auxConst π P M y) = auxConst π P M y := by
  rw [← auxLaurent_C, auxAction_auxLaurent]

/-- The Teichmüller representative of an element `u` of the separable closure, raised to the power
`p ^ M`, lies in the lifting. -/
theorem teichmuller_pow_mem_auxLifting {u : Ω} (hu : u ∈ auxSep K) :
    teichmuller p u ^ p ^ M ∈ lifting p (auxSep K) (auxUniformizer π P) (M + 1) := by
  rw [← map_pow]
  refine teichmuller_mem_lifting_of_mem ?_
  rw [Nat.add_sub_cancel]
  exact pow_mem_powLevel hu M

/-- For a Laurent series `f` over the Witt vectors of the residue field, the `p ^ M`-th power of the
Teichmüller representative of the image under φ₁ of the reduction of `f` has, in O′, the class
`auxLaurent π P M (f ^ p ^ M)` ([Abrashkin 2010, §4.3, Lem. 4.4][Abrashkin2010]). -/
theorem auxCoeffMk_teichmuller_pow (f : (WittVector p 𝓀[K])⸨X⸩) :
    auxCoeffMk π P M
        (teichmuller p (auxLaurentHom π P (HahnSeries.mapRingHom WittVector.constantCoeff f)) ^
          p ^ M)
        (teichmuller_pow_mem_auxLifting π P (auxLaurentHom_mem_auxSep π P _)) =
      auxLaurent π P M (f ^ p ^ M) := by
  rw [auxLaurent_apply, auxCoeffMk_eq_iff, map_pow]
  exact teichmuller_pow_sub_laurentSeriesLift_pow_mem_wittKer _ f M

end Laurent

/-! ## The coefficients at the letters -/

section InvPowLift

variable {p : ℕ} [Fact p.Prime] (k : Type*) [Field k] [CharP k p] (P : AuxData p)

/-- The Laurent series x̃ over the Witt vectors of `k`, the product of the `P.q`-th power of the
variable and the expansion by `P.mstar` of the image of `P.auxSeries`: the lift of the series
`auxPhi k P` ([Abrashkin 2010, §4.3][Abrashkin2010]). -/
def auxPhiLift : (WittVector p k)⸨X⸩ :=
  HahnSeries.ofPowerSeries ℤ _ (PowerSeries.X ^ P.q * PowerSeries.expand P.mstar P.mstar_pos.ne'
    (PowerSeries.map (algebraMap ℤ_[p] (WittVector p k)) P.auxSeries))

/-- The reduction of x̃ = `auxPhiLift k P` is the series `auxPhi k P`. -/
theorem mapRingHom_constantCoeff_auxPhiLift :
    HahnSeries.mapRingHom WittVector.constantCoeff (auxPhiLift k P) =
      HahnSeries.ofPowerSeries ℤ k (auxPhi k P) := by
  have hg : (WittVector.constantCoeff : WittVector p k →+* k).comp
      (algebraMap ℤ_[p] (WittVector p k)) = (ZMod.castHom (dvd_refl p) k).comp PadicInt.toZMod :=
    RingHom.ext fun c ↦ LocalFieldReconstruction.WittVector.coeff_zero_algebraMap c
  rw [auxPhiLift, HahnSeries.mapRingHom_apply, HahnSeries.map_ofPowerSeries, map_mul, map_pow,
    PowerSeries.map_X, PowerSeries.map_expand,
    ← RingHom.comp_apply (PowerSeries.map _) (PowerSeries.map _), ← PowerSeries.map_comp, hg,
    auxPhi]

/-- The Laurent series over the Witt vectors of `k` inverse to the `a`-th power of x̃ =
`auxPhiLift k P`: the product of the monomial of degree `-(a * P.q : ℤ)` and the expansion by
`P.mstar` of the image of the inverse `P.auxE a` of `P.auxSeries ^ a`
([Abrashkin 2010, §4.3][Abrashkin2010]). -/
def auxInvPowLift (a : ℕ) : (WittVector p k)⸨X⸩ :=
  HahnSeries.single (-((a * P.q : ℕ) : ℤ)) 1 *
    HahnSeries.ofPowerSeries ℤ _ (PowerSeries.expand P.mstar P.mstar_pos.ne'
      (PowerSeries.map (algebraMap ℤ_[p] (WittVector p k)) (P.auxE a)))

/-- `auxInvPowLift k P a` is the inverse of the `a`-th power of x̃ = `auxPhiLift k P`
([Abrashkin 2010, §4.3][Abrashkin2010]). -/
theorem auxInvPowLift_mul_auxPhiLift_pow (a : ℕ) :
    auxInvPowLift k P a * auxPhiLift k P ^ a = 1 := by
  have h : HahnSeries.ofPowerSeries ℤ (WittVector p k) (PowerSeries.expand P.mstar
        P.mstar_pos.ne' (PowerSeries.map (algebraMap ℤ_[p] (WittVector p k)) (P.auxE a))) *
      HahnSeries.ofPowerSeries ℤ (WittVector p k) (PowerSeries.expand P.mstar P.mstar_pos.ne'
        (PowerSeries.map (algebraMap ℤ_[p] (WittVector p k)) P.auxSeries)) ^ a = 1 := by
    rw [← map_pow, ← map_mul, ← map_pow, ← map_mul, ← map_pow, ← map_mul,
      P.auxE_mul_auxSeries_pow, map_one, map_one, map_one]
  rw [auxInvPowLift, auxPhiLift, map_mul, HahnSeries.ofPowerSeries_X_pow, mul_pow,
    HahnSeries.single_pow, one_pow, mul_mul_mul_comm, HahnSeries.single_mul_single, h, mul_one,
    mul_one, nsmul_eq_mul, Nat.cast_mul, neg_add_cancel, HahnSeries.single_zero_one]

/-- The `n`-th power of `auxInvPowLift k P a` is the product of the monomial of degree
`-(a * P.q * n : ℤ)` and the `n`-th power of the expansion by `P.mstar` of the image of `P.auxE a`
([Abrashkin 2010, §4.3][Abrashkin2010]). -/
theorem auxInvPowLift_pow (a n : ℕ) :
    auxInvPowLift k P a ^ n = HahnSeries.single (-((a * P.q * n : ℕ) : ℤ)) 1 *
      HahnSeries.ofPowerSeries ℤ _ (PowerSeries.expand P.mstar P.mstar_pos.ne'
        (PowerSeries.map (algebraMap ℤ_[p] (WittVector p k)) (P.auxE a))) ^ n := by
  rw [auxInvPowLift, mul_pow, HahnSeries.single_pow, one_pow, nsmul_eq_mul,
    show ((n : ℤ) * -((a * P.q : ℕ) : ℤ)) = -((a * P.q * n : ℕ) : ℤ) by push_cast; ring]

end InvPowLift

section Letters

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {p : ℕ} [Fact p.Prime] [CharP K p] (π : 𝒪[K]) [Fact (Irreducible π)] (P : AuxData p) {M : ℕ}
  {N0 : ℕ} (d : MagnusData K p N0)

local notation "Ω" => AlgebraicClosure K

/-- φ₁ sends the reduction of x̃ = `auxPhiLift 𝓀[K] P` to the image of `π`. -/
theorem auxLaurentHom_auxPhiLift :
    auxLaurentHom π P (HahnSeries.mapRingHom WittVector.constantCoeff (auxPhiLift 𝓀[K] P)) =
      algebraMap K Ω (π : K) := by
  rw [mapRingHom_constantCoeff_auxPhiLift, auxLaurentHom_auxPhi]

/-- φ₁ sends the reduction of `auxInvPowLift 𝓀[K] P a` to the `a`-th power of the inverse of the
image of `π` ([Abrashkin 2010, §4.3][Abrashkin2010]). -/
theorem auxLaurentHom_auxInvPowLift (a : ℕ) :
    auxLaurentHom π P (HahnSeries.mapRingHom WittVector.constantCoeff (auxInvPowLift 𝓀[K] P a)) =
      (algebraMap K Ω (π : K))⁻¹ ^ a := by
  have h : auxLaurentHom π P
        (HahnSeries.mapRingHom WittVector.constantCoeff (auxInvPowLift 𝓀[K] P a)) *
      auxLaurentHom π P
        (HahnSeries.mapRingHom WittVector.constantCoeff (auxPhiLift 𝓀[K] P)) ^ a = 1 := by
    rw [← map_pow, ← map_mul, ← map_pow, ← map_mul, auxInvPowLift_mul_auxPhiLift_pow, map_one,
      map_one]
  rw [auxLaurentHom_auxPhiLift] at h
  rw [inv_pow, eq_inv_of_mul_eq_one_left h]

/-- The image under `auxLaurent π P M` of the `p ^ M`-th power of x̃ = `auxPhiLift 𝓀[K] P` is the
class in O′ of the `p ^ M`-th power of the Teichmüller representative of the image of `π`
([Abrashkin 2010, §4.3, Lem. 4.4][Abrashkin2010]). -/
theorem auxLaurent_auxPhiLift_pow :
    auxLaurent π P M (auxPhiLift 𝓀[K] P ^ p ^ M) =
      auxCoeffMk π P M (teichmuller p (algebraMap K Ω (π : K)) ^ p ^ M)
        (teichmuller_pow_mem_auxLifting π P (IntermediateField.algebraMap_mem _ _)) := by
  rw [← auxCoeffMk_teichmuller_pow]
  exact auxCoeffMk_congr π P (by rw [auxLaurentHom_auxPhiLift]) _ _

/-- The image under `auxLaurent π P M` of the `p ^ M`-th power of the inverse
`auxInvPowLift 𝓀[K] P a` of the `a`-th power of x̃ is the class in O′ of the `p ^ M`-th power of the
Teichmüller representative of the `a`-th power of the inverse of the image of `π`
([Abrashkin 2010, §4.3, Lem. 4.4][Abrashkin2010]). -/
theorem auxLaurent_auxInvPowLift_pow (a : ℕ) :
    auxLaurent π P M (auxInvPowLift 𝓀[K] P a ^ p ^ M) =
      auxCoeffMk π P M (teichmuller p ((algebraMap K Ω (π : K))⁻¹ ^ a) ^ p ^ M)
        (teichmuller_pow_mem_auxLifting π P
          (pow_mem (inv_mem (IntermediateField.algebraMap_mem _ _)) a)) := by
  rw [← auxCoeffMk_teichmuller_pow]
  exact auxCoeffMk_congr π P (by rw [auxLaurentHom_auxInvPowLift]) _ _

/-- When the uniformizer `d.π` of the Magnus data is `π`, the coefficient of `auxFrobE π P M d` at
the letter `MagnusLetter.mk a r` is the image under λ of `WittVector.frobenius^[M] (d.α r)` times
the image under `auxLaurent π P M` of the `p ^ M`-th power of `auxInvPowLift 𝓀[K] P a`, expanded by
`auxInvPowLift_pow`: Lemma 4.4 in the form `auxLaurent_auxInvPowLift_pow` computes it
([Abrashkin 2010, §4.3, Lem. 4.4][Abrashkin2010]). -/
theorem coeff_auxFrobE_mk (hd : d.π = π) (a : PrimeToPNat p) (r : Fin N0) :
    WordSeries.coeff (FreeMonoid.of (MagnusLetter.mk a r)) (auxFrobE π P M d) =
      auxConst π P M (WittVector.frobenius^[M] (d.α r)) *
        auxLaurent π P M (HahnSeries.single (-((a * P.q * p ^ M : ℕ) : ℤ)) 1 *
          HahnSeries.ofPowerSeries ℤ _ (PowerSeries.expand P.mstar P.mstar_pos.ne'
            (PowerSeries.map (algebraMap ℤ_[p] (WittVector p 𝓀[K])) (P.auxE a))) ^ p ^ M) := by
  rw [← auxInvPowLift_pow, auxLaurent_auxInvPowLift_pow, auxFrobE, coeff_auxWordSeries,
    auxConst_apply,
    ← auxCoeffMk_mul π P _ _ (mul_mem (map_teichmullerToClosure_mem_auxLifting π P _)
      (teichmuller_pow_mem_auxLifting π P
        (pow_mem (inv_mem (IntermediateField.algebraMap_mem _ _)) _)))]
  refine auxCoeffMk_congr π P ?_ _ _
  rw [coeff_iterate_coeffFrobenius, coeff_of_magnusElement, magnusLetterElt_mk, iterate_map_mul,
    iterate_map_pow, WittVector.iterate_frobenius_teichmuller,
    ← Function.Semiconj.iterate_right (WittVector.map_frobenius_comm _) M, hd,
    ← map_pow (teichmuller p), ← map_pow (teichmuller p), ← pow_mul, ← pow_mul, mul_comm (p ^ M)]

/-- When the uniformizer `d.π` of the Magnus data is `π`, the coefficient of `auxTwistE π P M d` at
the letter `MagnusLetter.mk a r` is the image under λ of
`WittVector.frobenius^[M + P.Nstar] (d.α r)` times the image under `auxLaurent π P M` of the
monomial of degree `-((a * P.q * p ^ M : ℕ) : ℤ)` ([Abrashkin 2010, §4.3][Abrashkin2010]). -/
theorem coeff_auxTwistE_mk (hd : d.π = π) (a : PrimeToPNat p) (r : Fin N0) :
    WordSeries.coeff (FreeMonoid.of (MagnusLetter.mk a r)) (auxTwistE π P M d) =
      auxConst π P M (WittVector.frobenius^[M + P.Nstar] (d.α r)) *
        auxLaurent π P M (HahnSeries.single (-((a * P.q * p ^ M : ℕ) : ℤ)) 1) := by
  have hC : (auxTwist π P : Ω →+* Ω).comp (teichmullerToClosure K p) =
      teichmullerToClosure K p :=
    RingHom.ext fun c ↦ auxTwist_teichmuller π P c
  rw [auxTwistE, coeff_auxWordSeries, auxConst_apply, auxLaurent_single,
    ← auxCoeffMk_mul π P _ _ (mul_mem (map_teichmullerToClosure_mem_auxLifting π P _)
      (teichmuller_zpow_mem_lifting (auxUniformizer_mem_auxSep π P) _))]
  refine auxCoeffMk_congr π P ?_ _ _
  rw [coeff_iterate_coeffFrobenius, WordSeries.coeff_map, coeff_of_magnusElement,
    magnusLetterElt_mk, map_mul, map_pow, WittVector.map_teichmuller, WittVector.map_map, hC,
    RingHom.coe_coe, map_inv₀, hd, auxTwist_uniformizer, iterate_map_mul,
    iterate_map_pow, WittVector.iterate_frobenius_teichmuller,
    ← Function.Semiconj.iterate_right (WittVector.map_frobenius_comm _) (M + P.Nstar)]
  congr 1
  rw [← map_pow, zpow_neg, zpow_natCast, inv_pow, inv_pow, ← pow_mul, AuxData.q, pow_add]
  congr 3
  ring

/-- The coefficient of `auxFrobE π P M d` at the letter `MagnusLetter.zero` is the image under λ of
`WittVector.frobenius^[M] d.α₀`, where `d.α₀` is the Witt vector of trace `1`. -/
theorem coeff_auxFrobE_zero :
    WordSeries.coeff (FreeMonoid.of MagnusLetter.zero) (auxFrobE π P M d) =
      auxConst π P M (WittVector.frobenius^[M] d.α₀) := by
  rw [auxFrobE, coeff_auxWordSeries, auxConst_apply]
  refine auxCoeffMk_congr π P ?_ _ _
  rw [coeff_iterate_coeffFrobenius, coeff_of_magnusElement, magnusLetterElt_zero,
    ← Function.Semiconj.iterate_right (WittVector.map_frobenius_comm _) M]

/-- The coefficient of `auxTwistE π P M d` at the letter `MagnusLetter.zero` is the image under λ of
`WittVector.frobenius^[M + P.Nstar] d.α₀`, where `d.α₀` is the Witt vector of trace `1`. -/
theorem coeff_auxTwistE_zero :
    WordSeries.coeff (FreeMonoid.of MagnusLetter.zero) (auxTwistE π P M d) =
      auxConst π P M (WittVector.frobenius^[M + P.Nstar] d.α₀) := by
  have hC : (auxTwist π P : Ω →+* Ω).comp (teichmullerToClosure K p) =
      teichmullerToClosure K p :=
    RingHom.ext fun c ↦ auxTwist_teichmuller π P c
  rw [auxTwistE, coeff_auxWordSeries, auxConst_apply]
  refine auxCoeffMk_congr π P ?_ _ _
  rw [coeff_iterate_coeffFrobenius, WordSeries.coeff_map, coeff_of_magnusElement,
    magnusLetterElt_zero, WittVector.map_map, hC,
    ← Function.Semiconj.iterate_right (WittVector.map_frobenius_comm _) (M + P.Nstar)]

/-- When `N0` divides `P.Nstar`, `auxFrobE π P M d` and `auxTwistE π P M d` have the same
coefficient at the letter `MagnusLetter.zero`: the `P.Nstar`-th iterate of the Frobenius is the
identity on the Witt vectors of the residue field. -/
theorem coeff_auxTwistE_zero_eq (hNN : N0 ∣ P.Nstar) :
    WordSeries.coeff (FreeMonoid.of MagnusLetter.zero) (auxTwistE π P M d) =
      WordSeries.coeff (FreeMonoid.of MagnusLetter.zero) (auxFrobE π P M d) := by
  rw [coeff_auxTwistE_zero, coeff_auxFrobE_zero, Function.iterate_add_apply,
    WittVector.iterate_frobenius_eq_id_of_dvd d.hN hNN, id]

/-- The coefficients of `auxFrobE π P M d` at the words of length at least `2` are `0`. -/
theorem coeff_auxFrobE_of_two_le {w : FreeMonoid (MagnusLetter p N0)}
    (hw : 2 ≤ w.toList.length) : WordSeries.coeff w (auxFrobE π P M d) = 0 := by
  rw [auxFrobE, coeff_auxWordSeries]
  refine (auxCoeffMk_congr π P ?_ _ (zero_mem _)).trans (auxCoeffMk_zero π P _)
  rw [coeff_iterate_coeffFrobenius, coeff_magnusElement_of_two_le _ hw]
  exact Function.iterate_fixed (map_zero _) M

/-- The coefficients of `auxTwistE π P M d` at the words of length at least `2` are `0`. -/
theorem coeff_auxTwistE_of_two_le {w : FreeMonoid (MagnusLetter p N0)}
    (hw : 2 ≤ w.toList.length) : WordSeries.coeff w (auxTwistE π P M d) = 0 := by
  rw [auxTwistE, coeff_auxWordSeries]
  refine (auxCoeffMk_congr π P ?_ _ (zero_mem _)).trans (auxCoeffMk_zero π P _)
  rw [coeff_iterate_coeffFrobenius, WordSeries.coeff_map, coeff_magnusElement_of_two_le _ hw,
    map_zero]
  exact Function.iterate_fixed (map_zero _) (M + P.Nstar)

end Letters

end LocalFieldReconstruction
