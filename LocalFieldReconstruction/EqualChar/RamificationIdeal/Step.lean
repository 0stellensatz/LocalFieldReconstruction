module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.RamificationIdeal.Auxiliary.Reduction
public import LocalFieldReconstruction.Ramification.ArtinSchreierBreak

/-!
# The ramification ideal at one index

Let `K` be a local field of characteristic `p`, with Magnus data `d`, and let v0 > 0. This file
decides when a two-sided ideal `𝔦` of Abrashkin's algebra contains the ramification ideal
`ramificationIdeal d v0`, and identifies this ideal with the explicit ideal `explicitIdeal d.hN v0`
modulo a level ideal, when the two agree at every index above v0. This is the inductive step of
Abrashkin's description of the ramification filtration modulo the third power of the augmentation
ideal J.

For admissible auxiliary parameters, the class x of the element X^c modulo `𝔦` satisfies x − σx ≡
Ψ(t₁^(−b) G) modulo coboundaries, where b = q v0 − m* and `G` is made of the terms of F_γ for γ =
v0, and `𝔦` contains `ramificationIdeal d v0` if and only if the conjugates by the twist of the
upper ramification group of `K` of index ψ*(v0) fix x. If the extension of scalars of `𝔦` contains
`G`, then x − σx is a coboundary and x is fixed. If not, then `b` is an integer prime to `p` equal
to ψ*(v0); a functional on the quotient by `𝔦` sends the equation of x to an Artin–Schreier equation
x′ − σx′ = c [t₁]^(−b) over O′, and the twist takes the Artin–Schreier extension of `K` with the
upper break `b` to that of the residue of x′.

## Main statements

* `LocalFieldReconstruction.exists_lTensorHom_auxAction_ne`: the Artin–Schreier step. If x − σx ≡
  Ψ(t₁^(−b) G) modulo coboundaries, with `b` prime to `p` and `G` outside the extension of scalars
  of `𝔦`, then for every `v ≤ b` some element of the upper ramification group of `K` of index `v`
  has a conjugate by the twist that moves x.
* `LocalFieldReconstruction.ramificationIdeal_le_iff_explicitGen_mem`: the criterion at v0. An ideal
  `𝔦` above the level ideal that contains the products of `ramificationIdeal d v0` and J, and whose
  extension of scalars contains F_γ for γ > v0, contains `ramificationIdeal d v0` if and only if its
  extension of scalars contains F_γ for γ = v0.
* `LocalFieldReconstruction.auxX_one_sub_frobenius_equiv_auxLinearTop`: modulo an ideal above the
  level ideal and J² whose extension of scalars contains F_γ for γ > v0, the class x of X satisfies
  x − σx ≡ Ψ(t₁^(−b) G) modulo coboundaries, with G = `auxLinearTop d.hN C M v0` the sum of the
  linear terms p^s a D_{as} with p^s a = v0.
* `LocalFieldReconstruction.ramificationIdeal_le_iff_explicitGen_mem_of_filtration_two`: the same
  criterion for the ideals above the level ideal and J².
* `LocalFieldReconstruction.ramificationIdeal_sup_eq_explicitIdeal_sup_of_filtration_two`: the
  ramification ideal and the explicit ideal agree at v0 modulo J² and the level ideal, if they do at
  every index above v0.
* `LocalFieldReconstruction.ramificationIdeal_sup_eq_explicitIdeal_sup`: they agree at v0 modulo the
  level ideal, if they do at every index above v0, and at v0 modulo J².

## Implementation notes

* The criteria take an arbitrary ideal `𝔦`, so that the identification at v0 applies them twice: to
  the sum of the explicit ideal and the level ideal, which gives one inclusion, and to the sum of
  the ramification ideal and the level ideal, whose extension of scalars contains F_γ for γ > v0
  because the ideal contains the ramification ideals of the indices above v0. No description of the
  explicit ideals of the indices above v0 by generators is needed, nor the paper's congruence for p
  F_γ at γ = v0.
* The criterion modulo J² is proved by the same auxiliary construction, with X in place of X^c:
  modulo J² the equation of X is x − σx = Ψ(ω), and ω is equivalent to the sum of its linear terms
  t₁^(m* − a q p^s) p^s a D_{as}, of which only the term with p^s a = v0 remains. The abelian case
  therefore uses no class field theory.
* The criteria and the identifications take the Magnus data `d` alone: the uniformizer of the
  auxiliary construction is `d.π`, and admissible auxiliary parameters are chosen in the proofs.
  They assume that the basis `d.α` is `traceBasis d.hN`, since the elements F_γ are built from the
  trace basis and the ramification ideal from `d.α`.
* In the Artin–Schreier step the exponent `b` is a natural number, and the element is found in the
  upper ramification group of every index `v ≤ b`; the criteria use it at v = ψ*(v0) = b.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

open ValuativeRel
open scoped LaurentSeries PowerSeries TensorProduct

namespace LocalFieldReconstruction

open TauCeti (WordSeries localAbsoluteUpperRamificationGroup
  localAbsoluteUpperRamificationGroup_antitone)
open TauCeti.LocalFieldsRamification (RamificationIndexDomain)

/-! ## The Artin–Schreier step -/

section ArtinSchreier

/-- For a Witt vector `w` over a ring of characteristic `p` and a root `u` of the Artin–Schreier
equation u^p − u = −w₀ t, where w₀ is the zeroth coordinate of `w`, the Witt vector y = p^M [u]
satisfies y − σy ≡ p^M w [t] modulo `wittKer p R (M + 1)`. -/
private theorem pPowTeichmuller_sub_frobenius_sub_mem {p : ℕ} [Fact p.Prime] {R : Type*}
    [CommRing R] [CharP R p] (M : ℕ) (w : WittVector p R) {u t : R}
    (h : u ^ p = u + -(w.coeff 0 * t)) :
    WittVector.pPowTeichmuller p (M + 1) u -
        WittVector.frobenius (WittVector.pPowTeichmuller p (M + 1) u) -
      (p : WittVector p R) ^ M * w * WittVector.teichmuller p t ∈
      WittVector.wittKer p R (M + 1) := by
  have h1 := WittVector.pPowTeichmuller_add_sub_mem_wittKer (p := p) (M + 1) u (-(w.coeff 0 * t))
  have h2 := WittVector.pPowTeichmuller_neg_add_mem_wittKer (p := p) (M + 1) (w.coeff 0 * t)
  have h3 := Ideal.mul_mem_right (WittVector.teichmuller p t) _
    (WittVector.p_pow_mul_sub_pPowTeichmuller_mem_wittKer (p := p) (M + 1) w)
  have h4 := neg_mem (add_mem (add_mem h1 h2) h3)
  rw [WittVector.frobenius_pPowTeichmuller, h]
  convert h4 using 1
  simp only [WittVector.pPowTeichmuller, Nat.add_sub_cancel, map_mul]
  ring

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {p : ℕ} [hp : Fact p.Prime] [CharP K p] (π : 𝒪[K]) [Fact (Irreducible π)] (P : AuxData p) {M : ℕ}

variable (M) in
/-- For a Witt vector `γ0` over the residue field and a natural number `b`, the separable closure of
`K` contains a root `y` of the Artin–Schreier equation y^p − y = −c t₁^(−b), where `c` is the image
of the Teichmüller representative of the zeroth coordinate of `γ0`, and the class y′ of p^M [y] in
O′ satisfies y′ − σy′ = p^M λ(γ0) [t₁]^(−b). -/
private theorem exists_auxCoeffMk_sub_auxFrob_eq (γ0 : WittVector p 𝓀[K]) (b : ℕ) :
    ∃ (y : AlgebraicClosure K) (hy : y ∈ auxSep K),
      y ^ p - y = -(teichmullerToClosure K p (γ0.coeff 0) * auxUniformizer π P ^ (-(b : ℤ))) ∧
      auxCoeffMk π P M (WittVector.pPowTeichmuller p (M + 1) y) (pPowTeichmuller_mem_lifting hy) -
          auxFrob π P M (auxCoeffMk π P M (WittVector.pPowTeichmuller p (M + 1) y)
            (pPowTeichmuller_mem_lifting hy)) =
        (p : auxCoeff π P M) ^ M * auxConst π P M γ0 *
          auxLaurent π P M (HahnSeries.single (-(b : ℤ)) 1) := by
  have he : -(teichmullerToClosure K p (γ0.coeff 0) * auxUniformizer π P ^ (-(b : ℤ))) ∈
      auxSep K :=
    neg_mem (mul_mem ((separableClosure K (AlgebraicClosure K)).algebraMap_mem _)
      (zpow_mem (auxUniformizer_mem_auxSep π P) _))
  obtain ⟨y, hy, hyeq⟩ := auxSep_exists_artinSchreier (p := p) _ he
  refine ⟨y, hy, hyeq, ?_⟩
  have key := pPowTeichmuller_sub_frobenius_sub_mem M
    (WittVector.map (teichmullerToClosure K p) γ0) (u := y)
    (t := auxUniformizer π P ^ (-(b : ℤ))) (by rw [WittVector.map_coeff, ← hyeq]; ring)
  rw [auxFrob_auxCoeffMk, auxLaurent_single, auxConst_apply]
  simp only [auxCoeffMk]
  rw [← map_sub, ← map_natCast (liftingQuotMk p (auxSep K) (auxUniformizer π P) (M + 1)),
    ← map_pow, ← map_mul, ← map_mul, liftingQuotMk_eq_iff]
  exact key

/-- The image under Ψ of t₁^n G is the reduction of the image of `G` under λ = `auxConst π P M`,
times the class of [t₁]^n. -/
private theorem auxReduce_auxMonomial {N0 C : ℕ} {𝔦 : Ideal (magnusAlgebra p N0)} [𝔦.IsTwoSided]
    (h𝔦 : magnusLevelIdeal C (M + 1) 3 ≤ 𝔦) (n : ℤ)
    (G : WordSeries (MagnusLetter p N0) (WittVector p 𝓀[K])) :
    auxReduce π P h𝔦 (auxMonomial n G) =
      levelExtend (finite_levelLetters C) h𝔦 (WordSeries.map (auxConst π P M) G) *
        (1 ⊗ₜ[ℤ] auxLaurent π P M (HahnSeries.single n 1)) := by
  have h : WordSeries.map (auxLaurent π P M) (WordSeries.map HahnSeries.C G) =
      WordSeries.map (auxConst π P M) G := WordSeries.ext fun w ↦ by
    rw [WordSeries.coeff_map, WordSeries.coeff_map, WordSeries.coeff_map, auxLaurent_C]
  rw [auxReduce_apply, auxMonomial_apply, map_mul, WordSeries.map_C, h]
  refine (levelExtend_C_mul (finite_levelLetters C) h𝔦 _ _).trans ?_
  induction levelExtend (finite_levelLetters C) h𝔦 (WordSeries.map (auxConst π P M) G)
    using TensorProduct.inductionOn with
  | tmul a o => rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one, mul_comm]
  | add y z hy hz => rw [mul_add, add_mul, hy, hz]

/-- The Artin–Schreier step. Let x, modulo a two-sided ideal `𝔦` above the level ideal, satisfy x −
σx ≡ Ψ(t₁^(−b) G) modulo coboundaries, where `b` is prime to `p` and the extension of scalars of `𝔦`
does not contain `G`. Then, for every `v ≤ b`, some element of the upper ramification group of `K`
of index `v` has a conjugate by the twist that moves x. Indeed a functional μ on the quotient by `𝔦`
sends the class of `G` to a Witt vector p^j γ0 ≠ 0 with γ0 a unit; then x′ = p^(M−j) μ(x) and the
class y′ of p^M [y], for a root `y` of y^p − y = −c t₁^(−b) with `c` the Teichmüller representative
of the residue of γ0, satisfy the same equation up to a coboundary fixed by Γ₁, so that an element
of Γ₁ fixing x fixes x′, y′ and `y`; and the twist takes the Artin–Schreier extension of `K` with
the upper break `b` to that of `y` ([Abrashkin 2010, §4.7][Abrashkin2010]). -/
theorem exists_lTensorHom_auxAction_ne {N0 C : ℕ} {𝔦 : Ideal (magnusAlgebra p N0)}
    [𝔦.IsTwoSided] (h𝔦 : magnusLevelIdeal C (M + 1) 3 ≤ 𝔦) (hN : Nat.card 𝓀[K] = p ^ N0)
    {G : WordSeries (MagnusLetter p N0) (WittVector p 𝓀[K])} (hG : G ∉ extendIdeal hN 𝔦) {b : ℕ}
    (hpb : ¬p ∣ b) {x : (magnusAlgebra p N0 ⧸ 𝔦) ⊗[ℤ] auxCoeff π P M}
    (hx : x - lTensorHom (auxFrob π P M) x - auxReduce π P h𝔦 (auxMonomial (-(b : ℤ)) G) ∈
      auxCobound π P h𝔦)
    {v : RamificationIndexDomain} (hv : (v : ℝ) ≤ b) :
    ∃ σ ∈ localAbsoluteUpperRamificationGroup K v,
      ∀ hσ : auxTwistConj π P σ ∈ auxGaloisGroup π P,
        lTensorHom (auxAction π P M (auxTwistConj π P σ) hσ) x ≠ x := by
  -- a functional μ that does not kill the class of `G`
  obtain ⟨μ, γ, hμ, hγ⟩ : ∃ (μ : magnusAlgebra p N0 ⧸ 𝔦 →+ ZMod (p ^ (M + 1)))
      (γ : WittVector p 𝓀[K]), dualApply μ (levelExtend (finite_levelLetters C) h𝔦
        (WordSeries.map (auxConst π P M) G)) = auxConst π P M γ ∧
      γ ∉ WittVector.wittKer p 𝓀[K] (M + 1) :=
    (exists_dualApply_ne_zero (finite_levelLetters C) h𝔦 hN (auxConst π P M) hG).imp
      fun μ h ↦ ⟨_, h⟩
  obtain ⟨j, hj, γ0, hγ0⟩ := exists_eq_pow_mul_unit hγ
  obtain ⟨z, hz⟩ := (mem_auxCobound π P h𝔦).1 hx
  -- the equation of x_μ = μ(x)
  have hxμ : dualApply μ x - auxFrob π P M (dualApply μ x) -
      auxConst π P M γ * auxLaurent π P M (HahnSeries.single (-(b : ℤ)) 1) =
      dualApply μ (auxReduce π P h𝔦 z) - auxFrob π P M (dualApply μ (auxReduce π P h𝔦 z)) := by
    have h := congrArg (dualApply μ) hz
    rw [map_sub, map_sub, map_sub, dualApply_lTensorHom, dualApply_lTensorHom,
      auxReduce_auxMonomial, dualApply_mul_one_tmul, hμ] at h
    exact h.symm
  -- λ(γ) = p^j λ(γ0)
  have hγ' : auxConst π P M γ = (p : auxCoeff π P M) ^ j * auxConst π P M γ0 := by
    rw [WittVector.wittKer_eq_span, Ideal.mem_span_singleton'] at hγ0
    obtain ⟨δ, hδ⟩ := hγ0
    have h := congrArg (auxConst π P M) hδ
    rw [map_mul, map_pow, map_natCast, ← Nat.cast_pow, CharP.cast_eq_zero, mul_zero, map_sub,
      map_mul, map_pow, map_natCast] at h
    exact (sub_eq_zero.1 h.symm)
  -- the equations of x′ = p^(M−j) x_μ and y′ differ by a coboundary fixed by Γ₁
  obtain ⟨y, hy, hyeq, hyF⟩ := exists_auxCoeffMk_sub_auxFrob_eq π P M (γ0 : WittVector p 𝓀[K]) b
  have hE : (p : auxCoeff π P M) ^ (M - j) * dualApply μ x -
      auxFrob π P M ((p : auxCoeff π P M) ^ (M - j) * dualApply μ x) -
      (auxCoeffMk π P M (WittVector.pPowTeichmuller p (M + 1) y) (pPowTeichmuller_mem_lifting hy) -
        auxFrob π P M (auxCoeffMk π P M (WittVector.pPowTeichmuller p (M + 1) y)
          (pPowTeichmuller_mem_lifting hy))) =
      (p : auxCoeff π P M) ^ (M - j) * dualApply μ (auxReduce π P h𝔦 z) -
        auxFrob π P M ((p : auxCoeff π P M) ^ (M - j) * dualApply μ (auxReduce π P h𝔦 z)) := by
    have hpM : (p : auxCoeff π P M) ^ M =
        (p : auxCoeff π P M) ^ (M - j) * (p : auxCoeff π P M) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hj]
    rw [hyF, map_mul, map_mul, map_pow, map_natCast, ← mul_sub, ← mul_sub, ← hxμ, hγ', hpM]
    ring
  have hstab (τ : Field.absoluteGaloisGroup K) (hτ : τ ∈ auxGaloisGroup π P) :=
    stabilizer_eq_of_sub_sub_eq (auxFrob π P M).toAddMonoidHom
      (fun τ : auxGaloisGroup π P ↦ (auxAction π P M τ τ.property).toAddMonoidHom)
      (fun y hy τ ↦ auxAction_eq_of_auxFrob_eq π P τ.property hy)
      (x := (p : auxCoeff π P M) ^ (M - j) * dualApply μ x)
      (x' := auxCoeffMk π P M (WittVector.pPowTeichmuller p (M + 1) y)
        (pPowTeichmuller_mem_lifting hy))
      (z := (p : auxCoeff π P M) ^ (M - j) * dualApply μ (auxReduce π P h𝔦 z))
      (fun τ ↦ by
        change auxAction π P M τ τ.property _ = _
        rw [map_mul, map_pow, map_natCast, ← dualApply_lTensorHom,
          lTensorHom_auxAction_auxReduce])
      hE ⟨τ, hτ⟩
  -- the Artin–Schreier extension of `K` that the twist takes to that of `y`
  have hc0 : IsUnit ((γ0 : WittVector p 𝓀[K]).coeff 0) := γ0.isUnit.map WittVector.constantCoeff
  have hu : valuation K ((teichmullerRingHom K p ((γ0 : WittVector p 𝓀[K]).coeff 0) : 𝒪[K]) : K) =
      1 := (Valuation.integer.integers _).isUnit_iff_valuation_eq_one.1
    (hc0.map (teichmullerRingHom K p))
  have hc : valuation K
      (-(((teichmullerRingHom K p ((γ0 : WittVector p 𝓀[K]).coeff 0) : 𝒪[K]) : K) *
        (π : K) ^ (-(b : ℤ)))) = valuation K (π : K) ^ (-(b : ℤ)) := by
    rw [Valuation.map_neg, map_mul, hu, one_mul, map_zpow₀]
  have hy0 : (auxTwist π P).symm y ^ p - (auxTwist π P).symm y = algebraMap K (AlgebraicClosure K)
      (-(((teichmullerRingHom K p ((γ0 : WittVector p 𝓀[K]).coeff 0) : 𝒪[K]) : K) *
        (π : K) ^ (-(b : ℤ)))) := by
    apply (auxTwist π P).injective
    rw [map_sub, map_pow, RingEquiv.apply_symm_apply, hyeq, map_neg, map_mul, map_zpow₀, map_neg,
      map_mul, map_zpow₀, auxTwist_teichmuller, auxTwist_uniformizer, teichmullerToClosure_apply]
  obtain ⟨σ, hσ, hne⟩ := exists_mem_localAbsoluteUpperRamificationGroup_apply_ne p
    (Fact.out : Irreducible π) hpb hc hy0 hv
  refine ⟨σ, hσ, fun hτ hfix ↦ hne ?_⟩
  -- an element of Γ₁ fixing x fixes x_μ, x′, y′ and `y`
  have h3 := (hstab _ hτ).1 (by
    change auxAction π P M _ hτ _ = _
    rw [map_mul, map_pow, map_natCast, ← dualApply_lTensorHom, hfix])
  replace h3 : auxAction π P M (auxTwistConj π P σ) hτ
      (auxCoeffMk π P M (WittVector.pPowTeichmuller p (M + 1) y) (pPowTeichmuller_mem_lifting hy)) =
      auxCoeffMk π P M (WittVector.pPowTeichmuller p (M + 1) y) (pPowTeichmuller_mem_lifting hy) :=
    h3
  rw [auxAction_auxCoeffMk, auxCoeffMk_eq_iff, WittVector.map_pPowTeichmuller,
    WittVector.pPowTeichmuller, WittVector.pPowTeichmuller, Nat.add_sub_cancel,
    WittVector.p_pow_mul_sub_p_pow_mul_mem_wittKer_succ_iff, WittVector.teichmuller_coeff_zero,
    WittVector.teichmuller_coeff_zero] at h3
  have h4 : galoisAut (auxTwistConj π P σ) (auxTwist π P ((auxTwist π P).symm y)) =
      auxTwist π P ((auxTwist π P).symm y) := by
    rw [RingEquiv.apply_symm_apply]
    exact h3
  rw [auxTwistConj_apply_auxTwist] at h4
  exact (auxTwist π P).injective h4

end ArtinSchreier

/-! ## The criterion at one index -/

section Criterion

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {p : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- Let the class x of X^c = `auxX π P M d c` modulo `𝔦` satisfy x − σx ≡ Ψ(t₁^(−b) G) modulo
coboundaries, with b = `P.breakIndex v0`, and let q v0 be an integer divisible by `p` unless the
extension of scalars of `𝔦` contains `G`. Then `𝔦` contains `ramificationIdeal d v0` if and only if
its extension of scalars contains `G`. If it does, then x − σx is a coboundary and Γ₁ fixes x. If
not, then `b` is an integer prime to `p` equal to ψ*(v0), and the Artin–Schreier step gives an
element of the upper ramification group of `K` of index ψ*(v0) with a conjugate that moves x. -/
private theorem ramificationIdeal_le_iff_of_equiv (π : 𝒪[K]) [Fact (Irreducible π)] (P : AuxData p)
    {M N0 : ℕ} (d : MagnusData K p N0) {C : ℕ} {v0 : RamificationIndexDomain} {δ : ℝ}
    {𝔦 : Ideal (magnusAlgebra p N0)} [𝔦.IsTwoSided] (h𝔦 : magnusLevelIdeal C (M + 1) 3 ≤ 𝔦)
    (hadm : IsAuxAdmissible P N0 C M (v0 : ℝ) δ) {c : magnusAlgebra p N0}
    (hc : WordSeries.constantCoeff c = 1)
    {G : WordSeries (MagnusLetter p N0) (WittVector p 𝓀[K])}
    (hx : levelExtend (finite_levelLetters C) h𝔦 (auxX π P M d c) -
        lTensorHom (auxFrob π P M) (levelExtend (finite_levelLetters C) h𝔦 (auxX π P M d c)) -
      auxReduce π P h𝔦 (auxMonomial (-P.breakIndex v0) G) ∈ auxCobound π P h𝔦)
    (hk : G ∉ extendIdeal d.hN 𝔦 → ∃ k : ℤ, (P.q : ℝ) * v0 = k ∧ (p : ℤ) ∣ k) :
    ramificationIdeal d v0 ≤ 𝔦 ↔ G ∈ extendIdeal d.hN 𝔦 := by
  refine ⟨fun hle ↦ ?_, fun hG ↦ ?_⟩
  · by_contra hG
    obtain ⟨k, hk, hpk⟩ := hk hG
    have hb : (v0 : ℝ) < P.breakIndex v0 := hadm.lt_breakIndex ⟨k, hk⟩
    have hb0 : 0 ≤ P.breakIndex v0 := by exact_mod_cast (hadm.v0_pos.trans hb).le
    obtain ⟨b, hbn⟩ := Int.eq_ofNat_of_zero_le hb0
    have hpb : ¬p ∣ b := fun h ↦ AuxData.not_dvd_breakIndex ⟨k, hk, hpk⟩
      (hbn ▸ Int.natCast_dvd_natCast.2 h)
    rw [hbn] at hx
    obtain ⟨σ, hσ, hne⟩ := exists_lTensorHom_auxAction_ne π P h𝔦 d.hN hG hpb hx
      (v := psiStarRID P v0 hadm.rstar_lt) (by
        rw [coe_psiStarRID, ← AuxData.breakIndex_eq_psiStar ⟨k, hk⟩, hbn, Int.cast_natCast])
    exact not_ramificationIdeal_le_of π P d h𝔦 hadm.rstar_lt hσ (hne _) hle
  · refine ramificationIdeal_le_of_forall_fixed π P d h𝔦 hc hadm.rstar_lt fun τ hτ ↦
      (stabilizer_eq_of_equiv π P h𝔦 (x' := 0) (g' := 0) hx ?_ ?_ hτ).2 (map_zero _)
    · rw [map_zero, map_zero, sub_zero, sub_zero]
      exact zero_mem _
    · rw [sub_zero]
      exact mem_auxNegligible_of_auxReduce_eq_zero π P h𝔦
        (auxReduce_auxMonomial_eq_zero π P h𝔦 d.hN _ hG)

variable {N0 : ℕ} (d : MagnusData K p N0) {C M : ℕ} {v0 : RamificationIndexDomain}
  {𝔦 : Ideal (magnusAlgebra p N0)} [𝔦.IsTwoSided]

/-- The criterion for the ramification ideal at one index. Let `𝔦` be a two-sided ideal above the
level ideal that contains the products of `ramificationIdeal d v0` and J, and whose extension of
scalars contains F_γ for every γ > v0, and let every p^s D_{an} with p^s a ≥ v0 lie in the extension
of scalars of `auxRamificationIdeal d C M v0`. Then `𝔦` contains `ramificationIdeal d v0` if and
only if its extension of scalars contains F_γ for the rational number γ equal to v0; for an
irrational v0 the condition is empty. Indeed for admissible auxiliary parameters the class x of X^c
satisfies x − σx ≡ Ψ(t₁^(−b) F′_γ) modulo coboundaries, with b = q v0 − m* and F′_γ the terms of
level `(C, M + 1)` of F_γ with n₂ > M − N* in the commutator terms, and F′_γ is congruent to F_γ
modulo the extension of scalars of `𝔦`. Here v0 > 0, the basis `d.α` is `traceBasis d.hN`, from
which the F_γ are built, and the uniformizer of the auxiliary construction is `d.π`
([Abrashkin 2010, §4.7][Abrashkin2010]). -/
theorem ramificationIdeal_le_iff_explicitGen_mem (hα : ⇑d.α = traceBasis d.hN)
    (hv0 : 0 < (v0 : ℝ)) (h𝔦 : magnusLevelIdeal C (M + 1) 3 ≤ 𝔦)
    (hS2 : ∀ (a : PrimeToPNat p) (s : ℕ) (n : ZMod N0), (v0 : ℝ) ≤ (p : ℝ) ^ s * ((a : ℕ) : ℝ) →
      p ^ s • D d.hN a n ∈ extendIdeal d.hN (auxRamificationIdeal d C M v0))
    (h𝔦B : ∀ a ∈ ramificationIdeal d v0, ∀ j ∈ WordSeries.filtration 1, a * j ∈ 𝔦 ∧ j * a ∈ 𝔦)
    (hIH : ∀ γ : ℚ, (v0 : ℝ) < γ → explicitGen d.hN γ ∈ extendIdeal d.hN 𝔦) :
    ramificationIdeal d v0 ≤ 𝔦 ↔
      ∀ γ : ℚ, (γ : ℝ) = v0 → explicitGen d.hN γ ∈ extendIdeal d.hN 𝔦 := by
  have : Fact (Irreducible d.π) := ⟨d.hπ⟩
  have hN0 : 0 < N0 := (neZero_N0 d.hN).pos
  obtain ⟨P, δ, hadm⟩ := exists_isAuxAdmissible p C M hv0 hN0
  have hx := auxXc_sub_frobenius_equiv_auxTop d.π P d h𝔦 rfl hα hS2 hadm h𝔦B hIH
  by_cases h : ∃ γ : ℚ, (γ : ℝ) = v0
  · obtain ⟨γ, hγ⟩ := h
    have hγ0 : γ ≠ 0 := by
      rintro rfl
      rw [Rat.cast_zero] at hγ
      exact hv0.ne hγ
    have hcut : explicitGenCutLevel d.hN C (M + 1) ((M : ℤ) - P.Nstar) γ ∈ extendIdeal d.hN 𝔦 ↔
        explicitGen d.hN γ ∈ extendIdeal d.hN 𝔦 := by
      rw [← explicitGenCut_mem_extendIdeal_iff_of_level d.hN h𝔦]
      have hsub := explicitGenCut_sub_explicitGen_mem_extendIdeal P d h𝔦 hS2 hadm h𝔦B hγ.ge
      exact ⟨fun h ↦ (sub_sub_cancel (explicitGenCut d.hN ((M : ℤ) - P.Nstar) γ)
          (explicitGen d.hN γ)) ▸ sub_mem h hsub,
        fun h ↦ (sub_add_cancel (explicitGenCut d.hN ((M : ℤ) - P.Nstar) γ)
          (explicitGen d.hN γ)) ▸ add_mem hsub h⟩
    rw [auxTop_eq P M d.hN C hγ] at hx
    rw [ramificationIdeal_le_iff_of_equiv d.π P d h𝔦 hadm (constantCoeff_auxC d.π P d) hx
      fun hG ↦ hγ ▸ exists_q_mul_eq_of_mem_auxValues (mem_auxValues_of_explicitGenCut_notMem d.hN
        h𝔦 hγ0 fun hF ↦ hG ((explicitGenCut_mem_extendIdeal_iff_of_level d.hN h𝔦 _ γ).1 hF)), hcut]
    exact ⟨fun h γ' hγ' ↦ Rat.cast_injective (hγ'.trans hγ.symm) ▸ h, fun h ↦ h γ hγ⟩
  · rw [auxTop_eq_zero P M d.hN C (not_exists.1 h),
      ← map_zero (auxMonomial (-P.breakIndex (v0 : ℝ)))] at hx
    rw [ramificationIdeal_le_iff_of_equiv d.π P d h𝔦 hadm (constantCoeff_auxC d.π P d) hx
      fun hG ↦ absurd (zero_mem _) hG]
    exact ⟨fun _ γ hγ ↦ absurd ⟨γ, hγ⟩ h, fun _ ↦ zero_mem _⟩

end Criterion

/-! ## The criterion modulo J² -/

section FiltrationTwo

section Generators

variable {p : ℕ} [hp : Fact p.Prime] {k : Type*} [Field k] [Finite k] [CharP k p] {N0 : ℕ}
  (hN : Nat.card k = p ^ N0)

/-- The coefficient of `D hN a n` at the letter `MagnusLetter.mk b r`. -/
private theorem coeff_of_mk_D (a b : PrimeToPNat p) (n : ZMod N0) (r : Fin N0) :
    WordSeries.coeff (FreeMonoid.of (MagnusLetter.mk b r)) (D hN a n) =
      if b = a then WittVector.frobenius^[n.val] (traceBasis hN r) else 0 := by
  rw [D_eq_sum, WordSeries.coeff_sum]
  by_cases hba : b = a
  · subst hba
    rw [ite_eq_left rfl, Finset.sum_eq_single r]
    · rw [WordSeries.coeff_C_mul, WordSeries.coeff_X, ite_eq_left rfl, mul_one]
    · intro r' _ hr'
      rw [WordSeries.coeff_C_mul, WordSeries.coeff_X, ite_eq_right fun h ↦
        hr' (MagnusLetter.mk_inj.1 (FreeMonoid.of_injective h)).2.symm, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ r) h
  · rw [ite_eq_right hba]
    exact Finset.sum_eq_zero fun r' _ ↦ by
      rw [WordSeries.coeff_C_mul, WordSeries.coeff_X, ite_eq_right fun h ↦
        hba (MagnusLetter.mk_inj.1 (FreeMonoid.of_injective h)).1, mul_zero]

/-- The coefficient of `D hN a n` at a word that is not a letter `MagnusLetter.mk b r` is `0`. -/
private theorem coeff_D_eq_zero (a : PrimeToPNat p) (n : ZMod N0)
    {w : FreeMonoid (MagnusLetter p N0)} (hw : ∀ b r, w ≠ FreeMonoid.of (MagnusLetter.mk b r)) :
    WordSeries.coeff w (D hN a n) = 0 := by
  rw [D_eq_sum, WordSeries.coeff_sum]
  exact Finset.sum_eq_zero fun r _ ↦ by
    rw [WordSeries.coeff_C_mul, WordSeries.coeff_X, ite_eq_right (hw a r), mul_zero]

/-- If the extension of scalars of an ideal contains W times the constant p^s a, for `a` prime to
`p`, then it contains `p ^ s • W`: the integer `a` is a unit of the Witt vectors. -/
private theorem nsmul_mem_of_C_mul_mem {ι : Type*} {𝔞 : Ideal (WordSeries ι ℤ_[p])}
    {W : WordSeries ι (WittVector p k)} {s : ℕ} (a : PrimeToPNat p)
    (h : WordSeries.C ((p : WittVector p k) ^ s * ((a : ℕ) : WittVector p k)) * W ∈
      extendIdeal hN 𝔞) : p ^ s • W ∈ extendIdeal hN 𝔞 := by
  have ha : IsUnit ((a : ℕ) : ℤ_[p]) := PadicInt.isUnit_iff.mpr
    (PadicInt.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr a.not_dvd))
  obtain ⟨u, hu⟩ : IsUnit ((a : ℕ) : WittVector p k) := by
    simpa using ha.map (algebraMap ℤ_[p] (WittVector p k))
  have h' := C_mul_mem_extendIdeal hN (↑u⁻¹ : WittVector p k) h
  rwa [← mul_assoc, ← map_mul, ← hu, mul_left_comm, Units.inv_mul, mul_one, ← Nat.cast_pow,
    map_natCast, ← nsmul_eq_mul] at h'

omit [Finite k] [CharP k p] in
/-- For `0 < n` and a power series `f` in t₁, the series t₁^n f G lies in `orderGE 1`. -/
private theorem C_single_mul_mul_map_C_mem_orderGE {ι : Type*} {n : ℤ} (hn : 0 < n)
    (f : PowerSeries (WittVector p k)) (G : WordSeries ι (WittVector p k)) :
    WordSeries.C (HahnSeries.single n 1 * HahnSeries.ofPowerSeries ℤ _ f) *
      WordSeries.map HahnSeries.C G ∈ orderGE 1 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = ((1 + m : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
  refine mem_orderGE.2 fun w ↦ ⟨PowerSeries.X ^ m * f * PowerSeries.C (WordSeries.coeff w G), ?_⟩
  rw [WordSeries.coeff_C_mul, WordSeries.coeff_map, ← HahnSeries.ofPowerSeries_X_pow,
    ← HahnSeries.ofPowerSeries_C, ← map_mul, ← map_mul, pow_add]
  ring_nf

open Classical in
/-- The sum of the linear terms p^s a D_{as} with a ≤ C, s ≤ M and p^s a = v0. There is at most one,
and none if v0 is irrational. Modulo J² it is the term F_γ with γ = v0, cut at level
`(C, M + 1)`. -/
def auxLinearTop (C M : ℕ) (v0 : ℝ) : WordSeries (MagnusLetter p N0) (WittVector p k) :=
  ∑ s ∈ Finset.range (M + 1), ∑ a ∈ (PrimeToPNat.finite_setOf_le p C).toFinset,
    if (p : ℝ) ^ s * ((a : ℕ) : ℝ) = v0 then fTerm1 hN ⟨a, s⟩ else 0

/-- For a rational number `γ` equal to v0, `auxLinearTop hN C M v0` is the sum of the linear terms
of level `(C, M + 1)` of F_γ. -/
theorem auxLinearTop_eq {C M : ℕ} {v0 : ℝ} {γ : ℚ} (hγ : (γ : ℝ) = v0) :
    auxLinearTop hN C M v0 =
      ∑ x ∈ (FTerm1.fiber p γ).filter (FTerm1.IsLevel C (M + 1)), fTerm1 hN x := by
  rw [auxLinearTop, ← Finset.sum_product', ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun x ↦ ⟨x.2, x.1⟩) (fun x ↦ (x.s, x.a)) (fun x hx ↦ ?_)
    (fun x hx ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
    obtain ⟨hs, ha⟩ := Finset.mem_product.1 hx1
    exact Finset.mem_filter.2 ⟨FTerm1.mem_fiber.2 (Rat.cast_injective (by
      rw [hγ, ← hx2]
      simp [FTerm1.value])), (PrimeToPNat.finite_setOf_le p C).mem_toFinset.1 ha,
      Finset.mem_range.1 hs⟩
  · obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 hx2.2,
      (PrimeToPNat.finite_setOf_le p C).mem_toFinset.2 hx2.1⟩, by
        rw [← hγ, ← FTerm1.mem_fiber.1 hx1]
        simp [FTerm1.value]⟩

/-- For an irrational v0, `auxLinearTop hN C M v0` is `0`. -/
theorem auxLinearTop_eq_zero {C M : ℕ} {v0 : ℝ} (h : ∀ γ : ℚ, (γ : ℝ) ≠ v0) :
    auxLinearTop hN C M v0 = 0 :=
  Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun a _ ↦ ite_eq_right_iff.2 fun h' ↦
    absurd (by push_cast; exact h') (h ((p : ℚ) ^ s * ((a : ℕ) : ℚ)))

end Generators

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {p : ℕ} [hp : Fact p.Prime] [CharP K p] (π : 𝒪[K]) [Fact (Irreducible π)] (P : AuxData p) {M : ℕ}
  {N0 : ℕ} (d : MagnusData K p N0) {C : ℕ} {v0 : RamificationIndexDomain} {δ : ℝ}
  {𝔦 : Ideal (magnusAlgebra p N0)} [𝔦.IsTwoSided] (h𝔦 : magnusLevelIdeal C (M + 1) 3 ≤ 𝔦)

/-- Modulo `𝔦`, the series ω_s is the sum over a ≤ C of the t₁^(−a q p^s) E_s(a, Θ*) D_{as}, when
`d.α` is the trace basis: the two have the same coefficients at the words of length less than `3` in
the letters of level at most `C`. -/
private theorem auxReduce_auxOmegaS (hα : ⇑d.α = traceBasis d.hN) (s : ℕ) :
    auxReduce π P h𝔦 (auxOmegaS P d.α s) =
      auxReduce π P h𝔦 (∑ a ∈ (PrimeToPNat.finite_setOf_le p C).toFinset,
        WordSeries.C (HahnSeries.single (-((a * P.q * p ^ s : ℕ) : ℤ)) 1 *
          auxExpand 𝓀[K] P (P.auxEs a s)) * WordSeries.map HahnSeries.C (D d.hN a s)) := by
  rw [auxReduce_apply, auxReduce_apply, levelExtend_apply (finite_levelLetters C) h𝔦,
    levelExtend_apply (finite_levelLetters C) h𝔦]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hw' := WordSeries.mem_levelWords.1
    ((WordSeries.finite_levelWords (finite_levelLetters C) 3).mem_toFinset.1 hw)
  rw [WordSeries.coeff_map, WordSeries.coeff_map]
  congr 2
  rw [WordSeries.coeff_sum]
  simp only [WordSeries.coeff_C_mul, WordSeries.coeff_map]
  rcases hwl : w.toList with _ | ⟨x, _ | ⟨y, l⟩⟩
  · rw [show w = 1 from FreeMonoid.ext hwl, coeff_one_auxOmegaS]
    exact (Finset.sum_eq_zero fun a _ ↦ by
      rw [coeff_D_eq_zero d.hN a _ fun b r ↦ (FreeMonoid.of_ne_one _).symm, map_zero,
        mul_zero]).symm
  · have hx : x ∈ levelLetters C := hw'.2 x (by rw [hwl]; exact List.mem_singleton_self x)
    rw [show w = FreeMonoid.of x from FreeMonoid.ext hwl]
    rcases x with ⟨b, r⟩ | ⟨⟨⟩⟩
    · have hb : (b : ℕ) ≤ C := hx
      rw [coeff_auxOmegaS_mk, Finset.sum_eq_single_of_mem b
        ((PrimeToPNat.finite_setOf_le p C).mem_toFinset.2 hb) fun a _ hab ↦ by
          rw [coeff_of_mk_D, ite_eq_right fun h ↦ hab h.symm, map_zero, mul_zero],
        coeff_of_mk_D, ite_eq_left rfl, congrFun hα r, iterate_frobenius_eq_iterate_val d.hN s,
        mul_comm]
    · rw [coeff_auxOmegaS_zero]
      exact (Finset.sum_eq_zero fun a _ ↦ by
        rw [coeff_D_eq_zero d.hN a _ fun b r h ↦ Sum.inr_ne_inl (FreeMonoid.of_injective h),
          map_zero, mul_zero]).symm
  · rw [coeff_auxOmegaS_of_two_le P d.α s (by rw [hwl]; simp)]
    exact (Finset.sum_eq_zero fun a _ ↦ by
      rw [coeff_D_eq_zero d.hN a _ fun b r h ↦ by simp [h] at hwl, map_zero, mul_zero]).symm

open Classical in
/-- The term t₁^(−a q p^s) E_s(a, Θ*) D_{as} with a ≤ C is equivalent to t₁^(−b) p^s a D_{as}, with
b = q v0 − m*, if p^s a = v0, and to `0` otherwise, when J² lies in `𝔦` and the extension of scalars
of `𝔦` contains F_γ for γ > v0. Indeed E_s(a, Θ*) = p^s a Θ* + p^s Θ*² g(Θ*), which gives the terms
t₁^(m* − a q p^s) p^s a D_{as} and t₁^(2m* − a q p^s) g(Θ*) p^s D_{as}. If p^s a > v0, then the
extension of scalars of `𝔦` contains p^s a D_{as}, which is F_γ modulo J² for γ = p^s a. If p^s a ≤
v0, then 2m* − a q p^s is positive, and so is m* − a q p^s if p^s a < v0
([Abrashkin 2010, §4.5][Abrashkin2010]). -/
private theorem linearTerm_sub_auxMonomial_mem (hadm : IsAuxAdmissible P N0 C M (v0 : ℝ) δ)
    (h2 : WordSeries.filtration 2 ≤ 𝔦)
    (hIH : ∀ γ : ℚ, (v0 : ℝ) < γ → explicitGen d.hN γ ∈ extendIdeal d.hN 𝔦)
    {a : PrimeToPNat p} (ha : (a : ℕ) ≤ C) (s : ℕ) :
    WordSeries.C (HahnSeries.single (-((a * P.q * p ^ s : ℕ) : ℤ)) 1 *
        auxExpand 𝓀[K] P (P.auxEs a s)) * WordSeries.map HahnSeries.C (D d.hN a s) -
      auxMonomial (-P.breakIndex v0)
        (if (p : ℝ) ^ s * ((a : ℕ) : ℝ) = v0 then fTerm1 d.hN ⟨a, s⟩ else 0) ∈
      auxNegligible π P h𝔦 := by
  obtain ⟨g, hg⟩ := exists_auxExpand_auxEs_eq (k := 𝓀[K]) P a s
  obtain ⟨e, he⟩ : ∃ e : ℤ, e = ((a * P.q * p ^ s : ℕ) : ℤ) := ⟨_, rfl⟩
  have her : (e : ℝ) = ((a : ℕ) : ℝ) * P.q * (p : ℝ) ^ s := by
    rw [he]
    push_cast
    ring
  rw [← he]
  have hf : fTerm1 d.hN ⟨a, s⟩ = WordSeries.C ((p : WittVector p 𝓀[K]) ^ s *
      ((a : ℕ) : WittVector p 𝓀[K])) * D d.hN a s := rfl
  have e1 : HahnSeries.single (-(e - P.mstar)) (1 : WittVector p 𝓀[K]) =
      HahnSeries.single (-e) 1 * HahnSeries.single (P.mstar : ℤ) 1 := by
    rw [HahnSeries.single_mul_single, one_mul, neg_sub, sub_eq_neg_add]
  have e2 : HahnSeries.single (-e + 2 * P.mstar) (1 : WittVector p 𝓀[K]) =
      HahnSeries.single (-e) 1 * HahnSeries.single (2 * P.mstar : ℤ) 1 := by
    rw [HahnSeries.single_mul_single, one_mul]
  have key : WordSeries.C (HahnSeries.single (-e) 1 * auxExpand 𝓀[K] P (P.auxEs a s)) *
        WordSeries.map HahnSeries.C (D d.hN a s) -
      auxMonomial (-(e - P.mstar)) (fTerm1 d.hN ⟨a, s⟩) =
      WordSeries.C (HahnSeries.single (-e + 2 * P.mstar) 1 * auxExpand 𝓀[K] P g) *
        WordSeries.map HahnSeries.C (p ^ s • D d.hN a s) := by
    have hm (n : ℕ) (W : WordSeries (MagnusLetter p N0) (WittVector p 𝓀[K])) :
        WordSeries.map HahnSeries.C ((n : WordSeries (MagnusLetter p N0)
          (WittVector p 𝓀[K])) * W) = WordSeries.C (n : (WittVector p 𝓀[K])⸨X⸩) *
            WordSeries.map HahnSeries.C W := by
      rw [map_mul, map_natCast, map_natCast]
    rw [hf, auxMonomial_apply, ← Nat.cast_pow, ← Nat.cast_mul, map_natCast, nsmul_eq_mul, hm, hm,
      ← mul_assoc, ← mul_assoc, ← sub_mul, ← map_mul, ← map_mul, ← map_sub, hg, e1, e2]
    congr 2
    ring
  have hgt (h : (v0 : ℝ) < (p : ℝ) ^ s * ((a : ℕ) : ℝ)) :
      fTerm1 d.hN ⟨a, s⟩ ∈ extendIdeal d.hN 𝔦 := by
    have h' := sub_mem (hIH ((p : ℚ) ^ s * ((a : ℕ) : ℚ)) (by push_cast; exact h))
      (filtration_le_extendIdeal d.hN h2
        (explicitGen_sub_mem_filtration_two d.hN (a := a) (s := s) rfl))
    rwa [sub_sub_cancel] at h'
  have hT2 : WordSeries.C (HahnSeries.single (-e + 2 * P.mstar) 1 * auxExpand 𝓀[K] P g) *
      WordSeries.map HahnSeries.C (p ^ s • D d.hN a s) ∈ auxNegligible π P h𝔦 := by
    by_cases h : 0 < -e + 2 * (P.mstar : ℤ)
    · exact orderGE_one_le_auxNegligible π P h𝔦 (by
        rw [auxExpand_apply]
        exact C_single_mul_mul_map_C_mem_orderGE h _ _)
    · have h' : -((a : ℕ) : ℝ) * (p : ℝ) ^ (s : ℤ) * P.q + (2 : ℕ) * P.mstar ≤ 0 := by
        have : ((-e + 2 * P.mstar : ℤ) : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 h
        push_cast at this
        rw [zpow_natCast]
        push_cast
        linarith
      have h1 := hadm.lt_of_exponent_nonpos le_rfl h'
      rw [zpow_natCast] at h1
      exact mem_auxNegligible_of_auxReduce_eq_zero π P h𝔦
        (auxReduce_C_mul_map_C_eq_zero π P h𝔦 d.hN _ (nsmul_mem_of_C_mul_mem d.hN a (hgt h1)))
  have hT1 : auxMonomial (-(e - P.mstar)) (fTerm1 d.hN ⟨a, s⟩) -
      auxMonomial (-P.breakIndex v0)
        (if (p : ℝ) ^ s * ((a : ℕ) : ℝ) = v0 then fTerm1 d.hN ⟨a, s⟩ else 0) ∈
      auxNegligible π P h𝔦 := by
    rcases lt_trichotomy ((p : ℝ) ^ s * ((a : ℕ) : ℝ)) v0 with h | h | h
    · rw [ite_eq_right h.ne, map_zero, sub_zero]
      refine orderGE_one_le_auxNegligible π P h𝔦 (auxMonomial_mem_orderGE ?_ _)
      have h3 := hadm.lt_exponent a.coe_pos ha (s := (s : ℤ)) (by rwa [zpow_natCast])
      rw [zpow_natCast] at h3
      have h4 : (0 : ℝ) ≤ C * (p : ℝ) ^ M := by positivity
      have h5 : (e : ℝ) < P.mstar := by
        rw [her]
        linarith
      have h6 : e < (P.mstar : ℤ) := by exact_mod_cast h5
      omega
    · rw [ite_eq_left h, AuxData.breakIndex_eq (k := e) (by rw [← h, her]; ring), sub_self]
      exact zero_mem _
    · rw [ite_eq_right h.ne', map_zero, sub_zero]
      exact mem_auxNegligible_of_auxReduce_eq_zero π P h𝔦
        (auxReduce_auxMonomial_eq_zero π P h𝔦 d.hN _ (hgt h))
  have h := add_mem hT1 hT2
  rwa [← key, sub_add_sub_cancel'] at h

/-- The equation of X modulo J²: when `𝔦` contains J² and the extension of scalars of `𝔦` contains
F_γ for γ > v0, the class x of X = `auxX π P M d 1` modulo `𝔦` satisfies x − σx ≡ Ψ(t₁^(−b) G)
modulo coboundaries, with b = q v0 − m* and G = `auxLinearTop d.hN C M v0`, for admissible auxiliary
parameters, the uniformizer `d.π` and the trace basis as `d.α`. Indeed x − σx = Ψ(ω), as the
products in the equation of X lie in J²; ω is the sum of the σ_𝓛^(M−s) ω_s, each equivalent to ω_s,
and the terms of ω_s are those of the preceding lemma
([Abrashkin 2010, §§4.4–4.5][Abrashkin2010]). -/
theorem auxX_one_sub_frobenius_equiv_auxLinearTop (hd : d.π = π) (hα : ⇑d.α = traceBasis d.hN)
    (hadm : IsAuxAdmissible P N0 C M (v0 : ℝ) δ) (h2 : WordSeries.filtration 2 ≤ 𝔦)
    (hIH : ∀ γ : ℚ, (v0 : ℝ) < γ → explicitGen d.hN γ ∈ extendIdeal d.hN 𝔦) :
    levelExtend (finite_levelLetters C) h𝔦 (auxX π P M d 1) -
        lTensorHom (auxFrob π P M) (levelExtend (finite_levelLetters C) h𝔦 (auxX π P M d 1)) -
      auxReduce π P h𝔦 (auxMonomial (-P.breakIndex v0) (auxLinearTop d.hN C M v0)) ∈
      auxCobound π P h𝔦 := by
  rw [auxLinearTop]
  have hX : WordSeries.constantCoeff (auxX π P M d 1) = 0 := constantCoeff_auxX π P d (map_one _)
  have h0 {y : WordSeries (MagnusLetter p N0) (auxCoeff π P M)}
      (hy : y ∈ WordSeries.filtration 2) : levelExtend (finite_levelLetters C) h𝔦 y = 0 := by
    rw [levelExtend_apply (finite_levelLetters C) h𝔦]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hw : w.toList.length < 2
    · rw [(WordSeries.mem_filtration y 2).1 hy w hw, TensorProduct.tmul_zero]
    · rw [Ideal.Quotient.eq_zero_iff_mem.2
        (h2 (WordSeries.monomial_mem_filtration w 1 (not_lt.1 hw))), TensorProduct.zero_tmul]
  have h1 : levelExtend (finite_levelLetters C) h𝔦 (auxX π P M d 1) -
      lTensorHom (auxFrob π P M) (levelExtend (finite_levelLetters C) h𝔦 (auxX π P M d 1)) =
      auxReduce π P h𝔦 (auxOmega P M d.α d.α₀) := by
    rw [levelExtend_map (finite_levelLetters C) h𝔦, ← map_sub,
      sub_eq_of_mul_one_add_eq (auxX_equation π P d 1), auxReduce_apply,
      map_auxLaurent_auxOmega π P d hd hadm.dvd_Nstar, add_sub_assoc, map_add, add_eq_left]
    refine h0 (sub_mem (WordSeries.mul_mem_filtration (m := 1) (n := 1) ?_ ?_)
      (WordSeries.mul_mem_filtration (m := 1) (n := 1) ?_ ?_)) <;>
      rw [WordSeries.mem_filtration_one_iff]
    · rw [map_sub, constantCoeff_auxFrobE, map_one, sub_self]
    · rw [WordSeries.constantCoeff_map, hX, map_zero]
    · exact hX
    · rw [map_sub, constantCoeff_auxTwistE, map_one, sub_self]
  rw [h1, ← map_sub]
  refine (mem_auxNegligible π P h𝔦).1 ?_
  rw [auxOmega_eq_sum, map_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun s _ ↦ ?_
  have h := add_mem (add_mem (neg_mem (sub_iterate_mem_auxNegligible π P h𝔦 (auxOmegaS P d.α s)
    (M - s))) (mem_auxNegligible_of_auxReduce_eq_zero π P h𝔦 (sub_eq_zero.2
      (auxReduce_auxOmegaS π P d h𝔦 hα s) ▸ map_sub (auxReduce π P h𝔦) _ _)))
    (sum_mem fun a ha ↦ linearTerm_sub_auxMonomial_mem π P d h𝔦 hadm h2 hIH
      ((PrimeToPNat.finite_setOf_le p C).mem_toFinset.1 ha) s)
  rw [Finset.sum_sub_distrib, ← map_sum] at h
  convert h using 1
  abel

/-- The criterion for the ramification ideal at one index, modulo J². Let `𝔦` be a two-sided ideal
above the level ideal and J² whose extension of scalars contains F_γ for every γ > v0. Then `𝔦`
contains `ramificationIdeal d v0` if and only if its extension of scalars contains F_γ for the
rational number γ equal to v0; for an irrational v0 the condition is empty. Indeed for admissible
auxiliary parameters the class x of X satisfies x − σx ≡ Ψ(t₁^(−b) G) modulo coboundaries, with b =
q v0 − m* and G the linear term of level `(C, M + 1)` of F_γ, to which F_γ is congruent modulo the
extension of scalars of `𝔦`. Here v0 > 0, the basis `d.α` is `traceBasis d.hN`, from which the F_γ
are built, and the uniformizer of the auxiliary construction is `d.π`
([Abrashkin 2010, Prop. 4.2][Abrashkin2010]). -/
theorem ramificationIdeal_le_iff_explicitGen_mem_of_filtration_two
    (hα : ⇑d.α = traceBasis d.hN) (hv0 : 0 < (v0 : ℝ)) (h𝔦 : magnusLevelIdeal C (M + 1) 3 ≤ 𝔦)
    (h2 : WordSeries.filtration 2 ≤ 𝔦)
    (hIH : ∀ γ : ℚ, (v0 : ℝ) < γ → explicitGen d.hN γ ∈ extendIdeal d.hN 𝔦) :
    ramificationIdeal d v0 ≤ 𝔦 ↔
      ∀ γ : ℚ, (γ : ℝ) = v0 → explicitGen d.hN γ ∈ extendIdeal d.hN 𝔦 := by
  have : Fact (Irreducible d.π) := ⟨d.hπ⟩
  obtain ⟨P, δ, hadm⟩ := exists_isAuxAdmissible p C M hv0 (neZero_N0 d.hN).pos
  have hx := auxX_one_sub_frobenius_equiv_auxLinearTop d.π P d h𝔦 rfl hα hadm h2 hIH
  by_cases h : ∃ γ : ℚ, (γ : ℝ) = v0
  · obtain ⟨γ, hγ⟩ := h
    have hγ0 : γ ≠ 0 := by
      rintro rfl
      rw [Rat.cast_zero] at hγ
      exact hv0.ne hγ
    have hmem : auxLinearTop d.hN C M (v0 : ℝ) ∈ extendIdeal d.hN 𝔦 ↔
        explicitGen d.hN γ ∈ extendIdeal d.hN 𝔦 := by
      rw [explicitGen_mem_extendIdeal_iff_of_level d.hN h𝔦 γ, auxLinearTop_eq d.hN hγ]
      have hsub := filtration_le_extendIdeal d.hN h2
        (explicitGenOf_sub_mem_filtration_two d.hN
          ((FTerm1.fiber p γ).filter (FTerm1.IsLevel C (M + 1)))
          ((FTerm2.fiber p γ).filter (FTerm2.IsLevel C (M + 1)))
          ((FTerm3.fiber p γ).filter (FTerm3.IsLevel C (M + 1))))
      rw [explicitGenLevel, ite_eq_right hγ0]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have h' := add_mem hsub h
        rwa [sub_add_cancel] at h'
      · have h' := sub_mem h hsub
        rwa [sub_sub_cancel] at h'
    have hk (hG : auxLinearTop d.hN C M (v0 : ℝ) ∉ extendIdeal d.hN 𝔦) :
        ∃ k : ℤ, (P.q : ℝ) * v0 = k ∧ (p : ℤ) ∣ k := by
      obtain ⟨x, hx⟩ : ((FTerm1.fiber p γ).filter (FTerm1.IsLevel C (M + 1))).Nonempty :=
        Finset.ne_empty_iff_nonempty.1 fun he ↦ hG (by
          rw [auxLinearTop_eq d.hN hγ, he, Finset.sum_empty]
          exact zero_mem _)
      have hq := P.q_mul_value1_eq x
      rwa [FTerm1.mem_fiber.1 (Finset.mem_filter.1 hx).1, hγ] at hq
    rw [ramificationIdeal_le_iff_of_equiv d.π P d h𝔦 hadm (map_one _) hx hk, hmem]
    exact ⟨fun h γ' hγ' ↦ Rat.cast_injective (hγ'.trans hγ.symm) ▸ h, fun h ↦ h γ hγ⟩
  · rw [auxLinearTop_eq_zero d.hN (not_exists.1 h)] at hx
    rw [ramificationIdeal_le_iff_of_equiv d.π P d h𝔦 hadm (map_one _) hx
      fun hG ↦ absurd (zero_mem _) hG]
    exact ⟨fun _ γ hγ ↦ absurd ⟨γ, hγ⟩ h, fun _ ↦ zero_mem _⟩

end FiltrationTwo

/-! ## The identification at one index -/

section Identification

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {p : ℕ} [hp : Fact p.Prime] [CharP K p] {N0 : ℕ} (d : MagnusData K p N0)

/-- A two-sided ideal above a level ideal that contains `ramificationIdeal d v` contains
`ramificationIdeal d w` for `v ≤ w`: the upper ramification groups decrease. -/
private theorem ramificationIdeal_le_of_le {C M n : ℕ} {𝔦 : Ideal (magnusAlgebra p N0)}
    [𝔦.IsTwoSided] (h𝔦 : magnusLevelIdeal C M n ≤ 𝔦) {v w : RamificationIndexDomain} (hvw : v ≤ w)
    (h : ramificationIdeal d v ≤ 𝔦) : ramificationIdeal d w ≤ 𝔦 :=
  (ramificationIdeal_le_iff_le_magnusKer d h𝔦).2
    ((localAbsoluteUpperRamificationGroup_antitone K hvw).trans
      ((ramificationIdeal_le_iff_le_magnusKer d h𝔦).1 h))

/-- The identification at v0 from the criterion at v0. Let `𝔏` be a two-sided ideal above a level
ideal, and let the criterion at v0 hold for the two-sided ideals `𝔦` above `𝔏` that contain
`ramificationIdeal d v0` or `explicitIdeal d.hN v0` and whose extension of scalars contains F_γ for
every γ > v0. If the ramification ideal and the explicit ideal agree modulo `𝔏` at every index above
v0, then they agree modulo `𝔏` at v0. Indeed the criterion for `explicitIdeal d.hN v0 ⊔ 𝔏` gives one
inclusion; for the other, the extension of scalars of `ramificationIdeal d v0 ⊔ 𝔏` contains F_γ for
γ > v0, as this ideal contains the ramification ideal of index γ, and for γ = v0 by the
criterion. -/
private theorem sup_eq_sup_of_criterion {C M n : ℕ} {𝔏 : Ideal (magnusAlgebra p N0)}
    [𝔏.IsTwoSided] (h𝔏 : magnusLevelIdeal C M n ≤ 𝔏) {v0 : RamificationIndexDomain}
    (hcrit : ∀ (𝔦 : Ideal (magnusAlgebra p N0)) [𝔦.IsTwoSided], 𝔏 ≤ 𝔦 →
      (ramificationIdeal d v0 ≤ 𝔦 ∨ explicitIdeal d.hN v0 ≤ 𝔦) →
      (∀ γ : ℚ, (v0 : ℝ) < γ → explicitGen d.hN γ ∈ extendIdeal d.hN 𝔦) →
      (ramificationIdeal d v0 ≤ 𝔦 ↔
        ∀ γ : ℚ, (γ : ℝ) = v0 → explicitGen d.hN γ ∈ extendIdeal d.hN 𝔦))
    (hIH : ∀ w : RamificationIndexDomain, (v0 : ℝ) < w →
      ramificationIdeal d w ⊔ 𝔏 = explicitIdeal d.hN w ⊔ 𝔏) :
    ramificationIdeal d v0 ⊔ 𝔏 = explicitIdeal d.hN v0 ⊔ 𝔏 := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
  · exact (hcrit _ le_sup_right (.inr le_sup_left) fun γ hγ ↦ extendIdeal_mono d.hN le_sup_left
      (explicitGen_mem_extendIdeal d.hN hγ.le)).2 fun γ hγ ↦ extendIdeal_mono d.hN le_sup_left
        (explicitGen_mem_extendIdeal d.hN hγ.ge)
  · have hgt (γ : ℚ) (hγ : (v0 : ℝ) < γ) :
        explicitGen d.hN γ ∈ extendIdeal d.hN (ramificationIdeal d v0 ⊔ 𝔏) := by
      have hw : (γ : ℝ) ∈ Set.Ici (-1 : ℝ) :=
        Set.mem_Ici.2 ((Set.mem_Ici.1 v0.property).trans hγ.le)
      refine extendIdeal_mono d.hN (le_sup_left.trans ((hIH ⟨γ, hw⟩ hγ).ge.trans
        (sup_le ?_ le_sup_right))) (explicitGen_mem_extendIdeal d.hN le_rfl)
      exact ramificationIdeal_le_of_le d (h𝔏.trans le_sup_right) (Subtype.mk_le_mk.2 hγ.le)
        le_sup_left
    refine (explicitIdeal_le_iff_of_level d.hN (h𝔏.trans le_sup_right)).2 fun γ hγ ↦ ?_
    rcases hγ.lt_or_eq with h | h
    · exact hgt γ h
    · exact (hcrit _ le_sup_right (.inl le_sup_left) hgt).1 le_sup_left γ h.symm

variable {C M : ℕ} {v0 : RamificationIndexDomain}

/-- The identification of the ramification ideal at one index, modulo the level ideal: if the
ramification ideal and the explicit ideal agree modulo `magnusLevelIdeal C (M + 1) 3` at every index
above v0 > 0, and modulo J² and that ideal at v0, then they agree modulo
`magnusLevelIdeal C (M + 1) 3` at v0. The basis `d.α` is `traceBasis d.hN`, from which the explicit
ideal is built, and the uniformizer of the auxiliary construction is `d.π`
([Abrashkin 2010, §4.7][Abrashkin2010]). -/
theorem ramificationIdeal_sup_eq_explicitIdeal_sup (hα : ⇑d.α = traceBasis d.hN)
    (hv0 : 0 < (v0 : ℝ))
    (hS2level : ramificationIdeal d v0 ⊔ (WordSeries.filtration 2 ⊔ magnusLevelIdeal C (M + 1) 3) =
      explicitIdeal d.hN v0 ⊔ (WordSeries.filtration 2 ⊔ magnusLevelIdeal C (M + 1) 3))
    (hIH : ∀ w : RamificationIndexDomain, (v0 : ℝ) < w →
      ramificationIdeal d w ⊔ magnusLevelIdeal C (M + 1) 3 =
        explicitIdeal d.hN w ⊔ magnusLevelIdeal C (M + 1) 3) :
    ramificationIdeal d v0 ⊔ magnusLevelIdeal C (M + 1) 3 =
      explicitIdeal d.hN v0 ⊔ magnusLevelIdeal C (M + 1) 3 := by
  /- By `hS2level` the ideal `auxRamificationIdeal d C M v0` is the sum of the explicit ideal, of J²
  and of the level ideal, and the extension of scalars of the sum of the first two contains
  p^s D_{an} for p^s a ≥ v0. -/
  have hS2 (a : PrimeToPNat p) (s : ℕ) (n : ZMod N0) (h : (v0 : ℝ) ≤ (p : ℝ) ^ s * ((a : ℕ) : ℝ)) :
      p ^ s • D d.hN a n ∈ extendIdeal d.hN (auxRamificationIdeal d C M v0) := by
    have h1 := extendIdeal_mono d.hN (sup_le le_sup_left (le_sup_left.trans le_sup_right) :
      explicitIdeal d.hN v0 ⊔ WordSeries.filtration 2 ≤ explicitIdeal d.hN v0 ⊔
        (WordSeries.filtration 2 ⊔ magnusLevelIdeal C (M + 1) 3)) (C_p_pow_mul_D_mem d.hN h n)
    rwa [← Nat.cast_pow, map_natCast, ← nsmul_eq_mul, ← hS2level] at h1
  refine sup_eq_sup_of_criterion d le_rfl (fun 𝔦 _ h𝔏 hor hgt ↦
    ramificationIdeal_le_iff_explicitGen_mem d hα hv0 h𝔏 hS2 (fun a ha j hj ↦ ?_) hgt) hIH
  /- The products of `ramificationIdeal d v0` and J depend only on the sum of this ideal and J²,
  modulo J³: by `hS2level` they lie in the products of `explicitIdeal d.hN v0` and J, in J³ and in
  the level ideal, hence in every `𝔦` above the level ideal that contains
  `explicitIdeal d.hN v0`. -/
  rcases hor with h | h
  · exact ⟨Ideal.mul_mem_right _ _ (h ha), Ideal.mul_mem_left _ _ (h ha)⟩
  · obtain ⟨e, he, f', hf', rfl⟩ := Submodule.mem_sup.1
      (hS2level ▸ (le_sup_left : ramificationIdeal d v0 ≤ _) ha)
    obtain ⟨f, hf, l, hl, rfl⟩ := Submodule.mem_sup.1 hf'
    have h3 : WordSeries.filtration 3 ≤ 𝔦 := (WordSeries.filtration_le_levelIdeal _ _ 3).trans h𝔏
    refine ⟨?_, ?_⟩
    · rw [add_mul, add_mul]
      exact add_mem (Ideal.mul_mem_right _ _ (h he)) (add_mem
        (h3 (WordSeries.mul_mem_filtration (m := 2) (n := 1) hf hj))
        (Ideal.mul_mem_right _ _ (h𝔏 hl)))
    · rw [mul_add, mul_add]
      exact add_mem (Ideal.mul_mem_left _ _ (h he)) (add_mem
        (h3 (WordSeries.mul_mem_filtration (m := 1) (n := 2) hj hf))
        (Ideal.mul_mem_left _ _ (h𝔏 hl)))

/-- The identification of the ramification ideal at one index, modulo J² and the level ideal: if the
ramification ideal and the explicit ideal agree modulo J² and `magnusLevelIdeal C (M + 1) 3` at
every index above v0 > 0, then they agree modulo these ideals at v0. The basis `d.α` is
`traceBasis d.hN`, from which the explicit ideal is built, and the uniformizer of the auxiliary
construction is `d.π` ([Abrashkin 2010, Prop. 4.2][Abrashkin2010]). -/
theorem ramificationIdeal_sup_eq_explicitIdeal_sup_of_filtration_two
    (hα : ⇑d.α = traceBasis d.hN) (hv0 : 0 < (v0 : ℝ))
    (hIH : ∀ w : RamificationIndexDomain, (v0 : ℝ) < w →
      ramificationIdeal d w ⊔ (WordSeries.filtration 2 ⊔ magnusLevelIdeal C (M + 1) 3) =
        explicitIdeal d.hN w ⊔ (WordSeries.filtration 2 ⊔ magnusLevelIdeal C (M + 1) 3)) :
    ramificationIdeal d v0 ⊔ (WordSeries.filtration 2 ⊔ magnusLevelIdeal C (M + 1) 3) =
      explicitIdeal d.hN v0 ⊔ (WordSeries.filtration 2 ⊔ magnusLevelIdeal C (M + 1) 3) :=
  sup_eq_sup_of_criterion d le_sup_right (fun _ _ h𝔏 _ hgt ↦
    ramificationIdeal_le_iff_explicitGen_mem_of_filtration_two d hα hv0 (le_sup_right.trans h𝔏)
      (le_sup_left.trans h𝔏) hgt) hIH

end Identification

end LocalFieldReconstruction
