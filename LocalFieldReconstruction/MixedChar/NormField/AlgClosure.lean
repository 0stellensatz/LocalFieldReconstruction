module

public import Mathlib
public import LocalFieldReconstruction.MixedChar.NormField.GaloisEquiv

/-!
# The algebraic closure of the field of norms inside the tilt field

Let `D : LocalFieldReconstruction.MixedChar.NormFieldData K p` be an upper tower of `K`, with field
of norms `D.normField ⊤`, a subfield of the algebraically closed tilt field `tiltField p ℂ_[p]`.
This file studies the algebraic closure `D.algClosure` of `D.normField ⊤` inside the tilt field, a
model of `AlgebraicClosure (D.normField ⊤)` on which the absolute Galois group of `K` acts.

Its elements are the `z` with `z ^ p ^ m` in the union `D.normFieldUnion` of the fields of norms,
a separable closure of `D.normField ⊤`; so it is dense in the tilt field and its own perfect
closure there. An isomorphism `D.algClosureEquiv` of `AlgebraicClosure (D.normField ⊤)` with it
extends the isomorphism `IsSepClosure.equiv` of `SeparableClosure (D.normField ⊤)` with the union.
The Galois action of `K` on the tilt field preserves `D.algClosure`, and transported along
`D.algClosureEquiv` it is a faithful action `D.algClosureAct` on
`AlgebraicClosure (D.normField ⊤)`, which on the group `⨅ n, D.H n` of the tower is the action of
`Field.absoluteGaloisGroup (D.normField ⊤)` through `D.galoisNormEquiv`. Hence the latter acts
isometrically, and an element of `AlgebraicClosure (D.normField ⊤)` has norm at most `1` in the
tilt field exactly when it is a root of a monic polynomial over `D.normField ⊤` with coefficients
of norm at most `1`. Finally the orbit maps of the absolute Galois group of `K` on the tilt field
are continuous, so that the action on `D.algClosure` embeds the absolute Galois group of `K` as a
closed subspace of the space of maps from `D.algClosure` to the tilt field.

## Main definitions

* `LocalFieldReconstruction.MixedChar.NormFieldData.algClosure`: the algebraic closure of the
  field of norms of `⊤` in the tilt field.
* `LocalFieldReconstruction.MixedChar.NormFieldData.algClosureEquiv`: its isomorphism with
  `AlgebraicClosure (D.normField ⊤)`, extending `IsSepClosure.equiv`.
* `LocalFieldReconstruction.MixedChar.NormFieldData.algClosureAct`: the action of the absolute
  Galois group of `K` on `AlgebraicClosure (D.normField ⊤)`.

## Main statements

* `LocalFieldReconstruction.MixedChar.NormFieldData.mem_algClosure_iff_exists_pow_mem`:
  `D.algClosure` is the perfect closure of the union of the fields of norms;
  `LocalFieldReconstruction.MixedChar.NormFieldData.dense_perfectClosure_algClosure`: it is dense.
* `LocalFieldReconstruction.MixedChar.NormFieldData.algClosureEquiv_coe`: `D.algClosureEquiv`
  extends `IsSepClosure.equiv`.
* `LocalFieldReconstruction.MixedChar.NormFieldData.coe_algClosureEquiv_algClosureAct`,
  `LocalFieldReconstruction.MixedChar.NormFieldData.algClosureAct_injective`: the action
  `D.algClosureAct` is the Galois action on the tilt field, and is faithful.
* `LocalFieldReconstruction.MixedChar.NormFieldData.algClosureAct_apply_eq_galoisAut`: on
  `⨅ n, D.H n` it is the action through `D.galoisNormEquiv`.
* `LocalFieldReconstruction.MixedChar.NormFieldData.norm_algClosureEquiv_le_one_iff`: the closed
  unit ball, by integrality over the closed unit ball of `D.normField ⊤`.
* `LocalFieldReconstruction.MixedChar.NormFieldData.continuous_tiltGalois_apply`,
  `LocalFieldReconstruction.MixedChar.NormFieldData.isClosedEmbedding_tiltGalois_algClosure`:
  continuity of the orbit maps, and the closed embedding of the absolute Galois group of `K`.

## Implementation notes

* The steps that need no field of norms are proved for a separable closure `S` of a field `F`
  inside an algebraically closed field `C`
  (`LocalFieldReconstruction.MixedChar.algClosureEquivOfSepClosure`,
  `LocalFieldReconstruction.MixedChar.algClosureConj`) or for an embedding of
  `AlgebraicClosure F` into an ultrametric normed field
  (`LocalFieldReconstruction.MixedChar.norm_le_one_iff_exists_monic`), and specialised: instance
  search on the subfield `D.normField ⊤` of the tilt field is slow, and the algebra structure of
  `D.algClosure` over it is supplied directly.
* `D.algClosureEquiv` is chosen, by `Classical.choose`, from
  `LocalFieldReconstruction.MixedChar.exists_algEquiv_algebraicClosure`, whose witness is
  `IsAlgClosure.equivOfEquiv` applied to `IsSepClosure.equiv`; it is noncanonical, and all that is
  known of it is that it extends `IsSepClosure.equiv`
  (`LocalFieldReconstruction.MixedChar.algClosureEquivOfSepClosure_coe`,
  `LocalFieldReconstruction.MixedChar.NormFieldData.algClosureEquiv_coe`).
* Two ring homomorphisms out of `AlgebraicClosure F` agreeing on `SeparableClosure F` are equal
  (`IsPurelyInseparable.injective_comp_algebraMap`), which is how the action `D.algClosureAct` is
  compared with the action through `D.galoisNormEquiv`.
* The orbit maps are continuous on the whole tilt field, not only on `D.algClosure`: for `x` in the
  tilt, `D.pr n (σ • x)` is locally constant in `σ`, as the root `D.root n x` is within `D.ρ` of
  an element of `AlgebraicClosure K`, fixed by an open subgroup.
-/

@[expose] public section

open TauCeti TauCeti.Perfectoid IntermediateField

namespace LocalFieldReconstruction.MixedChar

section General

variable {F C : Type*} [Field F] [Field C] [Algebra F C] [IsAlgClosed C]
  (S : IntermediateField F C) [IsSepClosure F S]

omit [IsAlgClosed C] in
include S in
/-- A separable closure `S` of `F` inside `C` lies in the algebraic closure of `F` in `C`. -/
theorem le_algebraicClosure_of_isSepClosure : S ≤ algebraicClosure F C := fun z hz ↦ by
  have : Algebra.IsSeparable F S := IsSepClosure.separable
  exact mem_algebraicClosure_iff.2 ((isAlgebraic_algebraMap_iff (algebraMap S C).injective).2
    (Algebra.IsAlgebraic.isAlgebraic (⟨z, hz⟩ : S)) : IsAlgebraic F ((⟨z, hz⟩ : S) : C))

variable (F) in
/-- `AlgebraicClosure F` is an algebraic closure of `SeparableClosure F`. -/
theorem isAlgClosure_separableClosure : IsAlgClosure (SeparableClosure F) (AlgebraicClosure F) :=
  ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := F) _⟩

/-- There is an isomorphism of `F`-algebras of `AlgebraicClosure F` with the algebraic closure of
`F` in `C` extending the isomorphism `IsSepClosure.equiv` of `SeparableClosure F` with `S`. -/
theorem exists_algEquiv_algebraicClosure :
    ∃ e : AlgebraicClosure F ≃ₐ[F] algebraicClosure F C, ∀ y : SeparableClosure F,
      ((e y : algebraicClosure F C) : C) = (IsSepClosure.equiv F (SeparableClosure F) S y : C) := by
  set A := algebraicClosure F C
  set jS := IsSepClosure.equiv F (SeparableClosure F) S
  have hle := le_algebraicClosure_of_isSepClosure S
  let : Algebra S A := (inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower F S A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsAlgebraic S A := Algebra.IsAlgebraic.tower_top (K := F) S
  have : IsAlgClosure S A := ⟨IsAlgClosure.isAlgClosed F, inferInstance⟩
  have : Module.IsTorsionFree S A := DivisionSemiring.to_moduleIsTorsionFree
  have : Module.IsTorsionFree (SeparableClosure F) (AlgebraicClosure F) :=
    DivisionSemiring.to_moduleIsTorsionFree
  have := isAlgClosure_separableClosure F
  set f := IsAlgClosure.equivOfEquiv (AlgebraicClosure F) A jS.toRingEquiv
  have hf (y : SeparableClosure F) :
      f (algebraMap _ (AlgebraicClosure F) y) = inclusion hle (jS y) :=
    IsAlgClosure.equivOfEquiv_algebraMap _ _ _ y
  refine ⟨AlgEquiv.ofCommutes f fun x ↦ ?_, fun y ↦ congrArg Subtype.val (hf y)⟩
  rw [IsScalarTower.algebraMap_apply F (SeparableClosure F) (AlgebraicClosure F), hf,
    AlgEquiv.commutes]
  rfl

/-- An isomorphism of `F`-algebras of `AlgebraicClosure F` with the algebraic closure of `F` in
`C`, extending the isomorphism `IsSepClosure.equiv` of `SeparableClosure F` with the separable
closure `S` of `F` in `C`. -/
noncomputable def algClosureEquivOfSepClosure : AlgebraicClosure F ≃ₐ[F] algebraicClosure F C :=
  (exists_algEquiv_algebraicClosure S).choose

/-- `algClosureEquivOfSepClosure S` extends `IsSepClosure.equiv`. -/
theorem algClosureEquivOfSepClosure_coe (y : SeparableClosure F) :
    ((algClosureEquivOfSepClosure S y : algebraicClosure F C) : C) =
      (IsSepClosure.equiv F (SeparableClosure F) S y : C) :=
  (exists_algEquiv_algebraicClosure S).choose_spec y

omit [IsAlgClosed C] in
/-- An element `z` of `C` with a positive power in the algebraic closure of `F` in `C` lies in
it. -/
theorem mem_algebraicClosure_of_pow_mem {z : C} {n : ℕ} (hn : 0 < n)
    (h : z ^ n ∈ algebraicClosure F C) : z ∈ algebraicClosure F C :=
  mem_algebraicClosure_iff.2 (IsAlgebraic.of_pow hn (mem_algebraicClosure_iff.1 h))

omit [IsAlgClosed C] in
/-- The algebraic closure of `F` in `C` is its own perfect closure in `C`. -/
theorem mem_perfectClosure_algebraicClosure_iff {z : C} :
    z ∈ perfectClosure (algebraicClosure F C).toSubfield C ↔ z ∈ algebraicClosure F C := by
  refine ⟨fun h ↦ ?_, fun h ↦
    mem_perfectClosure_iff.2 ⟨0, ⟨z, h⟩, by rw [pow_zero, pow_one]; rfl⟩⟩
  obtain ⟨n, ⟨y, hy⟩⟩ := mem_perfectClosure_iff.1 h
  refine mem_algebraicClosure_of_pow_mem
    (pow_pos (expChar_pos (algebraicClosure F C).toSubfield
      (ringExpChar (algebraicClosure F C).toSubfield)) n) ?_
  rw [← hy]
  exact y.property

omit [IsAlgClosed C] in
include S in
/-- An element of `C` separable over `F` lies in the separable closure `S` of `F` in `C`. -/
theorem mem_of_isSeparable_of_isSepClosure {z : C} (hz : IsSeparable F z) : z ∈ S := by
  have : IsSepClosed S := IsSepClosure.sep_closed F
  have h : z ∈ separableClosure S C := mem_separableClosure_iff.2 (hz.tower_top S)
  rw [IntermediateField.eq_bot_of_isSepClosed_of_isSeparable (separableClosure S C)] at h
  obtain ⟨y, rfl⟩ := mem_bot.1 h
  exact y.property

omit [IsAlgClosed C] in
/-- In exponential characteristic `q`, the algebraic closure of `F` in `C` is the perfect closure
of the separable closure `S`: an element `z` of `C` is algebraic over `F` if and only if
`z ^ q ^ m` lies in `S` for some `m`. -/
theorem mem_algebraicClosure_iff_exists_pow_mem (q : ℕ) [ExpChar F q] {z : C} :
    z ∈ algebraicClosure F C ↔ ∃ m : ℕ, z ^ q ^ m ∈ S := by
  refine ⟨fun hz ↦ ?_, fun ⟨m, hm⟩ ↦ mem_algebraicClosure_of_pow_mem
    (pow_pos (expChar_pos F q) m) (le_algebraicClosure_of_isSepClosure S hm)⟩
  set A := algebraicClosure F C
  have : ExpChar (separableClosure F A) q :=
    expChar_of_injective_algebraMap (algebraMap F _).injective q
  obtain ⟨m, y, hy⟩ := IsPurelyInseparable.pow_mem (separableClosure F A) q (⟨z, hz⟩ : A)
  have hsep : IsSeparable F ((⟨z, hz⟩ : A) ^ q ^ m) := by
    rw [← hy]
    exact mem_separableClosure_iff.1 y.property
  have h := (isSeparable_map_iff A.val Subtype.val_injective).2 hsep
  rw [map_pow] at h
  exact ⟨m, mem_of_isSeparable_of_isSepClosure S h⟩

/-- The restriction to an intermediate field `A` of a ring automorphism `τ` of `C` preserving
it. -/
@[simps]
def ringEquivRestrict (A : IntermediateField F C) (τ : C ≃+* C) (hτ : ∀ z, τ z ∈ A ↔ z ∈ A) :
    A ≃+* A where
  toFun z := ⟨τ (z : C), (hτ z).2 z.property⟩
  invFun z := ⟨τ.symm (z : C), (hτ _).1 (by rw [τ.apply_symm_apply]; exact z.property)⟩
  left_inv z := Subtype.ext (τ.symm_apply_apply (z : C))
  right_inv z := Subtype.ext (τ.apply_symm_apply (z : C))
  map_mul' x y := Subtype.ext (map_mul τ (x : C) y)
  map_add' x y := Subtype.ext (map_add τ (x : C) y)

/-- The automorphism of `AlgebraicClosure F` corresponding, through
`algClosureEquivOfSepClosure S`, to a ring automorphism `τ` of `C` preserving the algebraic
closure of `F` in `C`. -/
noncomputable def algClosureConj (τ : C ≃+* C)
    (hτ : ∀ z, τ z ∈ algebraicClosure F C ↔ z ∈ algebraicClosure F C) :
    AlgebraicClosure F ≃+* AlgebraicClosure F :=
  ((algClosureEquivOfSepClosure S).toRingEquiv.trans
    (ringEquivRestrict _ τ hτ)).trans (algClosureEquivOfSepClosure S).symm.toRingEquiv

/-- `algClosureConj S τ hτ` acts as `τ` through `algClosureEquivOfSepClosure S`. -/
theorem coe_algClosureEquivOfSepClosure_algClosureConj (τ : C ≃+* C)
    (hτ : ∀ z, τ z ∈ algebraicClosure F C ↔ z ∈ algebraicClosure F C) (x : AlgebraicClosure F) :
    ((algClosureEquivOfSepClosure S (algClosureConj S τ hτ x) : algebraicClosure F C) : C) =
      τ (algClosureEquivOfSepClosure S x) := by
  simp [algClosureConj]

/-- If an element `γ` of the absolute Galois group of `F` acts on `SeparableClosure F` as `τ` acts
on `S`, through `IsSepClosure.equiv`, then `algClosureConj S τ hτ` is `γ`: the two agree on
`SeparableClosure F`, over which `AlgebraicClosure F` is purely inseparable. -/
theorem algClosureConj_apply_eq_galoisAut (τ : C ≃+* C)
    (hτ : ∀ z, τ z ∈ algebraicClosure F C ↔ z ∈ algebraicClosure F C)
    (γ : Field.absoluteGaloisGroup F)
    (h : ∀ y : SeparableClosure F,
      (IsSepClosure.equiv F (SeparableClosure F) S (absoluteGaloisGroupRestrictEquiv F γ y) : C) =
        τ (IsSepClosure.equiv F (SeparableClosure F) S y))
    (x : AlgebraicClosure F) : algClosureConj S τ hτ x = galoisAut γ x := by
  have key := IsPurelyInseparable.injective_comp_algebraMap (SeparableClosure F)
    (AlgebraicClosure F) (AlgebraicClosure F) (a₁ := (algClosureConj S τ hτ).toRingHom)
    (a₂ := (galoisAut γ).toRingHom) <| RingHom.ext fun y ↦ by
      refine (algClosureEquivOfSepClosure S).injective (Subtype.ext ?_)
      have hγ : galoisAut γ (y : AlgebraicClosure F) =
          (absoluteGaloisGroupRestrictEquiv F γ y : AlgebraicClosure F) :=
        (coe_absoluteGaloisGroupRestrictEquiv_apply (K := F) γ y).symm
      simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe]
      rw [coe_algClosureEquivOfSepClosure_algClosureConj, IntermediateField.algebraMap_apply,
        AlgEquiv.coe_toRingEquiv, hγ, algClosureEquivOfSepClosure_coe,
        algClosureEquivOfSepClosure_coe, h]
  exact RingHom.congr_fun key x

end General

section Continuity

open scoped Topology

/-- An action `act` of a topological group `G` on a normed ring `R` by isometric ring
automorphisms has continuous orbit map at `z` as soon as `act g z` tends to `z` as `g` tends to
`1`. -/
theorem continuous_apply_of_eventually_norm_sub_lt {G R : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [NormedRing R] (act : G →* (R ≃+* R)) (hiso : ∀ g w, ‖act g w‖ = ‖w‖)
    {z : R} (h : ∀ ε > 0, ∀ᶠ g in 𝓝 1, ‖act g z - z‖ < ε) : Continuous fun g ↦ act g z := by
  refine continuous_iff_continuousAt.2 fun g₀ ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have ht : Filter.Tendsto (fun g ↦ g₀⁻¹ * g) (𝓝 g₀) (𝓝 1) :=
    (continuous_const.mul continuous_id).tendsto' g₀ 1 (inv_mul_cancel g₀)
  filter_upwards [ht.eventually (h ε hε)] with g hg
  have hsub : act g z - act g₀ z = act g₀ (act (g₀⁻¹ * g) z - z) := by
    rw [map_sub, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel_left]
  rw [dist_eq_norm, hsub, hiso]
  exact hg

end Continuity

section Integral

open Polynomial

variable {F L : Type*} [Field F] [NormedField L] [IsUltrametricDist L] [Algebra F L]

/-- The ring of integers of the valuation `NormedField.valuation` of an ultrametric normed field
is its closed unit ball. -/
theorem mem_integer_normedFieldValuation_iff {z : L} :
    z ∈ (NormedField.valuation (K := L)).integer ↔ ‖z‖ ≤ 1 := by
  rw [Valuation.mem_integer_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnNorm,
    NNReal.coe_one]

/-- In an ultrametric normed field `L`, a root of a monic polynomial over `F` whose coefficients
have norm at most `1` in `L` has norm at most `1`: it is integral over the closed unit ball, which
is integrally closed (`Valuation.Integers.mem_of_integral`). -/
theorem norm_le_one_of_aeval_eq_zero {P : F[X]} (hP : P.Monic)
    (hc : ∀ i, ‖algebraMap F L (P.coeff i)‖ ≤ 1) {y : L} (hy : aeval y P = 0) : ‖y‖ ≤ 1 := by
  set T := (NormedField.valuation (K := L)).integer
  have hl : P.map (algebraMap F L) ∈ lifts T.subtype := (lifts_iff_coeff_lifts _).2 fun n ↦
    ⟨⟨algebraMap F L (P.coeff n), mem_integer_normedFieldValuation_iff.2 (hc n)⟩, by
      rw [coeff_map]
      rfl⟩
  obtain ⟨Q, hQ, -, hQm⟩ := lifts_and_natDegree_eq_and_monic hl (hP.map _)
  have hint : IsIntegral T y := ⟨Q, hQm, by
    rw [← eval_map]
    change eval y (Q.map T.subtype) = 0
    rw [hQ, eval_map, ← aeval_def, hy]⟩
  exact mem_integer_normedFieldValuation_iff.1
    ((Valuation.integer.integers _).mem_of_integral hint)

/-- For an embedding `ι` of `AlgebraicClosure F` into an ultrametric normed field `L` along which
the absolute Galois group of `F` acts isometrically, an element `x` has `‖ι x‖ ≤ 1` if and only if
it is a root of a monic polynomial over `F` whose coefficients have norm at most `1` in `L`. For
`⇒`, the minimal polynomial of `x`: its roots are conjugates of `x`, of the same norm, and its
coefficients are polynomial expressions with integer coefficients in its roots. -/
theorem norm_le_one_iff_exists_monic (ι : AlgebraicClosure F →ₐ[F] L)
    (hι : ∀ γ : Field.absoluteGaloisGroup F, ∀ x, ‖ι (galoisAut γ x)‖ = ‖ι x‖)
    (x : AlgebraicClosure F) :
    ‖ι x‖ ≤ 1 ↔ ∃ P : F[X], P.Monic ∧ (∀ i, ‖algebraMap F L (P.coeff i)‖ ≤ 1) ∧
      aeval x P = 0 := by
  refine ⟨fun hx ↦ ?_, fun ⟨P, hP, hc, hx⟩ ↦
    norm_le_one_of_aeval_eq_zero hP hc (by rw [aeval_algHom_apply, hx, map_zero])⟩
  set T := (NormedField.valuation (K := L)).integer
  have hxi : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  refine ⟨minpoly F x, minpoly.monic hxi, fun i ↦ ?_, minpoly.aeval F x⟩
  set Q := (minpoly F x).map (algebraMap F (AlgebraicClosure F))
  have hQ0 : Q ≠ 0 := map_monic_ne_zero (minpoly.monic hxi)
  have hQ : Q = (Q.roots.map (X - C ·)).prod :=
    (IsAlgClosed.splits Q).eq_prod_roots_of_monic ((minpoly.monic hxi).map _)
  -- step 1: the roots of `Q` are conjugates of `x`, so have the norm of `x` under `ι`
  have hroot (r : AlgebraicClosure F) (hr : r ∈ Q.roots) : ι r ∈ T := by
    have h0 : aeval r (minpoly F x) = 0 := by
      rw [mem_roots hQ0, IsRoot, eval_map, ← aeval_def] at hr
      exact hr
    obtain ⟨γ, hγ⟩ := (isConjRoot_iff_exists_algEquiv (K := F)).1
      (isConjRoot_of_aeval_eq_zero hxi h0)
    rw [mem_integer_normedFieldValuation_iff, ← hι γ r]
    rw [← hγ] at hx
    exact hx
  -- step 2: the minimal polynomial, mapped to `L`, is a product of `X - C a` with `‖a‖ ≤ 1`
  have hmap : (minpoly F x).map (algebraMap F L) =
      (Q.roots.map fun r ↦ X - C (ι r)).prod := by
    have h1 : (minpoly F x).map (algebraMap F L) = Q.map (ι : AlgebraicClosure F →+* L) := by
      rw [Polynomial.map_map, AlgHom.comp_algebraMap_of_tower]
    rw [h1]
    conv_lhs => rw [hQ]
    rw [Polynomial.map_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun r _ ↦ ?_
    simp
  have hl : (minpoly F x).map (algebraMap F L) ∈ lifts T.subtype := by
    rw [hmap]
    refine multiset_prod_mem _ fun f hf ↦ ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hf
    exact (mem_lifts _).2 ⟨X - C ⟨ι r, hroot r hr⟩, by simp⟩
  obtain ⟨c, hc⟩ := (lifts_iff_coeff_lifts _).1 hl i
  rw [← coeff_map, ← hc]
  exact mem_integer_normedFieldValuation_iff.1 c.property

end Integral

namespace NormFieldData

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {p : ℕ} [Fact p.Prime] [FinitePadicExtension K p]
  (D : NormFieldData K p)

section AlgClosure

/-- The algebraic closure of the field of norms of `⊤` inside the tilt field
`tiltField p ℂ_[p]`. -/
noncomputable def algClosure : IntermediateField (D.normField ⊤) (tiltField p ℂ_[p]) :=
  algebraicClosure (D.normField ⊤) (tiltField p ℂ_[p])

/-- An element of the tilt field lies in `D.algClosure` exactly when it is algebraic over the
field of norms of `⊤`. -/
theorem mem_algClosure_iff {z : tiltField p ℂ_[p]} :
    z ∈ D.algClosure ↔ IsAlgebraic (D.normField ⊤) z :=
  mem_algebraicClosure_iff

/-- The algebra structure of `D.algClosure` over the field of norms of `⊤`, supplied directly:
instance search for it through the subfield times out. -/
noncomputable instance instAlgebraAlgClosure : Algebra (D.normField ⊤) D.algClosure :=
  IntermediateField.algebra' _

/-- The scalar multiplication of the algebra `D.algClosure`, supplied directly. -/
noncomputable scoped instance instSMulAlgClosure : SMul (D.normField ⊤) D.algClosure :=
  Algebra.toSMul

/-- The module structure of `D.algClosure` over the field of norms of `⊤`, supplied directly. -/
noncomputable scoped instance instModuleAlgClosure : Module (D.normField ⊤) D.algClosure :=
  Algebra.toModule

/-- `D.algClosure` is torsion free over the field of norms of `⊤`, supplied directly. -/
instance instIsTorsionFreeAlgClosure : Module.IsTorsionFree (D.normField ⊤) D.algClosure :=
  DivisionSemiring.to_moduleIsTorsionFree

/-- `D.algClosure` is an algebraic closure of the field of norms of `⊤`, the tilt field being
algebraically closed. -/
instance isAlgClosure_algClosure : IsAlgClosure (D.normField ⊤) D.algClosure :=
  algebraicClosure.isAlgClosure _ _

/-- The union of the fields of norms lies in `D.algClosure`. -/
theorem normFieldUnion_le_algClosure : D.normFieldUnion ≤ D.algClosure :=
  le_algebraicClosure_of_isSepClosure _

/-- `D.algClosure` is the perfect closure of the union of the fields of norms: an element `z` of
the tilt field lies in it if and only if `z ^ p ^ m` lies in the union for some `m`. -/
theorem mem_algClosure_iff_exists_pow_mem {z : tiltField p ℂ_[p]} :
    z ∈ D.algClosure ↔ ∃ m : ℕ, z ^ p ^ m ∈ D.normFieldUnion :=
  mem_algebraicClosure_iff_exists_pow_mem _ p

/-- `D.algClosure`, as a subfield of the tilt field, is its own perfect closure in it. -/
theorem mem_perfectClosure_algClosure_iff {z : tiltField p ℂ_[p]} :
    z ∈ perfectClosure D.algClosure.toSubfield (tiltField p ℂ_[p]) ↔ z ∈ D.algClosure :=
  mem_perfectClosure_algebraicClosure_iff

/-- `D.algClosure` is dense in the tilt field
(`LocalFieldReconstruction.MixedChar.NormFieldData.exists_pow_mem_normFieldUnion_norm_sub_lt`). -/
theorem dense_algClosure : Dense (D.algClosure : Set (tiltField p ℂ_[p])) := by
  refine Metric.dense_iff.2 fun z ε hε ↦ ?_
  obtain ⟨β, m, hβ, hzβ⟩ := D.exists_pow_mem_normFieldUnion_norm_sub_lt z hε
  refine ⟨β, ?_, D.mem_algClosure_iff_exists_pow_mem.2 ⟨m, hβ⟩⟩
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  exact hzβ

/-- The perfect closure of `D.algClosure` in the tilt field, which is `D.algClosure` itself, is
dense, in the form `LocalFieldReconstruction.MixedChar.extendTilt` asks for. -/
theorem dense_perfectClosure_algClosure :
    Dense (perfectClosure D.algClosure.toSubfield (tiltField p ℂ_[p]) : Set (tiltField p ℂ_[p])) :=
  D.dense_algClosure.mono fun _ hz ↦ D.mem_perfectClosure_algClosure_iff.2 hz

/-- `D.algClosure` contains a nonzero element of norm `< 1`. -/
theorem exists_mem_algClosure_ne_zero_norm_lt_one :
    ∃ ϖ ∈ D.algClosure, ϖ ≠ 0 ∧ ‖ϖ‖ < 1 := by
  obtain ⟨t, ht0, ht1⟩ := D.exists_norm_pos_lt_one (U := ⊤) (by simp)
  exact ⟨t, D.algClosure.algebraMap_mem t, norm_pos_iff.1 ht0, ht1⟩

/-- An isomorphism of `AlgebraicClosure (D.normField ⊤)` with `D.algClosure` over the field of
norms of `⊤`, extending the isomorphism `IsSepClosure.equiv` of
`SeparableClosure (D.normField ⊤)` with the union of the fields of norms. -/
noncomputable def algClosureEquiv :
    AlgebraicClosure (D.normField ⊤) ≃ₐ[D.normField ⊤] D.algClosure :=
  algClosureEquivOfSepClosure D.normFieldUnion

/-- `D.algClosureEquiv` extends `IsSepClosure.equiv`. -/
theorem algClosureEquiv_coe (y : SeparableClosure (D.normField ⊤)) :
    ((D.algClosureEquiv y : D.algClosure) : tiltField p ℂ_[p]) =
      (IsSepClosure.equiv (D.normField ⊤) (SeparableClosure (D.normField ⊤)) D.normFieldUnion y :
        tiltField p ℂ_[p]) :=
  algClosureEquivOfSepClosure_coe _ y

end AlgClosure

section Action

/-- The algebraic closure of the field of norms of `⊤` in the tilt field is stable under the
Galois action, as the union of the fields of norms is. -/
theorem tiltGalois_mem_algClosure_iff (τ : PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p)
    {z : tiltField p ℂ_[p]} : tiltGalois K p τ z ∈ D.algClosure ↔ z ∈ D.algClosure := by
  have key (τ : PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p) {z : tiltField p ℂ_[p]}
      (hz : z ∈ D.algClosure) : tiltGalois K p τ z ∈ D.algClosure := by
    obtain ⟨m, hm⟩ := D.mem_algClosure_iff_exists_pow_mem.1 hz
    exact D.mem_algClosure_iff_exists_pow_mem.2
      ⟨m, by rw [← map_pow]; exact D.tiltGalois_mem_normFieldUnion τ hm⟩
  refine ⟨fun h ↦ ?_, key τ⟩
  have h' := key τ⁻¹ h
  rwa [← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, RingAut.one_apply] at h'

/-- Two elements of the absolute Galois group of `K` acting in the same way on `D.algClosure` are
equal: the action on the union of the fields of norms is faithful
(`LocalFieldReconstruction.MixedChar.NormFieldData.eq_one_of_forall_tiltGalois_eq`). -/
theorem eq_of_forall_mem_algClosure_tiltGalois_eq {σ τ : Field.absoluteGaloisGroup K}
    (h : ∀ z ∈ D.algClosure,
      tiltGalois K p (padicGaloisEquiv K p σ) z = tiltGalois K p (padicGaloisEquiv K p τ) z) :
    σ = τ := by
  have h1 : τ⁻¹ * σ = 1 := D.eq_one_of_forall_tiltGalois_eq fun z hz ↦ by
    rw [map_mul, map_mul, RingAut.mul_apply, h z (D.normFieldUnion_le_algClosure hz),
      ← RingAut.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one,
      RingAut.one_apply]
  exact (inv_mul_eq_one.1 h1).symm

/-- The automorphism of `AlgebraicClosure (D.normField ⊤)` induced by `τ`: the action of
`tiltGalois K p τ` on `D.algClosure`, transported along `D.algClosureEquiv`. -/
noncomputable def algClosureAut (τ : PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p) :
    AlgebraicClosure (D.normField ⊤) ≃+* AlgebraicClosure (D.normField ⊤) :=
  algClosureConj D.normFieldUnion (tiltGalois K p τ) fun _ ↦ D.tiltGalois_mem_algClosure_iff τ

/-- `D.algClosureAut τ` acts as `τ` acts on the tilt field, through `D.algClosureEquiv`. -/
theorem coe_algClosureEquiv_algClosureAut (τ : PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p)
    (x : AlgebraicClosure (D.normField ⊤)) :
    ((D.algClosureEquiv (D.algClosureAut τ x) : D.algClosure) : tiltField p ℂ_[p]) =
      tiltGalois K p τ (D.algClosureEquiv x) :=
  coe_algClosureEquivOfSepClosure_algClosureConj _ _ _ x

/-- The action of the absolute Galois group of `K` on `AlgebraicClosure (D.normField ⊤)`: the
action of `tiltGalois K p (padicGaloisEquiv K p σ)` on `D.algClosure`, transported along
`D.algClosureEquiv`. -/
noncomputable def algClosureAct : Field.absoluteGaloisGroup K →*
    (AlgebraicClosure (D.normField ⊤) ≃+* AlgebraicClosure (D.normField ⊤)) where
  toFun σ := D.algClosureAut (padicGaloisEquiv K p σ)
  map_one' := RingEquiv.ext fun x ↦ D.algClosureEquiv.injective <| Subtype.ext <| by
    rw [coe_algClosureEquiv_algClosureAut, map_one, map_one, RingAut.one_apply,
      RingAut.one_apply]
  map_mul' σ τ := RingEquiv.ext fun x ↦ D.algClosureEquiv.injective <| Subtype.ext <| by
    rw [coe_algClosureEquiv_algClosureAut, RingAut.mul_apply, coe_algClosureEquiv_algClosureAut,
      coe_algClosureEquiv_algClosureAut, map_mul, map_mul, RingAut.mul_apply]

/-- `D.algClosureAct σ` acts as `σ` acts on the tilt field, through `D.algClosureEquiv`. -/
theorem coe_algClosureEquiv_algClosureAct (σ : Field.absoluteGaloisGroup K)
    (x : AlgebraicClosure (D.normField ⊤)) :
    ((D.algClosureEquiv (D.algClosureAct σ x) : D.algClosure) : tiltField p ℂ_[p]) =
      tiltGalois K p (padicGaloisEquiv K p σ) (D.algClosureEquiv x) :=
  D.coe_algClosureEquiv_algClosureAut _ x

/-- `D.algClosureAct σ` acts on the field of norms of `⊤` as `σ` acts on the tilt field. -/
theorem algClosureAct_algebraMap (σ : Field.absoluteGaloisGroup K) (e : D.normField ⊤) :
    D.algClosureAct σ (algebraMap (D.normField ⊤) _ e) =
      algebraMap (D.normField ⊤) _ ⟨tiltGalois K p (padicGaloisEquiv K p σ) e,
        (D.tiltGalois_mem_normField_iff _).2 e.property⟩ := by
  refine D.algClosureEquiv.injective (Subtype.ext ?_)
  rw [coe_algClosureEquiv_algClosureAct, AlgEquiv.commutes, AlgEquiv.commutes]
  rfl

/-- The action `D.algClosureAct` of the absolute Galois group of `K` is faithful. -/
theorem algClosureAct_injective : Function.Injective D.algClosureAct := by
  intro σ τ h
  refine D.eq_of_forall_mem_algClosure_tiltGalois_eq fun z hz ↦ ?_
  obtain ⟨x, hx⟩ := D.algClosureEquiv.surjective ⟨z, hz⟩
  have h' := congrArg (fun f ↦ ((D.algClosureEquiv (f x) : D.algClosure) : tiltField p ℂ_[p])) h
  simp only [coe_algClosureEquiv_algClosureAct, hx] at h'
  exact h'

/-- On the group `⨅ n, D.H n` of the tower, `D.algClosureAct` is the action of the absolute Galois
group of the field of norms of `⊤` through `D.galoisNormEquiv`: the two agree on
`SeparableClosure (D.normField ⊤)`
(`LocalFieldReconstruction.MixedChar.NormFieldData.isSepClosureEquiv_restrict_galoisNormEquiv`),
over which `AlgebraicClosure (D.normField ⊤)` is purely inseparable. -/
theorem algClosureAct_apply_eq_galoisAut (σ : ↥(⨅ n, D.H n))
    (x : AlgebraicClosure (D.normField ⊤)) :
    D.algClosureAct σ x = galoisAut (D.galoisNormEquiv σ) x :=
  algClosureConj_apply_eq_galoisAut _ _ _ _ (D.isSepClosureEquiv_restrict_galoisNormEquiv σ) x

/-- The absolute Galois group of the field of norms of `⊤` acts isometrically on
`AlgebraicClosure (D.normField ⊤)`, measured in the tilt field through `D.algClosureEquiv`: each
of its elements is `D.galoisNormEquiv σ` for some `σ`. -/
theorem norm_algClosureEquiv_galoisAut (γ : Field.absoluteGaloisGroup (D.normField ⊤))
    (x : AlgebraicClosure (D.normField ⊤)) :
    ‖((D.algClosureEquiv (galoisAut γ x) : D.algClosure) : tiltField p ℂ_[p])‖ =
      ‖((D.algClosureEquiv x : D.algClosure) : tiltField p ℂ_[p])‖ := by
  rw [← D.galoisNormEquiv.apply_symm_apply γ,
    ← D.algClosureAct_apply_eq_galoisAut (D.galoisNormEquiv.symm γ),
    coe_algClosureEquiv_algClosureAct, norm_tiltGalois]

end Action

section Integral

/-- An element `x` of `AlgebraicClosure (D.normField ⊤)` has norm at most `1`, measured in the
tilt field through `D.algClosureEquiv`, if and only if it is a root of a monic polynomial over the
field of norms of `⊤` whose coefficients have norm at most `1`. -/
theorem norm_algClosureEquiv_le_one_iff (x : AlgebraicClosure (D.normField ⊤)) :
    ‖((D.algClosureEquiv x : D.algClosure) : tiltField p ℂ_[p])‖ ≤ 1 ↔
      ∃ P : Polynomial (D.normField ⊤), P.Monic ∧
        (∀ i, ‖((P.coeff i : D.normField ⊤) : tiltField p ℂ_[p])‖ ≤ 1) ∧
        Polynomial.aeval x P = 0 :=
  norm_le_one_iff_exists_monic (D.algClosure.val.comp D.algClosureEquiv.toAlgHom)
    (D.norm_algClosureEquiv_galoisAut) x

end Integral

section Continuity

open scoped Topology

/-- The Galois action on `𝓞_ℂ_[p]` commutes with the inclusion into `ℂ_[p]`. -/
theorem coe_padicComplexInt_smul (τ : PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p)
    (a : 𝓞_ℂ_[p]) : ((τ • a : 𝓞_ℂ_[p]) : ℂ_[p]) = τ • (a : ℂ_[p]) := by
  rw [PadicComplexInt.smul_eq_galoisEquiv, PadicComplexInt.galoisEquiv_apply_coe]

/-- For `x` in the tilt and every `n`, `D.pr n (σ • x) = D.pr n x` for `σ` near `1`: the root
`D.root n x` is within `D.ρ` of an element of `AlgebraicClosure K`, which an open subgroup fixes,
and the Galois action is isometric. -/
theorem eventually_pr_smul_eq (x : PreTilt 𝓞_ℂ_[p] p) (n : ℕ) :
    ∀ᶠ σ in 𝓝 (1 : Field.absoluteGaloisGroup K),
      D.pr n (padicGaloisEquiv K p σ • x) = D.pr n x := by
  set r := D.root n x
  obtain ⟨t, ht⟩ := exists_norm_sub_padicComplexEmbedding_lt (K := K) (r : ℂ_[p]) D.ρ_pos
  obtain ⟨U, hU⟩ := exists_openNormalSubgroup_mem_fixedField t
  filter_upwards [U.isOpen.mem_nhds (one_mem _)] with σ hσ
  set τ := padicGaloisEquiv K p σ
  have hfix : τ • padicComplexEmbedding K p t = padicComplexEmbedding K p t := by
    rw [← padicComplexEmbedding_galoisAut, (padicGaloisEquiv K p).symm_apply_apply]
    exact congrArg _ ((mem_fixedField_iff _ _).1 hU σ hσ)
  rw [pr_smul, pr_eq_mk_root, quotientGalois_mk, Ideal.Quotient.eq, mem_ideal]
  push_cast
  rw [coe_padicComplexInt_smul]
  have h : τ • (r : ℂ_[p]) - r =
      τ • ((r : ℂ_[p]) - padicComplexEmbedding K p t) + (padicComplexEmbedding K p t - r) := by
    rw [smul_sub, hfix]
    abel
  rw [h]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [IsIsometricSMul.norm_smul]
    exact ht.le
  · rw [norm_sub_rev]
    exact ht.le

include D in
/-- For `x` in the tilt, `tiltGalois K p (padicGaloisEquiv K p σ) (toTilt p x)` tends to
`toTilt p x` as `σ` tends to `1`. -/
theorem eventually_norm_tiltGalois_toTilt_sub_lt (x : PreTilt 𝓞_ℂ_[p] p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ σ in 𝓝 (1 : Field.absoluteGaloisGroup K),
      ‖tiltGalois K p (padicGaloisEquiv K p σ) (toTilt p x) - toTilt p x‖ < ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε D.ρ_lt_one
  filter_upwards [D.eventually_pr_smul_eq x n] with σ hσ
  rw [tiltGalois_toTilt, ← map_sub, norm_toTilt]
  refine ((D.pr_eq_pr_iff n _ _).1 hσ).trans_lt (lt_of_le_of_lt ?_ hn)
  exact pow_le_pow_of_le_one D.ρ_nonneg D.ρ_lt_one.le (Nat.lt_pow_self D.one_lt_d).le

include D in
/-- The orbit maps of the absolute Galois group of `K` on the tilt field are continuous: for every
`z`, `σ ↦ tiltGalois K p (padicGaloisEquiv K p σ) z` is continuous. For `z` of norm at most `1`,
`z = toTilt p x`, and `D.pr n (σ • x)` is locally constant in `σ`; otherwise `z⁻¹` has norm at
most `1`. -/
theorem continuous_tiltGalois_apply (z : tiltField p ℂ_[p]) :
    Continuous fun σ : Field.absoluteGaloisGroup K ↦ tiltGalois K p (padicGaloisEquiv K p σ) z := by
  let act : Field.absoluteGaloisGroup K →* (tiltField p ℂ_[p] ≃+* tiltField p ℂ_[p]) :=
    (tiltGalois K p).comp (padicGaloisEquiv K p).toMulEquiv.toMonoidHom
  have hiso (σ : Field.absoluteGaloisGroup K) (w : tiltField p ℂ_[p]) : ‖act σ w‖ = ‖w‖ :=
    norm_tiltGalois _ w
  have hball {w : tiltField p ℂ_[p]} (hw : ‖w‖ ≤ 1) : Continuous fun σ ↦ act σ w := by
    obtain ⟨x, rfl⟩ := exists_toTilt_eq hw
    exact continuous_apply_of_eventually_norm_sub_lt act hiso fun ε hε ↦
      D.eventually_norm_tiltGalois_toTilt_sub_lt x hε
  rcases le_or_gt ‖z‖ 1 with hz | hz
  · exact hball hz
  · have hz0 : z ≠ 0 := norm_pos_iff.1 (one_pos.trans hz)
    have hinv : ‖z⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ hz.le
    refine ((hball hinv).inv₀ fun σ ↦ (map_ne_zero _).2 (inv_ne_zero hz0)).congr fun σ ↦ ?_
    change (act σ z⁻¹)⁻¹ = act σ z
    rw [map_inv₀, inv_inv]

/-- The absolute Galois group of `K` embeds, as a closed subspace, into the space of maps from
`D.algClosure` to the tilt field, by its action: the map is continuous
(`LocalFieldReconstruction.MixedChar.NormFieldData.continuous_tiltGalois_apply`), injective, and
defined on a compact space. -/
theorem isClosedEmbedding_tiltGalois_algClosure :
    Topology.IsClosedEmbedding fun σ : Field.absoluteGaloisGroup K ↦
      fun z : D.algClosure ↦ tiltGalois K p (padicGaloisEquiv K p σ) (z : tiltField p ℂ_[p]) :=
  (continuous_pi fun z : D.algClosure ↦
    D.continuous_tiltGalois_apply (z : tiltField p ℂ_[p])).isClosedEmbedding fun _ _ h ↦
      D.eq_of_forall_mem_algClosure_tiltGalois_eq fun z hz ↦
        congrFun h (⟨z, hz⟩ : D.algClosure)

end Continuity

end NormFieldData

end LocalFieldReconstruction.MixedChar
