module

public import Mathlib
public import TauCeti.Topology.Algebra.Group.Profinite.DualRank
public import LocalFieldReconstruction.EqualChar.ArtinSchreier.Filtration

/-!
# The rank of the maximal pro-`p` quotient in characteristic `p`

Let `K` be a nonarchimedean local field of characteristic `p`. The classes of the powers
`(ϖ : K) ^ (-(a : ℤ))` of a uniformizer, for `a` prime to `p`, are linearly independent in
`ArtinSchreierQuotient K p`, so this `ZMod p`-vector space is infinite-dimensional. Through the
Artin–Schreier duality of `LocalFieldReconstruction.EqualChar.ArtinSchreier.Duality`, the continuous
`ZMod p`-dual of the maximal pro-`p` quotient `ProPQuotient K p` is infinite-dimensional, and
`ProPQuotient K p` is not topologically finitely generated: this is how the characteristic of a
local field is read off its maximal pro-`p` quotient ([Abrashkin 2010, §6][Abrashkin2010]).

The ramification filtration also gives back the order of the residue field. Let
`proPFiltrationOrth K p v` be the characters of `ProPQuotient K p` trivial on its ramification
subgroup `proPFiltration K p v`. The characters trivial on `proPFiltration K p v` for `(v : ℝ) = 2`,
modulo those trivial on it for `(v : ℝ) = 1`, are as many as the elements of the residue field
`𝓀[K]`. An isomorphism of maximal pro-`p` quotients matching the ramification filtrations therefore
forces the residue fields to have the same order ([Abrashkin 2010, §6][Abrashkin2010]).

## Main definitions

* `LocalFieldReconstruction.proPFiltrationOrth K p v`: the continuous `ZMod p`-valued characters of
  `ProPQuotient K p` that are trivial on `proPFiltration K p v`.

## Main statements

* `LocalFieldReconstruction.linearIndependent_mk_zpow` and
  `LocalFieldReconstruction.not_finite_artinSchreierQuotient`: `ArtinSchreierQuotient K p` is an
  infinite-dimensional `ZMod p`-vector space.
* `LocalFieldReconstruction.not_isTopologicallyFinitelyGenerated_proPQuotient` and
  `LocalFieldReconstruction.not_isTopologicallyFinitelyGenerated_absoluteGaloisGroup`: neither
  `ProPQuotient K p` nor `Field.absoluteGaloisGroup K` is topologically finitely generated.
* `LocalFieldReconstruction.map_proPFiltrationOrth`: under Artin–Schreier duality,
  `proPFiltrationOrth K p v` is the image of the elements with a pole of order at most
  `poleBound v`.
* `LocalFieldReconstruction.natCard_proPFiltrationOrth_two_quotient_one`: the quotient of the
  characters trivial on `proPFiltration K p v` for `(v : ℝ) = 2` by those trivial on it for
  `(v : ℝ) = 1` has as many elements as `𝓀[K]`.
* `LocalFieldReconstruction.natCard_residueField_eq`: an isomorphism of maximal pro-`p` quotients
  matching the ramification filtrations forces the residue fields to have the same order.

## Implementation notes

* Finite generation is refuted through `TauCeti.finite_continuousZModDual`: a topologically finitely
  generated group has a finite-dimensional continuous `ZMod p`-dual. This needs neither a pro-`p`
  hypothesis nor the first cohomology group, so the route through `TauCeti.IsProP` and the
  equivalence of finite generation with the finiteness of the cohomology in degree one, which would
  also need the identification of `ProPQuotient K p` with Tau Ceti's maximal pro-`p` quotient, is
  not taken.
* The residue field is counted through the Artin–Schreier coordinate of index `1`, which on the
  classes of the elements with a pole of order at most `1` is a surjection onto `𝓀[K]` whose kernel
  consists of the classes of the integers. Only the subspaces `artinSchreierPoleLE p ϖ 1` and
  `artinSchreierPoleLE p ϖ 0` of `ArtinSchreierQuotient K p` and their images under the linear
  equivalence `artinSchreierProPDualEquiv p` take part, so no duality between infinite-dimensional
  spaces is needed.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

open ValuativeRel TauCeti TauCeti.LocalFieldsRamification HahnSeries
open scoped LaurentSeries

namespace LocalFieldReconstruction

/-! ## The Artin–Schreier coordinates on the quotient -/

section Coordinates

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (p : ℕ) [hp : Fact p.Prime] [CharP K p] {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ)

/-- The Artin–Schreier coordinate of index `a`, in the coordinates given by `ϖ`, descended to
`ArtinSchreierQuotient K p`. -/
def quotientCoord (a : PrimeToPNat p) : ArtinSchreierQuotient K p →+ 𝓀[K] :=
  ArtinSchreierQuotient.lift p
    ((artinSchreierCoord p a).comp ((laurentSeriesEquiv p hϖ).symm : K →+ 𝓀[K]⸨X⸩)) fun y ↦ by
      change artinSchreierCoord p a ((laurentSeriesEquiv p hϖ).symm (y ^ p - y)) = 0
      rw [map_sub, map_pow, artinSchreierCoord_pow_sub_self]

private theorem quotientCoord_mk (a : PrimeToPNat p) (x : K) :
    quotientCoord p hϖ a (ArtinSchreierQuotient.mk p x) =
      artinSchreierCoord p a ((laurentSeriesEquiv p hϖ).symm x) :=
  rfl

private theorem quotientCoord_smul (a : PrimeToPNat p) (c : ZMod p)
    (q : ArtinSchreierQuotient K p) :
    quotientCoord p hϖ a (c • q) = c.val • quotientCoord p hϖ a q := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, map_nsmul]

private theorem laurentSeriesEquiv_symm_mul_zpow (n : ℤ) (c : 𝓀[K]) :
    (laurentSeriesEquiv p hϖ).symm ((TauCeti.teichmullerLift K c : K) * (ϖ : K) ^ n) =
      single n c :=
  (RingEquiv.symm_apply_eq _).2 (laurentSeriesEquiv_single p hϖ n c).symm

private theorem laurentSeriesEquiv_symm_zpow (n : ℤ) :
    (laurentSeriesEquiv p hϖ).symm ((ϖ : K) ^ n) = single n 1 :=
  (RingEquiv.symm_apply_eq _).2 (by rw [laurentSeriesEquiv_single, map_one,
    OneMemClass.coe_one, one_mul])

/-- The element `1` of `PrimeToPNat p`. -/
def primeToPNatOne : PrimeToPNat p := ⟨1, one_pos, hp.out.not_dvd_one⟩

end Coordinates

/-! ## The quotient by the Artin–Schreier map is infinite-dimensional -/

section Rank

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (p : ℕ) [hp : Fact p.Prime] [CharP K p] {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ)

include hϖ in
/-- The classes in `ArtinSchreierQuotient K p` of the powers `(ϖ : K) ^ (-(a : ℤ))` of a
uniformizer, for `a` prime to `p`, are linearly independent over `ZMod p`: for each such `a`, the
Artin–Schreier coordinate of index `a` vanishes on `artinSchreierRange K p` and takes the value `1`
at `(ϖ : K) ^ (-(a : ℤ))` and `0` at the other powers. -/
theorem linearIndependent_mk_zpow :
    LinearIndependent (ZMod p)
      (fun a : PrimeToPNat p ↦ ArtinSchreierQuotient.mk p ((ϖ : K) ^ (-(a : ℤ)))) := by
  rw [linearIndependent_iff']
  intro s g hg b hb
  have hterm (i : PrimeToPNat p) : quotientCoord p hϖ b
      (g i • ArtinSchreierQuotient.mk p ((ϖ : K) ^ (-(i : ℤ)))) =
        if b = i then ((g i).val : 𝓀[K]) else 0 := by
    rw [quotientCoord_smul, quotientCoord_mk, laurentSeriesEquiv_symm_zpow,
      artinSchreierCoord_single]
    split_ifs <;> simp
  have h := congrArg (quotientCoord p hϖ b) hg
  rw [map_sum, map_zero] at h
  simp only [hterm, Finset.sum_ite_eq, hb, ite_true] at h
  have hdvd : p ∣ (g b).val := (CharP.cast_eq_zero_iff 𝓀[K] p _).1 h
  exact (ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt _))

variable (K) in
/-- `ArtinSchreierQuotient K p` is an infinite-dimensional `ZMod p`-vector space. -/
theorem not_finite_artinSchreierQuotient :
    ¬ Module.Finite (ZMod p) (ArtinSchreierQuotient K p) := by
  intro _
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  exact Module.Finite.not_linearIndependent_of_infinite _ (linearIndependent_mk_zpow p hϖ)

variable (K) in
/-- The maximal pro-`p` quotient of the absolute Galois group of a local field of characteristic `p`
is not topologically finitely generated: its continuous `ZMod p`-dual is
`ArtinSchreierQuotient K p`, which is infinite-dimensional
([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem not_isTopologicallyFinitelyGenerated_proPQuotient :
    ¬ IsTopologicallyFinitelyGenerated (ProPQuotient K p) := fun hfg ↦
  have := finite_continuousZModDual (p := p) hfg
  not_finite_artinSchreierQuotient K p (Module.Finite.equiv (artinSchreierProPDualEquiv p).symm)

variable (K) in
include p in
/-- The absolute Galois group of a local field of characteristic `p` is not topologically finitely
generated. -/
theorem not_isTopologicallyFinitelyGenerated_absoluteGaloisGroup :
    ¬ IsTopologicallyFinitelyGenerated (Field.absoluteGaloisGroup K) := fun hfg ↦
  have := finite_continuousZModDual (p := p) hfg
  not_finite_artinSchreierQuotient K p (Module.Finite.equiv (artinSchreierDualEquiv p).symm)

end Rank

/-! ## The characters trivial on the ramification subgroups -/

section Orthogonal

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (p : ℕ)

/-- The continuous `ZMod p`-valued characters of `ProPQuotient K p` that are trivial on the
ramification subgroup `proPFiltration K p v`. -/
def proPFiltrationOrth (v : RamificationIndexDomain) :
    Submodule (ZMod p) (continuousZModDual p (ProPQuotient K p)) :=
  ⨅ τ ∈ proPFiltration K p v, LinearMap.ker (continuousZModDual.evalₗ τ)

variable {K p} in
/-- A character lies in `proPFiltrationOrth K p v` when it is trivial on `proPFiltration K p v`. -/
theorem mem_proPFiltrationOrth {v : RamificationIndexDomain}
    {ψ : continuousZModDual p (ProPQuotient K p)} :
    ψ ∈ proPFiltrationOrth K p v ↔ ∀ τ ∈ proPFiltration K p v, Additive.toMul ψ τ = 1 := by
  simp only [proPFiltrationOrth, Submodule.mem_iInf, LinearMap.mem_ker,
    continuousZModDual.evalₗ_apply, toAdd_eq_zero]

/-- The ramification subgroups decrease, so the characters trivial on them increase. -/
theorem proPFiltrationOrth_mono : Monotone (proPFiltrationOrth K p) := fun _ _ hvw _ hψ ↦
  mem_proPFiltrationOrth.2 fun τ hτ ↦ mem_proPFiltrationOrth.1 hψ τ
    (Subgroup.map_mono (localAbsoluteUpperRamificationGroup_antitone K hvw) hτ)

end Orthogonal

/-! ## The order of the residue field -/

section ResidueField

/-- A linear equivalence carries the quotient `A ⧸ B` of two submodules, read inside `A`, to the
quotient of their images. -/
private theorem natCard_quotient_comap_subtype_eq {R M N : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (A B : Submodule R M) :
    Nat.card (A ⧸ B.comap A.subtype) =
      Nat.card (A.map e.toLinearMap ⧸
        (B.map e.toLinearMap).comap (A.map e.toLinearMap).subtype) := by
  refine Nat.card_congr (Submodule.Quotient.equiv _ _ (e.submoduleMap A) ?_).toEquiv
  ext ⟨x, hx⟩
  constructor
  · rintro ⟨⟨y, hyA⟩, hyB, hyx⟩
    exact ⟨y, hyB, congrArg Subtype.val hyx⟩
  · rintro ⟨y, hyB, hyx⟩
    obtain ⟨y', hy'A, hy'⟩ := hx
    have hyy : y' = y := e.injective (hy'.trans hyx.symm)
    exact ⟨⟨y', hy'A⟩, show y' ∈ B from hyy ▸ hyB, Subtype.ext hy'⟩

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (p : ℕ) [hp : Fact p.Prime] [CharP K p] {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ)

include hϖ in
/-- For `0 ≤ (v : ℝ)`, the characters trivial on `proPFiltration K p v` are, under Artin–Schreier
duality, the classes of the elements with a pole of order at most `poleBound v`. -/
theorem map_proPFiltrationOrth {v : RamificationIndexDomain} (hv : 0 ≤ (v : ℝ)) :
    (proPFiltrationOrth K p v).map (artinSchreierProPDualEquiv p).symm.toLinearMap =
      artinSchreierPoleLE p ϖ (poleBound v) := by
  ext q
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm, mem_proPFiltrationOrth,
    ← artinSchreierOrth_localAbsoluteUpperRamificationGroup p hϖ hv,
    ← artinSchreierProPOrth_map_mk, mem_artinSchreierProPOrth]
  exact forall₂_congr fun τ _ ↦ by rw [artinSchreierProPChar_apply, toAdd_eq_zero]

include hϖ in
/-- The classes of the elements with a pole of order at most `1`, modulo those of the integers, are
as many as the elements of `𝓀[K]`: the Artin–Schreier coordinate of index `1` identifies them. -/
private theorem natCard_artinSchreierPoleLE_one_quotient :
    Nat.card (artinSchreierPoleLE p ϖ 1 ⧸
      (artinSchreierPoleLE p ϖ 0).comap (artinSchreierPoleLE p ϖ 1).subtype) = Nat.card 𝓀[K] := by
  set W₁ := artinSchreierPoleLE p ϖ 1
  set W₀ := artinSchreierPoleLE p ϖ 0
  set one := primeToPNatOne p
  let Φ : W₁ →+ 𝓀[K] := (quotientCoord p hϖ one).comp W₁.subtype.toAddMonoidHom
  have hcoord (c : 𝓀[K]) (a : PrimeToPNat p) :
      artinSchreierCoord p a (single (-(one : ℤ)) c) = if a = one then c else 0 :=
    artinSchreierCoord_single p a one c
  have hsurj : Function.Surjective Φ := fun c ↦ by
    have hmem : ArtinSchreierQuotient.mk p
        ((TauCeti.teichmullerLift K c : K) * (ϖ : K) ^ (-(one : ℤ))) ∈ W₁ := by
      rw [mk_mem_artinSchreierPoleLE, mem_sup_poleLE_iff p hϖ, laurentSeriesEquiv_symm_mul_zpow]
      intro a ha
      rw [hcoord, ite_eq_right]
      rintro rfl
      exact absurd ha (lt_irrefl 1)
    refine ⟨⟨_, hmem⟩, ?_⟩
    change quotientCoord p hϖ one (ArtinSchreierQuotient.mk p _) = c
    rw [quotientCoord_mk, laurentSeriesEquiv_symm_mul_zpow, hcoord, ite_eq_left rfl]
  have hker : Φ.ker = (W₀.comap W₁.subtype).toAddSubgroup := by
    ext ⟨q, hq⟩
    obtain ⟨x, rfl⟩ := ArtinSchreierQuotient.mk_surjective p q
    have hq' := (mem_sup_poleLE_iff p hϖ 1).1 ((mk_mem_artinSchreierPoleLE p).1 hq)
    change quotientCoord p hϖ one (ArtinSchreierQuotient.mk p x) = 0 ↔
      ArtinSchreierQuotient.mk p x ∈ W₀
    rw [quotientCoord_mk, mk_mem_artinSchreierPoleLE, mem_sup_poleLE_iff p hϖ]
    refine ⟨fun h a ha ↦ ?_, fun h ↦ h one one_pos⟩
    by_cases ha1 : (a : ℕ) = 1
    · obtain rfl : a = one := PrimeToPNat.ext ha1
      exact h
    · exact hq' a (by omega)
  calc Nat.card (W₁ ⧸ W₀.comap W₁.subtype) = Nat.card (W₁ ⧸ Φ.ker) := by rw [hker]; rfl
    _ = Nat.card 𝓀[K] :=
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective Φ hsurj).toEquiv

private theorem poleBound_two {h : (2 : ℝ) ∈ RamificationIndexDomain} : poleBound ⟨2, h⟩ = 1 := by
  simp [poleBound]

private theorem poleBound_one {h : (1 : ℝ) ∈ RamificationIndexDomain} : poleBound ⟨1, h⟩ = 0 :=
  poleBound_eq_zero_of_le_one (by norm_num)

variable (K) in
/-- The characters of `ProPQuotient K p` trivial on `proPFiltration K p v` for `(v : ℝ) = 2`, modulo
those trivial on it for `(v : ℝ) = 1`, are as many as the elements of the residue field `𝓀[K]`. -/
theorem natCard_proPFiltrationOrth_two_quotient_one :
    Nat.card (proPFiltrationOrth K p ⟨2, Set.mem_Ici.2 (neg_one_lt_zero.le.trans zero_le_two)⟩ ⧸
      (proPFiltrationOrth K p ⟨1, Set.mem_Ici.2 (neg_one_lt_zero.le.trans zero_le_one)⟩).comap
        (proPFiltrationOrth K p
          ⟨2, Set.mem_Ici.2 (neg_one_lt_zero.le.trans zero_le_two)⟩).subtype) =
      Nat.card 𝓀[K] := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  rw [natCard_quotient_comap_subtype_eq (artinSchreierProPDualEquiv p).symm,
    map_proPFiltrationOrth p hϖ (v := ⟨2, _⟩) zero_le_two,
    map_proPFiltrationOrth p hϖ (v := ⟨1, _⟩) zero_le_one,
    poleBound_two, poleBound_one]
  exact natCard_artinSchreierPoleLE_one_quotient p hϖ

variable {p} in
/-- An isomorphism of the maximal pro-`p` quotients of two local fields of characteristic `p` that
maps the ramification subgroup `proPFiltration K₀ p v` onto `proPFiltration K₁ p v` for every
`0 < (v : ℝ)` forces the residue fields to have the same order
([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem natCard_residueField_eq {K₀ K₁ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] [CharP K₀ p] [Field K₁] [ValuativeRel K₁]
    [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁] [CharP K₁ p]
    (g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p)
    (hg : ∀ v : RamificationIndexDomain, 0 < (v : ℝ) →
      (proPFiltration K₀ p v).map (g : ProPQuotient K₀ p →* ProPQuotient K₁ p) =
        proPFiltration K₁ p v) :
    Nat.card 𝓀[K₀] = Nat.card 𝓀[K₁] := by
  let T := LinearEquiv.ofBijective
    (g.toContinuousMonoidHom.continuousZModDualMap (n := p))
    (ContinuousMulEquiv.continuousZModDualMap_bijective g)
  have hT (v : RamificationIndexDomain) (hv : 0 < (v : ℝ)) :
      (proPFiltrationOrth K₁ p v).map T.toLinearMap = proPFiltrationOrth K₀ p v := by
    ext ψ
    obtain ⟨χ, rfl⟩ := T.surjective ψ
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, mem_proPFiltrationOrth,
      mem_proPFiltrationOrth, ← hg v hv]
    simp only [Subgroup.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, T,
      LinearEquiv.ofBijective_apply, ContinuousMonoidHom.toMul_continuousZModDualMap_apply]
    rfl
  rw [← natCard_proPFiltrationOrth_two_quotient_one K₀ p,
    ← natCard_proPFiltrationOrth_two_quotient_one K₁ p, natCard_quotient_comap_subtype_eq T,
    hT ⟨2, _⟩ zero_lt_two, hT ⟨1, _⟩ zero_lt_one]

end ResidueField

end LocalFieldReconstruction
