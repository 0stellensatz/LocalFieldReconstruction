import Mathlib
import LocalFieldReconstruction.ProPRestriction
import LocalFieldReconstruction.CompatibleSystemChart
import LocalFieldReconstruction.ArtinSchreierFiltration

/-!
# The compatible system of an isomorphism of maximal pro-`p` quotients on the unramified towers

Let `E` be a nonarchimedean local field of characteristic `p`, and
`g : ProPQuotient E p ≃ₜ* ProPQuotient E p` an automorphism of its maximal pro-`p` quotient that
maps `proPFiltration E p v` onto itself at every index `v` with `0 < (v : ℝ)`. Let `K` be a finite
Galois extension of `E` inside `maximalPExtension E p`, and `proPCorrespondingField g K` the
extension matching it under `g`. This file follows `g` up the unramified towers of the two fields.

The level `s` of the tower of `proPCorrespondingField g K` is the field corresponding to the level
`s` of the tower of `K`, so `g` restricts to isomorphisms `towerEquiv E p g hg K hK s` of the
maximal pro-`p` quotients of the levels, which respect their ramification filtrations. Their
transposes `towerTranspose E p g hg K hK s`, maps of Artin–Schreier quotients, form, read in the
Laurent series charts of the two towers, the compatible system `galoisSystem`, which preserves the
pole filtration and is injective at every level. The file also shows that the transposes of two
homomorphisms induced by `g` commute with the maps induced by restrictions of elements of
`Field.absoluteGaloisGroup E` matched by `g`, such as the inclusions of the levels.

## Main definitions

* `LocalFieldReconstruction.towerEquiv`: the isomorphism of the maximal pro-`p` quotients of the
  levels `s` of the two towers induced by `g`.
* `LocalFieldReconstruction.towerTranspose`: its transpose on the Artin–Schreier quotients.
* `LocalFieldReconstruction.galoisSystem`: the compatible system of these transposes, read in the
  charts of the two towers.

## Main statements

* `LocalFieldReconstruction.proPCorrespondingField_unramifiedTower`: the field corresponding to the
  level `s` of the tower of `K` is the level `s` of the tower of `proPCorrespondingField g K`.
* `LocalFieldReconstruction.map_towerEquiv_proPFiltration`: `towerEquiv E p g hg K hK s` respects
  the filtrations at the positive indices.
* `LocalFieldReconstruction.artinSchreierTranspose_mk_mem_poleLE`: the transpose of a homomorphism
  of maximal pro-`p` quotients of local fields that respects the filtrations maps the classes of the
  elements with a pole of order at most `n` to such classes.
* `LocalFieldReconstruction.artinSchreierCharacter_eq_galoisAut`: the Artin–Schreier character of an
  element of an intermediate field, computed in `AlgebraicClosure E`.
* `LocalFieldReconstruction.artinSchreierTranspose_comp_map_eq_map_comp`: the transposes of two
  homomorphisms induced by `g` commute with the maps induced by field homomorphisms that extend to
  elements of `Field.absoluteGaloisGroup E` matched by `g`.
* `LocalFieldReconstruction.isFiltered_galoisSystem`: the system is injective and preserves the pole
  filtration at every level.

## Implementation notes

* Local-field structures on `K` and on `proPCorrespondingField g K` are instance arguments, as in
  `LocalFieldReconstruction.ProPRestriction`. On the levels of the towers and on the fields
  corresponding to them, the statements use Tau Ceti's structures on finite intermediate fields,
  installed with `letI` inside the statements and the proofs, as
  `LocalFieldReconstruction.unramifiedTowerChart` does.
* The field corresponding to the level `s` of the tower of `K` is only equal to the level `s` of the
  tower of `proPCorrespondingField g K`, so `towerEquiv` composes `proPSubgroupEquiv` with the
  transport `proPQuotientEqCongr` along that equality.
* The Artin–Schreier quotient of the level `s` of the tower of `proPCorrespondingField g K` is read
  in the chart of that tower, in its own uniformizer, and that of the level `s` of the tower of `K`
  in the chart of `K`: the system is the paper's compatible system of `g` in transposed form, with
  no identification of the generators of one tower with those of the other.
* The filtration property of the system uses only the filtrations at the positive indices, the
  integral classes included: an element is integral up to the image of the Artin–Schreier map
  exactly when its character kills the filtration at the index `1`.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

noncomputable section

open scoped ValuativeRel

namespace LocalFieldReconstruction

/-! ## Transport along an equality of intermediate fields -/

section EqCongr

variable {F : Type*} [Field F] (p : ℕ) {L L' : IntermediateField F (AlgebraicClosure F)}

/-- The identification of the maximal pro-`p` quotients of two equal intermediate fields. -/
def proPQuotientEqCongr (h : L = L') : ProPQuotient L p ≃ₜ* ProPQuotient L' p := by
  subst h
  exact ContinuousMulEquiv.refl _

/-- `proPQuotientEqCongr p h` commutes with the maps `proPIncl` to `ProPQuotient F p`. -/
theorem proPIncl_proPQuotientEqCongr (h : L = L') (x : ProPQuotient L p) :
    proPIncl L' p (proPQuotientEqCongr p h x) = proPIncl L p x := by
  subst h
  rfl

/-- `proPQuotientEqCongr p h` maps the filtration of `ProPQuotient L p` onto that of
`ProPQuotient L' p`, for Tau Ceti's structures of local fields on the finite intermediate fields `L`
and `L'` of a local field `F`. -/
theorem map_proPQuotientEqCongr_proPFiltration [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [FiniteDimensional F L] [FiniteDimensional F L'] (h : L = L')
    (v : TauCeti.LocalFieldsRamification.RamificationIndexDomain) :
    letI := TauCeti.finiteIntermediateFieldValuativeRel F _ L
    letI := TauCeti.finiteIntermediateFieldTopology F _ L
    haveI := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField F _ L
    letI := TauCeti.finiteIntermediateFieldValuativeRel F _ L'
    letI := TauCeti.finiteIntermediateFieldTopology F _ L'
    haveI := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField F _ L'
    (proPFiltration L p v).map
        (proPQuotientEqCongr p h : ProPQuotient L p →* ProPQuotient L' p) =
      proPFiltration L' p v := by
  subst h
  ext x
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- The transpose of `proPQuotientEqCongr p h` is the map induced by the identification of `L'` with
`L`. -/
theorem artinSchreierTranspose_proPQuotientEqCongr [Fact p.Prime] [CharP F p] (h : L = L') :
    artinSchreierTranspose p (proPQuotientEqCongr p h : ProPQuotient L p →ₜ* ProPQuotient L' p) =
      ArtinSchreierQuotient.map p (IntermediateField.equivOfEq h).symm.toRingEquiv.toRingHom := by
  subst h
  exact (artinSchreierTranspose_id p).trans (ArtinSchreierQuotient.map_id p).symm

end EqCongr

/-! ## Transposes and the pole filtration -/

section Pole

variable {p : ℕ} [Fact p.Prime] {F F' : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP F p] [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] [CharP F' p]

/-- Let `F` and `F'` be local fields of characteristic `p`, with uniformizers `ϖ` and `ϖ'`, and
`φ : ProPQuotient F p →ₜ* ProPQuotient F' p` a homomorphism mapping the filtration of
`ProPQuotient F p` at every positive index into that of `ProPQuotient F' p` (`hφ`). Then the
transpose of `φ` maps the class of an element `y` of `F'` with a pole of order at most `n` to the
class of an element of `F` with a pole of order at most `n`: such classes are those whose characters
kill the filtration at the index `n + 1`. -/
theorem artinSchreierTranspose_mk_mem_poleLE {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {ϖ' : 𝒪[F']}
    (hϖ' : Irreducible ϖ') (φ : ProPQuotient F p →ₜ* ProPQuotient F' p)
    (hφ : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (proPFiltration F p v).map (φ : ProPQuotient F p →* ProPQuotient F' p) ≤
        proPFiltration F' p v)
    {n : ℕ} {y : F'} (hy : y ∈ poleLE ϖ' n) :
    ∃ x ∈ poleLE ϖ n, artinSchreierTranspose p φ (ArtinSchreierQuotient.mk p y) =
      ArtinSchreierQuotient.mk p x := by
  let v : TauCeti.LocalFieldsRamification.RamificationIndexDomain :=
    ⟨((n + 1 : ℕ) : ℝ), Nat.cast_mem_ramificationIndexDomain _⟩
  have hv : 0 < (v : ℝ) := Nat.cast_pos.mpr n.succ_pos
  have hb : poleBound v = n := by
    change ⌈((n + 1 : ℕ) : ℝ)⌉₊ - 1 = n
    rw [Nat.ceil_natCast, Nat.add_sub_cancel]
  obtain ⟨x, hx⟩ := ArtinSchreierQuotient.mk_surjective p
    (artinSchreierTranspose p φ (ArtinSchreierQuotient.mk p y))
  have hy' : y ∈ artinSchreierRange F' p ⊔ poleLE ϖ' (poleBound v) := by
    rw [hb]
    exact AddSubgroup.mem_sup_right hy
  have hmem : x ∈ artinSchreierRange F p ⊔ poleLE ϖ n := by
    rw [← hb, ← forall_mem_proPFiltration_iff p hϖ hv.le x]
    intro τ hτ
    have h1 := (forall_mem_proPFiltration_iff p hϖ' hv.le y).mpr hy' (φ τ)
      (hφ v hv ⟨τ, hτ, rfl⟩)
    have h2 := artinSchreierProPChar_transpose p φ (ArtinSchreierQuotient.mk p y) τ
    rw [← hx, artinSchreierProPChar_apply_mk, artinSchreierProPChar_apply_mk, h1] at h2
    exact Multiplicative.toAdd.injective h2
  obtain ⟨a, ha, b, hb', hab⟩ := AddSubgroup.mem_sup.mp hmem
  refine ⟨b, hb', ?_⟩
  rw [← hx, ← hab, map_add, (ArtinSchreierQuotient.mk_eq_zero_iff p).mpr ha, zero_add]

variable {Ω : Type*} [Field Ω] [CharP Ω p]

/-- The chart `constantsChart ι hN hπ` sends a Laurent series to an element with a pole of order at
most `n` exactly when the coefficients of the series of index below `-(n : ℤ)` vanish. -/
theorem constantsChart_mem_poleLE_iff (ι : F →+* Ω) {N : ℕ} (hN : Nat.card 𝓀[F] = p ^ N)
    {π : 𝒪[F]} (hπ : Irreducible π) {n : ℕ} {z : LaurentSeries (powFixedSubfield Ω p N)} :
    constantsChart ι hN hπ z ∈ poleLE π n ↔ ∀ j < -(n : ℤ), z.coeff j = 0 := by
  rw [mem_poleLE_iff_symm_mem p hπ, constantsChart, RingEquiv.trans_apply,
    RingEquiv.symm_apply_apply, mem_laurentPoleLE_iff]
  simp only [coeff_laurentSeriesCongr, EmbeddingLike.map_eq_zero_iff]

/-- Let `F` and `F'` be local fields of characteristic `p` with residue fields of `p ^ N` elements
(`hN`, `hN'`) and uniformizers `π` and `π'` (`hπ`, `hπ'`), read in the charts
`constantsChart ι hN hπ` and `constantsChart ι' hN' hπ'` over the same field of constants, and
`φ : ProPQuotient F p →ₜ* ProPQuotient F' p` a homomorphism mapping the filtration of
`ProPQuotient F p` at every positive index into that of `ProPQuotient F' p` (`hφ`). Then the
transpose of `φ` maps the class of the image of a Laurent series with a pole of order at most `n`
under the chart of `F'` to the class of the image of such a series under the chart of `F`. -/
theorem artinSchreierTranspose_mk_constantsChart (ι : F →+* Ω) (ι' : F' →+* Ω) {N : ℕ}
    (hN : Nat.card 𝓀[F] = p ^ N) (hN' : Nat.card 𝓀[F'] = p ^ N) {π : 𝒪[F]} (hπ : Irreducible π)
    {π' : 𝒪[F']} (hπ' : Irreducible π') (φ : ProPQuotient F p →ₜ* ProPQuotient F' p)
    (hφ : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (proPFiltration F p v).map (φ : ProPQuotient F p →* ProPQuotient F' p) ≤
        proPFiltration F' p v)
    (n : ℕ) (z : LaurentSeries (powFixedSubfield Ω p N)) (hz : ∀ j < -(n : ℤ), z.coeff j = 0) :
    ∃ z' : LaurentSeries (powFixedSubfield Ω p N), (∀ j < -(n : ℤ), z'.coeff j = 0) ∧
      artinSchreierTranspose p φ (ArtinSchreierQuotient.mk p (constantsChart ι' hN' hπ' z)) =
        ArtinSchreierQuotient.mk p (constantsChart ι hN hπ z') := by
  obtain ⟨x, hx, h⟩ := artinSchreierTranspose_mk_mem_poleLE hπ hπ' φ hφ
    ((constantsChart_mem_poleLE_iff ι' hN' hπ').mpr hz)
  refine ⟨(constantsChart ι hN hπ).symm x, (constantsChart_mem_poleLE_iff ι hN hπ).mp ?_, ?_⟩
  · rwa [RingEquiv.apply_symm_apply]
  · rw [h, RingEquiv.apply_symm_apply]

end Pole

/-! ## Artin–Schreier characters of intermediate fields -/

section Pairing

variable {E : Type*} [Field E] (p : ℕ) [hp : Fact p.Prime] [CharP E p]

omit hp in
private theorem zmodCast_injective (R : Type*) [Ring R] [CharP R p] :
    Function.Injective (ZMod.cast : ZMod p → R) := fun a b h ↦
  ZMod.castHom_injective R (by simpa only [ZMod.castHom_apply] using h)

private theorem map_zmodCast {R S G : Type*} [Ring R] [Ring S] [FunLike G R S]
    [RingHomClass G R S] (φ : G) (c : ZMod p) : φ (ZMod.cast c) = ZMod.cast c := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [ZMod.cast_eq_val, ZMod.cast_eq_val, map_natCast]

omit hp [CharP E p] in
private theorem map_mk_one (g : ProPQuotient E p ≃ₜ* ProPQuotient E p) :
    g (QuotientGroup.mk 1) = QuotientGroup.mk 1 := by
  rw [QuotientGroup.mk_one, map_one]

/-- The Artin–Schreier character of an element `x` of an intermediate field `L` of
`AlgebraicClosure E`, computed in `AlgebraicClosure E`: for every solution `y` there of
`y ^ p - y = x`, the value at `σ` is the difference `galoisAut (absoluteGaloisGroupIncl L σ) y - y`,
an element of the prime field. -/
theorem artinSchreierCharacter_eq_galoisAut (L : IntermediateField E (AlgebraicClosure E)) (x : L)
    (σ : Field.absoluteGaloisGroup L) {y : AlgebraicClosure E}
    (hy : y ^ p - y = (x : AlgebraicClosure E)) :
    (ZMod.cast (artinSchreierCharacter p x σ).toAdd : AlgebraicClosure E) =
      galoisAut (absoluteGaloisGroupIncl L σ) y - y := by
  have hz : (algebraicClosureEquiv L).symm y ^ p - (algebraicClosureEquiv L).symm y =
      algebraMap L (AlgebraicClosure L) x := by
    rw [← map_pow, ← map_sub, hy]
    exact (algebraicClosureEquiv L).symm.commutes x
  rw [galoisAut_absoluteGaloisGroupIncl_apply, galoisAut_apply_eq_add p hz σ, map_add,
    map_zmodCast, AlgEquiv.apply_symm_apply, add_sub_cancel_left]

variable {p} {M M' : IntermediateField E (AlgebraicClosure E)} (τ : Field.absoluteGaloisGroup E)
  {ρ : M →+* M'} (hρ : ∀ x : M, (ρ x : AlgebraicClosure E) = galoisAut τ x)
include hρ

omit hp [CharP E p] in
/-- For a field homomorphism `ρ : M →+* M'` that is the restriction of `τ`, every `σ` in the
absolute Galois group of `M'` has a conjugate by `τ` in that of `M`. -/
private theorem exists_absoluteGaloisGroupIncl_eq_conj (σ : Field.absoluteGaloisGroup M') :
    ∃ σ' : Field.absoluteGaloisGroup M,
      absoluteGaloisGroupIncl M σ' = τ⁻¹ * absoluteGaloisGroupIncl M' σ * τ := by
  have hmem : τ⁻¹ * absoluteGaloisGroupIncl M' σ * τ ∈ M.fixingSubgroup := by
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun m hm ↦ ?_
    change galoisAut (τ⁻¹ * absoluteGaloisGroupIncl M' σ * τ) m = m
    have h1 : galoisAut τ m = (ρ ⟨m, hm⟩ : AlgebraicClosure E) := (hρ ⟨m, hm⟩).symm
    have h2 : galoisAut (absoluteGaloisGroupIncl M' σ) (ρ ⟨m, hm⟩ : AlgebraicClosure E) =
        (ρ ⟨m, hm⟩ : AlgebraicClosure E) :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp
        (absoluteGaloisGroupIncl_mem_fixingSubgroup M' σ) _ (ρ ⟨m, hm⟩).2
    calc galoisAut (τ⁻¹ * absoluteGaloisGroupIncl M' σ * τ) m
        = galoisAut τ⁻¹ (galoisAut (absoluteGaloisGroupIncl M' σ) (galoisAut τ m)) := rfl
      _ = galoisAut (τ⁻¹ * τ) m := by rw [h1, h2, ← h1]; rfl
      _ = m := by rw [inv_mul_cancel]; rfl
  obtain ⟨σ', hσ'⟩ := (range_absoluteGaloisGroupIncl M).ge hmem
  exact ⟨σ', hσ'⟩

/-- For a field homomorphism `ρ : M →+* M'` between intermediate fields of `AlgebraicClosure E` that
is the restriction of `τ` (`hρ`), the Artin–Schreier character of `ρ x` at `σ` is that of `x` at the
conjugate `σ'` of `σ` by `τ` (`hσ`). -/
theorem artinSchreierCharacter_map_eq (x : M) {σ : Field.absoluteGaloisGroup M'}
    {σ' : Field.absoluteGaloisGroup M}
    (hσ : absoluteGaloisGroupIncl M σ' = τ⁻¹ * absoluteGaloisGroupIncl M' σ * τ) :
    artinSchreierCharacter p (ρ x) σ = artinSchreierCharacter p x σ' := by
  obtain ⟨y, hy⟩ := exists_pow_sub_eq p (x : AlgebraicClosure E)
  have hy' : galoisAut τ y ^ p - galoisAut τ y = (ρ x : AlgebraicClosure E) := by
    rw [hρ, ← map_pow, ← map_sub, hy]
  refine Multiplicative.toAdd.injective (zmodCast_injective p (AlgebraicClosure E) ?_)
  rw [artinSchreierCharacter_eq_galoisAut p M' (ρ x) σ hy',
    ← map_zmodCast p (galoisAut τ) (artinSchreierCharacter p x σ').toAdd,
    artinSchreierCharacter_eq_galoisAut p M x σ' hy, hσ, map_sub]
  congr 1
  change _ = galoisAut (τ * (τ⁻¹ * absoluteGaloisGroupIncl M' σ * τ)) y
  rw [show τ * (τ⁻¹ * absoluteGaloisGroupIncl M' σ * τ) = absoluteGaloisGroupIncl M' σ * τ by
    group]
  rfl

omit hp [CharP E p] in
/-- For a field homomorphism `ρ : M →+* M'` that is the restriction of `τ` (`hρ`), every element `γ`
of `ProPQuotient M' p` has an element of `ProPQuotient M p` whose image in `ProPQuotient E p` is
that of `γ` conjugated by the class of `τ`. -/
theorem exists_proPIncl_eq_conj (γ : ProPQuotient M' p) :
    ∃ γ' : ProPQuotient M p, proPIncl M p γ' =
      (QuotientGroup.mk τ)⁻¹ * proPIncl M' p γ * QuotientGroup.mk τ := by
  induction γ using QuotientGroup.induction_on with
  | H σ =>
    obtain ⟨σ', hσ'⟩ := exists_absoluteGaloisGroupIncl_eq_conj τ hρ σ
    exact ⟨QuotientGroup.mk σ', congrArg QuotientGroup.mk hσ'⟩

/-- For a field homomorphism `ρ : M →+* M'` that is the restriction of `τ` (`hρ`), with `M` inside
`maximalPExtension E p` (`hM`), the linear form of `γ` composed with the map induced by `ρ` is the
linear form of the element `γ'` of `ProPQuotient M p` whose image in `ProPQuotient E p` is that of
`γ` conjugated by the class of `τ` (`hγ`). -/
theorem artinSchreierProPChar_map_eq (hM : M ≤ maximalPExtension E p) {γ : ProPQuotient M' p}
    {γ' : ProPQuotient M p}
    (hγ : proPIncl M p γ' = (QuotientGroup.mk τ)⁻¹ * proPIncl M' p γ * QuotientGroup.mk τ)
    (q : ArtinSchreierQuotient M p) :
    (artinSchreierProPChar p γ).toAdd (ArtinSchreierQuotient.map p ρ q) =
      (artinSchreierProPChar p γ').toAdd q := by
  induction γ using QuotientGroup.induction_on with
  | H σ =>
    obtain ⟨σ', hσ'⟩ := exists_absoluteGaloisGroupIncl_eq_conj τ hρ σ
    obtain rfl : γ' = QuotientGroup.mk σ' :=
      injective_proPIncl hM (hγ.trans (congrArg QuotientGroup.mk hσ').symm)
    obtain ⟨x, rfl⟩ := ArtinSchreierQuotient.mk_surjective p q
    rw [ArtinSchreierQuotient.map_mk, artinSchreierProPChar_mk, artinSchreierProPChar_mk,
      artinSchreierChar_apply_mk, artinSchreierChar_apply_mk,
      artinSchreierCharacter_map_eq τ hρ x hσ']

/-- Let `M ≤ maximalPExtension E p` (`hM`), `N ≤ maximalPExtension E p` (`hN`), `M'` and `N'` be
intermediate fields of `AlgebraicClosure E`, and `φ`, `φ'` homomorphisms from the maximal pro-`p`
quotients of `M`, `M'` to those of `N`, `N'` that are `g` read through the maps `proPIncl` (`hφ`,
`hφ'`). Let `ρ : M →+* M'` and `ρ' : N →+* N'` be restrictions of `τ` and `τ'` (`hρ`, `hρ'`), where
`g` sends the class of `τ` to that of `τ'` (`hτ`). Then the transposes of `φ` and `φ'` commute with
the maps induced by `ρ` and `ρ'`: this is the transpose of the fact that `g` turns conjugation by
the class of `τ` into conjugation by that of `τ'`. -/
theorem artinSchreierTranspose_comp_map_eq_map_comp
    {N N' : IntermediateField E (AlgebraicClosure E)} (hM : M ≤ maximalPExtension E p)
    (hN : N ≤ maximalPExtension E p) (g : ProPQuotient E p ≃ₜ* ProPQuotient E p)
    {φ : ProPQuotient M p →ₜ* ProPQuotient N p} {φ' : ProPQuotient M' p →ₜ* ProPQuotient N' p}
    (hφ : ∀ x, proPIncl N p (φ x) = g (proPIncl M p x))
    (hφ' : ∀ x, proPIncl N' p (φ' x) = g (proPIncl M' p x)) {τ' : Field.absoluteGaloisGroup E}
    (hτ : g (QuotientGroup.mk τ) = QuotientGroup.mk τ') {ρ' : N →+* N'}
    (hρ' : ∀ x : N, (ρ' x : AlgebraicClosure E) = galoisAut τ' x) :
    artinSchreierTranspose p φ' ∘ₗ ArtinSchreierQuotient.map p ρ' =
      ArtinSchreierQuotient.map p ρ ∘ₗ artinSchreierTranspose p φ :=
  LinearMap.ext fun q ↦ eq_of_forall_artinSchreierProPChar_eq p fun γ ↦ by
    obtain ⟨γ', hγ'⟩ := exists_proPIncl_eq_conj τ hρ γ
    rw [LinearMap.comp_apply, LinearMap.comp_apply, artinSchreierProPChar_transpose,
      artinSchreierProPChar_map_eq τ hρ hM hγ', artinSchreierProPChar_transpose]
    refine artinSchreierProPChar_map_eq τ' hρ' hN ?_ q
    rw [hφ, hγ', map_mul, map_mul, map_inv, hτ, hφ']

end Pairing

/-! ## The towers matched by `g` -/

section Tower

variable (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  (p : ℕ) [hp : Fact p.Prime] [CharP E p] (g : ProPQuotient E p ≃ₜ* ProPQuotient E p)
  (hg : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
    (proPFiltration E p v).map (g : ProPQuotient E p →* ProPQuotient E p) = proPFiltration E p v)
  (K : IntermediateField E (AlgebraicClosure E)) [FiniteDimensional E K] [IsGalois E K]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeExtension E K]
  [ValuativeRel (proPCorrespondingField g K)] [TopologicalSpace (proPCorrespondingField g K)]
  [IsNonarchimedeanLocalField (proPCorrespondingField g K)]
  [ValuativeExtension E (proPCorrespondingField g K)] (hK : K ≤ maximalPExtension E p)

private theorem ringChar_residueField_eq : ringChar 𝓀[E] = p :=
  ringChar_residueField_of_charP E p hp.out.ne_zero

include hg hK in
/-- For `K` finite Galois over `E` inside `maximalPExtension E p` (`hK`) and `g` respecting the
filtrations at the positive indices (`hg`), the residue fields of `proPCorrespondingField g K` and
of `K` have the same number of elements, the two fields having the same residue degree over `E`. -/
theorem natCard_residueField_proPCorrespondingField :
    Nat.card 𝓀[proPCorrespondingField g K] = Nat.card 𝓀[K] := by
  rw [TauCeti.natCard_residueField E (proPCorrespondingField g K), TauCeti.natCard_residueField E K,
    inertiaDegree_proPCorrespondingField g K hK (ringChar_residueField_eq E p)
      (ringChar_residueField_eq E p) hg]

include hg hK in
/-- For `K` finite Galois over `E` inside `maximalPExtension E p` (`hK`) and `g` respecting the
filtrations at the positive indices (`hg`), `proPCorrespondingField g K` and `K` have the same
constants in `AlgebraicClosure E`. -/
theorem inf_constantSubfield_proPCorrespondingField :
    (proPCorrespondingField g K).toSubfield ⊓ constantSubfield (AlgebraicClosure E) p =
      K.toSubfield ⊓ constantSubfield (AlgebraicClosure E) p :=
  inf_constantSubfield_eq_of_natCard_eq p _ K
    (natCard_residueField_proPCorrespondingField E p g hg K hK)

include hg hK in
/-- For `K` finite Galois over `E` inside `maximalPExtension E p` (`hK`) and `g` respecting the
filtrations at the positive indices (`hg`), the field corresponding under `g` to the level `s` of
the unramified tower of `K` is the level `s` of the unramified tower of
`proPCorrespondingField g K`: it contains `proPCorrespondingField g K`, and has the residue degree
and the degree over `E` of that level ([Abrashkin 2010, §6][Abrashkin2010], where it is stated
without proof). -/
theorem proPCorrespondingField_unramifiedTower (s : ℕ) :
    proPCorrespondingField g (unramifiedTower K p s) =
      unramifiedTower (proPCorrespondingField g K) p s := by
  have hKs := unramifiedTower_le_maximalPExtension K p hK s
  have h₀ := ringChar_residueField_eq E p
  let := TauCeti.finiteIntermediateFieldValuativeRel E _ (unramifiedTower K p s)
  let := TauCeti.finiteIntermediateFieldTopology E _ (unramifiedTower K p s)
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _ (unramifiedTower K p s)
  have := TauCeti.finiteIntermediateField_valuativeExtension E _ (unramifiedTower K p s)
  let := TauCeti.finiteIntermediateFieldValuativeRel E _
    (proPCorrespondingField g (unramifiedTower K p s))
  let := TauCeti.finiteIntermediateFieldTopology E _
    (proPCorrespondingField g (unramifiedTower K p s))
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _
    (proPCorrespondingField g (unramifiedTower K p s))
  have := TauCeti.finiteIntermediateField_valuativeExtension E _
    (proPCorrespondingField g (unramifiedTower K p s))
  refine eq_unramifiedTower_of_le (proPCorrespondingField g K) p
    (proPCorrespondingField_mono g (le_unramifiedTower K p s)) ?_ ?_
  · rw [inertiaDegree_proPCorrespondingField g _ hKs h₀ h₀ hg, inertiaDegree_unramifiedTower,
      inertiaDegree_proPCorrespondingField g K hK h₀ h₀ hg]
  · rw [finrank_proPCorrespondingField g _ hKs, finrank_unramifiedTower,
      finrank_proPCorrespondingField g K hK]

/-- The isomorphism of the maximal pro-`p` quotients of the levels `s` of the unramified towers of
`K` and of `proPCorrespondingField g K` induced by `g`, for `K` finite Galois over `E` inside
`maximalPExtension E p` (`hK`) and `g` respecting the filtrations at the positive indices (`hg`):
`proPSubgroupEquiv` for the level of `K`, followed by the identification of the corresponding field
with the level of `proPCorrespondingField g K`. In the paper, this is `g` on the Galois group of
`maximalPExtension E p` over `unramifiedTower K p s`, which `g` maps onto the Galois group of
`maximalPExtension E p` over `unramifiedTower (proPCorrespondingField g K) p s`
([Abrashkin 2010, §6][Abrashkin2010]). -/
def towerEquiv (s : ℕ) : ProPQuotient (unramifiedTower K p s) p ≃ₜ*
    ProPQuotient (unramifiedTower (proPCorrespondingField g K) p s) p :=
  (proPSubgroupEquiv g (unramifiedTower K p s)
    (unramifiedTower_le_maximalPExtension K p hK s)).trans
    (proPQuotientEqCongr p (proPCorrespondingField_unramifiedTower E p g hg K hK s))

/-- `towerEquiv E p g hg K hK s` is `g` read through the maps `proPIncl`. -/
theorem proPIncl_towerEquiv (s : ℕ) (x : ProPQuotient (unramifiedTower K p s) p) :
    proPIncl (unramifiedTower (proPCorrespondingField g K) p s) p (towerEquiv E p g hg K hK s x) =
      g (proPIncl (unramifiedTower K p s) p x) := by
  rw [towerEquiv, ContinuousMulEquiv.trans_apply, proPIncl_proPQuotientEqCongr,
    proPIncl_proPSubgroupEquiv]

/-- For `K` finite Galois over `E` inside `maximalPExtension E p` (`hK`) and `g` respecting the
filtrations at the positive indices (`hg`), `towerEquiv E p g hg K hK s` maps the filtration of the
maximal pro-`p` quotient of the level `s` of the tower of `K` at every positive index `w` onto that
of the level `s` of the tower of `proPCorrespondingField g K`, for Tau Ceti's structures of local
fields on the levels. -/
theorem map_towerEquiv_proPFiltration (s : ℕ)
    (w : TauCeti.LocalFieldsRamification.RamificationIndexDomain) (hw : 0 < (w : ℝ)) :
    letI := TauCeti.finiteIntermediateFieldValuativeRel E _ (unramifiedTower K p s)
    letI := TauCeti.finiteIntermediateFieldTopology E _ (unramifiedTower K p s)
    haveI := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _ (unramifiedTower K p s)
    letI := TauCeti.finiteIntermediateFieldValuativeRel E _
      (unramifiedTower (proPCorrespondingField g K) p s)
    letI := TauCeti.finiteIntermediateFieldTopology E _
      (unramifiedTower (proPCorrespondingField g K) p s)
    haveI := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _
      (unramifiedTower (proPCorrespondingField g K) p s)
    (proPFiltration (unramifiedTower K p s) p w).map (towerEquiv E p g hg K hK s :
        ProPQuotient (unramifiedTower K p s) p →*
          ProPQuotient (unramifiedTower (proPCorrespondingField g K) p s) p) =
      proPFiltration (unramifiedTower (proPCorrespondingField g K) p s) p w := by
  have hKs := unramifiedTower_le_maximalPExtension K p hK s
  have h₀ := ringChar_residueField_eq E p
  let := TauCeti.finiteIntermediateFieldValuativeRel E _ (unramifiedTower K p s)
  let := TauCeti.finiteIntermediateFieldTopology E _ (unramifiedTower K p s)
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _ (unramifiedTower K p s)
  have := TauCeti.finiteIntermediateField_valuativeExtension E _ (unramifiedTower K p s)
  let := TauCeti.finiteIntermediateFieldValuativeRel E _
    (proPCorrespondingField g (unramifiedTower K p s))
  let := TauCeti.finiteIntermediateFieldTopology E _
    (proPCorrespondingField g (unramifiedTower K p s))
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _
    (proPCorrespondingField g (unramifiedTower K p s))
  have := TauCeti.finiteIntermediateField_valuativeExtension E _
    (proPCorrespondingField g (unramifiedTower K p s))
  have hc : (towerEquiv E p g hg K hK s : ProPQuotient (unramifiedTower K p s) p →*
      ProPQuotient (unramifiedTower (proPCorrespondingField g K) p s) p) =
        (proPQuotientEqCongr p (proPCorrespondingField_unramifiedTower E p g hg K hK s) :
          ProPQuotient (proPCorrespondingField g (unramifiedTower K p s)) p →*
            ProPQuotient (unramifiedTower (proPCorrespondingField g K) p s) p).comp
          (proPSubgroupEquiv g (unramifiedTower K p s) hKs :
            ProPQuotient (unramifiedTower K p s) p →*
              ProPQuotient (proPCorrespondingField g (unramifiedTower K p s)) p) :=
    MonoidHom.ext fun _ ↦ rfl
  rw [hc, ← Subgroup.map_map,
    map_proPSubgroupEquiv_proPFiltration g (unramifiedTower K p s) hKs h₀ h₀ hg w hw]
  exact map_proPQuotientEqCongr_proPFiltration p _ w

/-- For `K` finite Galois over `E` inside `maximalPExtension E p` (`hK`) and `g` respecting the
filtrations at the positive indices (`hg`), `towerEquiv E p g hg K hK s` maps the image of the
inertia subgroup of the level `s` of the tower of `K` onto that of the level `s` of the tower of
`proPCorrespondingField g K`, for Tau Ceti's structures of local fields on the levels: both are the
filtrations at the index `1`. -/
theorem map_towerEquiv_proPInertiaSubgroup (s : ℕ) :
    letI := TauCeti.finiteIntermediateFieldValuativeRel E _ (unramifiedTower K p s)
    letI := TauCeti.finiteIntermediateFieldTopology E _ (unramifiedTower K p s)
    haveI := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _ (unramifiedTower K p s)
    letI := TauCeti.finiteIntermediateFieldValuativeRel E _
      (unramifiedTower (proPCorrespondingField g K) p s)
    letI := TauCeti.finiteIntermediateFieldTopology E _
      (unramifiedTower (proPCorrespondingField g K) p s)
    haveI := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _
      (unramifiedTower (proPCorrespondingField g K) p s)
    (proPInertiaSubgroup (unramifiedTower K p s) p).map (towerEquiv E p g hg K hK s :
        ProPQuotient (unramifiedTower K p s) p →*
          ProPQuotient (unramifiedTower (proPCorrespondingField g K) p s) p) =
      proPInertiaSubgroup (unramifiedTower (proPCorrespondingField g K) p s) p := by
  have h₀ := ringChar_residueField_eq E p
  let := TauCeti.finiteIntermediateFieldValuativeRel E _ (unramifiedTower K p s)
  let := TauCeti.finiteIntermediateFieldTopology E _ (unramifiedTower K p s)
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _ (unramifiedTower K p s)
  have := TauCeti.finiteIntermediateField_valuativeExtension E _ (unramifiedTower K p s)
  let := TauCeti.finiteIntermediateFieldValuativeRel E _
    (unramifiedTower (proPCorrespondingField g K) p s)
  let := TauCeti.finiteIntermediateFieldTopology E _
    (unramifiedTower (proPCorrespondingField g K) p s)
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _
    (unramifiedTower (proPCorrespondingField g K) p s)
  have := TauCeti.finiteIntermediateField_valuativeExtension E _
    (unramifiedTower (proPCorrespondingField g K) p s)
  let one : TauCeti.LocalFieldsRamification.RamificationIndexDomain := ⟨1, by norm_num⟩
  have h1 : 0 ≤ (one : ℝ) := zero_le_one
  rw [← proPFiltration_eq_proPInertiaSubgroup _ p
      ((Algebra.ringChar_eq 𝓀[E] 𝓀[unramifiedTower K p s]).symm.trans h₀) h1 le_rfl,
    ← proPFiltration_eq_proPInertiaSubgroup _ p
      ((Algebra.ringChar_eq 𝓀[E] 𝓀[unramifiedTower (proPCorrespondingField g K) p s]).symm.trans h₀)
      h1 le_rfl]
  exact map_towerEquiv_proPFiltration E p g hg K hK s one zero_lt_one

/-- The transpose of `towerEquiv E p g hg K hK s`, from the Artin–Schreier quotient of the level `s`
of the tower of `proPCorrespondingField g K` to that of the level `s` of the tower of `K`, for `K`
finite Galois over `E` inside `maximalPExtension E p` (`hK`) and `g` respecting the filtrations at
the positive indices (`hg`). The paper's morphism of the level `s` is the map induced by `g` from
the inertia subgroup of the Galois group of `maximalPExtension E p` over `unramifiedTower K p s` to
that over `unramifiedTower (proPCorrespondingField g K) p s`, made abelian and reduced modulo `p`,
with scalars extended to the residue field of `maximalPExtension E p`, which
`maximalPExtensionConstantField E p` models; its transpose is the map this one induces on the
quotients by the integral classes ([Abrashkin 2010, §§3.1, 6][Abrashkin2010]). -/
def towerTranspose (s : ℕ) :
    ArtinSchreierQuotient (unramifiedTower (proPCorrespondingField g K) p s) p →ₗ[ZMod p]
      ArtinSchreierQuotient (unramifiedTower K p s) p :=
  artinSchreierTranspose p (towerEquiv E p g hg K hK s :
    ProPQuotient (unramifiedTower K p s) p →ₜ*
      ProPQuotient (unramifiedTower (proPCorrespondingField g K) p s) p)

variable {N0 : ℕ} (hN : Nat.card 𝓀[K] = p ^ N0) {π : 𝒪[K]} (hπ : Irreducible π)
  (hN' : Nat.card 𝓀[proPCorrespondingField g K] = p ^ N0) {π' : 𝒪[proPCorrespondingField g K]}
  (hπ' : Irreducible π')

/-- For `K` finite Galois over `E` inside `maximalPExtension E p` (`hK`), `g` respecting the
filtrations at the positive indices (`hg`), and the charts of the towers of `K` and of
`proPCorrespondingField g K` in uniformizers `π` and `π'` (`hπ`, `hπ'`), with residue fields of
`p ^ N0` elements (`hN`, `hN'`): `towerTranspose E p g hg K hK s` maps the class of the image of a
Laurent series with a pole of order at most `n` under the chart of the level of
`proPCorrespondingField g K` to the class of the image of such a series under the chart of the level
of `K`. -/
theorem towerTranspose_mk_poleLE (s n : ℕ)
    (z : LaurentSeries (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s)))
    (hz : ∀ j < -(n : ℤ), z.coeff j = 0) :
    ∃ z' : LaurentSeries (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s)),
      (∀ j < -(n : ℤ), z'.coeff j = 0) ∧
        towerTranspose E p g hg K hK s
            (ArtinSchreierQuotient.mk p (unramifiedTowerChart hN' hπ' s z)) =
          ArtinSchreierQuotient.mk p (unramifiedTowerChart hN hπ s z') := by
  let := TauCeti.finiteIntermediateFieldValuativeRel E _ (unramifiedTower K p s)
  let := TauCeti.finiteIntermediateFieldTopology E _ (unramifiedTower K p s)
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _ (unramifiedTower K p s)
  have := TauCeti.finiteIntermediateField_valuativeExtension E _ (unramifiedTower K p s)
  let := TauCeti.finiteIntermediateFieldValuativeRel E _
    (unramifiedTower (proPCorrespondingField g K) p s)
  let := TauCeti.finiteIntermediateFieldTopology E _
    (unramifiedTower (proPCorrespondingField g K) p s)
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _
    (unramifiedTower (proPCorrespondingField g K) p s)
  have := TauCeti.finiteIntermediateField_valuativeExtension E _
    (unramifiedTower (proPCorrespondingField g K) p s)
  exact artinSchreierTranspose_mk_constantsChart (unramifiedTower K p s).val.toRingHom
    (unramifiedTower (proPCorrespondingField g K) p s).val.toRingHom
    (by rw [natCard_residueField_unramifiedTower, hN, ← pow_mul])
    (by rw [natCard_residueField_unramifiedTower, hN', ← pow_mul])
    (irreducible_algebraMap_unramifiedTower K p s hπ)
    (irreducible_algebraMap_unramifiedTower _ p s hπ') _
    (fun v hv ↦ le_of_eq (map_towerEquiv_proPFiltration E p g hg K hK s v hv)) n z hz

/-- The same for the transpose of the inverse of `towerEquiv E p g hg K hK s`, with the charts
exchanged. -/
private theorem towerTranspose_symm_mk_poleLE (s n : ℕ)
    (z : LaurentSeries (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s)))
    (hz : ∀ j < -(n : ℤ), z.coeff j = 0) :
    ∃ z' : LaurentSeries (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s)),
      (∀ j < -(n : ℤ), z'.coeff j = 0) ∧
        artinSchreierTranspose p ((towerEquiv E p g hg K hK s).symm :
            ProPQuotient (unramifiedTower (proPCorrespondingField g K) p s) p →ₜ*
              ProPQuotient (unramifiedTower K p s) p)
            (ArtinSchreierQuotient.mk p (unramifiedTowerChart hN hπ s z)) =
          ArtinSchreierQuotient.mk p (unramifiedTowerChart hN' hπ' s z') := by
  let := TauCeti.finiteIntermediateFieldValuativeRel E _ (unramifiedTower K p s)
  let := TauCeti.finiteIntermediateFieldTopology E _ (unramifiedTower K p s)
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _ (unramifiedTower K p s)
  have := TauCeti.finiteIntermediateField_valuativeExtension E _ (unramifiedTower K p s)
  let := TauCeti.finiteIntermediateFieldValuativeRel E _
    (unramifiedTower (proPCorrespondingField g K) p s)
  let := TauCeti.finiteIntermediateFieldTopology E _
    (unramifiedTower (proPCorrespondingField g K) p s)
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _
    (unramifiedTower (proPCorrespondingField g K) p s)
  have := TauCeti.finiteIntermediateField_valuativeExtension E _
    (unramifiedTower (proPCorrespondingField g K) p s)
  refine artinSchreierTranspose_mk_constantsChart
    (unramifiedTower (proPCorrespondingField g K) p s).val.toRingHom
    (unramifiedTower K p s).val.toRingHom
    (by rw [natCard_residueField_unramifiedTower, hN', ← pow_mul])
    (by rw [natCard_residueField_unramifiedTower, hN, ← pow_mul])
    (irreducible_algebraMap_unramifiedTower _ p s hπ')
    (irreducible_algebraMap_unramifiedTower K p s hπ) _ (fun v hv ↦ ?_) n z hz
  rintro _ ⟨τ, hτ, rfl⟩
  have h : (proPFiltration (unramifiedTower K p s) p v).map (towerEquiv E p g hg K hK s :
      ProPQuotient (unramifiedTower K p s) p →*
        ProPQuotient (unramifiedTower (proPCorrespondingField g K) p s) p) =
      proPFiltration (unramifiedTower (proPCorrespondingField g K) p s) p v :=
    map_towerEquiv_proPFiltration E p g hg K hK s v hv
  rw [← h] at hτ
  obtain ⟨τ₀, hτ₀, rfl⟩ := hτ
  change (towerEquiv E p g hg K hK s).symm (towerEquiv E p g hg K hK s τ₀) ∈ _
  rwa [ContinuousMulEquiv.symm_apply_apply]

/-- For `K` finite Galois over `E` inside `maximalPExtension E p` (`hK`), `g` respecting the
filtrations at the positive indices (`hg`), and the charts of the towers of `K` and of
`proPCorrespondingField g K` in uniformizers `π` and `π'` (`hπ`, `hπ'`), with residue fields of
`p ^ N0` elements (`hN`, `hN'`): `towerTranspose E p g hg K hK s` maps the class of the image of a
power series under the chart of the level of `proPCorrespondingField g K` to the class of the image
of a power series under the chart of the level of `K`. -/
theorem towerTranspose_mk_integral (s : ℕ) :
    ∀ z ∈ integralPart (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s)),
      ∃ z' ∈ integralPart (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s)),
        towerTranspose E p g hg K hK s
            (ArtinSchreierQuotient.mk p (unramifiedTowerChart hN' hπ' s z)) =
          ArtinSchreierQuotient.mk p (unramifiedTowerChart hN hπ s z') :=
  polarConj_cond_of_pole p (towerTranspose_mk_poleLE E p g hg K hK hN hπ hN' hπ' s)

/-- For `K` finite Galois over `E` inside `maximalPExtension E p` (`hK`) and `g` respecting the
filtrations at the positive indices (`hg`), the transposes `towerTranspose E p g hg K hK s` commute
with the maps induced by the inclusions of the levels `s` and `s + 1` of the two towers. -/
theorem towerTranspose_comp_map_inclusion (s : ℕ) :
    towerTranspose E p g hg K hK (s + 1) ∘ₗ ArtinSchreierQuotient.map p
        (IntermediateField.inclusion
          (unramifiedTower_mono (proPCorrespondingField g K) p (Nat.le_succ s))).toRingHom =
      ArtinSchreierQuotient.map p
        (IntermediateField.inclusion (unramifiedTower_mono K p (Nat.le_succ s))).toRingHom ∘ₗ
          towerTranspose E p g hg K hK s :=
  artinSchreierTranspose_comp_map_eq_map_comp 1 (fun _ ↦ rfl)
    (unramifiedTower_le_maximalPExtension K p hK s)
    (unramifiedTower_le_maximalPExtension _ p (proPCorrespondingField_le_maximalPExtension g K) s)
    g (proPIncl_towerEquiv E p g hg K hK s) (proPIncl_towerEquiv E p g hg K hK (s + 1))
    (map_mk_one p g) (fun _ ↦ rfl)

/-- The compatible system of the transposes `towerTranspose E p g hg K hK s`, read in the charts of
the unramified towers of `K` and of `proPCorrespondingField g K` in uniformizers `π` and `π'` (`hπ`,
`hπ'`), whose residue fields have `p ^ N0` elements (`hN`, `hN'`), for `K` finite Galois over `E`
inside `maximalPExtension E p` (`hK`) and `g` respecting the filtrations at the positive indices
(`hg`). This is the paper's compatible system of the morphisms of the levels induced by `g`, in
transposed form, read in the charts of the paper's uniformizers of `K` and of
`proPCorrespondingField g K`, here `π` and `π'` ([Abrashkin 2010, §§3.3, 6][Abrashkin2010]). -/
def galoisSystem : CompatibleSystem (AlgebraicClosure E) p N0 :=
  CompatibleSystem.ofUnramifiedTower hN hπ hN' hπ' (towerTranspose E p g hg K hK)
    (towerTranspose_mk_integral E p g hg K hK hN hπ hN' hπ')
    (towerTranspose_comp_map_inclusion E p g hg K hK)

/-- The endomorphism of level `s` of `galoisSystem E p g hg K hK hN hπ hN' hπ'` is `polarConj p` of
`towerTranspose E p g hg K hK s` for the charts of the two towers at the level `s`. -/
theorem galoisSystem_toLinearMap (s : ℕ) :
    (galoisSystem E p g hg K hK hN hπ hN' hπ').toLinearMap s =
      polarConj p (unramifiedTowerChart hN hπ s) (unramifiedTowerChart hN' hπ' s)
        (towerTranspose E p g hg K hK s)
        (towerTranspose_mk_integral E p g hg K hK hN hπ hN' hπ' s) :=
  rfl

/-- The transpose of the inverse of an isomorphism, composed with its transpose, is the identity. -/
private theorem artinSchreierTranspose_symm_comp {F F' : Type*} [Field F] [Field F'] [CharP F p]
    [CharP F' p] (φ : ProPQuotient F p ≃ₜ* ProPQuotient F' p) :
    artinSchreierTranspose p (φ.symm : ProPQuotient F' p →ₜ* ProPQuotient F p) ∘ₗ
      artinSchreierTranspose p (φ : ProPQuotient F p →ₜ* ProPQuotient F' p) = LinearMap.id := by
  rw [← artinSchreierTranspose_comp]
  have h : (φ : ProPQuotient F p →ₜ* ProPQuotient F' p).comp
      (φ.symm : ProPQuotient F' p →ₜ* ProPQuotient F p) = ContinuousMonoidHom.id _ :=
    ContinuousMonoidHom.ext fun x ↦ φ.apply_symm_apply x
  rw [h, artinSchreierTranspose_id]

/-- For `K` finite Galois over `E` inside `maximalPExtension E p` (`hK`), `g` respecting the
filtrations at the positive indices (`hg`), and the charts of the towers of `K` and of
`proPCorrespondingField g K` in uniformizers `π` and `π'` (`hπ`, `hπ'`), with residue fields of
`p ^ N0` elements (`hN`, `hN'`) and `N0 ≠ 0`, the system `galoisSystem E p g hg K hK hN hπ hN' hπ'`
is injective and preserves the pole filtration at every level: `towerEquiv E p g hg K hK s` and its
inverse respect the filtrations at the positive indices, and the classes with a pole of order at
most `n` are those whose characters kill the filtration at the index `n + 1`. -/
theorem isFiltered_galoisSystem [NeZero N0] :
    (galoisSystem E p g hg K hK hN hπ hN' hπ').IsFiltered := by
  intro s
  rw [galoisSystem_toLinearMap]
  exact ⟨injective_polarConj p _ _ _ _ _
      (polarConj_cond_of_pole p (towerTranspose_symm_mk_poleLE E p g hg K hK hN hπ hN' hπ' s))
      (artinSchreierTranspose_symm_comp p (towerEquiv E p g hg K hK s)),
    mapsPoleFiltration_polarConj p (towerTranspose_mk_poleLE E p g hg K hK hN hπ hN' hπ' s)⟩

end Tower

end LocalFieldReconstruction
