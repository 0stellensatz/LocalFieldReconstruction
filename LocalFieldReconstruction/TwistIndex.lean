import Mathlib
import LocalFieldReconstruction.ProPTowerSystem
import LocalFieldReconstruction.MagnusArrayBridge

/-!
# The Frobenius twist index of the compatible system of an automorphism of the pro-`p` group

Let `E` be a nonarchimedean local field of characteristic `p`, `g` an automorphism of
`ProPQuotient E p` that maps `proPFiltration E p v` onto itself at every positive index `v`, and `K`
a finite Galois extension of `E` inside `maximalPExtension E p`, whose residue field has `p ^ N0`
elements, with `N0 ≠ 0`. Fix uniformizers `π` of `K` and `π'` of `proPCorrespondingField g K`. At
every level `s` of the unramified towers, the system `galoisSystem` of `g` differs from an
automorphism of the level of `K` read in the chart of `K` by a power of the Frobenius of the
coefficients. This file determines that power: it is the unique class
`twistIndex E p g hg K hK hN hπ hπ' s` modulo `N0 * p ^ s` at which the coefficient of indices `1`,
`1` of the system is nonzero. The classes are compatible, and twisting the system by them gives the
system `twistedSystem`, which is special and analytic at the levels. Glued along the levels, the
powers of the Frobenius they define form the automorphism `twistAut` of the residue field
`maximalPExtensionConstantField E p` of `maximalPExtension E p`.

## Main definitions

* `LocalFieldReconstruction.levelTwistIso`: the isomorphism of the levels `s` of the two towers that
  sends `π` to `π'` and applies the inverse of the `x`-th power of the Frobenius to the constants.
* `LocalFieldReconstruction.levelAut`: the automorphism of the maximal pro-`p` quotient of the level
  `s` of the tower of `K` induced by `g` followed by the inverse of `levelTwistIso`.
* `LocalFieldReconstruction.twistIndex`: the index of the unique nonzero coefficient of indices `1`,
  `1` of the system at the level `s`.
* `LocalFieldReconstruction.twistedSystem`: the system twisted by the Frobenius system of the family
  `twistIndex`.
* `LocalFieldReconstruction.twistAut`: the automorphism of `maximalPExtensionConstantField E p` that
  raises the constants of the level `s` to the power
  `p ^ (twistIndex E p g hg K hK hN hπ hπ' s).val`.

## Main statements

* `LocalFieldReconstruction.polarConj_levelAut`: the transpose of `levelAut`, read in the chart of
  `K`, is the endomorphism of level `s` of the system composed with the Frobenius system of `x`.
* `LocalFieldReconstruction.existsUnique_coeff_one_one`: at a level with `3 ≤ N0 * p ^ s`, exactly
  one coefficient of indices `1`, `1` of the system is nonzero.
* `LocalFieldReconstruction.CompatibleSystem.existsUnique_coeff_ne_zero_of_le`: such uniqueness
  descends from a level to the lower ones.
* `LocalFieldReconstruction.levelRed_twistIndex`: the indices are compatible.
* `LocalFieldReconstruction.eventuallyAdmissible_twistedSystem`,
  `LocalFieldReconstruction.isFiltered_twistedSystem`: the twisted system is special.
* `LocalFieldReconstruction.exists_coeff_twistedSystem_eq_analyticCoeff`: at a level with
  `3 ≤ N0 * p ^ s`, the twisted system is analytic below `p ^ (N0 * p ^ s - 3)`.
* `LocalFieldReconstruction.twistAut_apply_of_mem`: `twistAut` on the constants of the level `s`.

## Implementation notes

* The residue field of `proPCorrespondingField g K` has as many elements as that of `K`, so its
  count is derived from `hN` by `natCard_residueField_proPCorrespondingField_eq_pow`, which every
  statement passes to `galoisSystem`; no second count is a hypothesis.
* On the levels of the towers, the local-field structures are Tau Ceti's structures on finite
  intermediate fields, installed with `letI` where a statement needs them, as in
  `LocalFieldReconstruction.unramifiedTowerChart`. The arrays of the transposes of `levelAut` read
  in the chart `laurentSeriesEquiv` of the level are moved to the chart `unramifiedTowerChart` of
  the system by `LocalFieldReconstruction.artinSchreierCoeff_polarConj_constantsChart`.
* The paper obtains the uniqueness of the index at every level from its Prop. 5.6, which assumes
  `3 ≤ N0`; at the level `s` this is `3 ≤ N0 * p ^ s`, which fails at the first levels when
  `N0 * p ^ s ≤ 2`. Here uniqueness at those levels comes from the level `max s 2` through the
  compatibility of the arrays of two levels.
* The paper's limit of the indices in the inverse limit of the `ZMod (N0 * p ^ s)` is not built as a
  type: the family `twistIndex` and the automorphism `twistAut` are the two forms used.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

noncomputable section

open Filter
open scoped ValuativeRel

namespace LocalFieldReconstruction

/-- For `p` prime, `N0 ≠ 0` and `2 ≤ s`, `3 ≤ N0 * p ^ s`. -/
private theorem three_le_mul_pow (p N0 : ℕ) [hp : Fact p.Prime] [NeZero N0] {s : ℕ}
    (hs : 2 ≤ s) : 3 ≤ N0 * p ^ s :=
  calc 3 ≤ 2 ^ 2 := by norm_num
    _ ≤ p ^ 2 := Nat.pow_le_pow_left hp.out.two_le 2
    _ ≤ p ^ s := Nat.pow_le_pow_right hp.out.pos hs
    _ ≤ N0 * p ^ s := Nat.le_mul_of_pos_left _ (NeZero.pos N0)

/-! ## Uniqueness of a nonzero coefficient descends along the levels -/

namespace CompatibleSystem

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p] {N0 : ℕ}
  [NeZero N0] (φ : CompatibleSystem Ω p N0)

/-- For an algebraically closed field `Ω`, `N0 ≠ 0` and `s ≤ s'`, if the coefficient of indices `a`,
`b`, `n'` of level `s'` of a compatible system `φ` is nonzero (`hn'`) and is the only nonzero one of
indices `a`, `b` at that level (`huniq`), then the coefficient of indices `a`, `b` and the reduction
of `n'` of level `s` is nonzero: it is the sum of the coefficients of level `s'` over the classes
that reduce to it, among which only the one of `n'` is nonzero. This is the congruence between the
indices of two levels ([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem coeff_levelRed_ne_zero {s s' : ℕ} (h : s ≤ s') {a b : PrimeToPNat p}
    {n' : ZMod (N0 * p ^ s')} (hn' : φ.coeff s' a b n' ≠ 0)
    (huniq : ∀ m, φ.coeff s' a b m ≠ 0 → m = n') :
    φ.coeff s a b (levelRed p N0 h n') ≠ 0 := by
  rw [φ.coeff_eq_sum_of_le h, Finset.sum_eq_single n' (fun m _ hm ↦ ?_) fun hn ↦ ?_]
  · exact hn'
  · by_contra hne
    exact hm (huniq m hne)
  · exact (hn (Finset.mem_filter.2 ⟨Finset.mem_univ n', rfl⟩)).elim

/-- For an algebraically closed field `Ω`, `N0 ≠ 0` and `s ≤ s'`, if exactly one coefficient of
indices `a`, `b` of level `s'` of a compatible system `φ` is nonzero (`hs'`), then exactly one
coefficient of indices `a`, `b` of level `s` is nonzero, at the reduction of the index of the first
one. -/
theorem existsUnique_coeff_ne_zero_of_le {s s' : ℕ} (h : s ≤ s') {a b : PrimeToPNat p}
    (hs' : ∃! n' : ZMod (N0 * p ^ s'), φ.coeff s' a b n' ≠ 0) :
    ∃! n : ZMod (N0 * p ^ s), φ.coeff s a b n ≠ 0 := by
  obtain ⟨n', hn', hu⟩ := hs'
  refine ⟨levelRed p N0 h n', φ.coeff_levelRed_ne_zero h hn' hu,
    fun n (hn : φ.coeff s a b n ≠ 0) ↦ ?_⟩
  rw [φ.coeff_eq_sum_of_le h] at hn
  obtain ⟨m, hm, hm0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [← (Finset.mem_filter.1 hm).2, hu m hm0]

end CompatibleSystem

/-! ## Transposes of composites -/

section Trans

variable {p : ℕ} [Fact p.Prime] {F F' F'' : Type*} [Field F] [Field F'] [Field F''] [CharP F p]
  [CharP F' p] [CharP F'' p]

/-- The transpose of a composite of isomorphisms of maximal pro-`p` quotients is the composite of
the transposes, in the reverse order. -/
private theorem artinSchreierTranspose_trans (e₁ : ProPQuotient F p ≃ₜ* ProPQuotient F' p)
    (e₂ : ProPQuotient F' p ≃ₜ* ProPQuotient F'' p) :
    artinSchreierTranspose p (e₁.trans e₂ : ProPQuotient F p →ₜ* ProPQuotient F'' p) =
      artinSchreierTranspose p (e₁ : ProPQuotient F p →ₜ* ProPQuotient F' p) ∘ₗ
        artinSchreierTranspose p (e₂ : ProPQuotient F' p →ₜ* ProPQuotient F'' p) := by
  rw [← artinSchreierTranspose_comp]
  congr 1

/-- The image of a subgroup under a composite of isomorphisms of topological groups. -/
private theorem map_trans {G G' G'' : Type*} [Group G] [Group G'] [Group G''] [TopologicalSpace G]
    [TopologicalSpace G'] [TopologicalSpace G''] (e₁ : G ≃ₜ* G') (e₂ : G' ≃ₜ* G'')
    (H : Subgroup G) :
    H.map (e₁.trans e₂ : G →* G'') = (H.map (e₁ : G →* G')).map (e₂ : G' →* G'') := by
  rw [Subgroup.map_map]
  rfl

end Trans

/-! ## Powers of the Frobenius along the levels -/

section Gluing

/-- For a field `Ω` of characteristic `p`, `N0 ≠ 0`, a family `n` of classes modulo the `N0 * p ^ s`
that is compatible under reduction (`hn`), and `s ≤ s'`, the power `y ^ p ^ (n s').val` of an
element `y` of the level field of level `s` is `y ^ p ^ (n s).val`. -/
private theorem pow_pow_val_eq_of_le {Ω : Type*} [Field Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p]
    {N0 : ℕ} [NeZero N0] {n : ∀ s, ZMod (N0 * p ^ s)}
    (hn : ∀ s, levelRed p N0 (Nat.le_succ s) (n (s + 1)) = n s) {s s' : ℕ} (h : s ≤ s')
    {y : Ω} (hy : y ∈ powFixedSubfield Ω p (N0 * p ^ s)) :
    y ^ p ^ (n s').val = y ^ p ^ (n s).val := by
  have hc : (((n s').val : ℕ) : ZMod (N0 * p ^ s)) = (n s).val := by
    rw [← levelRed_natCast p N0 h, ZMod.natCast_zmod_val (n s'),
      CompatibleSystem.levelRed_of_le hn h, ZMod.natCast_zmod_val (n s)]
  exact congrArg Subtype.val (pow_pow_eq_of_val_eq p N0 ⟨y, hy⟩ hc)

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  (K : IntermediateField E (AlgebraicClosure E)) [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [ValuativeExtension E K] (p : ℕ) [hp : Fact p.Prime] [CharP E p]
  {N0 : ℕ} (hN : Nat.card 𝓀[K] = p ^ N0)

include hN in
/-- Let `E` be a nonarchimedean local field of characteristic `p`, and `K` an intermediate field of
`AlgebraicClosure E` over `E` that is a nonarchimedean local field whose valuation extends that of
`E`, and whose residue field has `p ^ N0` elements (`hN`). Every element of the residue field
`maximalPExtensionConstantField E p` of the maximal `p`-extension of `E` lies in the level field
`powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s)` of some level `s`: that residue field is
contained in the union of the level fields of the unramified tower of `K`. -/
theorem mem_powFixedSubfield_of_mem_maximalPExtensionConstantField {x : AlgebraicClosure E}
    (hx : x ∈ maximalPExtensionConstantField E p) :
    ∃ s, x ∈ powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s) := by
  obtain ⟨t, ht⟩ := (mem_maximalPExtensionConstantField_iff E p).1 hx
  refine ⟨t, mem_powFixedSubfield_iff.2 ?_⟩
  have h := pow_pow_eq_self ht (TauCeti.inertiaDegree E K)
  rwa [← pow_mul, mul_comm (p ^ t), pow_mul, ← TauCeti.natCard_residueField E K, hN,
    ← pow_mul] at h

variable [NeZero N0]

/-- A level whose level field contains `x`. -/
private def levelOf (x : maximalPExtensionConstantField E p) : ℕ :=
  (mem_powFixedSubfield_of_mem_maximalPExtensionConstantField K p hN x.2).choose

/-- The power `x ^ p ^ (n s).val` of `x`, at a level `s` whose level field contains `x`. -/
private def powTwist (n : ∀ s, ZMod (N0 * p ^ s)) (x : maximalPExtensionConstantField E p) :
    maximalPExtensionConstantField E p :=
  ⟨(x : AlgebraicClosure E) ^ p ^ (n (levelOf K p hN x)).val, pow_mem x.2 _⟩

/-- For a compatible family `n`, `powTwist K p hN n x` is `x ^ p ^ (n s).val` at every level `s`
whose level field contains `x`. -/
private theorem coe_powTwist {n : ∀ s, ZMod (N0 * p ^ s)}
    (hn : ∀ s, levelRed p N0 (Nat.le_succ s) (n (s + 1)) = n s) {s : ℕ}
    (x : maximalPExtensionConstantField E p)
    (hx : (x : AlgebraicClosure E) ∈ powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s)) :
    (powTwist K p hN n x : AlgebraicClosure E) = (x : AlgebraicClosure E) ^ p ^ (n s).val := by
  have hx' := (mem_powFixedSubfield_of_mem_maximalPExtensionConstantField K p hN x.2).choose_spec
  exact (pow_pow_val_eq_of_le hn (le_max_right s (levelOf K p hN x)) hx').symm.trans
    (pow_pow_val_eq_of_le hn (le_max_left s (levelOf K p hN x)) hx)

/-- For two compatible families `n` and `m` with `n s + m s = 0`, `powTwist K p hN m` is a left
inverse of `powTwist K p hN n`. -/
private theorem powTwist_powTwist {n m : ∀ s, ZMod (N0 * p ^ s)}
    (hn : ∀ s, levelRed p N0 (Nat.le_succ s) (n (s + 1)) = n s)
    (hm : ∀ s, levelRed p N0 (Nat.le_succ s) (m (s + 1)) = m s) (h : ∀ s, n s + m s = 0)
    (x : maximalPExtensionConstantField E p) :
    powTwist K p hN m (powTwist K p hN n x) = x := by
  obtain ⟨s, hs⟩ := mem_powFixedSubfield_of_mem_maximalPExtensionConstantField K p hN x.2
  have hs' : (powTwist K p hN n x : AlgebraicClosure E) ∈
      powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s) := by
    rw [coe_powTwist K p hN hn x hs]
    exact pow_mem hs _
  refine Subtype.ext ?_
  rw [coe_powTwist K p hN hm _ hs', coe_powTwist K p hN hn x hs, ← pow_mul, ← pow_add]
  have hc : (((n s).val + (m s).val : ℕ) : ZMod (N0 * p ^ s)) = ((0 : ℕ) : ZMod (N0 * p ^ s)) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h, Nat.cast_zero]
  have h0 := congrArg Subtype.val (pow_pow_eq_of_val_eq p N0 ⟨_, hs⟩ hc)
  simpa using h0

/-- The automorphism of `maximalPExtensionConstantField E p` that raises the elements of the level
field of every level `s` to the power `p ^ (n s).val`, for a compatible family `n`. -/
private def powTwistEquiv (n : ∀ s, ZMod (N0 * p ^ s))
    (hn : ∀ s, levelRed p N0 (Nat.le_succ s) (n (s + 1)) = n s) :
    maximalPExtensionConstantField E p ≃+* maximalPExtensionConstantField E p where
  toFun := powTwist K p hN n
  invFun := powTwist K p hN fun s ↦ -n s
  left_inv := powTwist_powTwist K p hN hn (fun s ↦ by rw [map_neg, hn]) fun s ↦ add_neg_cancel _
  right_inv := powTwist_powTwist K p hN (fun s ↦ by rw [map_neg, hn]) hn fun s ↦ neg_add_cancel _
  map_mul' x y := by
    obtain ⟨s, hx⟩ := mem_powFixedSubfield_of_mem_maximalPExtensionConstantField K p hN x.2
    obtain ⟨t, hy⟩ := mem_powFixedSubfield_of_mem_maximalPExtensionConstantField K p hN y.2
    have hx' := powFixedSubfield_mul_pow_le p N0 (le_max_left s t) hx
    have hy' := powFixedSubfield_mul_pow_le p N0 (le_max_right s t) hy
    refine Subtype.ext ?_
    rw [MulMemClass.coe_mul, coe_powTwist K p hN hn (x * y) (mul_mem hx' hy'),
      coe_powTwist K p hN hn x hx', coe_powTwist K p hN hn y hy', MulMemClass.coe_mul, mul_pow]
  map_add' x y := by
    obtain ⟨s, hx⟩ := mem_powFixedSubfield_of_mem_maximalPExtensionConstantField K p hN x.2
    obtain ⟨t, hy⟩ := mem_powFixedSubfield_of_mem_maximalPExtensionConstantField K p hN y.2
    have hx' := powFixedSubfield_mul_pow_le p N0 (le_max_left s t) hx
    have hy' := powFixedSubfield_mul_pow_le p N0 (le_max_right s t) hy
    refine Subtype.ext ?_
    rw [AddMemClass.coe_add, coe_powTwist K p hN hn (x + y) (add_mem hx' hy'),
      coe_powTwist K p hN hn x hx', coe_powTwist K p hN hn y hy', AddMemClass.coe_add,
      add_pow_char_pow]

end Gluing

/-! ## The levels of the towers matched by `g` -/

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
  {N0 : ℕ} (hN : Nat.card 𝓀[K] = p ^ N0)

include hg hK hN in
/-- For `K` finite Galois over `E` inside `maximalPExtension E p` (`hK`), `g` respecting the
filtrations at the positive indices (`hg`), and a residue field of `K` with `p ^ N0` elements
(`hN`), the residue field of `proPCorrespondingField g K` has `p ^ N0` elements too
(`LocalFieldReconstruction.natCard_residueField_proPCorrespondingField`). -/
theorem natCard_residueField_proPCorrespondingField_eq_pow :
    Nat.card 𝓀[proPCorrespondingField g K] = p ^ N0 :=
  (natCard_residueField_proPCorrespondingField E p g hg K hK).trans hN

variable [NeZero N0] {π : 𝒪[K]} (hπ : Irreducible π) {π' : 𝒪[proPCorrespondingField g K]}
  (hπ' : Irreducible π')

/-- The isomorphism from the level `s` of the unramified tower of `K` to the level `s` of the tower
of `proPCorrespondingField g K` that the charts in the uniformizers `π` and `π'` turn into the
inverse of the `x`-th power of the Frobenius applied to the coefficients: it sends `π` to `π'` and
applies the inverse of the `x`-th power of the Frobenius to the constants of the level. Here `K` is
finite Galois over `E` inside `maximalPExtension E p` (`hK`), `g` respects the filtrations at the
positive indices (`hg`), the residue field of `K` has `p ^ N0` elements (`hN`), `N0 ≠ 0`, and `hπ`,
`hπ'` say that `π` and `π'` are uniformizers. For `x = 0` it is the inverse of the paper's
isomorphism ξₛ, which fixes the constants and sends the uniformizer of `proPCorrespondingField g K`
to that of `K`; in general it is ξₛ⁻¹ followed by the power $\mathrm{Fr}(t_{K'})_s^{-x}$ of the
paper's Frobenius of `proPCorrespondingField g K` ([Abrashkin 2010, §6][Abrashkin2010]). -/
def levelTwistIso (s x : ℕ) :
    unramifiedTower K p s ≃+* unramifiedTower (proPCorrespondingField g K) p s :=
  ((unramifiedTowerChart hN hπ s).symm.trans (laurentSeriesCongr
    (iterateFrobeniusEquiv (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s)) p x).symm)).trans
      (unramifiedTowerChart (natCard_residueField_proPCorrespondingField_eq_pow E p g hg K hK hN)
        hπ' s)

/-- Under the hypotheses of `LocalFieldReconstruction.levelTwistIso`, the map induced by
`levelTwistIso E p g hg K hK hN hπ hπ' s x` on the Artin–Schreier quotients maps the classes of the
images of the power series under the chart of the level `s` of the tower of `K` to the classes of
such images under the chart of the tower of `proPCorrespondingField g K`: this is the hypothesis of
`polarConj` for it. -/
theorem polarConj_map_levelTwistIso_cond (s x : ℕ) :
    ∀ z ∈ integralPart (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s)),
      ∃ z' ∈ integralPart (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s)),
        ArtinSchreierQuotient.map p (levelTwistIso E p g hg K hK hN hπ hπ' s x).toRingHom
            (ArtinSchreierQuotient.mk p (unramifiedTowerChart hN hπ s z)) =
          ArtinSchreierQuotient.mk p (unramifiedTowerChart
            (natCard_residueField_proPCorrespondingField_eq_pow E p g hg K hK hN) hπ' s z') :=
  polarConj_map_symm_cond p _ _ (levelTwistIso E p g hg K hK hN hπ hπ' s x).symm

/-- Under the hypotheses of `LocalFieldReconstruction.levelTwistIso`, the map induced by
`levelTwistIso E p g hg K hK hN hπ hπ' s x` on the Artin–Schreier quotients, read in the charts of
the two towers, is `frobeniusDual p x`, the action of the `x`-th power of the Frobenius on the
coefficients ([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem polarConj_map_levelTwistIso (s x : ℕ) :
    polarConj p
        (unramifiedTowerChart (natCard_residueField_proPCorrespondingField_eq_pow E p g hg K hK hN)
          hπ' s) (unramifiedTowerChart hN hπ s)
        (ArtinSchreierQuotient.map p (levelTwistIso E p g hg K hK hN hπ hπ' s x).toRingHom)
        (polarConj_map_levelTwistIso_cond E p g hg K hK hN hπ hπ' s x) =
      (frobeniusDual p x : levelSpace (AlgebraicClosure E) p N0 s ≃ₗ[ZMod p]
        levelSpace (AlgebraicClosure E) p N0 s) := by
  refine (polarConj_map_symm p _ _ (levelTwistIso E p g hg K hK hN hπ hπ' s x).symm).trans ?_
  unfold frobeniusDual
  congr 3
  refine RingEquiv.ext fun z ↦ ?_
  simp [levelTwistIso, laurentSeriesCongr_symm]

/-- Under the hypotheses of `LocalFieldReconstruction.levelTwistIso`, the automorphism of the
maximal pro-`p` quotient of the level `s` of the unramified tower of `K` induced by `g`, followed by
the isomorphism induced by the inverse of `levelTwistIso E p g hg K hK hN hπ hπ' s x`. For `x` the
paper's index nₛ, it induces the paper's morphism $h_s = g'_{K K' s} \xi_s^*$, where
$g'_{K K' s} = g_{K K' s} \mathrm{Fr}(t_{K'})_s^{n_s *}$ ([Abrashkin 2010, §6][Abrashkin2010]). -/
def levelAut (s x : ℕ) :
    ProPQuotient (unramifiedTower K p s) p ≃ₜ* ProPQuotient (unramifiedTower K p s) p :=
  (towerEquiv E p g hg K hK s).trans (proPQuotientCongr (Classical.choose_spec
    (exists_algebraicClosure_ringEquiv (levelTwistIso E p g hg K hK hN hπ hπ' s x).symm)) p)

/-- Under the hypotheses of `LocalFieldReconstruction.levelTwistIso`,
`levelAut E p g hg K hK hN hπ hπ' s x` maps the filtration of the maximal pro-`p` quotient of the
level `s` of the tower of `K` at every positive index `v` onto itself, for Tau Ceti's structure of
local field on the level. -/
theorem map_levelAut_proPFiltration (s x : ℕ)
    (v : TauCeti.LocalFieldsRamification.RamificationIndexDomain) (hv : 0 < (v : ℝ)) :
    letI := TauCeti.finiteIntermediateFieldValuativeRel E _ (unramifiedTower K p s)
    letI := TauCeti.finiteIntermediateFieldTopology E _ (unramifiedTower K p s)
    haveI := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _ (unramifiedTower K p s)
    (proPFiltration (unramifiedTower K p s) p v).map (levelAut E p g hg K hK hN hπ hπ' s x :
        ProPQuotient (unramifiedTower K p s) p →* ProPQuotient (unramifiedTower K p s) p) =
      proPFiltration (unramifiedTower K p s) p v := by
  let := TauCeti.finiteIntermediateFieldValuativeRel E _ (unramifiedTower K p s)
  let := TauCeti.finiteIntermediateFieldTopology E _ (unramifiedTower K p s)
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _ (unramifiedTower K p s)
  let := TauCeti.finiteIntermediateFieldValuativeRel E _
    (unramifiedTower (proPCorrespondingField g K) p s)
  let := TauCeti.finiteIntermediateFieldTopology E _
    (unramifiedTower (proPCorrespondingField g K) p s)
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _
    (unramifiedTower (proPCorrespondingField g K) p s)
  rw [levelAut, map_trans, map_towerEquiv_proPFiltration E p g hg K hK s v hv]
  exact map_proPQuotientCongr_proPFiltration _ p v

/-- Under the hypotheses of `LocalFieldReconstruction.levelTwistIso`, the transpose of
`levelAut E p g hg K hK hN hπ hπ' s x` is `towerTranspose E p g hg K hK s` after the map induced by
`levelTwistIso E p g hg K hK hN hπ hπ' s x` on the Artin–Schreier quotients. -/
theorem artinSchreierTranspose_levelAut (s x : ℕ) :
    artinSchreierTranspose p (levelAut E p g hg K hK hN hπ hπ' s x :
        ProPQuotient (unramifiedTower K p s) p →ₜ* ProPQuotient (unramifiedTower K p s) p) =
      towerTranspose E p g hg K hK s ∘ₗ
        ArtinSchreierQuotient.map p (levelTwistIso E p g hg K hK hN hπ hπ' s x).toRingHom := by
  rw [levelAut, artinSchreierTranspose_trans, artinSchreierTranspose_of_mk_conjugate p _
    (proPQuotientCongr (Classical.choose_spec (exists_algebraicClosure_ringEquiv
      (levelTwistIso E p g hg K hK hN hπ hπ' s x).symm)) p : ProPQuotient (unramifiedTower
        (proPCorrespondingField g K) p s) p →ₜ* ProPQuotient (unramifiedTower K p s) p)
    (proPQuotientCongr_mk _ p)]
  rfl

/-- Under the hypotheses of `LocalFieldReconstruction.levelTwistIso`, the transpose of
`levelAut E p g hg K hK hN hπ hπ' s x` maps the classes of the images of the power series under the
chart of the level `s` of the tower of `K` to such classes: this is the hypothesis of `polarConj`
for it. -/
theorem polarConj_levelAut_cond (s x : ℕ) :
    ∀ z ∈ integralPart (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s)),
      ∃ z' ∈ integralPart (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s)),
        artinSchreierTranspose p (levelAut E p g hg K hK hN hπ hπ' s x :
            ProPQuotient (unramifiedTower K p s) p →ₜ* ProPQuotient (unramifiedTower K p s) p)
            (ArtinSchreierQuotient.mk p (unramifiedTowerChart hN hπ s z)) =
          ArtinSchreierQuotient.mk p (unramifiedTowerChart hN hπ s z') := by
  rw [artinSchreierTranspose_levelAut]
  exact polarConj_comp_cond p (towerTranspose_mk_integral E p g hg K hK hN hπ
    (natCard_residueField_proPCorrespondingField_eq_pow E p g hg K hK hN) hπ' s)
    (polarConj_map_levelTwistIso_cond E p g hg K hK hN hπ hπ' s x)

/-- Under the hypotheses of `LocalFieldReconstruction.levelTwistIso`, the transpose of
`levelAut E p g hg K hK hN hπ hπ' s x`, read in the chart of the level `s` of the tower of `K`, is
the endomorphism of level `s` of `galoisSystem` composed with the Frobenius system of `x`. For `x`
the paper's index nₛ, this is the paper's identity $h_s = g'_{K K' s} \xi_s^*$, read in the chart of
`K` ([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem polarConj_levelAut (s x : ℕ) :
    polarConj p (unramifiedTowerChart hN hπ s) (unramifiedTowerChart hN hπ s)
        (artinSchreierTranspose p (levelAut E p g hg K hK hN hπ hπ' s x :
          ProPQuotient (unramifiedTower K p s) p →ₜ* ProPQuotient (unramifiedTower K p s) p))
        (polarConj_levelAut_cond E p g hg K hK hN hπ hπ' s x) =
      ((galoisSystem E p g hg K hK hN hπ
        (natCard_residueField_proPCorrespondingField_eq_pow E p g hg K hK hN) hπ').comp
          (CompatibleSystem.frobeniusSystemNat x)).toLinearMap s := by
  rw [CompatibleSystem.comp_toLinearMap, galoisSystem_toLinearMap,
    CompatibleSystem.frobeniusSystemNat_toLinearMap, frobeniusDual_val_cast,
    ← polarConj_map_levelTwistIso E p g hg K hK hN hπ hπ' s x, polarConj_comp]
  refine LinearMap.ext fun v ↦ ArtinSchreierPolarQuotient.induction_on p v fun z ↦ ?_
  rw [polarConj_mk, polarConj_mk, artinSchreierTranspose_levelAut]

/-- The outputs of the paper's results on one field for `levelAut E p g hg K hK hN hπ hπ' s x`, at a
level with `3 ≤ N0 * p ^ s`, read in the chart of the system: for a compatible system `L` whose
endomorphism of level `s` is the transpose of `levelAut` in that chart, exactly one coefficient of
indices `1`, `1` of level `s` is nonzero, and if it is the one of index `0`, then `L` is admissible
below `p ^ (N0 * p ^ s - 2)` and analytic below `p ^ (N0 * p ^ s - 3)` at the level `s`. -/
private theorem levelAut_spec (s x : ℕ) (hs : 3 ≤ N0 * p ^ s)
    (L : CompatibleSystem (AlgebraicClosure E) p N0)
    (hL : L.toLinearMap s = polarConj p (unramifiedTowerChart hN hπ s)
      (unramifiedTowerChart hN hπ s)
      (artinSchreierTranspose p (levelAut E p g hg K hK hN hπ hπ' s x :
        ProPQuotient (unramifiedTower K p s) p →ₜ* ProPQuotient (unramifiedTower K p s) p))
      (polarConj_levelAut_cond E p g hg K hK hN hπ hπ' s x)) :
    (∃! n : ZMod (N0 * p ^ s), L.coeff s PrimeToPNat.one PrimeToPNat.one n ≠ 0) ∧
      (L.coeff s PrimeToPNat.one PrimeToPNat.one 0 ≠ 0 →
        L.AdmissibleBelow s (p ^ (N0 * p ^ s - 2)) ∧
          ∃ ψ : TauCeti.FormalCoordinate (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s)),
            ∀ a b : PrimeToPNat p, (a : ℕ) ≤ b → (b : ℕ) < p ^ (N0 * p ^ s - 3) →
              L.coeff s a b 0 = ((analyticCoeff ψ.toPowerSeries a b :
                powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s)) : AlgebraicClosure E)) := by
  let := TauCeti.finiteIntermediateFieldValuativeRel E _ (unramifiedTower K p s)
  let := TauCeti.finiteIntermediateFieldTopology E _ (unramifiedTower K p s)
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _ (unramifiedTower K p s)
  have := TauCeti.finiteIntermediateField_valuativeExtension E _ (unramifiedTower K p s)
  let := ZMod.algebra 𝓀[unramifiedTower K p s] p
  let := ZMod.algebra (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s)) p
  have hNs : Nat.card 𝓀[unramifiedTower K p s] = p ^ (N0 * p ^ s) := by
    rw [natCard_residueField_unramifiedTower, hN, ← pow_mul]
  have hπs := irreducible_algebraMap_unramifiedTower K p s hπ
  have hh := map_levelAut_proPFiltration E p g hg K hK hN hπ hπ' s x
  have hint := polarConj_artinSchreierTranspose_cond p hπs _ hh
  set c := powFixedSubfieldEquiv (unramifiedTower K p s).val.toRingHom hNs
  have key : ∀ a b n, L.coeff s a b n = (c.symm (artinSchreierCoeff p hNs
      (polarConj p _ _ _ hint) a b n) : AlgebraicClosure E) := fun a b n ↦ by
    rw [CompatibleSystem.coeff, hL]
    exact congrArg Subtype.val (artinSchreierCoeff_polarConj_constantsChart p _ hNs
      (natCard_powFixedSubfield p (N0 * p ^ s)) hπs _ hint a b n)
  have hc : ∀ y, (c.symm y : AlgebraicClosure E) = 0 ↔ y = 0 := fun y ↦ by simp
  obtain ⟨n, hn, hu⟩ := existsUnique_artinSchreierCoeff_one_one p hπs hNs _ hh hs hint
  refine ⟨⟨n, ?_, fun m hm ↦ hu m ?_⟩, fun h1 ↦ ?_⟩
  · beta_reduce
    rwa [key, ne_eq, hc]
  · beta_reduce at hm ⊢
    rwa [key, ne_eq, hc] at hm
  rw [key, ne_eq, hc] at h1
  refine ⟨CompatibleSystem.admissibleBelow_iff.2 fun a b ha hb m hm hlt ↦ ?_, ?_⟩
  · rw [key, isAdmissibleBelow_iff.1 (isAdmissibleBelow_polarConj p hπs hNs _ hh hs hint h1) a b
      ha hb m hm hlt, map_zero]
    rfl
  · obtain ⟨ψ, hψ⟩ := exists_formalCoordinate_artinSchreierCoeff_eq p hπs hNs _ hh hs hint h1
    refine ⟨TauCeti.FormalCoordinate.map (c.symm : 𝓀[unramifiedTower K p s] →+*
      powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s)) ψ, fun a b hab hb ↦ ?_⟩
    rw [key, hψ a b hab hb, analyticCoeff_formalCoordinate_map]
    rfl

/-- Let `K` be finite Galois over `E` inside `maximalPExtension E p` (`hK`), `g` respect the
filtrations at the positive indices (`hg`), the residue field of `K` have `p ^ N0` elements (`hN`),
with `N0 ≠ 0`, and `π`, `π'` be uniformizers of `K` and of `proPCorrespondingField g K` (`hπ`,
`hπ'`). At a level `s` with `3 ≤ N0 * p ^ s` (`hs`), exactly one coefficient of indices `1`, `1` of
level `s` of `galoisSystem` is nonzero. The paper chooses an index with a nonzero coefficient, and
derives its uniqueness from its Prop. 5.6 applied to the automorphism `levelAut` of the level
([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem existsUnique_coeff_one_one (s : ℕ) (hs : 3 ≤ N0 * p ^ s) :
    ∃! n : ZMod (N0 * p ^ s), (galoisSystem E p g hg K hK hN hπ
      (natCard_residueField_proPCorrespondingField_eq_pow E p g hg K hK hN) hπ').coeff s
        PrimeToPNat.one PrimeToPNat.one n ≠ 0 :=
  (levelAut_spec E p g hg K hK hN hπ hπ' s 0 hs _ ((polarConj_levelAut E p g hg K hK hN hπ hπ' s
    0).trans (by rw [CompatibleSystem.frobeniusSystemNat_zero, CompatibleSystem.comp_toLinearMap,
      CompatibleSystem.id_toLinearMap, LinearMap.comp_id])).symm).1

/-- Exactly one coefficient of indices `1`, `1` of every level of `galoisSystem` is nonzero. -/
private theorem existsUnique_coeff_one_one_all (s : ℕ) :
    ∃! n : ZMod (N0 * p ^ s), (galoisSystem E p g hg K hK hN hπ
      (natCard_residueField_proPCorrespondingField_eq_pow E p g hg K hK hN) hπ').coeff s
        PrimeToPNat.one PrimeToPNat.one n ≠ 0 :=
  CompatibleSystem.existsUnique_coeff_ne_zero_of_le _ (le_max_left s 2)
    (existsUnique_coeff_one_one E p g hg K hK hN hπ hπ' (max s 2)
      (three_le_mul_pow p N0 (le_max_right s 2)))

/-- Under the hypotheses of `LocalFieldReconstruction.existsUnique_coeff_one_one`, but at any level
`s`, the index of the unique nonzero coefficient of indices `1`, `1` of level `s` of `galoisSystem`:
the paper's index nₛ. The paper obtains its uniqueness from its Prop. 5.6, which needs
`3 ≤ N0 * p ^ s` at the level `s`; this fails at the first levels when `N0 * p ^ s ≤ 2`, and
uniqueness there comes from the level `max s 2` by
`LocalFieldReconstruction.CompatibleSystem.existsUnique_coeff_ne_zero_of_le`
([Abrashkin 2010, §6][Abrashkin2010]). -/
def twistIndex (s : ℕ) : ZMod (N0 * p ^ s) :=
  (existsUnique_coeff_one_one_all E p g hg K hK hN hπ hπ' s).exists.choose

/-- Under the hypotheses of `LocalFieldReconstruction.existsUnique_coeff_one_one`, but at any level
`s`, the coefficient of indices `1`, `1` and `twistIndex E p g hg K hK hN hπ hπ' s` of level `s` of
`galoisSystem` is nonzero ([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem coeff_twistIndex_ne_zero (s : ℕ) :
    (galoisSystem E p g hg K hK hN hπ
      (natCard_residueField_proPCorrespondingField_eq_pow E p g hg K hK hN) hπ').coeff s
        PrimeToPNat.one PrimeToPNat.one (twistIndex E p g hg K hK hN hπ hπ' s) ≠ 0 :=
  (existsUnique_coeff_one_one_all E p g hg K hK hN hπ hπ' s).exists.choose_spec

/-- Under the hypotheses of `LocalFieldReconstruction.existsUnique_coeff_one_one`, but at any level
`s`, the coefficients of indices `1`, `1` and `n ≠ twistIndex E p g hg K hK hN hπ hπ' s` (`hn`) of
level `s` of `galoisSystem` vanish ([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem coeff_eq_zero_of_ne_twistIndex (s : ℕ) {n : ZMod (N0 * p ^ s)}
    (hn : n ≠ twistIndex E p g hg K hK hN hπ hπ' s) :
    (galoisSystem E p g hg K hK hN hπ
      (natCard_residueField_proPCorrespondingField_eq_pow E p g hg K hK hN) hπ').coeff s
        PrimeToPNat.one PrimeToPNat.one n = 0 := by
  by_contra h
  exact hn ((existsUnique_coeff_one_one_all E p g hg K hK hN hπ hπ' s).unique h
    (coeff_twistIndex_ne_zero E p g hg K hK hN hπ hπ' s))

/-- Under the hypotheses of `LocalFieldReconstruction.existsUnique_coeff_one_one`, the indices
`twistIndex E p g hg K hK hN hπ hπ' s` are compatible: the reduction of the index of level `s + 1`
is the index of level `s`, the paper's congruence of nₛ₊₁ and nₛ modulo `N0 * p ^ s`
([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem levelRed_twistIndex (s : ℕ) :
    levelRed p N0 (Nat.le_succ s) (twistIndex E p g hg K hK hN hπ hπ' (s + 1)) =
      twistIndex E p g hg K hK hN hπ hπ' s :=
  (existsUnique_coeff_one_one_all E p g hg K hK hN hπ hπ' s).unique
    (CompatibleSystem.coeff_levelRed_ne_zero _ (Nat.le_succ s)
      (coeff_twistIndex_ne_zero E p g hg K hK hN hπ hπ' (s + 1)) fun _ hm ↦
        (existsUnique_coeff_one_one_all E p g hg K hK hN hπ hπ' (s + 1)).unique hm
          (coeff_twistIndex_ne_zero E p g hg K hK hN hπ hπ' (s + 1)))
    (coeff_twistIndex_ne_zero E p g hg K hK hN hπ hπ' s)

/-- Under the hypotheses of `LocalFieldReconstruction.existsUnique_coeff_one_one`, `galoisSystem`
composed with the Frobenius system of the compatible family `twistIndex`. It is the paper's system
$h_{K K'} = \{h_s\}$, the system $g'_{K K'} = \{g_{K K' s} \mathrm{Fr}(t_{K'})_s^{n_s *}\}$ read in
the chart of `K` ([Abrashkin 2010, §6][Abrashkin2010]). -/
def twistedSystem : CompatibleSystem (AlgebraicClosure E) p N0 :=
  (galoisSystem E p g hg K hK hN hπ
    (natCard_residueField_proPCorrespondingField_eq_pow E p g hg K hK hN) hπ').comp
    (CompatibleSystem.frobeniusSystem (twistIndex E p g hg K hK hN hπ hπ')
      (levelRed_twistIndex E p g hg K hK hN hπ hπ'))

/-- Under the hypotheses of `LocalFieldReconstruction.existsUnique_coeff_one_one`, the endomorphism
of level `s` of `twistedSystem` is the transpose of
`levelAut E p g hg K hK hN hπ hπ' s (twistIndex E p g hg K hK hN hπ hπ' s).val`, read in the chart
of the level `s` of the tower of `K` ([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem twistedSystem_toLinearMap (s : ℕ) :
    (twistedSystem E p g hg K hK hN hπ hπ').toLinearMap s =
      polarConj p (unramifiedTowerChart hN hπ s) (unramifiedTowerChart hN hπ s)
        (artinSchreierTranspose p (levelAut E p g hg K hK hN hπ hπ' s
          (twistIndex E p g hg K hK hN hπ hπ' s).val :
          ProPQuotient (unramifiedTower K p s) p →ₜ* ProPQuotient (unramifiedTower K p s) p))
        (polarConj_levelAut_cond E p g hg K hK hN hπ hπ' s _) := by
  rw [polarConj_levelAut, CompatibleSystem.comp_toLinearMap,
    CompatibleSystem.frobeniusSystemNat_toLinearMap, ZMod.natCast_zmod_val]
  rfl

/-- Under the hypotheses of `LocalFieldReconstruction.existsUnique_coeff_one_one`, the coefficient
of indices `a`, `b`, `n` of level `s` of `twistedSystem` is the coefficient of indices `a`, `b`,
`n + twistIndex E p g hg K hK hN hπ hπ' s` of level `s` of `galoisSystem`
([Abrashkin 2010, Prop. 2.1 and §6][Abrashkin2010]). -/
theorem coeff_twistedSystem (s : ℕ) (a b : PrimeToPNat p) (n : ZMod (N0 * p ^ s)) :
    (twistedSystem E p g hg K hK hN hπ hπ').coeff s a b n =
      (galoisSystem E p g hg K hK hN hπ
        (natCard_residueField_proPCorrespondingField_eq_pow E p g hg K hK hN) hπ').coeff s a b
          (n + twistIndex E p g hg K hK hN hπ hπ' s) := by
  let := ZMod.algebra (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s)) p
  have h := artinSchreierCoeff_comp_frobeniusDual p (natCard_powFixedSubfield p (N0 * p ^ s))
    ((galoisSystem E p g hg K hK hN hπ
      (natCard_residueField_proPCorrespondingField_eq_pow E p g hg K hK hN) hπ').toLinearMap s)
    (twistIndex E p g hg K hK hN hπ hπ' s).val a b n
  rw [ZMod.natCast_zmod_val] at h
  exact congrArg Subtype.val h

/-- Under the hypotheses of `LocalFieldReconstruction.existsUnique_coeff_one_one`, the coefficient
of indices `1`, `1`, `0` of every level of `twistedSystem` is nonzero
([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem coeff_twistedSystem_one_one_zero (s : ℕ) :
    (twistedSystem E p g hg K hK hN hπ hπ').coeff s PrimeToPNat.one PrimeToPNat.one 0 ≠ 0 := by
  rw [coeff_twistedSystem, zero_add]
  exact coeff_twistIndex_ne_zero E p g hg K hK hN hπ hπ' s

/-- Under the hypotheses of `LocalFieldReconstruction.existsUnique_coeff_one_one`, at a level `s`
with `3 ≤ N0 * p ^ s` (`hs`), `twistedSystem` is admissible below `p ^ (N0 * p ^ s - 2)`
([Abrashkin 2010, Prop. 5.6 and §6][Abrashkin2010]). -/
theorem admissibleBelow_twistedSystem (s : ℕ) (hs : 3 ≤ N0 * p ^ s) :
    (twistedSystem E p g hg K hK hN hπ hπ').AdmissibleBelow s (p ^ (N0 * p ^ s - 2)) :=
  ((levelAut_spec E p g hg K hK hN hπ hπ' s _ hs _
    (twistedSystem_toLinearMap E p g hg K hK hN hπ hπ' s)).2
      (coeff_twistedSystem_one_one_zero E p g hg K hK hN hπ hπ' s)).1

/-- Under the hypotheses of `LocalFieldReconstruction.existsUnique_coeff_one_one`, `twistedSystem`
is eventually admissible: at every level `s` with `3 ≤ N0 * p ^ s` it is admissible below
`p ^ (N0 * p ^ s - 2)`, which tends to infinity with `s`
([Abrashkin 2010, Prop. 5.6 and §6][Abrashkin2010]). -/
theorem eventuallyAdmissible_twistedSystem :
    (twistedSystem E p g hg K hK hN hπ hπ').EventuallyAdmissible := by
  refine CompatibleSystem.EventuallyAdmissible.of_tendsto
    (fun s ↦ if 3 ≤ N0 * p ^ s then p ^ (N0 * p ^ s - 2) else 1)
    (tendsto_atTop.2 fun B ↦ eventually_atTop.2 ⟨B + 2, fun s hs ↦ ?_⟩) fun s ↦ ?_
  · have h1 : s < p ^ s := Nat.lt_pow_self hp.out.one_lt
    have h2 : p ^ s ≤ N0 * p ^ s := Nat.le_mul_of_pos_left _ (NeZero.pos N0)
    have h3 : N0 * p ^ s - 2 < p ^ (N0 * p ^ s - 2) := Nat.lt_pow_self hp.out.one_lt
    simp only [three_le_mul_pow p N0 (show 2 ≤ s by omega), ↓reduceIte]
    omega
  · split_ifs with h
    · exact admissibleBelow_twistedSystem E p g hg K hK hN hπ hπ' s h
    · refine CompatibleSystem.admissibleBelow_iff.2 fun a _ ha ↦ ?_
      have := a.2.1
      omega

/-- Under the hypotheses of `LocalFieldReconstruction.existsUnique_coeff_one_one`, `twistedSystem`
is injective and preserves the pole filtration at every level, as `galoisSystem` and the Frobenius
systems do. -/
theorem isFiltered_twistedSystem : (twistedSystem E p g hg K hK hN hπ hπ').IsFiltered := fun s ↦
  ⟨((isFiltered_galoisSystem E p g hg K hK hN hπ _ hπ') s).1.comp
      ((CompatibleSystem.isFiltered_frobeniusSystem _ _) s).1,
    ((isFiltered_galoisSystem E p g hg K hK hN hπ _ hπ') s).2.comp
      ((CompatibleSystem.isFiltered_frobeniusSystem _ _) s).2⟩

/-- Under the hypotheses of `LocalFieldReconstruction.existsUnique_coeff_one_one`, at a level `s`
with `3 ≤ N0 * p ^ s` (`hs`), there is a formal coordinate `ψ` over the level field whose analytic
coefficients are the coefficients of index `0` of level `s` of `twistedSystem`, at the indices
`a ≤ b` with `b < p ^ (N0 * p ^ s - 3)`: the system is analytic at the level
([Abrashkin 2010, Prop. 5.9 and §6][Abrashkin2010]). -/
theorem exists_coeff_twistedSystem_eq_analyticCoeff (s : ℕ) (hs : 3 ≤ N0 * p ^ s) :
    ∃ ψ : TauCeti.FormalCoordinate (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s)),
      ∀ a b : PrimeToPNat p, (a : ℕ) ≤ b → (b : ℕ) < p ^ (N0 * p ^ s - 3) →
        (twistedSystem E p g hg K hK hN hπ hπ').coeff s a b 0 =
          ((analyticCoeff ψ.toPowerSeries a b :
            powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s)) : AlgebraicClosure E) :=
  ((levelAut_spec E p g hg K hK hN hπ hπ' s _ hs _
    (twistedSystem_toLinearMap E p g hg K hK hN hπ hπ' s)).2
      (coeff_twistedSystem_one_one_zero E p g hg K hK hN hπ hπ' s)).2

/-- Under the hypotheses of `LocalFieldReconstruction.existsUnique_coeff_one_one`, the automorphism
of the residue field `maximalPExtensionConstantField E p` of the maximal `p`-extension of `E` that
raises the elements of the level field of every level `s` to the power
`p ^ (twistIndex E p g hg K hK hN hπ hπ' s).val`. It is the paper's limit $\bar{n}_{K K'}$ of the
indices nₛ, in the inverse limit of the `ZMod (N0 * p ^ s)`, as an element of the Galois group of
the residue field over `ZMod p` ([Abrashkin 2010, §6][Abrashkin2010]). -/
def twistAut : maximalPExtensionConstantField E p ≃+* maximalPExtensionConstantField E p :=
  powTwistEquiv K p hN (twistIndex E p g hg K hK hN hπ hπ')
    (levelRed_twistIndex E p g hg K hK hN hπ hπ')

/-- Under the hypotheses of `LocalFieldReconstruction.existsUnique_coeff_one_one`, `twistAut` raises
an element `x` of the level field of the level `s` (`hx`) to the power
`p ^ (twistIndex E p g hg K hK hN hπ hπ' s).val`, whatever the level `s` that contains `x`. -/
theorem twistAut_apply_of_mem (s : ℕ) {x : maximalPExtensionConstantField E p}
    (hx : (x : AlgebraicClosure E) ∈ powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s)) :
    (twistAut E p g hg K hK hN hπ hπ' x : AlgebraicClosure E) =
      (x : AlgebraicClosure E) ^ p ^ (twistIndex E p g hg K hK hN hπ hπ' s).val :=
  coe_powTwist K p hN (levelRed_twistIndex E p g hg K hK hN hπ hπ') x hx

/-- Under the hypotheses of `LocalFieldReconstruction.existsUnique_coeff_one_one`, the inverse of
`twistAut` raises an element `x` of the level field of the level `s` (`hx`) to the power
`p ^ (-twistIndex E p g hg K hK hN hπ hπ' s).val`. -/
theorem twistAut_symm_apply_of_mem (s : ℕ) {x : maximalPExtensionConstantField E p}
    (hx : (x : AlgebraicClosure E) ∈ powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ s)) :
    ((twistAut E p g hg K hK hN hπ hπ').symm x : AlgebraicClosure E) =
      (x : AlgebraicClosure E) ^ p ^ (-twistIndex E p g hg K hK hN hπ hπ' s).val :=
  coe_powTwist K p hN (fun s ↦ by rw [map_neg, levelRed_twistIndex]) x hx

end Tower

end LocalFieldReconstruction
