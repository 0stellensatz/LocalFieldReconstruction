module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.ProP.MuRestriction

/-!
# The automorphism of the maximal `p`-extension through which `g` acts

Let `E` be a nonarchimedean local field of characteristic `p`, and `g` an automorphism of
`ProPQuotient E p` that maps the filtration `proPFiltration E p` onto itself at every positive
index. For each finite Galois extension `K` of `E` inside `maximalPExtension E p`,
`muOf E p g hg K hK` is the field isomorphism `LocalFieldReconstruction.muField` of `K` onto
`proPCorrespondingField g K`, built from the structures of a local field that Tau Ceti puts on `K`
and on `proPCorrespondingField g K` and from a choice of residue degree and uniformizers. These
isomorphisms restrict to one another (`LocalFieldReconstruction.coe_muOf_restrict`), and the finite
Galois extensions of `E` inside `maximalPExtension E p` form a directed family exhausting it, so
they glue to a ring automorphism `muMax E p g hg` of `maximalPExtension E p`, the paper's limit of
its field isomorphisms ([Abrashkin 2010, §6, p.47][Abrashkin2010]). It intertwines every element of
the inertia subgroup of the absolute Galois group of `E` with any element whose class is the image
under `g` of its class ([Abrashkin 2010, Prop. 6.1][Abrashkin2010]), and then every element `σ` with
any such `σ'`: `g` is induced by `muMax E p g hg` ([Abrashkin 2010, Prop. 6.2][Abrashkin2010]).

## Main definitions

* `LocalFieldReconstruction.muOf`: the field isomorphism of a finite Galois extension `K` of `E`
  inside `maximalPExtension E p` onto `proPCorrespondingField g K`.
* `LocalFieldReconstruction.muMax`: the glued automorphism of `maximalPExtension E p`.
* `LocalFieldReconstruction.muConj`: an element of the absolute Galois group of `E` acting on
  `maximalPExtension E p` as the conjugate of `σ` by `muMax E p g hg`.

## Main statements

* `LocalFieldReconstruction.exists_mem_finiteGalois`,
  `LocalFieldReconstruction.exists_mem_finiteGalois_rigid`: finitely many elements of
  `maximalPExtension E p` lie in a finite Galois extension of `E` inside it, which can be taken with
  a residue field of more than two elements.
* `LocalFieldReconstruction.galoisAut_eq_self_of_forall_commute`: an element of the absolute Galois
  group of `E` that commutes on `maximalPExtension E p` with the inertia subgroup acts trivially on
  it.
* `LocalFieldReconstruction.coe_muOf_restrict`, `LocalFieldReconstruction.coe_muMax_of_mem`,
  `LocalFieldReconstruction.muMax_mem_iff_of_mem_finiteGalois`: the isomorphisms restrict to one
  another, and `muMax E p g hg` restricts to each of them.
* `LocalFieldReconstruction.muMax_galoisAut_of_mem_inertia`: `muMax E p g hg` intertwines inertia.
* `LocalFieldReconstruction.commute_of_mem_proPInertiaSubgroup`,
  `LocalFieldReconstruction.galoisAut_eq_of_mk_eq`, `LocalFieldReconstruction.muMax_spec`:
  `muMax E p g hg` intertwines `σ` with `σ'` whenever `g` maps the class of `σ` to that of `σ'`.

## Implementation notes

* The paper deduces Prop. 6.2 from Prop. 6.1(b) through local class field theory. The proof here
  uses no class field theory. For `σ` and `σ'` as above, the element `(muConj E p g hg σ)⁻¹ * σ'`
  commutes on `maximalPExtension E p` with the inertia subgroup, by Prop. 6.1(b) for an inertia
  element and for its conjugate by `σ`. So it moves no element `x` of a finite Galois extension `K`
  of `E` inside `maximalPExtension E p` by more than some `y ^ p - y` with `y` in `K` plus an
  element of `𝒪[K]`: the Artin–Schreier character of its displacement of `x` is trivial on the
  inertia subgroup of `K` (`LocalFieldReconstruction.forall_mem_inertiaSubgroup_iff`). By
  Artin–Schreier rigidity (`LocalFieldReconstruction.eq_refl_of_forall_exists_pow_sub_vle`), it is
  then the identity on `K` once the residue field of `K` has more than two elements, which holds
  after passing to `unramifiedTower K p 1`.
* The element of the absolute Galois group whose class is mapped by `g` onto that of an inertia
  element is found through the equality of `proPInertiaSubgroup E p` with its image under `g`
  (`LocalFieldReconstruction.map_proPInertiaSubgroup_of_forall_pos`), whose residue characteristic
  hypotheses are discharged by `LocalFieldReconstruction.ringChar_residueField_of_charP`.
* Surjectivity of `muMax E p g hg` uses that every finite Galois extension of `E` inside
  `maximalPExtension E p` is the field corresponding under `g` to the one corresponding to it under
  `g.symm` (`LocalFieldReconstruction.proPCorrespondingField_symm_proPCorrespondingField`).
* The data chosen to build `muOf E p g hg K hK`, which `LocalFieldReconstruction.muOf_eq` exposes,
  do not matter: `LocalFieldReconstruction.coe_muField_restrict` holds for any data on both fields.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

open ValuativeRel

namespace LocalFieldReconstruction

/-! ## The finite Galois extensions inside the maximal `p`-extension -/

section Directed

variable {E : Type*} [Field E] {p : ℕ}

/-- Finitely many elements of `maximalPExtension E p` lie in a finite Galois extension of `E` inside
`maximalPExtension E p`: the normal closure of the field they generate. -/
theorem exists_mem_finiteGalois (S : Finset (AlgebraicClosure E))
    (hS : ∀ x ∈ S, x ∈ maximalPExtension E p) :
    ∃ K : IntermediateField E (AlgebraicClosure E), ∃ _ : FiniteDimensional E K,
      ∃ _ : IsGalois E K, K ≤ maximalPExtension E p ∧ ∀ x ∈ S, x ∈ K := by
  let A := IntermediateField.adjoin E (S : Set (AlgebraicClosure E))
  have hA : A ≤ maximalPExtension E p := IntermediateField.adjoin_le_iff.mpr fun x hx ↦ hS x hx
  have : FiniteDimensional E A :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  have : Algebra.IsSeparable E A := (le_separableClosure_iff E _ A).mp
    (hA.trans (maximalPExtension_le_separableClosure E p))
  exact ⟨IntermediateField.normalClosure E A (AlgebraicClosure E), inferInstance, inferInstance,
    IntermediateField.normalClosure_le_iff_of_normal.mpr hA,
    fun x hx ↦ IntermediateField.le_normalClosure A (IntermediateField.subset_adjoin E _ hx)⟩

/-- An element of `maximalPExtension E p` lies in a finite Galois extension of `E` inside it. -/
private theorem exists_mem_finiteGalois_of_mem (x : maximalPExtension E p) :
    ∃ K : IntermediateField E (AlgebraicClosure E), ∃ _ : FiniteDimensional E K,
      ∃ _ : IsGalois E K, K ≤ maximalPExtension E p ∧ (x : AlgebraicClosure E) ∈ K := by
  obtain ⟨K, h₁, h₂, hK, hx⟩ :=
    exists_mem_finiteGalois {(x : AlgebraicClosure E)} fun y hy ↦ by
      rw [Finset.mem_singleton.mp hy]
      exact x.property
  exact ⟨K, h₁, h₂, hK, hx _ (Finset.mem_singleton_self _)⟩

end Directed

/-- The structures of a local field that Tau Ceti puts on a finite intermediate field `K` of
`AlgebraicClosure E`, installed as local instances. -/
local macro "local_field_structures " E:term:max K:term:max : tactic => `(tactic| (
  let := TauCeti.finiteIntermediateFieldValuativeRel $E (AlgebraicClosure $E) $K
  let := TauCeti.finiteIntermediateFieldTopology $E (AlgebraicClosure $E) $K
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField $E (AlgebraicClosure $E) $K
  have := TauCeti.finiteIntermediateField_valuativeExtension $E (AlgebraicClosure $E) $K))

/-! ## Automorphisms commuting with inertia -/

section Rigidity

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  (p : ℕ) [Fact p.Prime] [CharP E p]

/-- An element `x` of `maximalPExtension E p` lies in a finite Galois extension of `E` inside
`maximalPExtension E p` whose residue field, for the structure of a local field that Tau Ceti puts
on it, has more than two elements. The unramified extension of degree `p` of any finite Galois
extension of `E` inside `maximalPExtension E p` containing `x` is one
(`LocalFieldReconstruction.unramifiedTower`): its residue field has the `p`-th power of the number
of elements of the smaller one, at least four. -/
theorem exists_mem_finiteGalois_rigid {x : AlgebraicClosure E} (hx : x ∈ maximalPExtension E p) :
    ∃ K : IntermediateField E (AlgebraicClosure E), ∃ _ : FiniteDimensional E K,
      ∃ _ : IsGalois E K, K ≤ maximalPExtension E p ∧ x ∈ K ∧
        letI := TauCeti.finiteIntermediateFieldValuativeRel E (AlgebraicClosure E) K
        2 < Nat.card 𝓀[K] := by
  obtain ⟨K, _, _, hK, hxK⟩ := exists_mem_finiteGalois (p := p) {x} (by simpa using hx)
  local_field_structures E K
  local_field_structures E (unramifiedTower K p 1)
  refine ⟨unramifiedTower K p 1, inferInstance, inferInstance,
    unramifiedTower_le_maximalPExtension K p hK 1,
    le_unramifiedTower K p 1 (hxK x (Finset.mem_singleton_self x)), ?_⟩
  change 2 < Nat.card 𝓀[unramifiedTower K p 1]
  rw [natCard_residueField_unramifiedTower K p 1, pow_one]
  have h2 : 2 ≤ Nat.card 𝓀[K] := Finite.one_lt_card
  calc 2 < 2 ^ 2 := by norm_num
    _ ≤ Nat.card 𝓀[K] ^ 2 := Nat.pow_le_pow_left h2 2
    _ ≤ Nat.card 𝓀[K] ^ p := Nat.pow_le_pow_right (by omega) (Fact.out : p.Prime).two_le

/-- Let `ρ` be an element of the absolute Galois group of `E` that commutes on
`maximalPExtension E p` with every element whose class lies in `proPInertiaSubgroup E p` (`hρ`), and
`K` a finite Galois extension of `E` inside `maximalPExtension E p` (`hK`), with the structure of a
local field that Tau Ceti puts on it. Then `ρ` moves every `x` in `K` by some `y ^ p - y` with `y`
in `K` plus an element of `𝒪[K]`. The displacement by `ρ` of a root in `maximalPExtension E p` of
the Artin–Schreier equation for `x` is a root of the equation for the displacement of `x`, and it is
fixed by the inertia subgroup of `K`, which moves the first root by an element of the prime field
and commutes with `ρ`. So the Artin–Schreier character of the displacement of `x` is trivial on
inertia, which is `LocalFieldReconstruction.forall_mem_inertiaSubgroup_iff`
([Abrashkin 2010, Prop. 6.2][Abrashkin2010]). -/
theorem exists_pow_sub_vle_one (ρ : Field.absoluteGaloisGroup E)
    (hρ : ∀ ι : Field.absoluteGaloisGroup E,
      (QuotientGroup.mk ι : ProPQuotient E p) ∈ proPInertiaSubgroup E p →
        ∀ x ∈ maximalPExtension E p, galoisAut ρ (galoisAut ι x) = galoisAut ι (galoisAut ρ x))
    (K : IntermediateField E (AlgebraicClosure E)) [FiniteDimensional E K] [IsGalois E K]
    (hK : K ≤ maximalPExtension E p) :
    letI := TauCeti.finiteIntermediateFieldValuativeRel E (AlgebraicClosure E) K
    ∀ x : K, ∃ y : K, (galoisAut ρ).restrictNormal K x - x - (y ^ p - y) ≤ᵥ 1 := by
  intro x
  local_field_structures E K
  obtain ⟨z, hz, hzx⟩ := exists_pow_sub_self_eq_of_mem_maximalPExtension (hK x.property)
  set a : K := (galoisAut ρ).restrictNormal K x - x with ha_def
  have ha : (a : AlgebraicClosure E) = galoisAut ρ x - x :=
    congrArg (· - (x : AlgebraicClosure E)) (AlgEquiv.restrictNormal_commutes _ K x)
  have hw : (galoisAut ρ z - z) ^ p - (galoisAut ρ z - z) = (a : AlgebraicClosure E) := by
    rw [ha, sub_pow_char, ← map_pow, ← hzx, map_sub]
    ring
  -- the character of `a` is trivial on the inertia subgroup of `K`
  have hchar : ∀ γ ∈ TauCeti.inertiaSubgroup K, artinSchreierCharacter p a γ = 1 := by
    intro γ hγ
    have hι : (QuotientGroup.mk (absoluteGaloisGroupIncl K γ) : ProPQuotient E p) ∈
        proPInertiaSubgroup E p := by
      have h : proPIncl K p (QuotientGroup.mk γ) ∈
          (proPInertiaSubgroup K p).map (proPIncl K p) :=
        Subgroup.mem_map_of_mem _
          (Subgroup.mem_map_of_mem (QuotientGroup.mk' (proPKernel K p)) hγ)
      rw [map_proPIncl_proPInertiaSubgroup hK] at h
      exact h.2
    have hc := hρ _ hι z hz
    have hx' := artinSchreierCharacter_eq_galoisAut p K x γ hzx
    have hρc : galoisAut ρ (galoisAut (absoluteGaloisGroupIncl K γ) z - z) =
        galoisAut (absoluteGaloisGroupIncl K γ) z - z := by
      rw [← hx', ZMod.cast_eq_val, map_natCast]
    have h0 : (ZMod.cast (artinSchreierCharacter p a γ).toAdd : AlgebraicClosure E) =
        ZMod.cast (0 : ZMod p) := by
      rw [artinSchreierCharacter_eq_galoisAut p K a γ hw, ZMod.cast_zero, map_sub, ← hc]
      rw [map_sub] at hρc
      linear_combination hρc
    have h0' := ZMod.castHom_injective (AlgebraicClosure E)
      (by simpa only [ZMod.castHom_apply] using h0)
    exact toAdd_eq_zero.mp h0'
  obtain ⟨b, hb, o, ho, hbo⟩ :=
    AddSubgroup.mem_sup.mp ((forall_mem_inertiaSubgroup_iff p a).mp hchar)
  obtain ⟨y, rfl⟩ := mem_artinSchreierRange.mp hb
  refine ⟨y, ?_⟩
  rw [← hbo, add_sub_cancel_left]
  exact ((valuation K).vle_one_iff).mpr ho

/-- An element `ρ` of the absolute Galois group of `E` that commutes on `maximalPExtension E p` with
every element whose class lies in `proPInertiaSubgroup E p` (`hρ`) fixes `maximalPExtension E p`
pointwise. Each element of it lies in a finite Galois extension of `E` inside it whose residue field
has more than two elements (`LocalFieldReconstruction.exists_mem_finiteGalois_rigid`), where `ρ` is
the identity by `LocalFieldReconstruction.exists_pow_sub_vle_one` and Artin–Schreier rigidity,
`LocalFieldReconstruction.eq_refl_of_forall_exists_pow_sub_vle`
([Abrashkin 2010, Prop. 6.2][Abrashkin2010]). -/
theorem galoisAut_eq_self_of_forall_commute (ρ : Field.absoluteGaloisGroup E)
    (hρ : ∀ ι : Field.absoluteGaloisGroup E,
      (QuotientGroup.mk ι : ProPQuotient E p) ∈ proPInertiaSubgroup E p →
        ∀ x ∈ maximalPExtension E p, galoisAut ρ (galoisAut ι x) = galoisAut ι (galoisAut ρ x))
    {x : AlgebraicClosure E} (hx : x ∈ maximalPExtension E p) : galoisAut ρ x = x := by
  obtain ⟨K, _, _, hK, hxK, hcard⟩ := exists_mem_finiteGalois_rigid p hx
  local_field_structures E K
  have h := eq_refl_of_forall_exists_pow_sub_vle p (Or.inr hcard)
    ((galoisAut ρ).restrictNormal K).toRingEquiv one_ne_zero (exists_pow_sub_vle_one p ρ hρ K hK)
  have hx' := congrArg (fun f : K ≃+* K ↦ (f ⟨x, hxK⟩ : AlgebraicClosure E)) h
  exact (AlgEquiv.restrictNormal_commutes (galoisAut ρ) K ⟨x, hxK⟩).symm.trans hx'

end Rigidity

/-! ## The action on the maximal `p`-extension and a computation in a group -/

section Restriction

variable (E : Type*) [Field E] (p : ℕ)

/-- The restriction to `maximalPExtension E p` of the action of the absolute Galois group, as a
homomorphism to the ring automorphisms of `maximalPExtension E p`. -/
def restrictMax : Field.absoluteGaloisGroup E →* RingAut (maximalPExtension E p) where
  toFun σ := ((galoisAut σ).restrictNormal (maximalPExtension E p)).toRingEquiv
  map_one' := RingEquiv.ext fun x ↦ Subtype.ext (AlgEquiv.restrictNormal_commutes _ _ x)
  map_mul' σ τ := RingEquiv.ext fun x ↦ Subtype.ext <|
    (AlgEquiv.restrictNormal_commutes (galoisAut (σ * τ)) _ x).trans <|
      (congrArg (galoisAut σ) (AlgEquiv.restrictNormal_commutes (galoisAut τ) _ x).symm).trans
        (AlgEquiv.restrictNormal_commutes (galoisAut σ) _ _).symm

private theorem restrictMax_apply (σ : Field.absoluteGaloisGroup E) (x : maximalPExtension E p) :
    restrictMax E p σ x = ⟨galoisAut σ x, galoisAut_mem_maximalPExtension σ x.property⟩ :=
  Subtype.ext (AlgEquiv.restrictNormal_commutes _ _ x)

end Restriction

/-- If `m` conjugates `i` to `i'` and `s * i * s⁻¹` to `s' * i' * s'⁻¹`, then `(m * s * m⁻¹)⁻¹ * s'`
commutes with `i'`. -/
private theorem conj_inv_mul_commute {G : Type*} [Group G] {m s s' i i' : G}
    (h₁ : m * i = i' * m) (h₂ : m * (s * i * s⁻¹) = s' * i' * s'⁻¹ * m) :
    (m * s * m⁻¹)⁻¹ * s' * i' = i' * ((m * s * m⁻¹)⁻¹ * s') := by
  obtain rfl : i' = m * i * m⁻¹ := by rw [h₁]; group
  calc (m * s * m⁻¹)⁻¹ * s' * (m * i * m⁻¹)
      = m * s⁻¹ * m⁻¹ * (s' * (m * i * m⁻¹) * s'⁻¹ * m) * m⁻¹ * s' := by group
    _ = m * s⁻¹ * m⁻¹ * (m * (s * i * s⁻¹)) * m⁻¹ * s' := by rw [← h₂]
    _ = m * i * m⁻¹ * ((m * s * m⁻¹)⁻¹ * s') := by group

/-! ## The glued isomorphism -/

section Gluing

variable (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  (p : ℕ) [Fact p.Prime] [CharP E p] (g : ProPQuotient E p ≃ₜ* ProPQuotient E p)
  (hg : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
    (proPFiltration E p v).map (g : ProPQuotient E p →* ProPQuotient E p) = proPFiltration E p v)

/-- Let `g` respect the filtrations at the positive indices (`hg`), and `K` be a finite Galois
extension of `E` inside `maximalPExtension E p` (`hK`). The field isomorphism of `K` onto
`proPCorrespondingField g K` of `LocalFieldReconstruction.muField`, for the structures of a local
field that Tau Ceti puts on `K` and on `proPCorrespondingField g K` and for a chosen residue degree
and chosen uniformizers: the paper's μKK′ ([Abrashkin 2010, §6][Abrashkin2010]). -/
def muOf (K : IntermediateField E (AlgebraicClosure E)) [FiniteDimensional E K] [IsGalois E K]
    (hK : K ≤ maximalPExtension E p) : K ≃+* proPCorrespondingField g K :=
  letI := TauCeti.finiteIntermediateFieldValuativeRel E (AlgebraicClosure E) K
  letI := TauCeti.finiteIntermediateFieldTopology E (AlgebraicClosure E) K
  haveI := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E (AlgebraicClosure E) K
  haveI := TauCeti.finiteIntermediateField_valuativeExtension E (AlgebraicClosure E) K
  letI := TauCeti.finiteIntermediateFieldValuativeRel E (AlgebraicClosure E)
    (proPCorrespondingField g K)
  letI := TauCeti.finiteIntermediateFieldTopology E (AlgebraicClosure E)
    (proPCorrespondingField g K)
  haveI := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E (AlgebraicClosure E)
    (proPCorrespondingField g K)
  haveI := TauCeti.finiteIntermediateField_valuativeExtension E (AlgebraicClosure E)
    (proPCorrespondingField g K)
  haveI : NeZero (exists_natCard_residueField_eq_pow K p).choose :=
    ⟨(exists_natCard_residueField_eq_pow K p).choose_spec.1.ne'⟩
  muField E p g hg K hK (exists_natCard_residueField_eq_pow K p).choose_spec.2
    (IsDiscreteValuationRing.exists_irreducible 𝒪[K]).choose_spec
    (IsDiscreteValuationRing.exists_irreducible 𝒪[proPCorrespondingField g K]).choose_spec

/-- `muOf E p g hg K hK` is `LocalFieldReconstruction.muField` for the structures of a local field
that Tau Ceti puts on `K` and on `proPCorrespondingField g K`, the residue degree of `K` chosen by
`LocalFieldReconstruction.exists_natCard_residueField_eq_pow`, and the uniformizers of `K` and of
`proPCorrespondingField g K` chosen by `IsDiscreteValuationRing.exists_irreducible`. -/
theorem muOf_eq (K : IntermediateField E (AlgebraicClosure E)) [FiniteDimensional E K]
    [IsGalois E K] (hK : K ≤ maximalPExtension E p) :
    muOf E p g hg K hK =
      letI := TauCeti.finiteIntermediateFieldValuativeRel E (AlgebraicClosure E) K
      letI := TauCeti.finiteIntermediateFieldTopology E (AlgebraicClosure E) K
      haveI := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E (AlgebraicClosure E) K
      haveI := TauCeti.finiteIntermediateField_valuativeExtension E (AlgebraicClosure E) K
      letI := TauCeti.finiteIntermediateFieldValuativeRel E (AlgebraicClosure E)
        (proPCorrespondingField g K)
      letI := TauCeti.finiteIntermediateFieldTopology E (AlgebraicClosure E)
        (proPCorrespondingField g K)
      haveI := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E (AlgebraicClosure E)
        (proPCorrespondingField g K)
      haveI := TauCeti.finiteIntermediateField_valuativeExtension E (AlgebraicClosure E)
        (proPCorrespondingField g K)
      haveI : NeZero (exists_natCard_residueField_eq_pow K p).choose :=
        ⟨(exists_natCard_residueField_eq_pow K p).choose_spec.1.ne'⟩
      muField E p g hg K hK (exists_natCard_residueField_eq_pow K p).choose_spec.2
        (IsDiscreteValuationRing.exists_irreducible 𝒪[K]).choose_spec
        (IsDiscreteValuationRing.exists_irreducible 𝒪[proPCorrespondingField g K]).choose_spec :=
  rfl

/-- For finite Galois extensions `K ≤ L` (`hKL`) of `E` inside `maximalPExtension E p` (`hK`, `hL`),
`muOf E p g hg L hL` restricts on `K` to `muOf E p g hg K hK`: this is
`LocalFieldReconstruction.coe_muField_restrict`, which holds whatever data the two isomorphisms are
built from ([Abrashkin 2010, Prop. 6.1][Abrashkin2010]). -/
theorem coe_muOf_restrict {K L : IntermediateField E (AlgebraicClosure E)} [FiniteDimensional E K]
    [IsGalois E K] [FiniteDimensional E L] [IsGalois E L] (hK : K ≤ maximalPExtension E p)
    (hL : L ≤ maximalPExtension E p) (hKL : K ≤ L) (x : K) :
    ((muOf E p g hg L hL ⟨x, hKL x.property⟩ : proPCorrespondingField g L) : AlgebraicClosure E) =
      ((muOf E p g hg K hK x : proPCorrespondingField g K) : AlgebraicClosure E) := by
  local_field_structures E K
  local_field_structures E (proPCorrespondingField g K)
  local_field_structures E L
  local_field_structures E (proPCorrespondingField g L)
  have := NeZero.of_pos (exists_natCard_residueField_eq_pow K p).choose_spec.1
  have := NeZero.of_pos (exists_natCard_residueField_eq_pow L p).choose_spec.1
  rw [muOf_eq E p g hg K hK, muOf_eq E p g hg L hL]
  exact coe_muField_restrict E p g hg hK hL hKL
    (exists_natCard_residueField_eq_pow K p).choose_spec.2
    (exists_natCard_residueField_eq_pow L p).choose_spec.2
    (IsDiscreteValuationRing.exists_irreducible 𝒪[K]).choose_spec
    (IsDiscreteValuationRing.exists_irreducible 𝒪[proPCorrespondingField g K]).choose_spec
    (IsDiscreteValuationRing.exists_irreducible 𝒪[L]).choose_spec
    (IsDiscreteValuationRing.exists_irreducible 𝒪[proPCorrespondingField g L]).choose_spec x

/-- The isomorphisms of the finite Galois extensions containing `x` agree at `x`. -/
theorem exists_muOf_apply_eq (x : maximalPExtension E p) :
    ∃ y : AlgebraicClosure E, ∀ (K : IntermediateField E (AlgebraicClosure E))
      [FiniteDimensional E K] [IsGalois E K] (hK : K ≤ maximalPExtension E p)
        (hx : (x : AlgebraicClosure E) ∈ K),
          ((muOf E p g hg K hK ⟨x, hx⟩ : proPCorrespondingField g K) : AlgebraicClosure E) = y := by
  obtain ⟨K₁, _, _, hK₁, hx₁⟩ := exists_mem_finiteGalois_of_mem x
  refine ⟨muOf E p g hg K₁ hK₁ ⟨x, hx₁⟩, fun K _ _ hK hx ↦ ?_⟩
  have hM : K ⊔ K₁ ≤ maximalPExtension E p := sup_le hK hK₁
  rw [← coe_muOf_restrict E p g hg hK hM le_sup_left ⟨x, hx⟩,
    ← coe_muOf_restrict E p g hg hK₁ hM le_sup_right ⟨x, hx₁⟩]

/-- The value at `x` of the glued isomorphism. -/
def muAux (x : maximalPExtension E p) : AlgebraicClosure E :=
  (exists_muOf_apply_eq E p g hg x).choose

theorem muAux_eq (K : IntermediateField E (AlgebraicClosure E)) [FiniteDimensional E K]
    [IsGalois E K] (hK : K ≤ maximalPExtension E p) (x : maximalPExtension E p)
    (hx : (x : AlgebraicClosure E) ∈ K) :
    muAux E p g hg x =
      ((muOf E p g hg K hK ⟨x, hx⟩ : proPCorrespondingField g K) : AlgebraicClosure E) :=
  ((exists_muOf_apply_eq E p g hg x).choose_spec K hK hx).symm

theorem muAux_mem (x : maximalPExtension E p) :
    muAux E p g hg x ∈ maximalPExtension E p := by
  obtain ⟨K, _, _, hK, hx⟩ := exists_mem_finiteGalois_of_mem x
  rw [muAux_eq E p g hg K hK x hx]
  exact proPCorrespondingField_le_maximalPExtension g K (muOf E p g hg K hK ⟨x, hx⟩).property

/-- The glued map, as a ring homomorphism. -/
def muMaxHom : maximalPExtension E p →+* maximalPExtension E p where
  toFun x := ⟨muAux E p g hg x, muAux_mem E p g hg x⟩
  map_one' := by
    refine Subtype.ext ?_
    change muAux E p g hg 1 = 1
    rw [muAux_eq E p g hg ⊥ bot_le 1 (one_mem _)]
    exact congrArg Subtype.val (map_one (muOf E p g hg ⊥ bot_le))
  map_mul' x y := by
    classical
    obtain ⟨K, _, _, hK, hxy⟩ := exists_mem_finiteGalois (p := p)
      {(x : AlgebraicClosure E), (y : AlgebraicClosure E)} (by simp)
    have hx := hxy x (by simp)
    have hy := hxy y (by simp)
    refine Subtype.ext ?_
    change muAux E p g hg (x * y) = muAux E p g hg x * muAux E p g hg y
    have e : (⟨(x * y : maximalPExtension E p), mul_mem hx hy⟩ : K) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [muAux_eq E p g hg K hK _ (mul_mem hx hy), muAux_eq E p g hg K hK x hx,
      muAux_eq E p g hg K hK y hy, e, map_mul, MulMemClass.coe_mul]
  map_zero' := by
    refine Subtype.ext ?_
    change muAux E p g hg 0 = 0
    rw [muAux_eq E p g hg ⊥ bot_le 0 (zero_mem _)]
    exact congrArg Subtype.val (map_zero (muOf E p g hg ⊥ bot_le))
  map_add' x y := by
    classical
    obtain ⟨K, _, _, hK, hxy⟩ := exists_mem_finiteGalois (p := p)
      {(x : AlgebraicClosure E), (y : AlgebraicClosure E)} (by simp)
    have hx := hxy x (by simp)
    have hy := hxy y (by simp)
    refine Subtype.ext ?_
    change muAux E p g hg (x + y) = muAux E p g hg x + muAux E p g hg y
    have e : (⟨(x + y : maximalPExtension E p), add_mem hx hy⟩ : K) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [muAux_eq E p g hg K hK _ (add_mem hx hy), muAux_eq E p g hg K hK x hx,
      muAux_eq E p g hg K hK y hy, e, map_add, AddMemClass.coe_add]

theorem surjective_muMaxHom : Function.Surjective (muMaxHom E p g hg) := by
  intro y
  obtain ⟨M, _, _, hM, hy⟩ := exists_mem_finiteGalois_of_mem y
  have hK := proPCorrespondingField_le_maximalPExtension g.symm M
  have he : proPCorrespondingField g (proPCorrespondingField g.symm M) = M :=
    proPCorrespondingField_symm_proPCorrespondingField g.symm M hM
  have hy' : (y : AlgebraicClosure E) ∈
      proPCorrespondingField g (proPCorrespondingField g.symm M) := by
    rw [he]
    exact hy
  obtain ⟨z, hz⟩ := (muOf E p g hg _ hK).surjective ⟨y, hy'⟩
  refine ⟨⟨z, hK z.property⟩, Subtype.ext ?_⟩
  exact (muAux_eq E p g hg _ hK ⟨z, hK z.property⟩ z.property).trans (congrArg Subtype.val hz)

/-- Let `g` respect the filtrations at the positive indices (`hg`). The ring automorphism of
`maximalPExtension E p` that restricts on each finite Galois extension of `E` inside it to the field
isomorphism `LocalFieldReconstruction.muOf` of that extension
(`LocalFieldReconstruction.coe_muMax_of_mem`): the paper's limit μ of its field isomorphisms μKK′,
which are compatible by `LocalFieldReconstruction.coe_muOf_restrict`
([Abrashkin 2010, §6, p.47][Abrashkin2010]). -/
def muMax : maximalPExtension E p ≃+* maximalPExtension E p :=
  RingEquiv.ofBijective (muMaxHom E p g hg)
    ⟨(muMaxHom E p g hg).injective, surjective_muMaxHom E p g hg⟩

/-- On a finite Galois extension `K` of `E` inside `maximalPExtension E p` (`hK`), `muMax E p g hg`
is `muOf E p g hg K hK` ([Abrashkin 2010, §6, p.47][Abrashkin2010]). -/
theorem coe_muMax_of_mem (K : IntermediateField E (AlgebraicClosure E)) [FiniteDimensional E K]
    [IsGalois E K] (hK : K ≤ maximalPExtension E p) (x : maximalPExtension E p)
    (hx : (x : AlgebraicClosure E) ∈ K) :
    (muMax E p g hg x : AlgebraicClosure E) =
      ((muOf E p g hg K hK ⟨x, hx⟩ : proPCorrespondingField g K) : AlgebraicClosure E) :=
  muAux_eq E p g hg K hK x hx

/-- `muMax E p g hg` maps a finite Galois extension `K` of `E` inside `maximalPExtension E p` (`hK`)
onto `proPCorrespondingField g K`; for `K` the bottom intermediate field, it maps `E` onto `E`
(`LocalFieldReconstruction.proPCorrespondingField_bot`)
([Abrashkin 2010, §6, p.47][Abrashkin2010]). -/
theorem muMax_mem_iff_of_mem_finiteGalois (K : IntermediateField E (AlgebraicClosure E))
    [FiniteDimensional E K] [IsGalois E K] (hK : K ≤ maximalPExtension E p)
    (x : maximalPExtension E p) :
    (muMax E p g hg x : AlgebraicClosure E) ∈ proPCorrespondingField g K ↔
      (x : AlgebraicClosure E) ∈ K := by
  refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨z, hz⟩ := (muOf E p g hg K hK).surjective ⟨_, h⟩
    have hzx : muMax E p g hg ⟨z, hK z.property⟩ = muMax E p g hg x := Subtype.ext
      ((coe_muMax_of_mem E p g hg K hK ⟨z, hK z.property⟩ z.property).trans
        (congrArg Subtype.val hz))
    rw [← (muMax E p g hg).injective hzx]
    exact z.property
  · rw [coe_muMax_of_mem E p g hg K hK x hx]
    exact (muOf E p g hg K hK ⟨x, hx⟩).property

/-- Let `σ` lie in the inertia subgroup of the absolute Galois group of `E` (`hσ`), and let the
class of `σ'` be the image under `g` of that of `σ` (`h`). Then `muMax E p g hg` intertwines `σ`
with `σ'` on `maximalPExtension E p`: on a finite Galois extension of `E` inside
`maximalPExtension E p` containing `x` this is `LocalFieldReconstruction.muField_galoisAut`
([Abrashkin 2010, Prop. 6.1][Abrashkin2010]). -/
theorem muMax_galoisAut_of_mem_inertia (σ σ' : Field.absoluteGaloisGroup E)
    (hσ : σ ∈ TauCeti.inertiaSubgroup E) (h : g (QuotientGroup.mk σ) = QuotientGroup.mk σ')
    (x : maximalPExtension E p) :
    (muMax E p g hg ⟨galoisAut σ x, galoisAut_mem_maximalPExtension σ x.property⟩ :
        AlgebraicClosure E) =
      galoisAut σ' (muMax E p g hg x : AlgebraicClosure E) := by
  obtain ⟨L, _, _, hL, hx⟩ := exists_mem_finiteGalois_of_mem x
  have hσx : galoisAut σ x ∈ L := (congrArg (· ∈ L)
    (AlgEquiv.restrictNormal_commutes (galoisAut σ) L ⟨x, hx⟩)).mp
      ((galoisAut σ).restrictNormal L ⟨x, hx⟩).property
  rw [coe_muMax_of_mem E p g hg L hL _ hσx, coe_muMax_of_mem E p g hg L hL x hx]
  local_field_structures E L
  local_field_structures E (proPCorrespondingField g L)
  have := NeZero.of_pos (exists_natCard_residueField_eq_pow L p).choose_spec.1
  rw [muOf_eq E p g hg L hL]
  exact muField_galoisAut E p g hg hL (exists_natCard_residueField_eq_pow L p).choose_spec.2
    (IsDiscreteValuationRing.exists_irreducible 𝒪[L]).choose_spec
    (IsDiscreteValuationRing.exists_irreducible 𝒪[proPCorrespondingField g L]).choose_spec
    σ σ' hσ h ⟨x, hx⟩

/-! ## The conjugate of an automorphism by the glued isomorphism -/

/-- The conjugate of the action of `σ` by `muMax E p g hg` fixes `E`, which `muMax E p g hg` maps
onto itself. -/
theorem muMax_conj_algebraMap (σ : Field.absoluteGaloisGroup E) (a : E) :
    (muMax E p g hg).symm.trans (restrictMax E p σ |>.trans (muMax E p g hg))
        (algebraMap E (maximalPExtension E p) a) =
      algebraMap E (maximalPExtension E p) a := by
  set b := (muMax E p g hg).symm (algebraMap E (maximalPExtension E p) a) with hb_def
  have hb : (b : AlgebraicClosure E) ∈ (⊥ : IntermediateField E (AlgebraicClosure E)) := by
    rw [← muMax_mem_iff_of_mem_finiteGalois E p g hg ⊥ bot_le, proPCorrespondingField_bot,
      hb_def, RingEquiv.apply_symm_apply]
    exact IntermediateField.algebraMap_mem _ a
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hb
  have hσb : restrictMax E p σ b = b := by
    rw [restrictMax_apply]
    refine Subtype.ext ?_
    change galoisAut σ (b : AlgebraicClosure E) = b
    rw [← hc, AlgEquiv.commutes]
  rw [RingEquiv.trans_apply, RingEquiv.trans_apply, ← hb_def, hσb, hb_def,
    RingEquiv.apply_symm_apply]

/-- An element of the absolute Galois group of `E` that acts on `maximalPExtension E p` as the
conjugate of `σ` by `muMax E p g hg` (`LocalFieldReconstruction.galoisAut_muConj`): that conjugate
fixes `E`, and is extended to `AlgebraicClosure E` by `AlgEquiv.liftNormal`. In the paper's
notation, it is a lift of the image of the class of `σ` under the map induced by μ
([Abrashkin 2010, Prop. 6.2][Abrashkin2010]). -/
def muConj (σ : Field.absoluteGaloisGroup E) : Field.absoluteGaloisGroup E :=
  (AlgEquiv.ofCommutes _ (muMax_conj_algebraMap E p g hg σ)).liftNormal (AlgebraicClosure E)

/-- `muConj E p g hg σ` acts on the image under `muMax E p g hg` of an element `x` of
`maximalPExtension E p` as `σ` acts on `x` ([Abrashkin 2010, Prop. 6.2][Abrashkin2010]). -/
theorem galoisAut_muConj (σ : Field.absoluteGaloisGroup E) (x : maximalPExtension E p) :
    galoisAut (muConj E p g hg σ) (muMax E p g hg x : AlgebraicClosure E) =
      muMax E p g hg ⟨galoisAut σ x, galoisAut_mem_maximalPExtension σ x.property⟩ := by
  refine (AlgEquiv.liftNormal_commutes _ (AlgebraicClosure E) (muMax E p g hg x)).trans ?_
  change ((muMax E p g hg (restrictMax E p σ ((muMax E p g hg).symm (muMax E p g hg x))) :
    AlgebraicClosure E)) = _
  rw [RingEquiv.symm_apply_apply, restrictMax_apply]

private theorem restrictMax_muConj (σ : Field.absoluteGaloisGroup E) :
    restrictMax E p (muConj E p g hg σ) =
      (muMax E p g hg : RingAut (maximalPExtension E p)) * restrictMax E p σ *
        (muMax E p g hg : RingAut (maximalPExtension E p))⁻¹ := by
  refine RingEquiv.ext fun y ↦ ?_
  obtain ⟨x, rfl⟩ := (muMax E p g hg).surjective y
  rw [restrictMax_apply, RingAut.mul_apply, RingAut.mul_apply, RingAut.inv_apply,
    RingEquiv.symm_apply_apply, restrictMax_apply]
  exact Subtype.ext (galoisAut_muConj E p g hg σ x)

private theorem muMax_mul_restrictMax {ι ι' : Field.absoluteGaloisGroup E}
    (hι : ι ∈ TauCeti.inertiaSubgroup E) (h : g (QuotientGroup.mk ι) = QuotientGroup.mk ι') :
    (muMax E p g hg : RingAut (maximalPExtension E p)) * restrictMax E p ι =
      restrictMax E p ι' * (muMax E p g hg : RingAut (maximalPExtension E p)) := by
  refine RingEquiv.ext fun x ↦ ?_
  rw [RingAut.mul_apply, RingAut.mul_apply, restrictMax_apply, restrictMax_apply]
  exact Subtype.ext (muMax_galoisAut_of_mem_inertia E p g hg ι ι' hι h x)

/-- Let the class of `σ'` be the image under `g` of that of `σ` (`h`), and let the class of `ι` lie
in `proPInertiaSubgroup E p` (`hι`). Then `(muConj E p g hg σ)⁻¹ * σ'` commutes with `ι` on
`maximalPExtension E p`. As `g` maps `proPInertiaSubgroup E p` onto itself, the class of `ι` is the
image under `g` of the class of an element of the inertia subgroup of the absolute Galois group of
`E`, so `LocalFieldReconstruction.muMax_galoisAut_of_mem_inertia` applies to that element and `ι`,
and to their conjugates by `σ` and by `σ'` ([Abrashkin 2010, Prop. 6.2][Abrashkin2010]). -/
theorem commute_of_mem_proPInertiaSubgroup (σ σ' : Field.absoluteGaloisGroup E)
    (h : g (QuotientGroup.mk σ) = QuotientGroup.mk σ') (ι : Field.absoluteGaloisGroup E)
    (hι : (QuotientGroup.mk ι : ProPQuotient E p) ∈ proPInertiaSubgroup E p)
    {x : AlgebraicClosure E} (hx : x ∈ maximalPExtension E p) :
    galoisAut ((muConj E p g hg σ)⁻¹ * σ') (galoisAut ι x) =
      galoisAut ι (galoisAut ((muConj E p g hg σ)⁻¹ * σ') x) := by
  have h₀ := ringChar_residueField_of_charP E p (Fact.out : p.Prime).ne_zero
  rw [← map_proPInertiaSubgroup_of_forall_pos g h₀ h₀ hg] at hι
  obtain ⟨q, hq, hgq⟩ := Subgroup.mem_map.mp hι
  obtain ⟨ι₁, hι₁, rfl⟩ := Subgroup.mem_map.mp hq
  have hgq' : g (QuotientGroup.mk ι₁) = QuotientGroup.mk ι := hgq
  have h₁ := muMax_mul_restrictMax E p g hg hι₁ hgq'
  have h₂ := muMax_mul_restrictMax E p g hg
    ((TauCeti.inertiaSubgroup_normal E).conj_mem ι₁ hι₁ σ) (ι' := σ' * ι * σ'⁻¹) (by
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, map_mul, map_inv, h, hgq'])
  rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv] at h₂
  have key := conj_inv_mul_commute h₁ h₂
  rw [← restrictMax_muConj, ← map_inv, ← map_mul, ← map_mul, ← map_mul] at key
  have hk := congrArg (fun f : RingAut (maximalPExtension E p) ↦
    (f ⟨x, hx⟩ : AlgebraicClosure E)) key
  simp only [restrictMax_apply] at hk
  exact hk

/-- Let the class of `σ'` be the image under `g` of that of `σ` (`h`). Then `muMax E p g hg`
intertwines `σ` with `σ'` on `maximalPExtension E p`: `(muConj E p g hg σ)⁻¹ * σ'` commutes with
inertia there (`LocalFieldReconstruction.commute_of_mem_proPInertiaSubgroup`), so it fixes
`maximalPExtension E p` (`LocalFieldReconstruction.galoisAut_eq_self_of_forall_commute`), and `σ'`
acts there as `muConj E p g hg σ` ([Abrashkin 2010, Prop. 6.2][Abrashkin2010]). -/
theorem galoisAut_eq_of_mk_eq (σ σ' : Field.absoluteGaloisGroup E)
    (h : g (QuotientGroup.mk σ) = QuotientGroup.mk σ') (x : maximalPExtension E p) :
    galoisAut σ' (muMax E p g hg x : AlgebraicClosure E) =
      muMax E p g hg ⟨galoisAut σ x, galoisAut_mem_maximalPExtension σ x.property⟩ := by
  have hfix := galoisAut_eq_self_of_forall_commute p ((muConj E p g hg σ)⁻¹ * σ')
    (fun ι hι _ hy ↦ commute_of_mem_proPInertiaSubgroup E p g hg σ σ' h ι hι hy)
    (muMax E p g hg x).property
  change (galoisAut (muConj E p g hg σ)).symm (galoisAut σ' _) = _ at hfix
  exact ((galoisAut (muConj E p g hg σ)).symm_apply_eq.mp hfix).trans
    (galoisAut_muConj E p g hg σ x)

/-- `g` is induced by `muMax E p g hg`: whenever `g` maps the class of `σ` to that of `τ` and `σ`
maps `x` to `y` in `maximalPExtension E p`, `τ` maps the image of `x` under `muMax E p g hg` to that
of `y`. This is the hypothesis of
`LocalFieldReconstruction.exists_ringEquiv_eq_conjugate_of_maximalPExtension` for `muMax E p g hg`
([Abrashkin 2010, Prop. 6.2][Abrashkin2010]). -/
theorem muMax_spec : ∀ (σ τ : Field.absoluteGaloisGroup E),
    g (QuotientGroup.mk σ) = QuotientGroup.mk τ → ∀ x y : maximalPExtension E p,
      galoisAut σ (x : AlgebraicClosure E) = y →
        galoisAut τ (muMax E p g hg x : AlgebraicClosure E) = muMax E p g hg y := by
  intro σ τ h x y hxy
  have hy : (⟨galoisAut σ x, galoisAut_mem_maximalPExtension σ x.property⟩ :
      maximalPExtension E p) = y := Subtype.ext hxy
  rw [galoisAut_eq_of_mk_eq E p g hg σ τ h x, hy]

end Gluing

end LocalFieldReconstruction
