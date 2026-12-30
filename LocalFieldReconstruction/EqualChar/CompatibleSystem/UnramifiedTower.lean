module

public import Mathlib
public import LocalFieldReconstruction.LocalField.ConstantField
public import LocalFieldReconstruction.WittVector.LaurentSeries

/-!
# The unramified tower of a local field and its Laurent series charts

Let `E` be a nonarchimedean local field, `K` a finite extension of `E` inside `AlgebraicClosure E`
and `p` a prime. For `s : ℕ`, `LocalFieldReconstruction.unramifiedTower K p s` is the unramified
extension of `K` of degree `p ^ s`: the field Kₛ of Abrashkin's compatible systems
([Abrashkin 2010, §3, p.14; §6, p.44][Abrashkin2010]). When `E` has characteristic `p` and the
residue field of `K` has `p ^ N` elements, Kₛ is the field of Laurent series in a uniformizer of `K`
over its constants `powFixedSubfield (AlgebraicClosure E) p (N * p ^ s)`, the paper's kₛ, by charts
compatible with the inclusions of the levels ([Serre 1979, Chap. II, §4, Thm. 2][Serre1979]).

## Main definitions

* `LocalFieldReconstruction.constantsChart ι hN hπ`: the isomorphism
  `LaurentSeries (powFixedSubfield Ω p N) ≃+* L` sending each constant to the element of `L` that
  `ι` maps to it, and `X` to `π`.
* `LocalFieldReconstruction.unramifiedTower K p s`: the unramified extension of `K` of degree
  `p ^ s`.
* `LocalFieldReconstruction.unramifiedTowerChart hN hπ s`: the chart of `unramifiedTower K p s` in
  the uniformizer `π` of `K`.

## Main statements

* `LocalFieldReconstruction.laurentSeries_ringHom_ext_of_valuation_lt_one`: two ring homomorphisms
  from Laurent series to a local field `L`, mapping power series to integers, are equal when they
  agree on the constants and on `X`, and `X` goes to an element of valuation less than `1`.
* `LocalFieldReconstruction.algebraMap_constantsChart`: the charts commute with an extension of
  local fields.
* `LocalFieldReconstruction.unramifiedTower_le_maximalPExtension`: the tower lies in the maximal
  `p`-extension when `K` does.
* `LocalFieldReconstruction.inertiaDegree_unramifiedTower`: the residue degree of
  `unramifiedTower K p s` over `E` is `TauCeti.inertiaDegree E K * p ^ s`.
* `LocalFieldReconstruction.isUnramified_unramifiedTower`,
  `LocalFieldReconstruction.irreducible_algebraMap_unramifiedTower`: `unramifiedTower K p s` is
  unramified over `K`, so a uniformizer of `K` stays one at every level.
* `LocalFieldReconstruction.eq_unramifiedTower_of_le`: an intermediate field containing `K` with the
  residue degree and the degree of `unramifiedTower K p s` over `E` is `unramifiedTower K p s`.
* `LocalFieldReconstruction.coe_unramifiedTowerChart_mapRingHom`: the charts of two levels agree on
  series with coefficients in the smaller residue field.

## Implementation notes

* Every field is an intermediate field of `AlgebraicClosure E` over `E`, with a structure of
  nonarchimedean local field compatible with `E` taken as instance arguments. An algebra between two
  of them, `K ≤ L`, is the inclusion `(IntermediateField.inclusion h).toRingHom.toAlgebra`,
  installed locally and never as an instance, and in the type of the statements that need it.
* `LocalFieldReconstruction.unramifiedTower` is a `def`, not an `abbrev`: unfolded, Mathlib's
  instances on `IntermediateField.restrictScalars` would give an algebra from `K` that competes with
  the inclusion algebra.
* The charts have their coefficients in the subfield `powFixedSubfield Ω p N` of the ambient field
  rather than in the residue field, so that the residue fields of the levels are subfields of one
  field, all in `maximalPExtensionConstantField E p` when `K` lies in `maximalPExtension E p`.
* The uniformizer of `K` is used at every level, as in the paper. The charts of the levels install
  Tau Ceti's local field structure, and the lemmas about them other than
  `LocalFieldReconstruction.unramifiedTowerChart_eq_constantsChart` are stated after coercion to
  `AlgebraicClosure E`, so that no such structure, and no algebra between levels, appears in them.
* Uniqueness of ring homomorphisms out of power series uses the maximal ideal of the target and
  `LocalFieldReconstruction.PowerSeries.ringHom_ext_of_iInf_eq_bot`, in place of continuity.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
* [Serre1979] J.-P. Serre, *Local Fields*, translated by M. J. Greenberg, Graduate Texts in
  Mathematics 67, Springer, New York (1979).
-/

@[expose] public section

open ValuativeRel IsLocalRing

namespace LocalFieldReconstruction

/-! ## Ring homomorphisms out of power series and Laurent series -/

section Ext

variable {k : Type*} [CommRing k] {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]

/-- Two ring homomorphisms `φ` and `ψ` from power series to the integers `𝒪[L]` of a local field are
equal when they agree on the constants and on `X`, and `φ` sends `X` into the maximal ideal: the
powers of the maximal ideal meet in `0`. -/
theorem powerSeries_ringHom_ext_of_mem_maximalIdeal {φ ψ : _root_.PowerSeries k →+* 𝒪[L]}
    (hC : φ.comp _root_.PowerSeries.C = ψ.comp _root_.PowerSeries.C)
    (hX : φ _root_.PowerSeries.X = ψ _root_.PowerSeries.X)
    (hm : φ _root_.PowerSeries.X ∈ 𝓂[L]) : φ = ψ :=
  PowerSeries.ringHom_ext_of_iInf_eq_bot (I := fun m ↦ 𝓂[L] ^ m)
    (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (Ideal.IsMaximal.ne_top inferInstance)) hC hX
    fun m ↦ Ideal.pow_mem_pow hm m

/-- Two ring homomorphisms `φ` and `ψ` from Laurent series to a local field `L` that map power
series into `𝒪[L]` are equal when they agree on the constants and on `X`, the image of
`PowerSeries.X`, and `φ` sends `X` to an element of valuation less than `1`. -/
theorem laurentSeries_ringHom_ext_of_valuation_lt_one {φ ψ : LaurentSeries k →+* L}
    (hφ : ∀ f : _root_.PowerSeries k, φ f ∈ 𝒪[L]) (hψ : ∀ f : _root_.PowerSeries k, ψ f ∈ 𝒪[L])
    (hC : ∀ c, φ (HahnSeries.C c) = ψ (HahnSeries.C c))
    (hX : φ (_root_.PowerSeries.X : _root_.PowerSeries k) =
      ψ (_root_.PowerSeries.X : _root_.PowerSeries k))
    (hm : valuation L (φ (_root_.PowerSeries.X : _root_.PowerSeries k)) < 1) : φ = ψ := by
  have h : (φ.comp (HahnSeries.ofPowerSeries ℤ k)).codRestrict 𝒪[L] hφ =
      (ψ.comp (HahnSeries.ofPowerSeries ℤ k)).codRestrict 𝒪[L] hψ :=
    powerSeries_ringHom_ext_of_mem_maximalIdeal
      (RingHom.ext fun c ↦ Subtype.ext <| by
        simp only [RingHom.comp_apply, RingHom.codRestrict_apply, HahnSeries.ofPowerSeries_C]
        exact hC c)
      (Subtype.ext hX) ((valuation L).mem_maximalIdeal_iff.mpr hm)
  exact IsLocalization.ringHom_ext (Submonoid.powers (_root_.PowerSeries.X : _root_.PowerSeries k))
    (RingHom.ext fun f ↦ congrArg Subtype.val (RingHom.congr_fun h f))

end Ext

/-! ## Laurent series charts with constant coefficients -/

section Chart

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {p : ℕ} [Fact p.Prime] [CharP L p] {Ω : Type*} [Field Ω] [CharP Ω p]

/-- The residue field `𝓀[L]` of a local field `L` whose residue field has `p ^ N` elements, as
`powFixedSubfield Ω p N` for a ring homomorphism `ι : L →+* Ω`: the inverse of the Teichmüller lift
followed by `ι`, whose image is `powFixedSubfield Ω p N`
(`LocalFieldReconstruction.map_constantSubfield_eq_powFixedSubfield`). -/
noncomputable def powFixedSubfieldEquiv (ι : L →+* Ω) {N : ℕ} (hN : Nat.card 𝓀[L] = p ^ N) :
    powFixedSubfield Ω p N ≃+* 𝓀[L] :=
  (RingEquiv.ofBijective
    ((ι.comp ((𝒪[L]).subtype.comp (teichmullerRingHom L p))).codRestrict
      (powFixedSubfield Ω p N) fun a ↦ by
        rw [← map_constantSubfield_eq_powFixedSubfield ι hN]
        exact Subfield.mem_map.mpr ⟨_, teichmullerLift_mem_constantSubfield L p a, rfl⟩)
    ⟨fun a b h ↦ by
      have h' : ι (TauCeti.teichmullerLift L a : L) = ι (TauCeti.teichmullerLift L b : L) :=
        congrArg Subtype.val h
      exact (constantSubfieldEquiv L p).injective (Subtype.ext (ι.injective h')),
    fun x ↦ by
      have hx : (x : Ω) ∈ (constantSubfield L p).map ι := by
        rw [map_constantSubfield_eq_powFixedSubfield ι hN]
        exact x.property
      obtain ⟨c, hc, hcx⟩ := Subfield.mem_map.mp hx
      obtain ⟨a, rfl⟩ := exists_teichmullerLift_eq_of_mem_constantSubfield hc
      exact ⟨a, Subtype.ext hcx⟩⟩).symm

/-- The inverse of `LocalFieldReconstruction.powFixedSubfieldEquiv ι hN` sends `a` to `ι` of its
Teichmüller lift. -/
@[simp]
theorem coe_powFixedSubfieldEquiv_symm_apply (ι : L →+* Ω) {N : ℕ} (hN : Nat.card 𝓀[L] = p ^ N)
    (a : 𝓀[L]) :
    ((powFixedSubfieldEquiv ι hN).symm a : Ω) = ι (TauCeti.teichmullerLift L a : L) :=
  rfl

/-- `ι` sends the Teichmüller lift of `LocalFieldReconstruction.powFixedSubfieldEquiv ι hN c` back
to `c`. -/
theorem ι_teichmullerLift_powFixedSubfieldEquiv (ι : L →+* Ω) {N : ℕ}
    (hN : Nat.card 𝓀[L] = p ^ N) (c : powFixedSubfield Ω p N) :
    ι (TauCeti.teichmullerLift L (powFixedSubfieldEquiv ι hN c) : L) = c := by
  rw [← coe_powFixedSubfieldEquiv_symm_apply ι hN, RingEquiv.symm_apply_apply]

/-- A local field `L` of characteristic `p` whose residue field has `p ^ N` elements is the field of
Laurent series in a uniformizer `π`, with coefficients the image `powFixedSubfield Ω p N` of its
constants under a ring homomorphism `ι : L →+* Ω` ([Serre 1979, Chap. II, §4, Thm. 2][Serre1979]).
This is `LocalFieldReconstruction.laurentSeriesEquiv` with the residue field replaced by
`powFixedSubfield Ω p N`. -/
noncomputable def constantsChart (ι : L →+* Ω) {N : ℕ} (hN : Nat.card 𝓀[L] = p ^ N) {π : 𝒪[L]}
    (hπ : Irreducible π) : LaurentSeries (powFixedSubfield Ω p N) ≃+* L :=
  (laurentSeriesCongr (powFixedSubfieldEquiv ι hN)).trans (laurentSeriesEquiv p hπ)

/-- On power series, `LocalFieldReconstruction.constantsChart ι hN hπ` is
`LocalFieldReconstruction.powerSeriesEquiv` after the change of coefficients. -/
theorem constantsChart_ofPowerSeries (ι : L →+* Ω) {N : ℕ} (hN : Nat.card 𝓀[L] = p ^ N)
    {π : 𝒪[L]} (hπ : Irreducible π) (g : _root_.PowerSeries (powFixedSubfield Ω p N)) :
    constantsChart ι hN hπ g =
      (powerSeriesEquiv p hπ (_root_.PowerSeries.map (powFixedSubfieldEquiv ι hN).toRingHom g) :
        L) := by
  rw [constantsChart, RingEquiv.trans_apply, laurentSeriesCongr_ofPowerSeries,
    laurentSeriesEquiv_coe]

/-- `LocalFieldReconstruction.constantsChart ι hN hπ` sends a constant `c` to the element of `L`
that `ι` maps to `c`. -/
theorem ι_constantsChart_C (ι : L →+* Ω) {N : ℕ} (hN : Nat.card 𝓀[L] = p ^ N) {π : 𝒪[L]}
    (hπ : Irreducible π) (c : powFixedSubfield Ω p N) :
    ι (constantsChart ι hN hπ (HahnSeries.C c)) = c := by
  rw [← HahnSeries.ofPowerSeries_C, constantsChart_ofPowerSeries, _root_.PowerSeries.map_C,
    powerSeriesEquiv_C]
  exact ι_teichmullerLift_powFixedSubfieldEquiv ι hN c

/-- `LocalFieldReconstruction.constantsChart ι hN hπ` sends `X` to the uniformizer `π`. -/
theorem constantsChart_X (ι : L →+* Ω) {N : ℕ} (hN : Nat.card 𝓀[L] = p ^ N) {π : 𝒪[L]}
    (hπ : Irreducible π) :
    constantsChart ι hN hπ
      ((_root_.PowerSeries.X : _root_.PowerSeries (powFixedSubfield Ω p N)) :
        LaurentSeries (powFixedSubfield Ω p N)) = π := by
  rw [constantsChart_ofPowerSeries, _root_.PowerSeries.map_X, powerSeriesEquiv_X]

/-- `LocalFieldReconstruction.constantsChart ι hN hπ` sends power series to integers. -/
theorem constantsChart_ofPowerSeries_mem (ι : L →+* Ω) {N : ℕ} (hN : Nat.card 𝓀[L] = p ^ N)
    {π : 𝒪[L]} (hπ : Irreducible π) (g : _root_.PowerSeries (powFixedSubfield Ω p N)) :
    constantsChart ι hN hπ g ∈ 𝒪[L] := by
  rw [constantsChart_ofPowerSeries]
  exact SetLike.coe_mem _

variable {L' : Type*} [Field L'] [ValuativeRel L'] [TopologicalSpace L']
  [IsNonarchimedeanLocalField L'] [CharP L' p] [Algebra L L'] [ValuativeExtension L L']

/-- The charts commute with an extension `L'` of `L`, compatible with the maps to `Ω`, whose
uniformizer `π'` is the image of that of `L`: the coefficients are included in the larger
`powFixedSubfield Ω p N'`. -/
theorem algebraMap_constantsChart_of_eq {ι : L →+* Ω} {ι' : L' →+* Ω}
    (hι : ι'.comp (algebraMap L L') = ι) {N N' : ℕ} (hN : Nat.card 𝓀[L] = p ^ N)
    (hN' : Nat.card 𝓀[L'] = p ^ N') (hNN : N ∣ N') {π : 𝒪[L]} (hπ : Irreducible π) {π' : 𝒪[L']}
    (hπ' : Irreducible π') (hππ' : algebraMap L L' π = π')
    (f : LaurentSeries (powFixedSubfield Ω p N)) :
    algebraMap L L' (constantsChart ι hN hπ f) =
      constantsChart ι' hN' hπ'
        (HahnSeries.mapRingHom (Subfield.inclusion (powFixedSubfield_mono Ω p hNN)) f) := by
  have hXφ : algebraMap L L' (constantsChart ι hN hπ
      ((_root_.PowerSeries.X : _root_.PowerSeries (powFixedSubfield Ω p N)) :
        LaurentSeries (powFixedSubfield Ω p N))) = π' := by
    rw [constantsChart_X, hππ']
  have key : (algebraMap L L').comp (constantsChart ι hN hπ).toRingHom =
      (constantsChart ι' hN' hπ').toRingHom.comp
        (HahnSeries.mapRingHom (Subfield.inclusion (powFixedSubfield_mono Ω p hNN))) := by
    refine laurentSeries_ringHom_ext_of_valuation_lt_one (fun g ↦ ?_) (fun g ↦ ?_) (fun c ↦ ?_)
      ?_ ?_
    · exact (algebraMap 𝒪[L] 𝒪[L'] ⟨_, constantsChart_ofPowerSeries_mem ι hN hπ g⟩).property
    · change constantsChart ι' hN' hπ' (HahnSeries.mapRingHom _ _) ∈ 𝒪[L']
      rw [HahnSeries.mapRingHom_apply, HahnSeries.map_ofPowerSeries]
      exact constantsChart_ofPowerSeries_mem ι' hN' hπ' _
    · apply ι'.injective
      change ι' (algebraMap L L' (constantsChart ι hN hπ (HahnSeries.C c))) =
        ι' (constantsChart ι' hN' hπ' (HahnSeries.mapRingHom _ (HahnSeries.C c)))
      rw [← RingHom.comp_apply ι' (algebraMap L L'), hι, ι_constantsChart_C,
        HahnSeries.mapRingHom_apply, HahnSeries.map_C]
      exact (ι_constantsChart_C ι' hN' hπ'
        (Subfield.inclusion (powFixedSubfield_mono Ω p hNN) c)).symm
    · change algebraMap L L' (constantsChart ι hN hπ _) =
        constantsChart ι' hN' hπ' (HahnSeries.mapRingHom _ _)
      rw [hXφ, HahnSeries.mapRingHom_apply, HahnSeries.map_ofPowerSeries,
        _root_.PowerSeries.map_X, constantsChart_X]
    · change valuation L' (algebraMap L L' (constantsChart ι hN hπ _)) < 1
      rw [hXφ]
      exact (valuation L').mem_maximalIdeal_iff.mp ((mem_maximalIdeal _).mpr hπ'.not_isUnit)
  exact RingHom.congr_fun key f

/-- The charts are natural: for an extension `L'` of `L` with maps `ι' : L' →+* Ω` and `ι : L →+* Ω`
compatible with it, in which a uniformizer `π` of `L` stays irreducible, the chart of `L` followed
by the inclusion is the chart of `L'` in `π` on the coefficients included in the larger
`powFixedSubfield Ω p N'`. -/
theorem algebraMap_constantsChart {ι : L →+* Ω} {ι' : L' →+* Ω}
    (hι : ι'.comp (algebraMap L L') = ι) {N N' : ℕ} (hN : Nat.card 𝓀[L] = p ^ N)
    (hN' : Nat.card 𝓀[L'] = p ^ N') (hNN : N ∣ N') {π : 𝒪[L]} (hπ : Irreducible π)
    (hπ' : Irreducible (algebraMap 𝒪[L] 𝒪[L'] π)) (f : LaurentSeries (powFixedSubfield Ω p N)) :
    algebraMap L L' (constantsChart ι hN hπ f) =
      constantsChart ι' hN' hπ'
        (HahnSeries.mapRingHom (Subfield.inclusion (powFixedSubfield_mono Ω p hNN)) f) :=
  algebraMap_constantsChart_of_eq hι hN hN' hNN hπ hπ' rfl f

end Chart

/-! ## Inclusion algebras between intermediate fields -/

section Inclusion

variable {E : Type*} [Field E] {Ω : Type*} [Field Ω] [Algebra E Ω] {K L : IntermediateField E Ω}

/-- With the inclusion algebra of `K ≤ L`, `E`, `K`, `L` form a scalar tower. -/
theorem isScalarTower_inclusion (h : K ≤ L) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    IsScalarTower E K L :=
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- With the inclusion algebra of `K ≤ L`, `K`, `L` and the ambient field form a scalar tower. -/
theorem isScalarTower_inclusion_ambient (h : K ≤ L) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    IsScalarTower K L Ω :=
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- With the inclusion algebra of `K ≤ L`, the valuative relation of `L` extends that of `K`, when
both extend that of the local field `E` and `K` is algebraic over `E`. -/
theorem valuativeExtension_inclusion [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra.IsAlgebraic E K] [ValuativeRel K]
    [ValuativeExtension E K] [ValuativeRel L] [ValuativeExtension E L] (h : K ≤ L) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    ValuativeExtension K L :=
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI := isScalarTower_inclusion h
  ValuativeExtension.of_isScalarTower (K := E)

private theorem val_comp_algebraMap_inclusion (h : K ≤ L) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    L.val.toRingHom.comp (algebraMap K L) = K.val.toRingHom :=
  RingHom.ext fun _ ↦ rfl

private theorem coe_algebraMap_inclusion (h : K ≤ L) (x : K) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    ((algebraMap K L x : L) : Ω) = x :=
  rfl

end Inclusion

/-! ## The unramified tower -/

section Tower

open Polynomial IntermediateField

private theorem mem_rootSet_X_pow_sub_X {F A : Type*} [Field F] [Field A] [Algebra F A] {n : ℕ}
    (hn : 1 < n) {x : A} : x ∈ (X ^ n - X : F[X]).rootSet A ↔ x ^ n = x := by
  simp [mem_rootSet, X_pow_sub_X_ne_zero hn, sub_eq_zero]

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  (K : IntermediateField E (AlgebraicClosure E)) [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [ValuativeExtension E K]
  (p : ℕ) [hp : Fact p.Prime]

/-- The unramified extension of `K` of degree `p ^ s`, as an intermediate field of
`AlgebraicClosure E` over `E`: the field Kₛ of the paper
([Abrashkin 2010, §3, p.14][Abrashkin2010]). -/
noncomputable def unramifiedTower (s : ℕ) : IntermediateField E (AlgebraicClosure E) :=
  (TauCeti.unramifiedExtension K (AlgebraicClosure E) (p ^ s)).restrictScalars E

/-- `unramifiedTower K p s` is the compositum of `K` with the unramified extension of `E` of degree
`TauCeti.inertiaDegree E K * p ^ s`: both are generated over `K` by the roots of
`(X ^ Nat.card 𝓀[K] ^ p ^ s - X : K[X])`. -/
theorem unramifiedTower_eq_sup (s : ℕ) :
    unramifiedTower K p s =
      K ⊔ TauCeti.unramifiedExtension E (AlgebraicClosure E)
        (TauCeti.inertiaDegree E K * p ^ s) := by
  have hq : Nat.card 𝓀[E] ^ (TauCeti.inertiaDegree E K * p ^ s) = Nat.card 𝓀[K] ^ p ^ s := by
    rw [pow_mul, TauCeti.natCard_residueField E K]
  have h1 : 1 < Nat.card 𝓀[K] ^ p ^ s :=
    Nat.one_lt_pow (pow_ne_zero _ hp.out.ne_zero) Finite.one_lt_card
  have hroots : (X ^ Nat.card 𝓀[K] ^ p ^ s - X : K[X]).rootSet (AlgebraicClosure E) =
      (X ^ Nat.card 𝓀[E] ^ (TauCeti.inertiaDegree E K * p ^ s) - X : E[X]).rootSet
        (AlgebraicClosure E) := by
    ext x
    rw [hq, mem_rootSet_X_pow_sub_X h1, mem_rootSet_X_pow_sub_X h1]
  rw [unramifiedTower, TauCeti.unramifiedExtension_def K, TauCeti.unramifiedExtension_def E,
    restrictScalars_adjoin, adjoin_union, adjoin_self, hroots]

/-- `K` lies in `unramifiedTower K p s`. -/
theorem le_unramifiedTower (s : ℕ) : K ≤ unramifiedTower K p s :=
  le_sup_left.trans (unramifiedTower_eq_sup K p s).ge

/-- The unramified extension of `E` of degree `TauCeti.inertiaDegree E K * p ^ s` lies in
`unramifiedTower K p s`. -/
theorem unramifiedExtension_le_unramifiedTower (s : ℕ) :
    TauCeti.unramifiedExtension E (AlgebraicClosure E) (TauCeti.inertiaDegree E K * p ^ s) ≤
      unramifiedTower K p s :=
  le_sup_right.trans (unramifiedTower_eq_sup K p s).ge

omit [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [ValuativeExtension E K] in
/-- The tower grows with `s`. -/
theorem unramifiedTower_mono {s s' : ℕ} (h : s ≤ s') :
    unramifiedTower K p s ≤ unramifiedTower K p s' := by
  unfold unramifiedTower
  exact (restrictScalars_le_iff E).mpr
    (TauCeti.unramifiedExtension_le_of_dvd (pow_ne_zero _ hp.out.ne_zero) (pow_dvd_pow p h))

omit [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [ValuativeExtension E K]
  hp in
/-- The level `0` of the tower is `K`. -/
theorem unramifiedTower_zero : unramifiedTower K p 0 = K := by
  have h : TauCeti.unramifiedExtension K (AlgebraicClosure E) 1 = ⊥ :=
    finrank_eq_one_iff.mp (TauCeti.finrank_unramifiedExtension one_ne_zero)
  rw [unramifiedTower, pow_zero, h, restrictScalars_bot_eq_self]

/-- `unramifiedTower K p s` lies in the maximal `p`-extension of `E` when `K` does: the residue
degree of `K` over `E` is a power of `p`, so the unramified extension of `E` it contains has degree
a power of `p`. This is the paper's inclusion of Kₛ in E(p)
([Abrashkin 2010, §6, p.44][Abrashkin2010]). -/
theorem unramifiedTower_le_maximalPExtension (hK : K ≤ maximalPExtension E p) (s : ℕ) :
    unramifiedTower K p s ≤ maximalPExtension E p := by
  obtain ⟨c, hc⟩ := exists_inertiaDegree_eq_pow K hK
  rw [unramifiedTower_eq_sup, hc, ← pow_add]
  exact sup_le hK (unramifiedExtension_le_maximalPExtension E p (c + s))

variable [FiniteDimensional E K]

/-- `unramifiedTower K p s` is finite over `E`. -/
instance finiteDimensional_unramifiedTower (s : ℕ) :
    FiniteDimensional E (unramifiedTower K p s) := by
  rw [unramifiedTower_eq_sup]
  infer_instance

omit [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [ValuativeExtension E K] in
/-- `unramifiedTower K p s` has degree `Module.finrank E K * p ^ s` over `E`. -/
theorem finrank_unramifiedTower (s : ℕ) :
    Module.finrank E (unramifiedTower K p s) = Module.finrank E K * p ^ s := by
  unfold unramifiedTower
  rw [← Module.finrank_mul_finrank E K
    ((TauCeti.unramifiedExtension K (AlgebraicClosure E) (p ^ s)).restrictScalars E)]
  congr 1
  exact TauCeti.finrank_unramifiedExtension (pow_ne_zero s hp.out.ne_zero)

/-- `unramifiedTower K p s` is Galois over `E` when `K` is. -/
instance isGalois_unramifiedTower [IsGalois E K] (s : ℕ) :
    IsGalois E (unramifiedTower K p s) := by
  rw [unramifiedTower_eq_sup]
  exact isGalois_iff.mpr ⟨inferInstance, inferInstance⟩

/-- With the inclusion algebra, `unramifiedTower K p s` has degree `p ^ s` over `K`. -/
private theorem finrank_inclusion_unramifiedTower (s : ℕ) :
    letI := (inclusion (le_unramifiedTower K p s)).toRingHom.toAlgebra
    Module.finrank K (unramifiedTower K p s) = p ^ s := by
  let := (inclusion (le_unramifiedTower K p s)).toRingHom.toAlgebra
  have := isScalarTower_inclusion (le_unramifiedTower K p s)
  have h := Module.finrank_mul_finrank E K (unramifiedTower K p s)
  rw [finrank_unramifiedTower] at h
  exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos h

variable [CharP E p]

include p in
private theorem ncard_setOf_pow_natCard_pow {n : ℕ} (hn : n ≠ 0) :
    {x : AlgebraicClosure E | x ^ Nat.card 𝓀[E] ^ n = x}.ncard = Nat.card 𝓀[E] ^ n := by
  obtain ⟨N0, hN0, hN⟩ := exists_natCard_residueField_eq_pow E p
  refine ncard_setOf_pow_eq_self (p := p) (Nat.one_lt_pow hn Finite.one_lt_card) ?_
  rw [hN, ← pow_mul]
  exact dvd_pow_self p (Nat.mul_ne_zero hN0.ne' hn)

/-- The residue degree of `unramifiedTower K p s` over `E` is `TauCeti.inertiaDegree E K * p ^ s`,
for any structure of local field on it compatible with `E`. It is at least that, as
`unramifiedTower K p s` contains the `Nat.card 𝓀[E] ^ (TauCeti.inertiaDegree E K * p ^ s)` roots of
`(X ^ Nat.card 𝓀[E] ^ (TauCeti.inertiaDegree E K * p ^ s) - X : E[X])`, all constants; and at most
that, as its residue degree over `K` is at most its degree `p ^ s` over `K`
([Serre 1979, Chap. III, §5, Thm. 2][Serre1979]). -/
theorem inertiaDegree_unramifiedTower (s : ℕ) [ValuativeRel (unramifiedTower K p s)]
    [TopologicalSpace (unramifiedTower K p s)] [IsNonarchimedeanLocalField (unramifiedTower K p s)]
    [ValuativeExtension E (unramifiedTower K p s)] :
    TauCeti.inertiaDegree E (unramifiedTower K p s) = TauCeti.inertiaDegree E K * p ^ s := by
  refine le_antisymm ?_ ?_
  · let := (inclusion (le_unramifiedTower K p s)).toRingHom.toAlgebra
    have := isScalarTower_inclusion (le_unramifiedTower K p s)
    have := valuativeExtension_inclusion (le_unramifiedTower K p s)
    rw [TauCeti.inertiaDegree_tower E K (unramifiedTower K p s)]
    refine Nat.mul_le_mul_left _ ?_
    have h := TauCeti.ramificationIndex_mul_inertiaDegree K (unramifiedTower K p s)
    rw [finrank_inclusion_unramifiedTower K p s] at h
    exact (Nat.le_mul_of_pos_left _ TauCeti.ramificationIndex_pos).trans_eq h
  · obtain ⟨N0, hN0, hN⟩ := exists_natCard_residueField_eq_pow E p
    have hfs : TauCeti.inertiaDegree E K * p ^ s ≠ 0 :=
      Nat.mul_ne_zero TauCeti.inertiaDegree_pos.ne' (pow_ne_zero s hp.out.ne_zero)
    have hfs' : TauCeti.inertiaDegree E (unramifiedTower K p s) ≠ 0 :=
      TauCeti.inertiaDegree_pos.ne'
    have hsub : {x : AlgebraicClosure E | x ^ Nat.card 𝓀[E] ^ (TauCeti.inertiaDegree E K * p ^ s) =
        x} ⊆ {x | x ^ Nat.card 𝓀[E] ^ TauCeti.inertiaDegree E (unramifiedTower K p s) = x} := by
      intro x hx
      change x ^ Nat.card 𝓀[E] ^ TauCeti.inertiaDegree E (unramifiedTower K p s) = x
      rw [← TauCeti.natCard_residueField E (unramifiedTower K p s)]
      refine (mem_inf_constantSubfield_iff p (unramifiedTower K p s)).mp
        (Subfield.mem_inf.mpr ⟨?_, ?_⟩)
      · exact unramifiedExtension_le_unramifiedTower K p s
          (TauCeti.rootSet_subset_unramifiedExtension E (AlgebraicClosure E)
            (TauCeti.inertiaDegree E K * p ^ s)
            ((mem_rootSet_X_pow_sub_X (Nat.one_lt_pow hfs Finite.one_lt_card)).mpr hx))
      · refine ⟨N0 * (TauCeti.inertiaDegree E K * p ^ s), Nat.mul_pos hN0 (Nat.pos_of_ne_zero hfs),
          ?_⟩
        rw [pow_mul, ← hN]
        exact hx
    have hle := Set.ncard_le_ncard hsub (Set.finite_of_ncard_ne_zero (by
      rw [ncard_setOf_pow_natCard_pow p hfs']
      exact (pow_pos Nat.card_pos _).ne'))
    rw [ncard_setOf_pow_natCard_pow p hfs, ncard_setOf_pow_natCard_pow p hfs'] at hle
    exact (Nat.pow_le_pow_iff_right Finite.one_lt_card).mp hle

/-- The residue field of `unramifiedTower K p s` has `Nat.card 𝓀[K] ^ p ^ s` elements. -/
theorem natCard_residueField_unramifiedTower (s : ℕ) [ValuativeRel (unramifiedTower K p s)]
    [TopologicalSpace (unramifiedTower K p s)] [IsNonarchimedeanLocalField (unramifiedTower K p s)]
    [ValuativeExtension E (unramifiedTower K p s)] :
    Nat.card 𝓀[unramifiedTower K p s] = Nat.card 𝓀[K] ^ p ^ s := by
  rw [TauCeti.natCard_residueField E (unramifiedTower K p s), inertiaDegree_unramifiedTower,
    pow_mul, ← TauCeti.natCard_residueField E K]

theorem natCard_residueField_unramifiedTower_eq_pow {N : ℕ} (hN : Nat.card 𝓀[K] = p ^ N)
    (s : ℕ) [ValuativeRel (unramifiedTower K p s)] [TopologicalSpace (unramifiedTower K p s)]
    [IsNonarchimedeanLocalField (unramifiedTower K p s)]
    [ValuativeExtension E (unramifiedTower K p s)] :
    Nat.card 𝓀[unramifiedTower K p s] = p ^ (N * p ^ s) := by
  rw [natCard_residueField_unramifiedTower, hN, ← pow_mul]

/-- `unramifiedTower K p s` is unramified over `K`, with the inclusion algebra: its residue degree
over `K` is its degree `p ^ s` ([Serre 1979, Chap. III, §5, Thm. 2][Serre1979]). -/
theorem isUnramified_unramifiedTower (s : ℕ) [ValuativeRel (unramifiedTower K p s)]
    [TopologicalSpace (unramifiedTower K p s)] [IsNonarchimedeanLocalField (unramifiedTower K p s)]
    [ValuativeExtension E (unramifiedTower K p s)] :
    letI := (inclusion (le_unramifiedTower K p s)).toRingHom.toAlgebra
    haveI := valuativeExtension_inclusion (le_unramifiedTower K p s)
    TauCeti.IsUnramified K (unramifiedTower K p s) := by
  let := (inclusion (le_unramifiedTower K p s)).toRingHom.toAlgebra
  have := isScalarTower_inclusion (le_unramifiedTower K p s)
  have := valuativeExtension_inclusion (le_unramifiedTower K p s)
  have h := TauCeti.inertiaDegree_tower E K (unramifiedTower K p s)
  rw [inertiaDegree_unramifiedTower] at h
  rw [TauCeti.isUnramified_iff_inertiaDegree_eq_finrank, finrank_inclusion_unramifiedTower]
  exact (Nat.eq_of_mul_eq_mul_left TauCeti.inertiaDegree_pos h).symm

/-- A uniformizer of `K` stays a uniformizer of `unramifiedTower K p s`, for the inclusion
algebra. -/
theorem irreducible_algebraMap_unramifiedTower (s : ℕ) [ValuativeRel (unramifiedTower K p s)]
    [TopologicalSpace (unramifiedTower K p s)] [IsNonarchimedeanLocalField (unramifiedTower K p s)]
    [ValuativeExtension E (unramifiedTower K p s)] {π : 𝒪[K]} (hπ : Irreducible π) :
    letI := (inclusion (le_unramifiedTower K p s)).toRingHom.toAlgebra
    haveI := valuativeExtension_inclusion (le_unramifiedTower K p s)
    Irreducible (algebraMap 𝒪[K] 𝒪[unramifiedTower K p s] π) := by
  let := (inclusion (le_unramifiedTower K p s)).toRingHom.toAlgebra
  have := valuativeExtension_inclusion (le_unramifiedTower K p s)
  have := isUnramified_unramifiedTower K p s
  exact TauCeti.IsUnramified.irreducible_algebraMap hπ

/-- If the residue field of `K` has `p ^ N` elements, the constants of `unramifiedTower K p s` form
`powFixedSubfield (AlgebraicClosure E) p (N * p ^ s)`: the residue field kₛ of the paper
([Abrashkin 2010, §3, p.14][Abrashkin2010]). It depends on `K` only through `N`. -/
theorem inf_constantSubfield_unramifiedTower {N : ℕ} (hN : Nat.card 𝓀[K] = p ^ N) (s : ℕ) :
    (unramifiedTower K p s).toSubfield ⊓ constantSubfield (AlgebraicClosure E) p =
      powFixedSubfield (AlgebraicClosure E) p (N * p ^ s) := by
  let := TauCeti.finiteIntermediateFieldValuativeRel E _ (unramifiedTower K p s)
  let := TauCeti.finiteIntermediateFieldTopology E _ (unramifiedTower K p s)
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _ (unramifiedTower K p s)
  have := TauCeti.finiteIntermediateField_valuativeExtension E _ (unramifiedTower K p s)
  exact inf_constantSubfield_eq_powFixedSubfield _
    (natCard_residueField_unramifiedTower_eq_pow K p hN s)

/-- If `K` lies in the maximal `p`-extension of `E` and its residue field has `p ^ N` elements,
`powFixedSubfield (AlgebraicClosure E) p (N * p ^ s)` lies in the residue field
`maximalPExtensionConstantField E p` of the maximal `p`-extension: the paper's inclusion of kₛ in
k(p) ([Abrashkin 2010, §3, p.14][Abrashkin2010]). -/
theorem powFixedSubfield_le_maximalPExtensionConstantField (hK : K ≤ maximalPExtension E p)
    {N : ℕ} (hN : Nat.card 𝓀[K] = p ^ N) (s : ℕ) :
    powFixedSubfield (AlgebraicClosure E) p (N * p ^ s) ≤ maximalPExtensionConstantField E p := by
  rw [← inf_constantSubfield_unramifiedTower K p hN s]
  exact inf_constantSubfield_le_maximalPExtensionConstantField
    (unramifiedTower_le_maximalPExtension K p hK s)

/-- An intermediate field `L` containing `K` whose residue degree and degree over `E` are those of
`unramifiedTower K p s` is `unramifiedTower K p s`: its residue field has
`Nat.card 𝓀[E] ^ (TauCeti.inertiaDegree E K * p ^ s)` elements, so it contains the roots of
`(X ^ Nat.card 𝓀[E] ^ (TauCeti.inertiaDegree E K * p ^ s) - X : E[X])`, hence
`unramifiedTower K p s` ([Serre 1979, Chap. III, §5, Thm. 3][Serre1979]). In the paper's claim,
stated there without proof, that g maps the Galois group of E(p) over Kₛ onto that over K′ₛ, it
identifies the field fixed by the image with K′ₛ ([Abrashkin 2010, §6, p.44][Abrashkin2010]). -/
theorem eq_unramifiedTower_of_le {L : IntermediateField E (AlgebraicClosure E)}
    [FiniteDimensional E L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [ValuativeExtension E L] (hKL : K ≤ L) {s : ℕ}
    (hf : TauCeti.inertiaDegree E L = TauCeti.inertiaDegree E K * p ^ s)
    (hn : Module.finrank E L = Module.finrank E K * p ^ s) : L = unramifiedTower K p s := by
  have hfs : TauCeti.inertiaDegree E K * p ^ s ≠ 0 :=
    Nat.mul_ne_zero TauCeti.inertiaDegree_pos.ne' (pow_ne_zero s hp.out.ne_zero)
  have hU : TauCeti.unramifiedExtension E (AlgebraicClosure E)
      (TauCeti.inertiaDegree E K * p ^ s) ≤ L := by
    refine TauCeti.unramifiedExtension_le_iff.mpr fun x hx ↦ ?_
    rw [mem_rootSet_X_pow_sub_X (Nat.one_lt_pow hfs Finite.one_lt_card), ← hf,
      ← TauCeti.natCard_residueField E L] at hx
    exact (Subfield.mem_inf.mp ((mem_inf_constantSubfield_iff p L).mpr hx)).1
  have hle : unramifiedTower K p s ≤ L := by
    rw [unramifiedTower_eq_sup]
    exact sup_le hKL hU
  exact (eq_of_le_of_finrank_eq hle (by rw [finrank_unramifiedTower, hn])).symm

/-- An intermediate field `L` containing `K` is `unramifiedTower K p s` exactly when its residue
degree and its degree over `E` are those of `unramifiedTower K p s`. -/
theorem eq_unramifiedTower_iff {L : IntermediateField E (AlgebraicClosure E)}
    [FiniteDimensional E L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [ValuativeExtension E L] (hKL : K ≤ L) {s : ℕ} :
    L = unramifiedTower K p s ↔
      TauCeti.inertiaDegree E L = TauCeti.inertiaDegree E K * p ^ s ∧
        Module.finrank E L = Module.finrank E K * p ^ s := by
  refine ⟨fun h ↦ ?_, fun h ↦ eq_unramifiedTower_of_le K p hKL h.1 h.2⟩
  subst h
  exact ⟨inertiaDegree_unramifiedTower K p s, finrank_unramifiedTower K p s⟩

/-! ### The charts of the levels -/

variable {K p}

/-- The chart of `unramifiedTower K p s` in a uniformizer `π` of `K`, when the residue field of `K`
has `p ^ N` elements: `LocalFieldReconstruction.constantsChart` for Tau Ceti's structure of local
field on `unramifiedTower K p s`, in which `π` stays a uniformizer. This is the paper's
identification of Kₛ with the Laurent series over kₛ in t, with t = `π` fixed once for all levels
([Abrashkin 2010, §3, p.14][Abrashkin2010]). -/
noncomputable def unramifiedTowerChart {N : ℕ} (hN : Nat.card 𝓀[K] = p ^ N) {π : 𝒪[K]}
    (hπ : Irreducible π) (s : ℕ) :
    LaurentSeries (powFixedSubfield (AlgebraicClosure E) p (N * p ^ s)) ≃+*
      unramifiedTower K p s :=
  letI := TauCeti.finiteIntermediateFieldValuativeRel E _ (unramifiedTower K p s)
  letI := TauCeti.finiteIntermediateFieldTopology E _ (unramifiedTower K p s)
  haveI := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _ (unramifiedTower K p s)
  haveI := TauCeti.finiteIntermediateField_valuativeExtension E _ (unramifiedTower K p s)
  constantsChart (unramifiedTower K p s).val.toRingHom
    (natCard_residueField_unramifiedTower_eq_pow K p hN s)
    (irreducible_algebraMap_unramifiedTower K p s hπ)

variable {N : ℕ} {hN : Nat.card 𝓀[K] = p ^ N} {π : 𝒪[K]} {hπ : Irreducible π}

/-- With Tau Ceti's structure of local field on `unramifiedTower K p s`, as in its definition,
`LocalFieldReconstruction.unramifiedTowerChart hN hπ s` is `LocalFieldReconstruction.constantsChart`
for the inclusion in `AlgebraicClosure E` and the image of `π`, whatever the proof `h` that the
residue field has `p ^ (N * p ^ s)` elements. Through it, the lemmas about
`LocalFieldReconstruction.constantsChart` apply to the charts of the levels. -/
theorem unramifiedTowerChart_eq_constantsChart (s : ℕ) :
    letI := TauCeti.finiteIntermediateFieldValuativeRel E _ (unramifiedTower K p s)
    letI := TauCeti.finiteIntermediateFieldTopology E _ (unramifiedTower K p s)
    haveI := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _ (unramifiedTower K p s)
    haveI := TauCeti.finiteIntermediateField_valuativeExtension E _ (unramifiedTower K p s)
    ∀ h : Nat.card 𝓀[unramifiedTower K p s] = p ^ (N * p ^ s),
      unramifiedTowerChart hN hπ s =
        constantsChart (unramifiedTower K p s).val.toRingHom h
          (irreducible_algebraMap_unramifiedTower K p s hπ) :=
  fun _ ↦ rfl

/-- `LocalFieldReconstruction.unramifiedTowerChart hN hπ s` sends a constant `c` to `c`. -/
theorem coe_unramifiedTowerChart_C {s : ℕ}
    (c : powFixedSubfield (AlgebraicClosure E) p (N * p ^ s)) :
    (unramifiedTowerChart hN hπ s (HahnSeries.C c) : AlgebraicClosure E) = c := by
  let := TauCeti.finiteIntermediateFieldValuativeRel E _ (unramifiedTower K p s)
  let := TauCeti.finiteIntermediateFieldTopology E _ (unramifiedTower K p s)
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _ (unramifiedTower K p s)
  have := TauCeti.finiteIntermediateField_valuativeExtension E _ (unramifiedTower K p s)
  exact ι_constantsChart_C (unramifiedTower K p s).val.toRingHom
    (natCard_residueField_unramifiedTower_eq_pow K p hN s)
    (irreducible_algebraMap_unramifiedTower K p s hπ) c

/-- `LocalFieldReconstruction.unramifiedTowerChart hN hπ s` sends `X` to the uniformizer `π` of
`K`. -/
theorem coe_unramifiedTowerChart_X {s : ℕ} :
    (unramifiedTowerChart hN hπ s
        ((_root_.PowerSeries.X :
            _root_.PowerSeries (powFixedSubfield (AlgebraicClosure E) p (N * p ^ s))) :
          LaurentSeries (powFixedSubfield (AlgebraicClosure E) p (N * p ^ s))) :
        AlgebraicClosure E) = ((π : K) : AlgebraicClosure E) := by
  let := TauCeti.finiteIntermediateFieldValuativeRel E _ (unramifiedTower K p s)
  let := TauCeti.finiteIntermediateFieldTopology E _ (unramifiedTower K p s)
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _ (unramifiedTower K p s)
  have := TauCeti.finiteIntermediateField_valuativeExtension E _ (unramifiedTower K p s)
  exact congrArg Subtype.val (constantsChart_X (unramifiedTower K p s).val.toRingHom
    (natCard_residueField_unramifiedTower_eq_pow K p hN s)
    (irreducible_algebraMap_unramifiedTower K p s hπ))

/-- The charts of two levels `s ≤ s'` agree on the series with coefficients in the residue field of
the lower level: the inclusion of `unramifiedTower K p s` in `unramifiedTower K p s'` sends a series
to the same series ([Abrashkin 2010, §3, p.14][Abrashkin2010]). -/
theorem coe_unramifiedTowerChart_mapRingHom {s s' : ℕ} (h : s ≤ s')
    (f : LaurentSeries (powFixedSubfield (AlgebraicClosure E) p (N * p ^ s))) :
    (unramifiedTowerChart hN hπ s'
        (HahnSeries.mapRingHom (Subfield.inclusion (powFixedSubfield_mono _ p
          (mul_dvd_mul_left N (pow_dvd_pow p h)))) f) : AlgebraicClosure E) =
      (unramifiedTowerChart hN hπ s f : AlgebraicClosure E) := by
  let := TauCeti.finiteIntermediateFieldValuativeRel E _ (unramifiedTower K p s)
  let := TauCeti.finiteIntermediateFieldTopology E _ (unramifiedTower K p s)
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _ (unramifiedTower K p s)
  have := TauCeti.finiteIntermediateField_valuativeExtension E _ (unramifiedTower K p s)
  let := TauCeti.finiteIntermediateFieldValuativeRel E _ (unramifiedTower K p s')
  let := TauCeti.finiteIntermediateFieldTopology E _ (unramifiedTower K p s')
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _ (unramifiedTower K p s')
  have := TauCeti.finiteIntermediateField_valuativeExtension E _ (unramifiedTower K p s')
  let := (inclusion (unramifiedTower_mono K p h)).toRingHom.toAlgebra
  have := valuativeExtension_inclusion (unramifiedTower_mono K p h)
  rw [unramifiedTowerChart_eq_constantsChart s'
      (natCard_residueField_unramifiedTower_eq_pow K p hN s'),
    unramifiedTowerChart_eq_constantsChart s (natCard_residueField_unramifiedTower_eq_pow K p hN s),
    ← algebraMap_constantsChart_of_eq (ι := (unramifiedTower K p s).val.toRingHom)
      (ι' := (unramifiedTower K p s').val.toRingHom)
      (val_comp_algebraMap_inclusion (unramifiedTower_mono K p h))
      (natCard_residueField_unramifiedTower_eq_pow K p hN s)
      (natCard_residueField_unramifiedTower_eq_pow K p hN s')
      (mul_dvd_mul_left N (pow_dvd_pow p h)) (irreducible_algebraMap_unramifiedTower K p s hπ)
      (irreducible_algebraMap_unramifiedTower K p s' hπ)
      -- through `((π : K) : AlgebraicClosure E)`: the kernel times out comparing the two levels
      (Subtype.ext <| (coe_algebraMap_inclusion (unramifiedTower_mono K p h) _).trans <|
        (rfl : _ = ((π : K) : AlgebraicClosure E)).trans rfl) f]
  exact coe_algebraMap_inclusion (unramifiedTower_mono K p h) _

/-- The chart of `K` itself, `LocalFieldReconstruction.constantsChart` for the inclusion of `K`,
agrees with the chart of every level on the series with coefficients in the residue field of `K`. -/
theorem coe_unramifiedTowerChart_mapRingHom_eq_constantsChart (s : ℕ)
    (f : LaurentSeries (powFixedSubfield (AlgebraicClosure E) p N)) :
    (unramifiedTowerChart hN hπ s
        (HahnSeries.mapRingHom (Subfield.inclusion (powFixedSubfield_mono _ p
          (dvd_mul_right N (p ^ s)))) f) : AlgebraicClosure E) =
      (constantsChart K.val.toRingHom hN hπ f : AlgebraicClosure E) := by
  let := TauCeti.finiteIntermediateFieldValuativeRel E _ (unramifiedTower K p s)
  let := TauCeti.finiteIntermediateFieldTopology E _ (unramifiedTower K p s)
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E _ (unramifiedTower K p s)
  have := TauCeti.finiteIntermediateField_valuativeExtension E _ (unramifiedTower K p s)
  let := (inclusion (le_unramifiedTower K p s)).toRingHom.toAlgebra
  have := valuativeExtension_inclusion (le_unramifiedTower K p s)
  exact (congrArg Subtype.val (algebraMap_constantsChart
    (ι := K.val.toRingHom) (ι' := (unramifiedTower K p s).val.toRingHom)
    (val_comp_algebraMap_inclusion (le_unramifiedTower K p s)) hN
    (natCard_residueField_unramifiedTower_eq_pow K p hN s)
    (dvd_mul_right N (p ^ s)) hπ (irreducible_algebraMap_unramifiedTower K p s hπ) f)).symm

end Tower

end LocalFieldReconstruction
