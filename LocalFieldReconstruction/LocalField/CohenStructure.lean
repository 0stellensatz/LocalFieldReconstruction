module

public import Mathlib
public import TauCeti.NumberTheory.LocalField.Teichmuller
public import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent

/-!
# Local fields of characteristic `p` are Laurent series fields

Let `K` be a nonarchimedean local field of characteristic `p` and `π` a uniformizer of `𝒪[K]`. In
characteristic `p` the Teichmüller lift `𝓀[K] → 𝒪[K]` is additive, as `x ↦ x ^ q` is (`q` the
order of the residue field), so it is a ring homomorphism whose image is a field of
representatives of `𝓀[K]`. Evaluating power series through it at `π` identifies `𝓀[K]⟦X⟧` with
`𝒪[K]`, and passing to fraction fields identifies `𝓀[K]⸨X⸩` with `K`
([Serre 1979, Chap. II, §4, Prop. 5 and Thm. 2][Serre1979]).

## Main statements

* `LocalFieldReconstruction.teichmullerRingHom`: the Teichmüller lift as a ring homomorphism.
* `LocalFieldReconstruction.powerSeriesEquiv`: `𝓀[K]⟦X⟧ ≃+* 𝒪[K]`, sending `X` to `π` and a
  constant to its Teichmüller lift.
* `LocalFieldReconstruction.laurentSeriesEquiv`: `𝓀[K]⸨X⸩ ≃+* K`.

## Implementation notes

The evaluation `LocalFieldReconstruction.powerSeriesEval` is Mathlib's `PowerSeries.eval₂Hom`, for
the discrete topology on `𝓀[K]` and the topology of `𝒪[K]`. Its surjectivity is proved through the
`π`-adic expansion (`LocalFieldReconstruction.digitRemainder`) and Krull's intersection theorem, so
no further topology is used.

## References

* [Serre1979] J.-P. Serre, *Local Fields*, translated by M. J. Greenberg, Graduate Texts in
  Mathematics 67, Springer, New York (1979).
-/

@[expose] public section

open ValuativeRel IsLocalRing

namespace LocalFieldReconstruction

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]

instance charP_residueField : CharP 𝓀[K] p :=
  CharP.of_ringHom_of_ne_zero (residue 𝒪[K]) p hp.out.ne_zero

include p in
theorem teichmullerLift_add (a b : 𝓀[K]) :
    TauCeti.teichmullerLift K (a + b) =
      TauCeti.teichmullerLift K a + TauCeti.teichmullerLift K b := by
  classical
  let _ := Fintype.ofFinite 𝓀[K]
  obtain ⟨n, -, hn⟩ := FiniteField.card 𝓀[K] p
  symm
  rw [TauCeti.eq_teichmullerLift_iff, map_add, TauCeti.residue_teichmullerLift,
    TauCeti.residue_teichmullerLift, Nat.card_eq_fintype_card, hn, add_pow_char_pow,
    ← hn, ← Nat.card_eq_fintype_card, TauCeti.teichmullerLift_pow_natCard,
    TauCeti.teichmullerLift_pow_natCard]
  exact ⟨rfl, rfl⟩

/-- The Teichmüller lift of a local field of characteristic `p`, a ring homomorphism. -/
noncomputable def teichmullerRingHom : 𝓀[K] →+* 𝒪[K] where
  __ := (TauCeti.teichmullerLift K : 𝓀[K] →*₀ 𝒪[K])
  map_add' := teichmullerLift_add K p


variable {K} in
theorem isTopologicallyNilpotent_of_mem_maximalIdeal {π : 𝒪[K]} (hπ : π ∈ 𝓂[K]) :
    IsTopologicallyNilpotent π := by
  have hK : IsTopologicallyNilpotent (π : K) :=
    TauCeti.isTopologicallyNilpotent_of_valuation_lt_one
      ((valuation K).mem_maximalIdeal_iff.mp hπ)
  unfold IsTopologicallyNilpotent at hK ⊢
  rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
  exact hK

/-- Evaluation of power series over the residue field at an element `π` of the maximal ideal,
through the Teichmüller lift. -/
noncomputable def powerSeriesEval (π : 𝒪[K]) (hπ : π ∈ 𝓂[K]) : PowerSeries 𝓀[K] →+* 𝒪[K] :=
  let _ : UniformSpace 𝓀[K] := ⊥
  let _ := IsTopologicalAddGroup.rightUniformSpace K
  have := isUniformAddGroup_of_addCommGroup (G := K)
  PowerSeries.eval₂Hom (φ := teichmullerRingHom K p) continuous_of_discreteTopology
    (isTopologicallyNilpotent_of_mem_maximalIdeal hπ)

variable {K p}

@[simp]
theorem powerSeriesEval_C (π : 𝒪[K]) (hπ : π ∈ 𝓂[K]) (a : 𝓀[K]) :
    powerSeriesEval K p π hπ (PowerSeries.C a) = TauCeti.teichmullerLift K a := by
  simp only [powerSeriesEval, PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_C]
  rfl

@[simp]
theorem powerSeriesEval_X (π : 𝒪[K]) (hπ : π ∈ 𝓂[K]) :
    powerSeriesEval K p π hπ PowerSeries.X = π := by
  simp only [powerSeriesEval, PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_X]

theorem powerSeriesEval_injective (π : 𝒪[K]) (hπ : π ∈ 𝓂[K]) (hπ0 : π ≠ 0) :
    Function.Injective (powerSeriesEval K p π hπ) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf ↦ ?_
  by_contra h0
  rw [← PowerSeries.X_pow_order_mul_divXPowOrder (f := f), map_mul, map_pow,
    powerSeriesEval_X] at hf
  exact ((PowerSeries.isUnit_divided_by_X_pow_order h0).map _).ne_zero
    ((mul_eq_zero.mp hf).resolve_left (pow_ne_zero _ hπ0))

theorem exists_eq_teichmullerLift_add_mul {π : 𝒪[K]} (hπ : Irreducible π) (z : 𝒪[K]) :
    ∃ w : 𝒪[K], z = TauCeti.teichmullerLift K (residue 𝒪[K] z) + π * w := by
  have hz : z - TauCeti.teichmullerLift K (residue 𝒪[K] z) ∈ 𝓂[K] := by
    rw [← residue_eq_zero_iff, map_sub, TauCeti.residue_teichmullerLift, sub_self]
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ,
    Ideal.mem_span_singleton'] at hz
  obtain ⟨w, hw⟩ := hz
  exact ⟨w, by rw [mul_comm, hw, add_sub_cancel]⟩

/-- The remainders of the `π`-adic expansion of `z`: `z = ∑_{i < n} [aᵢ] πⁱ + πⁿ rₙ`, where
`aᵢ` is the residue of `rᵢ`. -/
noncomputable def digitRemainder {π : 𝒪[K]} (hπ : Irreducible π) (z : 𝒪[K]) : ℕ → 𝒪[K]
  | 0 => z
  | n + 1 => (exists_eq_teichmullerLift_add_mul hπ (digitRemainder hπ z n)).choose

theorem eq_zero_of_forall_mem_span_pow {π : 𝒪[K]} (hπ : Irreducible π) {z : 𝒪[K]}
    (hz : ∀ n : ℕ, z ∈ Ideal.span {π ^ n}) : z = 0 := by
  have hm : 𝓂[K] ≠ ⊤ := Ideal.IsMaximal.ne_top inferInstance
  rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing _ hm, Ideal.mem_iInf]
  intro n
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ, Ideal.span_singleton_pow]
  exact hz n

theorem powerSeriesEval_surjective {π : 𝒪[K]} (hπ : Irreducible π) :
    Function.Surjective (powerSeriesEval K p π ((mem_maximalIdeal _).2 hπ.not_isUnit)) := by
  intro z
  set Φ := powerSeriesEval K p π ((mem_maximalIdeal _).2 hπ.not_isUnit)
  set r := digitRemainder hπ z
  set a : ℕ → 𝓀[K] := fun i ↦ residue 𝒪[K] (r i)
  set P : ℕ → PowerSeries 𝓀[K] := fun n ↦
    ∑ i ∈ Finset.range n, PowerSeries.C (a i) * PowerSeries.X ^ i
  have hr (n : ℕ) : r n = TauCeti.teichmullerLift K (a n) + π * r (n + 1) :=
    (exists_eq_teichmullerLift_add_mul hπ (r n)).choose_spec
  have hz (n : ℕ) : z = Φ (P n) + π ^ n * r n := by
    induction n with
    | zero => simp [P, r, digitRemainder]
    | succ n ih =>
      rw [ih, hr n]
      simp only [P, Finset.sum_range_succ, map_add, map_mul, map_pow, powerSeriesEval_C,
        powerSeriesEval_X, Φ]
      ring
  refine ⟨PowerSeries.mk a, sub_eq_zero.mp (eq_zero_of_forall_mem_span_pow hπ fun n ↦ ?_)⟩
  obtain ⟨g, hg⟩ : PowerSeries.X ^ n ∣ PowerSeries.mk a - P n := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    simp [P, Finset.mem_range.mpr hm]
  rw [Ideal.mem_span_singleton']
  refine ⟨Φ g - r n, ?_⟩
  have hΦ : Φ (PowerSeries.mk a) = Φ (P n) + π ^ n * Φ g := by
    have := congrArg Φ hg
    rw [map_sub, map_mul, map_pow, powerSeriesEval_X] at this
    rw [← this]; ring
  rw [hΦ]
  conv_rhs => rw [hz n]
  ring

variable (p) in
/-- The ring of integers of a local field of characteristic `p` is the power series ring over its
residue field, in the variable `π`. -/
noncomputable def powerSeriesEquiv {π : 𝒪[K]} (hπ : Irreducible π) :
    PowerSeries 𝓀[K] ≃+* 𝒪[K] :=
  RingEquiv.ofBijective (powerSeriesEval K p π ((mem_maximalIdeal _).2 hπ.not_isUnit))
    ⟨powerSeriesEval_injective _ _ hπ.ne_zero, powerSeriesEval_surjective hπ⟩

variable (p) in
/-- A local field of characteristic `p` is the Laurent series field over its residue field, in
the variable `π`. -/
noncomputable def laurentSeriesEquiv {π : 𝒪[K]} (hπ : Irreducible π) :
    LaurentSeries 𝓀[K] ≃+* K :=
  IsFractionRing.ringEquivOfRingEquiv (powerSeriesEquiv p hπ)

theorem laurentSeriesEquiv_coe {π : 𝒪[K]} (hπ : Irreducible π) (f : PowerSeries 𝓀[K]) :
    laurentSeriesEquiv p hπ f = (powerSeriesEquiv p hπ f : K) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ f

@[simp]
theorem powerSeriesEquiv_C {π : 𝒪[K]} (hπ : Irreducible π) (a : 𝓀[K]) :
    powerSeriesEquiv p hπ (PowerSeries.C a) = TauCeti.teichmullerLift K a :=
  powerSeriesEval_C _ ((mem_maximalIdeal _).2 hπ.not_isUnit) a

@[simp]
theorem powerSeriesEquiv_X {π : 𝒪[K]} (hπ : Irreducible π) :
    powerSeriesEquiv p hπ PowerSeries.X = π :=
  powerSeriesEval_X _ ((mem_maximalIdeal _).2 hπ.not_isUnit)

end LocalFieldReconstruction
