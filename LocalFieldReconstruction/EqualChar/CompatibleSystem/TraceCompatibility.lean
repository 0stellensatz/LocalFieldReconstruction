module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.CompatibleSystem.AnalyticPart
public import LocalFieldReconstruction.LaurentSeries.ResidueTraceIntegral

/-!
# The trace of differential forms and comparable special admissible maps

Let `κ` be a perfect field of characteristic `p`, and let `θ` be a nonzero power series with zero
constant coefficient and nonzero derivative θ'. The substitution chart
`LocalFieldReconstruction.SubstChart κ θ` is the Laurent series field in a variable u, a finite
separable extension of the Laurent series field in a variable t through t = θ(u): it is the form
that an extension of local fields with residue field `κ` takes once uniformizers are chosen. A
differential f dt is recorded by the series `f`, and
`LocalFieldReconstruction.SubstChart.differentialTrace θ` is the trace of differential forms from u
to t.

The residue map `piInf p` carries the restriction `LocalFieldReconstruction.restrictionCoeff p θ` of
the module of special coefficients to this trace: `piInf p (restrictionCoeff p θ D)` is the
coefficient of the trace of the form with coefficient `piInf p D`. This is, at the level of the
modules that `SpecialCoeff p κ` models, the commutative diagram
([Abrashkin 2010, §3.7, (3.5)][Abrashkin2010]). Now let `θ` be the chart of the source extension and
`θ₁` that of the target extension, and let `F` and `G` be special admissible endomorphisms of
`SpecialCoeff p κ`, for the smaller and for the larger fields, that are comparable:
`restrictionCoeff p θ₁ ∘ₗ G = F ∘ₗ restrictionCoeff p θ`. Then `infMap p F` carries the trace along
`θ` of an exact form to the trace along `θ₁` of its image under `infMap p G`, which is the
commutative diagram ([Abrashkin 2010, §3.7, (3.9)][Abrashkin2010]) on the exact forms.

Suppose moreover that `F` and `G` are analytic with coordinates `ψK` and `ψL`, that `G` intertwines
the changes of uniformizer attached to the elements of the inertia group with those attached to
their images, and that the traces along `θ` and `θ₁` are the sums of the conjugates under the
inertia. Then `θ.subst ψL.toPowerSeries = ψK.toPowerSeries.subst θ₁`: the isomorphism of the larger
fields that `ψL` defines restricts to the isomorphism of the smaller fields that `ψK` defines
([Abrashkin 2010, Prop. 3.6][Abrashkin2010]).

## Main statements

* `LocalFieldReconstruction.piInf_restrictionCoeff`: the residue map carries the restriction along
  `θ` to the trace of differential forms.
* `LocalFieldReconstruction.infMap_trace_of_cartier_eq_zero`: for comparable special admissible
  maps, `infMap p F` and `infMap p G` commute with the traces on the exact forms.
* `LocalFieldReconstruction.subst_eq_subst_of_comparable`: for comparable analytic maps, the
  coordinates commute with the charts.

## Implementation notes

* No field, Galois group or inertia group appears. The inertia group enters through a finite family
  `ρ` of formal coordinates, the substitutions that its elements induce on the larger source field,
  and a family `ρ'`, the substitutions that their images induce on the larger target field. It is
  used through two hypotheses, which a user of the file proves: that `G` intertwines the
  restrictions along the compositional inverses of corresponding members of `ρ` and of `ρ'`, which
  is condition C of the paper at the level of the modules that `SpecialCoeff p κ` models
  ([Abrashkin 2010, §3.7][Abrashkin2010]), and that whenever the trace of a power series y in u is a
  power series q in t, q(θ) is the sum of the substitutions into y of the members of `ρ`.
* The restriction of the isomorphisms only needs exact forms, so the compatibility of the maps on
  all differential forms with the traces, which the paper states, is not formalized here.
* The paper deduces from a Galois descent, using the intertwining of the isomorphism of the larger
  fields with the inertia groups, that this isomorphism maps the smaller source field onto the
  smaller target field, which in the charts says that `θ.subst ψL.toPowerSeries` is a series in
  `θ₁`. Here this follows from the computation on the exact forms instead, and no Galois descent
  enters.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

open HahnSeries PowerSeries
open scoped LaurentSeries PowerSeries

namespace LocalFieldReconstruction

/-! ## Two facts about substitution -/

section Substitution

variable {κ : Type*} [Field κ] (θ₁ : κ⟦X⟧) [Fact (PowerSeries.constantCoeff θ₁ = 0)]
  [Fact (θ₁ ≠ 0)]

/-- Substitution of `θ₁` into power series is injective. -/
private theorem eq_of_subst_eq {f g : κ⟦X⟧} (h : (f.subst θ₁ : κ⟦X⟧) = g.subst θ₁) : f = g := by
  refine ofPowerSeries_injective (TauCeti.LaurentSeries.substAlgHom_injective
    (Fact.out : PowerSeries.constantCoeff θ₁ = 0) (Fact.out : θ₁ ≠ 0) ?_)
  rw [TauCeti.LaurentSeries.substAlgHom_coe, TauCeti.LaurentSeries.substAlgHom_coe, h]

/-- If two consecutive powers of a nonzero power series `Φ` are substitutions of `θ₁` into power
series, then so is `Φ`. -/
private theorem exists_subst_eq_of_pow_subst_eq {Φ R₀ R₁ : κ⟦X⟧} (hΦ : Φ ≠ 0) {c : ℕ}
    (h₀ : (R₀.subst θ₁ : κ⟦X⟧) = Φ ^ c) (h₁ : (R₁.subst θ₁ : κ⟦X⟧) = Φ ^ (c + 1)) :
    ∃ Ψ₀ : κ⟦X⟧, (Ψ₀.subst θ₁ : κ⟦X⟧) = Φ := by
  have hθ₁ : PowerSeries.constantCoeff θ₁ = 0 := Fact.out
  have hθ₁₀ : θ₁ ≠ 0 := Fact.out
  have hS (f : κ⟦X⟧) : TauCeti.LaurentSeries.substAlgHom hθ₁ hθ₁₀ (f : κ⸨X⸩) =
      ((f.subst θ₁ : κ⟦X⟧) : κ⸨X⸩) := TauCeti.LaurentSeries.substAlgHom_coe hθ₁ hθ₁₀ f
  have hΦ' : (Φ : κ⸨X⸩) ≠ 0 := (map_ne_zero_iff _ ofPowerSeries_injective).mpr hΦ
  -- the quotient of the two series substitutes to `Φ`
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : κ⸨X⸩, Ψ = (R₁ : κ⸨X⸩) / (R₀ : κ⸨X⸩) := ⟨_, rfl⟩
  have hSΨ : TauCeti.LaurentSeries.substAlgHom hθ₁ hθ₁₀ Ψ = (Φ : κ⸨X⸩) := by
    rw [hΨ, map_div₀, hS, hS, h₀, h₁, PowerSeries.coe_pow, PowerSeries.coe_pow, pow_succ,
      mul_div_cancel_left₀ _ (pow_ne_zero _ hΦ')]
  -- so its order is not negative, and it is a power series
  have hord : 0 ≤ Ψ.order := by
    have h := TauCeti.LaurentSeries.order_substAlgHom hθ₁ hθ₁₀ Ψ
    rw [hSΨ, PowerSeries.order_coe] at h
    have hpos : 0 < (θ₁.order.toNat : ℤ) := by
      exact_mod_cast Nat.pos_of_ne_zero (PowerSeries.toNat_order_ne_zero hθ₁ hθ₁₀)
    exact nonneg_of_mul_nonneg_right (h ▸ Int.natCast_nonneg _) hpos
  obtain ⟨Ψ₀, hΨ₀⟩ := TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mpr fun n hn ↦
    HahnSeries.coeff_eq_zero_of_lt_order (hn.trans_le hord)
  refine ⟨Ψ₀, (ofPowerSeries_injective : Function.Injective (ofPowerSeries ℤ κ)) ?_⟩
  rw [← hS, hΨ₀, hSΨ]

end Substitution

variable (p : ℕ) [hp : Fact p.Prime] {κ : Type*} [Field κ] [CharP κ p] [PerfectRing κ p]
  (θ θ₁ : κ⟦X⟧) [Fact (PowerSeries.constantCoeff θ = 0)] [Fact (θ ≠ 0)]
  [Fact (PowerSeries.constantCoeff θ₁ = 0)] [Fact (θ₁ ≠ 0)]
  {F G : SpecialCoeff p κ →ₗ[κ] SpecialCoeff p κ} {ψK ψL : TauCeti.FormalCoordinate κ}

/-! ## The residue map and the trace -/

/-- Let `θ` be a nonzero power series with zero constant coefficient and nonzero derivative θ'. For
every family `D` of special coefficients, the image under the residue map `piInf p` of the
restriction `restrictionCoeff p θ D` is the coefficient of the trace along `θ` of the form whose
coefficient is `piInf p D`. This is the commutative diagram of the paper at the level of the modules
that `SpecialCoeff p κ` models, with `piInf p` for its two residue maps, `restrictionCoeff p θ` for
its map j and `SubstChart.differentialTrace θ` for its trace
([Abrashkin 2010, §3.7, (3.5)][Abrashkin2010]). The paper deduces the diagram from the description
of the restriction by the norm map. Here the two sides are compared coefficient by coefficient. For
a positive integer b prime to p and a natural number k, the coefficient of index b pᵏ - 1 on the
left is the residue of `piInf p D` times the power of `θ` of exponent -b pᵏ, by
`LocalFieldReconstruction.evalCoeff_zero`, and so is the coefficient of t to the power b pᵏ - 1 in
the trace, by the residue formula `LocalFieldReconstruction.SubstChart.coeff_differentialTrace`. -/
theorem piInf_restrictionCoeff (hθ' : d⁄dX θ ≠ 0) (D : SpecialCoeff p κ) :
    ((piInf p (restrictionCoeff p θ D) : κ⟦X⟧) : κ⸨X⸩) =
      SubstChart.differentialTrace θ (piInf p D : κ⸨X⸩) := by
  obtain ⟨q, hq⟩ := SubstChart.exists_differentialTrace_eq_coe θ p (piInf p D)
  rw [hq]
  refine congrArg (HahnSeries.ofPowerSeries ℤ κ) (PowerSeries.ext fun r ↦ ?_)
  obtain ⟨b, k, rfl⟩ := PrimeToPNat.exists_eq_mul_pow_sub_one p r
  have hpos : 1 ≤ (b : ℕ) * p ^ k := Nat.mul_pos b.coe_pos (pow_pos hp.out.pos k)
  have hpow : ((θ : κ⸨X⸩) ^ (-(b : ℤ))) ^ p ^ k =
      (θ : κ⸨X⸩) ^ (-((((b : ℕ) * p ^ k - 1 : ℕ) : ℤ) + 1)) := by
    rw [← zpow_natCast, ← zpow_mul]
    congr 1
    push_cast [Nat.cast_sub hpos]
    ring
  have hshift := evalCoeff_pow_char_pow p D ((θ : κ⸨X⸩) ^ (-(b : ℤ))) 0 k
  rw [zero_add] at hshift
  rw [coeff_piInf, restrictionCoeff_apply, ← hshift, evalCoeff_zero, hpow,
    ← LaurentSeries.coeff_coe_powerSeries, ← hq, SubstChart.coeff_differentialTrace θ p hθ',
    mul_comm]

/-- Let `θ` and `θ₁` be nonzero power series with zero constant coefficient and nonzero derivatives,
the charts of the smaller fields in the larger ones, and let `F` and `G` be special admissible
endomorphisms of the module of special coefficients, for the smaller and for the larger fields, that
are comparable: `restrictionCoeff p θ₁ ∘ₗ G = F ∘ₗ restrictionCoeff p θ`. Let `ω` be a power series
that the Cartier operator `PowerSeries.cartier κ p (p - 1)` kills, the coefficient of an exact form,
and let `q` be the coefficient of the trace along `θ` of the form with coefficient `ω`. Then the
image of `q` under `infMap p F` is the coefficient of the trace along `θ₁` of the image of `ω` under
`infMap p G`. This is the commutative diagram of the paper on the exact forms, in which `infMap p F`
and `infMap p G` are the maps of the smaller and of the larger fields, cf.
([Abrashkin 2010, §3.7, (3.9)][Abrashkin2010]), which is all that the proof of
([Abrashkin 2010, Prop. 3.6][Abrashkin2010]) uses of that diagram. The paper obtains the diagram
under condition C, defining the map of the smaller fields as a restriction of that of the larger
fields. Here it follows from `LocalFieldReconstruction.piInf_restrictionCoeff` and from the
comparability alone, since `ω` is the image under `piInf p` of `exactFormCoeff p ω`. -/
theorem infMap_trace_of_cartier_eq_zero (hθ' : d⁄dX θ ≠ 0) (hθ₁' : d⁄dX θ₁ ≠ 0)
    (hF : IsSpecialAdmissible p F) (hG : IsSpecialAdmissible p G)
    (hcomp : restrictionCoeff p θ₁ ∘ₗ G = F ∘ₗ restrictionCoeff p θ)
    {ω : κ⟦X⟧} (hω : PowerSeries.cartier κ p (p - 1) ω = 0)
    {q : κ⟦X⟧} (hq : (q : κ⸨X⸩) = SubstChart.differentialTrace θ (ω : κ⸨X⸩)) :
    ((infMap p F q : κ⟦X⟧) : κ⸨X⸩) = SubstChart.differentialTrace θ₁ (infMap p G ω : κ⸨X⸩) := by
  have hD : piInf p (exactFormCoeff p ω) = ω := piInf_exactFormCoeff p hω
  have hjD : piInf p (restrictionCoeff p θ (exactFormCoeff p ω)) = q := by
    refine (ofPowerSeries_injective : Function.Injective (ofPowerSeries ℤ κ)) ?_
    rw [piInf_restrictionCoeff p θ hθ', hD, hq]
  rw [← hjD, ← hF.piInf_apply, ← LinearMap.comp_apply F, ← hcomp, LinearMap.comp_apply,
    piInf_restrictionCoeff p θ₁ hθ₁', hG.piInf_apply, hD]

/-! ## Traces of power series -/

include hp in
/-- Let `θ` be a nonzero power series with zero constant coefficient and nonzero derivative θ'. For
every `c` at least the order of θ', the monomial `X ^ c` is the trace along `θ` of a power series:
the trace of the ring of power series in u contains tᶜ. Indeed θ' divides `θ ^ c`, and if h du is an
integral form whose trace is dt
(`LocalFieldReconstruction.SubstChart.exists_differentialTrace_eq_one`), then θᶜ h / θ' is a power
series whose trace is tᶜ. The last step of the proof of ([Abrashkin 2010, Prop. 3.6][Abrashkin2010])
uses this in the form that the trace of the integers contains a power of the uniformizer times the
integers. -/
theorem exists_trace_eq_X_pow (hθ' : d⁄dX θ ≠ 0) {c : ℕ} (hc : (d⁄dX θ).order.toNat ≤ c) :
    ∃ y : κ⟦X⟧, Algebra.trace κ⸨X⸩ (SubstChart κ θ) (.ofLaurentSeries (y : κ⸨X⸩)) =
      ((X ^ c : κ⟦X⟧) : κ⸨X⸩) := by
  have hθ0 : ((d⁄dX θ : κ⟦X⟧) : κ⸨X⸩) ≠ 0 := (map_ne_zero_iff _ ofPowerSeries_injective).mpr hθ'
  obtain ⟨h, hh⟩ := SubstChart.exists_differentialTrace_eq_one θ p hθ'
  obtain ⟨e, he⟩ : d⁄dX θ ∣ θ ^ c := by
    have hX : d⁄dX θ ∣ X ^ (d⁄dX θ).order.toNat :=
      (isUnit_divided_by_X_pow_order hθ').dvd_mul_right.mp X_pow_order_mul_divXPowOrder.symm.dvd
    exact hX.trans ((pow_dvd_pow X hc).trans
      (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr Fact.out) _))
  refine ⟨e * h, ?_⟩
  have heh : ((e * h : κ⟦X⟧) : κ⸨X⸩) =
      TauCeti.LaurentSeries.substAlgHom (Fact.out : PowerSeries.constantCoeff θ = 0)
        (Fact.out : θ ≠ 0) ((X ^ c : κ⟦X⟧) : κ⸨X⸩) * h /
        ((d⁄dX θ : κ⟦X⟧) : κ⸨X⸩) := by
    rw [eq_div_iff hθ0, ofPowerSeries_X_pow, TauCeti.LaurentSeries.substAlgHom_single, map_one,
      one_mul, zpow_natCast, ← PowerSeries.coe_pow, he, PowerSeries.coe_mul, PowerSeries.coe_mul]
    ring
  rw [heh, ← SubstChart.differentialTrace_apply, SubstChart.differentialTrace_substAlgHom_mul, hh,
    mul_one]

/-! ## Comparable analytic maps -/

/-- Let `θ` and `θ₁` be nonzero power series with zero constant coefficient and nonzero derivatives,
the charts of the smaller fields in the larger ones, and let `F` and `G` be special admissible maps
that are comparable, `restrictionCoeff p θ₁ ∘ₗ G = F ∘ₗ restrictionCoeff p θ`, and analytic with
coordinates `ψK` and `ψL`:
`∀ a b : PrimeToPNat p, arrayOf p F b (a, 0) = analyticCoeff ψK.toPowerSeries a b`, and likewise for
`G` and `ψL`. Let `ρ` and `ρ'` be finite families of formal coordinates such that
`∀ i, ρ i * ψL = ψL * ρ' i`, and such that whenever the trace along `θ` of a power series y is a
power series q, q(θ) is the sum of the substitutions into y of the members of `ρ`, and likewise for
`θ₁` and `ρ'`. Let `y` be a power series whose trace along `θ` is the power series `Q`. Then
`Q.subst (θ.subst ψL.toPowerSeries)` is the substitution of `θ₁` into a power series whose
derivative is that of `Q.subst ψK.toPowerSeries`.

This is the central computation of the proof of ([Abrashkin 2010, Prop. 3.6][Abrashkin2010]). The
derivative of the image of `Q` under the coordinate of `F` is the trace along `θ₁` of the derivative
of the image of `y` under the coordinate of `G`, by `LocalFieldReconstruction.infMap_derivative` and
`LocalFieldReconstruction.infMap_trace_of_cartier_eq_zero`, so it is the derivative of the trace of
the image of `y`. Since the coordinate of `G` commutes with the conjugations, that trace, written in
the uniformizer of the larger target field, is the image of `Q` written in that of the larger source
field. -/
theorem exists_derivative_subst_eq (hθ' : d⁄dX θ ≠ 0) (hθ₁' : d⁄dX θ₁ ≠ 0)
    (hF : IsSpecialAdmissible p F) (hG : IsSpecialAdmissible p G)
    (hcomp : restrictionCoeff p θ₁ ∘ₗ G = F ∘ₗ restrictionCoeff p θ)
    (hFan : ∀ a b : PrimeToPNat p, arrayOf p F b (a, 0) = analyticCoeff ψK.toPowerSeries a b)
    (hGan : ∀ a b : PrimeToPNat p, arrayOf p G b (a, 0) = analyticCoeff ψL.toPowerSeries a b)
    {ι : Type*} [Fintype ι] {ρ ρ' : ι → TauCeti.FormalCoordinate κ}
    (hρ : ∀ i, ρ i * ψL = ψL * ρ' i)
    (hTr : ∀ y q : κ⟦X⟧, Algebra.trace κ⸨X⸩ (SubstChart κ θ) (.ofLaurentSeries (y : κ⸨X⸩)) =
      (q : κ⸨X⸩) → q.subst θ = ∑ i, y.subst (ρ i).toPowerSeries)
    (hTr₁ : ∀ y q : κ⟦X⟧, Algebra.trace κ⸨X⸩ (SubstChart κ θ₁) (.ofLaurentSeries (y : κ⸨X⸩)) =
      (q : κ⸨X⸩) → q.subst θ₁ = ∑ i, y.subst (ρ' i).toPowerSeries)
    (y Q : κ⟦X⟧)
    (hQ : Algebra.trace κ⸨X⸩ (SubstChart κ θ) (.ofLaurentSeries (y : κ⸨X⸩)) = (Q : κ⸨X⸩)) :
    ∃ Q' : κ⟦X⟧, d⁄dX (Q.subst ψK.toPowerSeries : κ⟦X⟧) = d⁄dX Q' ∧
      (Q'.subst θ₁ : κ⟦X⟧) = Q.subst (θ.subst ψL.toPowerSeries : κ⟦X⟧) := by
  have hθ : PowerSeries.constantCoeff θ = 0 := Fact.out
  -- the trace of the exact form dy is dQ
  obtain ⟨q₀, hq₀, hdq₀⟩ := SubstChart.exists_differentialTrace_derivative_eq θ y
  rw [show q₀ = Q from ofPowerSeries_injective (hq₀.symm.trans hQ)] at hdq₀
  -- so the derivative of the image of `Q` is the trace of the derivative of the image of `y`
  have h2 := infMap_trace_of_cartier_eq_zero p θ θ₁ hθ' hθ₁' hF hG hcomp
    (cartier_derivative_eq_zero p y) hdq₀.symm
  rw [infMap_derivative p hF hFan, infMap_derivative p hG hGan] at h2
  obtain ⟨Q', hQ', hdQ'⟩ :=
    SubstChart.exists_differentialTrace_derivative_eq θ₁ (y.subst ψL.toPowerSeries : κ⟦X⟧)
  refine ⟨Q', ofPowerSeries_injective (h2.trans hdQ'), ?_⟩
  -- and `Q'` is the sum of the conjugates of the image of `y`
  rw [hTr₁ _ Q' hQ', ← PowerSeries.subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hθ)
    ψL.hasSubst, hTr y Q hQ, ← PowerSeries.coe_substAlgHom ψL.hasSubst, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PowerSeries.coe_substAlgHom, TauCeti.FormalCoordinate.subst_subst,
    TauCeti.FormalCoordinate.subst_subst, hρ i]

/-- Let `θ` and `θ₁` be nonzero power series with zero constant coefficient and nonzero derivatives,
the charts of the smaller fields in the larger ones, and let `F` and `G` be special admissible
endomorphisms of the module of special coefficients, for the smaller and for the larger fields, that
are comparable, `restrictionCoeff p θ₁ ∘ₗ G = F ∘ₗ restrictionCoeff p θ`, and analytic with
coordinates `ψK` and `ψL`:
`∀ a b : PrimeToPNat p, arrayOf p F b (a, 0) = analyticCoeff ψK.toPowerSeries a b`, and likewise for
`G` and `ψL`. Let `ρ` and `ρ'` be finite families of formal coordinates, the substitutions induced
by the elements of the inertia group and by their images. Suppose that `G` intertwines the
restrictions along the compositional inverses of corresponding members of `ρ` and of `ρ'`, which is
condition C, and that whenever the trace along `θ` of a power series y is a power series q, q(θ) is
the sum of the substitutions into y of the members of `ρ`, and likewise for `θ₁` and `ρ'`. Then
`θ.subst ψL.toPowerSeries = ψK.toPowerSeries.subst θ₁`.

The isomorphism of the larger fields sends the uniformizer of the source to the series `ψL` in that
of the target, the isomorphism of the smaller fields does the same with `ψK`, and the charts express
the uniformizers of the smaller fields in those of the larger ones. So the statement is that the
first isomorphism restricts to the second ([Abrashkin 2010, Prop. 3.6][Abrashkin2010]). The proof
follows the paper's, with one change. The paper deduces from a Galois descent, using the
intertwining of the first isomorphism with the inertia groups, that it maps the smaller source field
onto the smaller target field. Here this, that `θ.subst ψL.toPowerSeries` is a series in `θ₁`, is
deduced from `LocalFieldReconstruction.exists_derivative_subst_eq` applied to the traces
`LocalFieldReconstruction.exists_trace_eq_X_pow` of two consecutive powers of the uniformizer. The
paper uses its Prop. 2.7 twice. Its first use, that the first isomorphism intertwines the inertia
groups, is `LocalFieldReconstruction.mul_eq_mul_of_comp_restrictionCoeff_inv`, and its second, that
the restriction of the first isomorphism is the second once their differentials agree on the forms
of high order, is `LocalFieldReconstruction.eq_of_analyticCoeff_eq`. -/
theorem subst_eq_subst_of_comparable (hθ' : d⁄dX θ ≠ 0) (hθ₁' : d⁄dX θ₁ ≠ 0)
    (hF : IsSpecialAdmissible p F) (hG : IsSpecialAdmissible p G)
    (hcomp : restrictionCoeff p θ₁ ∘ₗ G = F ∘ₗ restrictionCoeff p θ)
    (hFan : ∀ a b : PrimeToPNat p, arrayOf p F b (a, 0) = analyticCoeff ψK.toPowerSeries a b)
    (hGan : ∀ a b : PrimeToPNat p, arrayOf p G b (a, 0) = analyticCoeff ψL.toPowerSeries a b)
    {ι : Type*} [Fintype ι] {ρ ρ' : ι → TauCeti.FormalCoordinate κ}
    (hC : ∀ i, G ∘ₗ restrictionCoeff p (ρ i)⁻¹.toPowerSeries =
      restrictionCoeff p (ρ' i)⁻¹.toPowerSeries ∘ₗ G)
    (hTr : ∀ y q : κ⟦X⟧, Algebra.trace κ⸨X⸩ (SubstChart κ θ) (.ofLaurentSeries (y : κ⸨X⸩)) =
      (q : κ⸨X⸩) → q.subst θ = ∑ i, y.subst (ρ i).toPowerSeries)
    (hTr₁ : ∀ y q : κ⟦X⟧, Algebra.trace κ⸨X⸩ (SubstChart κ θ₁) (.ofLaurentSeries (y : κ⸨X⸩)) =
      (q : κ⸨X⸩) → q.subst θ₁ = ∑ i, y.subst (ρ' i).toPowerSeries) :
    θ.subst ψL.toPowerSeries = ψK.toPowerSeries.subst θ₁ := by
  have hθ : PowerSeries.constantCoeff θ = 0 := Fact.out
  have hθ₁ : PowerSeries.constantCoeff θ₁ = 0 := Fact.out
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : κ⟦X⟧, Φ = θ.subst ψL.toPowerSeries := ⟨_, rfl⟩
  have hΦc : PowerSeries.constantCoeff Φ = 0 := by
    rw [hΦ, TauCeti.FormalCoordinate.constantCoeff_subst_toPowerSeries, hθ]
  have hΦ0 : Φ ≠ 0 := fun h ↦ (Fact.out : θ ≠ 0) <| ofPowerSeries_injective <|
    TauCeti.LaurentSeries.substAlgHom_injective ψL.constantCoeff_toPowerSeries
      ψL.toPowerSeries_ne_zero <| by
        rw [TauCeti.LaurentSeries.substAlgHom_coe, ← hΦ, h, map_zero, map_zero]
  -- step (a)
  have hρ : ∀ i, ρ i * ψL = ψL * ρ' i := fun i ↦
    mul_eq_mul_of_comp_restrictionCoeff_inv p hG hGan (hC i)
  -- step (b), for the traces `X ^ c`
  obtain ⟨N, hN⟩ : ∃ N, N = (d⁄dX θ).order.toNat := ⟨_, rfl⟩
  have hR : ∀ c, N ≤ c → ∃ R : κ⟦X⟧, d⁄dX (ψK.toPowerSeries ^ c) = d⁄dX R ∧
      (R.subst θ₁ : κ⟦X⟧) = Φ ^ c := by
    intro c hc
    obtain ⟨y, hy⟩ := exists_trace_eq_X_pow p θ hθ' (hN ▸ hc)
    obtain ⟨R, hR₁, hR₂⟩ := exists_derivative_subst_eq p θ θ₁ hθ' hθ₁' hF hG hcomp hFan hGan hρ
      hTr hTr₁ y _ hy
    refine ⟨R, ?_, ?_⟩
    · rwa [PowerSeries.subst_pow ψK.hasSubst, TauCeti.FormalCoordinate.X_subst_toPowerSeries] at hR₁
    · rw [hR₂, ← hΦ, PowerSeries.subst_pow (HasSubst.of_constantCoeff_zero' hΦc),
        PowerSeries.subst_X (HasSubst.of_constantCoeff_zero' hΦc)]
  -- `Φ` is a series `Ψ₀` in `θ₁`
  obtain ⟨R₀, -, hR₀⟩ := hR N le_rfl
  obtain ⟨R₁, -, hR₁⟩ := hR (N + 1) N.le_succ
  obtain ⟨Ψ₀, hΨ₀⟩ := exists_subst_eq_of_pow_subst_eq θ₁ hΦ0 hR₀ hR₁
  have hΨ₀c : PowerSeries.constantCoeff Ψ₀ = 0 := by
    have h : PowerSeries.constantCoeff (Ψ₀.subst θ₁ : κ⟦X⟧) = PowerSeries.constantCoeff Ψ₀ :=
      (PowerSeries.constantCoeff_subst_of_constantCoeff_zero hθ₁ Ψ₀).trans
        (Algebra.algebraMap_self_apply _)
    rw [hΨ₀, hΦc] at h
    exact h.symm
  have hd : ∀ c, N ≤ c → d⁄dX (ψK.toPowerSeries ^ c) = d⁄dX (Ψ₀ ^ c) := by
    intro c hc
    obtain ⟨R, hR₁, hR₂⟩ := hR c hc
    rw [hR₁, eq_of_subst_eq θ₁ (hR₂.trans (by
      rw [PowerSeries.subst_pow (HasSubst.of_constantCoeff_zero' hθ₁), hΨ₀]))]
  have hcoeff (φ : κ⟦X⟧) {b : ℕ} (hb : 0 < b) :
      PowerSeries.coeff (b - 1) (d⁄dX φ) = PowerSeries.coeff b φ * (b : κ) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    rw [Nat.succ_sub_one, coeff_derivative, Nat.cast_succ]
  -- the linear coefficient of `Ψ₀` is not zero
  obtain ⟨c₀, hc₀N, hc₀⟩ : ∃ c, max N 1 ≤ c ∧ ¬ p ∣ c := by
    by_cases h : p ∣ max N 1
    · exact ⟨max N 1 + 1, (max N 1).le_succ, fun h' ↦
        hp.out.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right h).mp h'))⟩
    · exact ⟨max N 1, le_rfl, h⟩
  have hc₀κ : (c₀ : κ) ≠ 0 := (CharP.cast_eq_zero_iff κ p c₀).not.2 hc₀
  have hlin : PowerSeries.coeff 1 Ψ₀ ≠ 0 := by
    have h := congrArg (PowerSeries.coeff (c₀ - 1)) (hd c₀ (le_of_max_le_left hc₀N))
    rw [hcoeff _ (by omega), hcoeff _ (by omega), coeff_self_pow ψK.constantCoeff_toPowerSeries,
      coeff_self_pow hΨ₀c] at h
    have h' := mul_right_cancel₀ hc₀κ h
    intro h0
    rw [h0, zero_pow (by omega)] at h'
    exact pow_ne_zero _ ψK.isUnit_coeff_one.ne_zero h'
  obtain ⟨ψ₀, hψ₀⟩ : ∃ ψ₀ : TauCeti.FormalCoordinate κ, ψ₀.toPowerSeries = Ψ₀ :=
    ⟨⟨Ψ₀, hΨ₀c, hlin.isUnit⟩, rfl⟩
  -- step (c): the coordinate of `F` is `ψ₀`, by rigidity
  have hψ : ψK = ψ₀ := eq_of_analyticCoeff_eq p (max N 1) fun c b hc hcb _ _ ↦ by
    have h := congrArg (PowerSeries.coeff (b - 1)) (hd c (le_of_max_le_left hc))
    rw [hcoeff _ (by omega), hcoeff _ (by omega)] at h
    rw [analyticCoeff, analyticCoeff, hψ₀]
    linear_combination (c : κ)⁻¹ * h
  rw [hψ, hψ₀, hΨ₀, hΦ]

end LocalFieldReconstruction
