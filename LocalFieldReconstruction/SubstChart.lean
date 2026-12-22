import Mathlib
import TauCeti.RingTheory.LaurentSeries.Substitution.Basic
import TauCeti.RingTheory.Derivation.FormallyEtale

/-!
# The substitution chart of a Laurent series field

Let `κ` be a field and `g : κ⟦X⟧` a nonzero power series with zero constant coefficient. The
substitution f ↦ f(g) of `g` for the variable (`TauCeti.LaurentSeries.substAlgHom`) makes the
Laurent series field in a variable u an algebra over the Laurent series field in a variable t,
through t ↦ g(u). This is the form in which a finite separable extension of a Laurent series field,
with residue field `κ` separable over that of the base, is read in a chart over its maximal
unramified subextension, the Laurent series field over `κ` in t: the extension is totally ramified
over it, and u is a uniformizer of the extension
([Serre 1979, Chap. III, §5, Cor. 3 and Rem. 1][Serre1979]). The field
`LocalFieldReconstruction.SubstChart κ g` defined here is this chart: a copy of `κ⸨X⸩`, with the
algebra structure over `κ⸨X⸩` given by f ↦ f(g).

The chart carries two derivations over `κ`: the derivative in the chart variable u
(`LocalFieldReconstruction.SubstChart.laurentDerivation g`), and its quotient by the derivative g'
of `g` (`LocalFieldReconstruction.SubstChart.derivation g`). By the chain rule for substitution,
`TauCeti.LaurentSeries.derivative_substAlgHom`, the derivative of f(g) in u is the derivative of f
taken at `g`, times g'. So the second derivation extends the derivative of the base when g' is
nonzero. When g' vanishes, the first one vanishes on the base but not on u. Since a derivation of a
formally unramified extension is determined by its values on the base
(`Derivation.eq_of_formallyUnramified`), the chart is then neither formally unramified nor separable
over the base: separability forces g' to be nonzero, a standard argument.

## Main definitions

* `LocalFieldReconstruction.SubstChart κ g`: the chart, a copy of `κ⸨X⸩` that is a `κ⸨X⸩`-algebra
  through f ↦ f(g).
* `LocalFieldReconstruction.SubstChart.parameter g`: the chart variable u.
* `LocalFieldReconstruction.SubstChart.laurentDerivation g`: the derivative in u.
* `LocalFieldReconstruction.SubstChart.derivation g`: the derivative in u divided by g'.

## Main statements

* `LocalFieldReconstruction.SubstChart.toLaurentSeries_algebraMap_single`: the algebra map sends the
  monomial a Xⁿ, for every integer n, to a gⁿ.
* `LocalFieldReconstruction.SubstChart.laurentDerivation_algebraMap`: the chain rule.
* `LocalFieldReconstruction.SubstChart.derivation_algebraMap`: the second derivation extends the
  derivative of the base when g' is nonzero.
* `LocalFieldReconstruction.SubstChart.derivation_single`,
  `LocalFieldReconstruction.SubstChart.derivation_parameter`: its values on monomials in u.
* `LocalFieldReconstruction.SubstChart.derivation_pow_char`: in characteristic `p` it kills `p`-th
  powers.
* `LocalFieldReconstruction.SubstChart.derivative_ne_zero`,
  `LocalFieldReconstruction.SubstChart.derivative_ne_zero_of_isSeparable`,
  `LocalFieldReconstruction.SubstChart.not_isSeparable_of_derivative_eq_zero`: g' is nonzero when
  the chart is formally unramified, or separable, over the base.

## Implementation notes

* The chart and its base have the same coefficient field `κ`. A base whose coefficient field is a
  proper subfield of `κ` is not modelled here: its algebra structure on the chart would give, when
  the two fields coincide, a second algebra structure over `κ⸨X⸩`, equal to the first but not by
  definition.
* As Tau Ceti's ramified levels of `TauCeti/RingTheory/LaurentSeries/Level/Basis.lean`, which it
  copies, `SubstChart κ g` is a structure wrapping `κ⸨X⸩` rather than `κ⸨X⸩` itself, so that its
  algebra structure over `κ⸨X⸩` does not collide with `Algebra.id`. Its field structure is
  transported along `LocalFieldReconstruction.SubstChart.equivLaurentSeries`, so that the arithmetic
  of `toLaurentSeries` holds by definition. The power series `g` is a phantom parameter.
* In `simp` normal form, the two derivations are unfolded to `LaurentSeries.derivative κ` on
  underlying Laurent series; their values on u and on monomials are lemmas for `rw`, not `simp`.
* The hypotheses on `g` are the instances `Fact (PowerSeries.constantCoeff g = 0)` and
  `Fact (g ≠ 0)`, since the algebra instance needs them; a subtype of power series would force every
  use to carry them as an anonymous constructor.
* The derivative g' is written `((d⁄dX g : κ⟦X⟧) : κ⸨X⸩)`, the power series derivative cast to a
  Laurent series; `PowerSeries.coe_derivative` rewrites it to
  `LaurentSeries.derivative κ (g : κ⸨X⸩)`. `LocalFieldReconstruction.SubstChart.derivation g`
  divides by it without a hypothesis: it is `0` when g' is, since `(0 : SubstChart κ g)⁻¹ = 0`.
* Inside the namespace `LocalFieldReconstruction.SubstChart`, its ring homomorphism `algebraMap g`
  shadows the root `algebraMap`, so statements there write `Algebra.algebraMap`.

## References

* [Serre1979] J.-P. Serre, *Local Fields*, translated by M. J. Greenberg, Graduate Texts in
  Mathematics **67**, Springer, New York (1979).
-/

open HahnSeries PowerSeries TauCeti.LaurentSeries
open scoped LaurentSeries PowerSeries

namespace LocalFieldReconstruction

/-- The chart field: the Laurent series field `κ⸨X⸩` in a variable u, made an algebra over the
Laurent series field `κ⸨X⸩` in a variable t through the substitution t ↦ g(u), once `g` has zero
constant coefficient and is nonzero. A finite separable extension of a Laurent series field in t,
with residue field `κ` separable over that of the base, is totally ramified over its maximal
unramified subextension, the Laurent series field over `κ` in t
([Serre 1979, Chap. III, §5, Cor. 3 and Rem. 1][Serre1979]), and a uniformizer u identifies it with
`SubstChart κ g` for some `g` of order the ramification index. -/
@[ext]
structure SubstChart (κ : Type*) [Field κ] (g : κ⟦X⟧) where
  /-- The element of the chart with a given underlying Laurent series. -/
  ofLaurentSeries ::
  /-- The Laurent series in the chart variable underlying an element of the chart. -/
  toLaurentSeries : κ⸨X⸩

namespace SubstChart

section Field

variable {κ : Type*} [Field κ] (g : κ⟦X⟧)

/-- The underlying Laurent series of an element of the chart. -/
def equivLaurentSeries : SubstChart κ g ≃ κ⸨X⸩ where
  toFun := toLaurentSeries
  invFun := ofLaurentSeries
  left_inv _ := rfl
  right_inv _ := rfl

/-- The chart has the field structure of its underlying Laurent series. -/
noncomputable instance : Field (SubstChart κ g) := (equivLaurentSeries g).field

/-- The ring isomorphism from the chart to its underlying Laurent series field. -/
def ringEquivLaurentSeries : SubstChart κ g ≃+* κ⸨X⸩ where
  __ := equivLaurentSeries g
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The ring isomorphism to the underlying Laurent series field is `toLaurentSeries`. -/
@[simp]
theorem ringEquivLaurentSeries_apply (x : SubstChart κ g) :
    ringEquivLaurentSeries g x = x.toLaurentSeries := rfl

/-- The inverse of the ring isomorphism to the underlying Laurent series is `ofLaurentSeries`. -/
@[simp]
theorem ringEquivLaurentSeries_symm_apply (f : κ⸨X⸩) :
    (ringEquivLaurentSeries g).symm f = ofLaurentSeries f := rfl

variable {g}

/-- Wrapping `f` and taking the underlying Laurent series gives back `f`. -/
@[simp]
theorem toLaurentSeries_ofLaurentSeries (f : κ⸨X⸩) :
    (ofLaurentSeries f : SubstChart κ g).toLaurentSeries = f := rfl

/-- Wrapping the underlying Laurent series of `x` gives back `x`. -/
@[simp]
theorem ofLaurentSeries_toLaurentSeries (x : SubstChart κ g) :
    ofLaurentSeries x.toLaurentSeries = x := rfl

/-- The element of the chart with underlying Laurent series `0` is `0`. -/
@[simp]
theorem ofLaurentSeries_zero : (ofLaurentSeries 0 : SubstChart κ g) = 0 := rfl

/-- The element of the chart with underlying Laurent series `1` is `1`. -/
@[simp]
theorem ofLaurentSeries_one : (ofLaurentSeries 1 : SubstChart κ g) = 1 := rfl

/-- The underlying Laurent series of `0` is `0`. -/
@[simp]
theorem toLaurentSeries_zero : (0 : SubstChart κ g).toLaurentSeries = 0 := rfl

/-- The underlying Laurent series of `1` is `1`. -/
@[simp]
theorem toLaurentSeries_one : (1 : SubstChart κ g).toLaurentSeries = 1 := rfl

/-- Taking the underlying Laurent series is additive. -/
@[simp]
theorem toLaurentSeries_add (x y : SubstChart κ g) :
    (x + y).toLaurentSeries = x.toLaurentSeries + y.toLaurentSeries := rfl

/-- Taking the underlying Laurent series commutes with negation. -/
@[simp]
theorem toLaurentSeries_neg (x : SubstChart κ g) : (-x).toLaurentSeries = -x.toLaurentSeries :=
  rfl

/-- Taking the underlying Laurent series commutes with subtraction. -/
@[simp]
theorem toLaurentSeries_sub (x y : SubstChart κ g) :
    (x - y).toLaurentSeries = x.toLaurentSeries - y.toLaurentSeries := rfl

/-- Taking the underlying Laurent series is multiplicative. -/
@[simp]
theorem toLaurentSeries_mul (x y : SubstChart κ g) :
    (x * y).toLaurentSeries = x.toLaurentSeries * y.toLaurentSeries := rfl

/-- Taking the underlying Laurent series commutes with inversion. -/
@[simp]
theorem toLaurentSeries_inv (x : SubstChart κ g) : x⁻¹.toLaurentSeries = x.toLaurentSeries⁻¹ :=
  rfl

/-- Taking the underlying Laurent series commutes with natural powers. -/
@[simp]
theorem toLaurentSeries_pow (x : SubstChart κ g) (n : ℕ) :
    (x ^ n).toLaurentSeries = x.toLaurentSeries ^ n :=
  map_pow (ringEquivLaurentSeries g) x n

/-- An element of the chart with a nonzero underlying Laurent series is nonzero. -/
theorem ofLaurentSeries_ne_zero {f : κ⸨X⸩} (hf : f ≠ 0) :
    (ofLaurentSeries f : SubstChart κ g) ≠ 0 :=
  fun h ↦ hf congr(toLaurentSeries $h)

variable (g)

/-- The chart variable u, a uniformizer of the chart. -/
noncomputable def parameter : SubstChart κ g := .ofLaurentSeries (single 1 1)

/-- The underlying Laurent series of the chart variable u is the variable `single 1 1`. -/
@[simp]
theorem toLaurentSeries_parameter : (parameter g).toLaurentSeries = single 1 1 := rfl

/-- The chart variable u is nonzero. -/
theorem parameter_ne_zero : parameter g ≠ 0 :=
  ofLaurentSeries_ne_zero (single_ne_zero one_ne_zero)

end Field

section Substitution

variable {κ : Type*} [Field κ] (g : κ⟦X⟧) [Fact (PowerSeries.constantCoeff g = 0)] [Fact (g ≠ 0)]

/-- The base field map into the chart: the substitution f ↦ f(g) on underlying Laurent series. -/
noncomputable def algebraMap : κ⸨X⸩ →+* SubstChart κ g :=
  (ringEquivLaurentSeries g).symm.toRingHom.comp (substAlgHom (φ := g) Fact.out Fact.out).toRingHom

/-- The chart is a `κ⸨X⸩`-algebra through the substitution f ↦ f(g). -/
noncomputable instance : Algebra κ⸨X⸩ (SubstChart κ g) := (algebraMap g).toAlgebra

/-- The algebra map into the chart is the substitution f ↦ f(g) on underlying Laurent series. -/
@[simp]
theorem toLaurentSeries_algebraMap (f : κ⸨X⸩) :
    (Algebra.algebraMap κ⸨X⸩ (SubstChart κ g) f).toLaurentSeries =
      substAlgHom (φ := g) Fact.out Fact.out f := rfl

/-- The chart is a `κ`-algebra through its base Laurent series field. -/
noncomputable instance : Algebra κ (SubstChart κ g) :=
  ((algebraMap g).comp (Algebra.algebraMap κ κ⸨X⸩)).toAlgebra

/-- The algebra structures of the chart over `κ` and over `κ⸨X⸩` are compatible. -/
instance : IsScalarTower κ κ⸨X⸩ (SubstChart κ g) where
  smul_assoc r f x := by
    rw [← C_mul_eq_smul, ← _root_.LaurentSeries.algebraMap_apply, Algebra.smul_def,
      Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
    -- both paths from `κ` are `(algebraMap g).comp (Algebra.algebraMap κ κ⸨X⸩)` by definition
    rfl

/-- Constants embed into the chart as constant Laurent series. -/
@[simp]
theorem toLaurentSeries_algebraMap_const (c : κ) :
    (Algebra.algebraMap κ (SubstChart κ g) c).toLaurentSeries = HahnSeries.C c := by
  rw [IsScalarTower.algebraMap_apply κ κ⸨X⸩ (SubstChart κ g), toLaurentSeries_algebraMap,
    AlgHom.commutes, _root_.LaurentSeries.algebraMap_apply]

/-- The scalar action of `κ` on the chart is the coefficientwise action on underlying Laurent
series. -/
@[simp]
theorem toLaurentSeries_smul (c : κ) (x : SubstChart κ g) :
    (c • x).toLaurentSeries = c • x.toLaurentSeries := by
  rw [Algebra.smul_def, toLaurentSeries_mul, toLaurentSeries_algebraMap_const, C_mul_eq_smul]

/-- Reading the chart in its variable u is a `κ`-algebra isomorphism. -/
noncomputable def algEquivLaurentSeries : SubstChart κ g ≃ₐ[κ] κ⸨X⸩ where
  __ := ringEquivLaurentSeries g
  commutes' c := by
    rw [RingEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe, EquivLike.coe_coe,
      ringEquivLaurentSeries_apply, toLaurentSeries_algebraMap_const,
      _root_.LaurentSeries.algebraMap_apply]

/-- The `κ`-algebra isomorphism to the underlying Laurent series field is `toLaurentSeries`. -/
@[simp]
theorem algEquivLaurentSeries_apply (x : SubstChart κ g) :
    algEquivLaurentSeries g x = x.toLaurentSeries := rfl

/-- The algebra map sends the monomial a Xⁿ, for every integer `n`, to a gⁿ. -/
theorem toLaurentSeries_algebraMap_single (n : ℤ) (a : κ) :
    (Algebra.algebraMap κ⸨X⸩ (SubstChart κ g) (single n a)).toLaurentSeries =
      HahnSeries.C a * (g : κ⸨X⸩) ^ n :=
  substAlgHom_single _ _ n a

/-- On power series, the algebra map is `PowerSeries.subst g`. -/
theorem toLaurentSeries_algebraMap_coe (f : κ⟦X⟧) :
    (Algebra.algebraMap κ⸨X⸩ (SubstChart κ g) (f : κ⸨X⸩)).toLaurentSeries =
      ((f.subst g : κ⟦X⟧) : κ⸨X⸩) :=
  substAlgHom_coe _ _ f

/-- The algebra map into the chart is injective, as a ring homomorphism of fields. -/
theorem algebraMap_injective : Function.Injective (Algebra.algebraMap κ⸨X⸩ (SubstChart κ g)) :=
  (Algebra.algebraMap κ⸨X⸩ (SubstChart κ g)).injective

/-- The algebra map multiplies the order by the order of `g`. -/
theorem order_toLaurentSeries_algebraMap (f : κ⸨X⸩) :
    (Algebra.algebraMap κ⸨X⸩ (SubstChart κ g) f).toLaurentSeries.order = g.order.toNat * f.order :=
  order_substAlgHom _ _ f

/-- The chart has the characteristic of `κ`. -/
instance charP (p : ℕ) [CharP κ p] : CharP (SubstChart κ g) p :=
  charP_of_injective_algebraMap (Algebra.algebraMap κ (SubstChart κ g)).injective p

/-! ## The derivative in the chart variable -/

/-- The derivative in the chart variable u: the derivative `LaurentSeries.derivative κ` on
underlying Laurent series. -/
noncomputable def laurentDerivation : Derivation κ (SubstChart κ g) (SubstChart κ g) :=
  Derivation.mk'
    { toFun x := .ofLaurentSeries (LaurentSeries.derivative κ x.toLaurentSeries)
      map_add' x y := by ext; simp
      map_smul' c x := by ext; simp }
    fun x y ↦ by
      ext : 1
      simp only [toLaurentSeries_mul, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul,
        toLaurentSeries_add, toLaurentSeries_ofLaurentSeries, _root_.LaurentSeries.derivative_mul]
      ring

/-- The derivative in u is `LaurentSeries.derivative κ` on underlying Laurent series. -/
@[simp]
theorem laurentDerivation_apply (x : SubstChart κ g) :
    laurentDerivation g x = .ofLaurentSeries (LaurentSeries.derivative κ x.toLaurentSeries) :=
  rfl

/-- **The chain rule**: the derivative in u of f(g) is the derivative of `f`, taken at `g`, times g'
(`TauCeti.LaurentSeries.derivative_substAlgHom`). -/
theorem laurentDerivation_algebraMap (f : κ⸨X⸩) :
    laurentDerivation g (Algebra.algebraMap κ⸨X⸩ (SubstChart κ g) f) =
      Algebra.algebraMap κ⸨X⸩ (SubstChart κ g) (LaurentSeries.derivative κ f) *
        .ofLaurentSeries ((d⁄dX g : κ⟦X⟧) : κ⸨X⸩) := by
  ext
  rw [laurentDerivation_apply, toLaurentSeries_ofLaurentSeries, toLaurentSeries_algebraMap,
    derivative_substAlgHom, toLaurentSeries_mul, toLaurentSeries_algebraMap,
    toLaurentSeries_ofLaurentSeries, PowerSeries.coe_derivative]

/-- The derivative in u of the chart variable u is `1`. -/
theorem laurentDerivation_parameter : laurentDerivation g (parameter g) = 1 := by
  ext
  simp

/-- The derivative in u of the monomial c u ^ j is j c u ^ (j - 1). -/
theorem laurentDerivation_single (j : ℤ) (c : κ) :
    laurentDerivation g (.ofLaurentSeries (single j c)) =
      .ofLaurentSeries (single (j - 1) (j * c)) := by
  ext
  simp [zsmul_eq_mul]

/-! ## The derivative in u divided by g' -/

/-- The derivative in u divided by g', which extends the derivative of the base when g' is nonzero
(`LocalFieldReconstruction.SubstChart.derivation_algebraMap`). It is `0` when g' is. -/
noncomputable def derivation : Derivation κ (SubstChart κ g) (SubstChart κ g) :=
  (ofLaurentSeries ((d⁄dX g : κ⟦X⟧) : κ⸨X⸩) : SubstChart κ g)⁻¹ • laurentDerivation g

/-- The derivative in u divided by g' is the inverse of g' times the derivative in u. -/
@[simp]
theorem derivation_apply (x : SubstChart κ g) :
    derivation g x = (ofLaurentSeries ((d⁄dX g : κ⟦X⟧) : κ⸨X⸩))⁻¹ * laurentDerivation g x :=
  rfl

/-- When g' is nonzero, the derivative in u divided by g' extends the derivative of the base. -/
theorem derivation_algebraMap (hg' : d⁄dX g ≠ 0) (f : κ⸨X⸩) :
    derivation g (Algebra.algebraMap κ⸨X⸩ (SubstChart κ g) f) =
      Algebra.algebraMap κ⸨X⸩ (SubstChart κ g) (LaurentSeries.derivative κ f) := by
  have h : (ofLaurentSeries ((d⁄dX g : κ⟦X⟧) : κ⸨X⸩) : SubstChart κ g) ≠ 0 :=
    ofLaurentSeries_ne_zero ((map_ne_zero_iff _ ofPowerSeries_injective).mpr hg')
  rw [derivation_apply, laurentDerivation_algebraMap, mul_left_comm, inv_mul_cancel₀ h, mul_one]

/-- `LocalFieldReconstruction.SubstChart.derivation_algebraMap`, with the derivative of the base
written as `TauCeti.laurentSeriesAlgebraDerivation κ`: the hypothesis of the trace and norm lemmas
of `TauCeti/RingTheory/Derivation/Determinant.lean`. -/
theorem derivation_algebraMap' (hg' : d⁄dX g ≠ 0) (f : κ⸨X⸩) :
    derivation g (Algebra.algebraMap κ⸨X⸩ (SubstChart κ g) f) =
      Algebra.algebraMap κ⸨X⸩ (SubstChart κ g) (TauCeti.laurentSeriesAlgebraDerivation κ f) := by
  rw [TauCeti.laurentSeriesAlgebraDerivation_apply, derivation_algebraMap g hg']

/-- The derivative in u divided by g' sends the monomial c u ^ j to j c u ^ j w, where w is the
inverse of u g'. -/
theorem derivation_single (j : ℤ) (c : κ) :
    derivation g (.ofLaurentSeries (single j c)) =
      .ofLaurentSeries (single j ((j : κ) * c) * (single 1 1 * ((d⁄dX g : κ⟦X⟧) : κ⸨X⸩))⁻¹) := by
  have hX : (single 1 1 : κ⸨X⸩) ≠ 0 := single_ne_zero one_ne_zero
  have hj : single j ((j : κ) * c) = single (j - 1) ((j : κ) * c) * single 1 1 := by
    rw [single_mul_single, sub_add_cancel, mul_one]
  ext : 1
  rw [derivation_apply, laurentDerivation_single, toLaurentSeries_mul, toLaurentSeries_inv,
    toLaurentSeries_ofLaurentSeries, toLaurentSeries_ofLaurentSeries,
    toLaurentSeries_ofLaurentSeries, hj, mul_inv, mul_assoc, ← mul_assoc (single 1 1),
    mul_inv_cancel₀ hX, one_mul, mul_comm]

/-- The derivative in u divided by g' sends the chart variable u to the inverse of g'. -/
theorem derivation_parameter :
    derivation g (parameter g) = .ofLaurentSeries ((d⁄dX g : κ⟦X⟧) : κ⸨X⸩)⁻¹ := by
  rw [derivation_apply, laurentDerivation_parameter, mul_one]
  rfl

/-- In characteristic `p`, the derivative in u divided by g' kills `p`-th powers. -/
theorem derivation_pow_char (p : ℕ) [CharP κ p] (x : SubstChart κ g) :
    derivation g (x ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

/-! ## Separability forces g' to be nonzero -/

/-- If the chart is formally unramified over the base, then g' is nonzero: otherwise the derivative
in u vanishes on the base by the chain rule, hence everywhere
(`Derivation.eq_of_formallyUnramified`), whereas it sends u to `1`. -/
theorem derivative_ne_zero [Algebra.FormallyUnramified κ⸨X⸩ (SubstChart κ g)] : d⁄dX g ≠ 0 := by
  intro hg'
  have h : laurentDerivation g = 0 := Derivation.eq_of_formallyUnramified fun f ↦ by
    rw [laurentDerivation_algebraMap, hg', map_zero, ofLaurentSeries_zero, mul_zero,
      zero_apply]
  exact one_ne_zero ((laurentDerivation_parameter g).symm.trans congr($h (parameter g)))

/-- If the chart is separable over the base, then g' is nonzero. -/
theorem derivative_ne_zero_of_isSeparable [Algebra.IsSeparable κ⸨X⸩ (SubstChart κ g)] :
    d⁄dX g ≠ 0 :=
  haveI := Algebra.FormallyUnramified.of_isSeparable κ⸨X⸩ (SubstChart κ g)
  derivative_ne_zero g

/-- If g' vanishes, the chart is not separable over the base. -/
theorem not_isSeparable_of_derivative_eq_zero (h : d⁄dX g = 0) :
    ¬ Algebra.IsSeparable κ⸨X⸩ (SubstChart κ g) :=
  fun _ ↦ derivative_ne_zero_of_isSeparable g h

end Substitution

end SubstChart

end LocalFieldReconstruction
