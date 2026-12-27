module

public import Mathlib
public import TauCeti.RingTheory.LaurentSeries.Substitution.Coefficient
public import LocalFieldReconstruction.LaurentSeries.SubstChart

/-!
# The power basis of the substitution chart

Let `κ` be a field and `g : κ⟦X⟧` a nonzero power series with zero constant coefficient, of order e.
The substitution chart `LocalFieldReconstruction.SubstChart κ g` is the Laurent series field in a
variable u, seen as an algebra over the Laurent series field in a variable t through t ↦ g(u). This
file shows that 1, u, …, uᵉ⁻¹ is a basis of the chart over its base, so that the chart has degree e
over the base, and that the same powers of u form a basis of the power series ring in u over the
power series ring in t.

It follows that a power series in u acts on the chart by a matrix of power series in t. Its trace
and its norm down to the base are therefore power series in t, and the norm of a unit is a unit.
Since g(u) is uᵉ times a unit, taking norms shows that the norm of u has order 1 in t.

The chart is totally ramified over its base, with uniformizer u, and these are the properties of
such an extension of discretely valued fields: the uniformizer generates the ring of integers of the
extension over that of the base, and is a root of an Eisenstein polynomial
([Serre 1979, Chap. I, §6, Prop. 18][Serre1979]). There the extension is assumed finite, with
ramification index its degree; here the finiteness is part of what is proved, and the proof is a
direct computation with power series.

## Main definitions

* `LocalFieldReconstruction.SubstChart.basis g`: the basis 1, u, …, uᵉ⁻¹ of the chart over its base.
* `LocalFieldReconstruction.SubstChart.powerBasis g`: the same basis, as a `PowerBasis`.

## Main statements

* `LocalFieldReconstruction.SubstChart.exists_eq_sum_substAlgHom_mul_X_pow`,
  `LocalFieldReconstruction.SubstChart.existsUnique_eq_sum_substAlgHom_mul_X_pow`: a power series in
  u is a combination of 1, u, …, uᵉ⁻¹ with unique coefficients power series in t.
* `LocalFieldReconstruction.SubstChart.sum_substAlgHom_mul_X_pow_eq_zero`: the powers 1, u, …, uᵉ⁻¹
  are linearly independent over the base.
* `LocalFieldReconstruction.SubstChart.basis_repr_eq`: the coordinates of an element of the chart
  are the coefficients of any expansion of it in 1, u, …, uᵉ⁻¹.
* `LocalFieldReconstruction.SubstChart.finrank_eq`: the chart has degree e over its base.
* `LocalFieldReconstruction.SubstChart.leftMulMatrix_mem_range`: a power series in u acts by a
  matrix of power series in t.
* `LocalFieldReconstruction.SubstChart.exists_trace_eq_coe`,
  `LocalFieldReconstruction.SubstChart.exists_norm_eq_coe`,
  `LocalFieldReconstruction.SubstChart.exists_isUnit_norm_eq_coe`: the trace and the norm of a power
  series are power series, and the norm of a unit is a unit.
* `LocalFieldReconstruction.SubstChart.order_norm_parameter`: the norm of u has order 1.

## Implementation notes

* The coordinates of a power series h come from iterating the division with remainder by `g`: h is
  the sum of a remainder r₀ and of `g` times a quotient h₁, this h₁ is the sum of a remainder r₁ and
  of `g` times a quotient h₂, and so on, where every remainder is a polynomial of degree less than
  e. This is **Weierstrass division** (`PowerSeries.exists_isWeierstrassDivision`), which over a
  field only takes the inversion of a unit. The i-th coordinate is the power series in t whose
  coefficient at tʲ is that of uⁱ in rⱼ. Let D(h) be the difference of h and the expansion with
  these coordinates. Then D(h) is `g` times D(h₁), so every power of `g` divides D(h), which is
  therefore zero. No partial sum and no convergence is involved.
* That the trace of a power series is a power series is read off from its coordinates being power
  series. Neither the integrality of the trace of an integral element nor the different is used.
* The coordinates are substituted by `TauCeti.LaurentSeries.substAlgHom`, on Laurent series, since
  this is how the base acts on the chart. On a power series it is `PowerSeries.subst`, by
  `TauCeti.LaurentSeries.substAlgHom_coe`.
* That a Laurent series is a power series is stated either as an equality with the cast of some
  `q : κ⟦X⟧`, or as membership in the range of that cast, which is `HahnSeries.ofPowerSeries ℤ κ`.
  `TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff` turns the latter into the vanishing of the
  coefficients at negative exponents.
* There is no `Module.Free` instance here: the base is a field, so `Module.Free.of_divisionRing`
  applies.

## References

* [Serre1979] J.-P. Serre, *Local Fields*, translated by M. J. Greenberg, Graduate Texts in
  Mathematics **67**, Springer, New York (1979).
-/

@[expose] public section

open HahnSeries PowerSeries TauCeti.LaurentSeries
open scoped LaurentSeries PowerSeries

namespace LocalFieldReconstruction

namespace SubstChart

variable {κ : Type*} [Field κ] (g : κ⟦X⟧) [Fact (PowerSeries.constantCoeff g = 0)] [Fact (g ≠ 0)]

/-! ## Expansion in powers of u -/

omit [Fact (PowerSeries.constantCoeff g = 0)] in
/-- Division with remainder by `g`: a power series is the sum of its terms of degree less than the
order of `g` and of a multiple of `g`. This is Weierstrass division,
`PowerSeries.exists_isWeierstrassDivision`, over a field. -/
private theorem exists_eq_sum_coeff_add_mul (h : κ⟦X⟧) :
    ∃ h' : κ⟦X⟧, h =
      ∑ i : Fin g.order.toNat, PowerSeries.C (PowerSeries.coeff i h) * X ^ (i : ℕ) + g * h' := by
  have hdvd : g ∣ X ^ g.order.toNat :=
    (dvd_of_eq X_pow_order_mul_divXPowOrder.symm).trans
      ((isUnit_divided_by_X_pow_order Fact.out).mul_right_dvd.mpr dvd_rfl)
  have hrem : X ^ g.order.toNat ∣
      h - ∑ i : Fin g.order.toNat, PowerSeries.C (PowerSeries.coeff i h) * X ^ (i : ℕ) :=
    X_pow_dvd_iff.mpr fun m hm ↦ by
      rw [map_sub, map_sum, Fintype.sum_eq_single ⟨m, hm⟩ fun i hi ↦ ?_, coeff_C_mul_X_pow,
        ite_eq_left rfl, sub_self]
      rw [coeff_C_mul_X_pow, ite_eq_right fun h ↦ hi (Fin.ext h.symm)]
  obtain ⟨h', hh'⟩ := hdvd.trans hrem
  exact ⟨h', by rw [← hh', add_sub_cancel]⟩

/-- The expansion of a power series in u in the powers 1, u, …, uᵉ⁻¹, where e is the order of `g`,
with power series in g(u) as coefficients: the statement inside `κ⟦X⟧`. -/
private theorem exists_eq_sum_subst_mul_X_pow (h : κ⟦X⟧) :
    ∃ q : Fin g.order.toNat → κ⟦X⟧, h = ∑ i, (q i).subst g * X ^ (i : ℕ) := by
  choose next hnext using exists_eq_sum_coeff_add_mul g
  let q (h : κ⟦X⟧) (i : Fin g.order.toNat) : κ⟦X⟧ :=
    PowerSeries.mk fun j ↦ PowerSeries.coeff i (next^[j] h)
  have hs : PowerSeries.HasSubst g := .of_constantCoeff_zero' Fact.out
  have hq (h i) : q h i = PowerSeries.C (PowerSeries.coeff i h) + X * q (next h) i := by
    ext j
    cases j <;> simp [q, PowerSeries.coeff_succ_X_mul]
  have hsubst (h i) : (q h i).subst g =
      PowerSeries.C (PowerSeries.coeff i h) + g * (q (next h) i).subst g := by
    rw [hq, subst_add hs, subst_mul hs, subst_X hs, subst_C]
    -- `subst_C` ends in `MvPowerSeries.C`, which `PowerSeries.C` is by definition
    rfl
  -- one step multiplies the error by `g`
  have hstep (h) : h - ∑ i, (q h i).subst g * X ^ (i : ℕ) =
      g * (next h - ∑ i, (q (next h) i).subst g * X ^ (i : ℕ)) := by
    simp only [hsubst h, add_mul, Finset.sum_add_distrib, mul_sub, Finset.mul_sum, mul_assoc]
    linear_combination hnext h
  have hpow (J : ℕ) : ∀ h, g ^ J ∣ h - ∑ i, (q h i).subst g * X ^ (i : ℕ) := by
    induction J with
    | zero => simp
    | succ J ih =>
      intro h
      rw [hstep, pow_succ']
      exact mul_dvd_mul_left g (ih _)
  refine ⟨q h, sub_eq_zero.mp (PowerSeries.ext fun n ↦ ?_)⟩
  have hX : X ^ (n + 1) ∣ g ^ (n + 1) := pow_dvd_pow_of_dvd (X_dvd_iff.mpr Fact.out) _
  exact X_pow_dvd_iff.mp (hX.trans (hpow (n + 1) h)) n n.lt_succ_self

/-- Every power series in u is a combination of 1, u, …, uᵉ⁻¹, where e is the order of `g`, with
power series in g(u) as coefficients; compare ([Serre 1979, Chap. I, §6, Prop. 18][Serre1979]). -/
theorem exists_eq_sum_substAlgHom_mul_X_pow (h : κ⟦X⟧) :
    ∃ q : Fin g.order.toNat → κ⟦X⟧, (h : κ⸨X⸩) =
      ∑ i, substAlgHom (φ := g) Fact.out Fact.out ((q i : κ⟦X⟧) : κ⸨X⸩) * single (i : ℤ) 1 := by
  obtain ⟨q, hq⟩ := exists_eq_sum_subst_mul_X_pow g h
  refine ⟨q, ?_⟩
  conv_lhs => rw [hq]
  simp only [TauCeti.LaurentSeries.substAlgHom_coe, map_sum, map_mul, ofPowerSeries_X_pow]

/-- A finite nonempty sum of nonzero Laurent series of distinct orders is nonzero: its coefficient
at the least of the orders is that of a single term. -/
private theorem sum_ne_zero_of_injOn_order {ι : Type*} {s : Finset ι} {f : ι → κ⸨X⸩}
    (hs : s.Nonempty) (hf : ∀ i ∈ s, f i ≠ 0) (hord : Set.InjOn (fun i ↦ (f i).order) s) :
    ∑ i ∈ s, f i ≠ 0 := by
  obtain ⟨k, hk, hmin⟩ := s.exists_min_image (fun i ↦ (f i).order) hs
  intro h
  refine hf k hk (coeff_order_eq_zero.mp ?_)
  have hcoeff : (∑ i ∈ s, f i).coeff (f k).order = (f k).coeff (f k).order := by
    rw [HahnSeries.coeff_sum]
    exact Finset.sum_eq_single_of_mem k hk fun i hi hik ↦ coeff_eq_zero_of_lt_order <|
      (hmin i hi).lt_of_ne fun h ↦ hik (hord hi hk h.symm)
  rw [← hcoeff, h, coeff_zero]

/-- The powers 1, u, …, uᵉ⁻¹, where e is the order of `g`, are linearly independent over the Laurent
series in t: the orders in u of the nonzero terms of a combination are distinct, as they are
distinct modulo e. -/
theorem sum_substAlgHom_mul_X_pow_eq_zero {φ : Fin g.order.toNat → κ⸨X⸩}
    (h : ∑ i, substAlgHom (φ := g) Fact.out Fact.out (φ i) * single (i : ℤ) 1 = 0) : φ = 0 := by
  classical
  by_contra hφ
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hφ
  have hι {i} (hi : φ i ≠ 0) : substAlgHom (φ := g) Fact.out Fact.out (φ i) ≠ 0 :=
    (map_ne_zero _).mpr hi
  have hX (i : Fin g.order.toNat) : (single (i : ℤ) 1 : κ⸨X⸩) ≠ 0 := single_ne_zero one_ne_zero
  refine sum_ne_zero_of_injOn_order (s := {i | φ i ≠ 0})
    (f := fun i ↦ substAlgHom (φ := g) Fact.out Fact.out (φ i) * single (i : ℤ) 1)
    ⟨k, by simpa using hk⟩ (fun i hi ↦ mul_ne_zero (hι (by simpa using hi)) (hX i)) ?_ ?_
  · -- the order of the `i`-th term is congruent to `i` modulo the order of `g`
    intro i hi j hj hij
    have hi' : φ i ≠ 0 := by simpa using hi
    have hj' : φ j ≠ 0 := by simpa using hj
    dsimp only at hij
    rw [HahnSeries.order_mul (hι hi') (hX i), HahnSeries.order_mul (hι hj') (hX j),
      order_substAlgHom, order_substAlgHom, order_single one_ne_zero, order_single one_ne_zero]
      at hij
    have hmod := congr($hij % (g.order.toNat : ℤ))
    rw [Int.mul_add_emod_self_left, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega)
      (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hmod
    exact Fin.ext (by exact_mod_cast hmod)
  · rw [Finset.sum_filter_of_ne, h]
    intro i _ hi hφi
    exact hi (by rw [hφi, map_zero, zero_mul])

/-- The powers 1, u, …, uᵉ⁻¹, where e is the order of `g`, form a basis of the power series ring in
u over the power series ring in t: every power series in u is a combination of them with unique
coefficients power series in t; compare ([Serre 1979, Chap. I, §6, Prop. 18][Serre1979]). -/
theorem existsUnique_eq_sum_substAlgHom_mul_X_pow (h : κ⟦X⟧) :
    ∃! q : Fin g.order.toNat → κ⟦X⟧, (h : κ⸨X⸩) =
      ∑ i, substAlgHom (φ := g) Fact.out Fact.out ((q i : κ⟦X⟧) : κ⸨X⸩) * single (i : ℤ) 1 := by
  obtain ⟨q, hq⟩ := exists_eq_sum_substAlgHom_mul_X_pow g h
  refine ⟨q, hq, fun q' hq' ↦ funext fun i ↦ ?_⟩
  have hsub := sum_substAlgHom_mul_X_pow_eq_zero g
    (φ := fun i ↦ ((q' i : κ⟦X⟧) : κ⸨X⸩) - ((q i : κ⟦X⟧) : κ⸨X⸩)) <| by
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
      rw [← hq, ← hq', sub_self]
  exact ofPowerSeries_injective (sub_eq_zero.mp congr($hsub i))

/-! ## The basis -/

/-- The underlying Laurent series of a combination of 1, u, …, uᵉ⁻¹, where e is the order of `g`. -/
theorem toLaurentSeries_sum_smul_parameter_pow (φ : Fin g.order.toNat → κ⸨X⸩) :
    (∑ i, φ i • parameter g ^ (i : ℕ)).toLaurentSeries =
      ∑ i, substAlgHom (φ := g) Fact.out Fact.out (φ i) * single (i : ℤ) 1 := by
  rw [← ringEquivLaurentSeries_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ringEquivLaurentSeries_apply, Algebra.smul_def, toLaurentSeries_mul,
    toLaurentSeries_algebraMap, toLaurentSeries_pow, toLaurentSeries_parameter, single_pow,
    one_pow, nsmul_one]

/-- The powers 1, u, …, uᵉ⁻¹, where e is the order of `g`, are linearly independent in the chart. -/
theorem linearIndependent_parameter_pow :
    LinearIndependent κ⸨X⸩ fun i : Fin g.order.toNat ↦ parameter g ^ (i : ℕ) :=
  Fintype.linearIndependent_iff.mpr fun φ hφ ↦ congrFun <|
    sum_substAlgHom_mul_X_pow_eq_zero g <| by
      rw [← toLaurentSeries_sum_smul_parameter_pow, hφ, toLaurentSeries_zero]

/-- The span of 1, u, …, uᵉ⁻¹, where e is the order of `g`, contains the power series in u. -/
private theorem ofLaurentSeries_coe_mem_span (h : κ⟦X⟧) :
    ofLaurentSeries (h : κ⸨X⸩) ∈
      Submodule.span κ⸨X⸩ (Set.range fun i : Fin g.order.toNat ↦ parameter g ^ (i : ℕ)) := by
  obtain ⟨q, hq⟩ := exists_eq_sum_substAlgHom_mul_X_pow g h
  exact (Submodule.mem_span_range_iff_exists_fun κ⸨X⸩).mpr
    ⟨fun i ↦ q i, SubstChart.ext ((toLaurentSeries_sum_smul_parameter_pow g _).trans hq.symm)⟩

/-- The powers 1, u, …, uᵉ⁻¹, where e is the order of `g`, span the chart: a power of t clears the
pole of any element. -/
theorem top_le_span_parameter_pow :
    ⊤ ≤ Submodule.span κ⸨X⸩
      (Set.range fun i : Fin g.order.toNat ↦ parameter g ^ (i : ℕ)) := by
  rintro x -
  rcases eq_or_ne x 0 with rfl | hx
  · exact Submodule.zero_mem _
  have hx' : x.toLaurentSeries ≠ 0 := fun h ↦ hx (SubstChart.ext h)
  have he := PowerSeries.toNat_order_ne_zero (φ := g) Fact.out Fact.out
  -- multiply by a power of t large enough to clear the pole of `x`
  let N := (-x.toLaurentSeries.order).toNat
  have ht : (single 1 1 : κ⸨X⸩) ^ N ≠ 0 := pow_ne_zero N (single_ne_zero one_ne_zero)
  have hord : 0 ≤ ((single 1 1 : κ⸨X⸩) ^ N • x).toLaurentSeries.order := by
    rw [Algebra.smul_def, toLaurentSeries_mul, HahnSeries.order_mul _ hx',
      order_toLaurentSeries_algebraMap, HahnSeries.order_pow, order_single one_ne_zero,
      nsmul_one]
    · have : (N : ℤ) ≤ g.order.toNat * N := by
        exact_mod_cast Nat.le_mul_of_pos_left N (Nat.pos_of_ne_zero he)
      omega
    · rw [toLaurentSeries_algebraMap]
      exact (map_ne_zero _).mpr ht
  obtain ⟨h, hh⟩ := TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mpr fun n hn ↦
    coeff_eq_zero_of_lt_order (hn.trans_le hord)
  rw [← Submodule.smul_mem_iff _ ht, ← ofLaurentSeries_toLaurentSeries (_ • x), ← hh]
  exact ofLaurentSeries_coe_mem_span g h

/-- The basis 1, u, …, uᵉ⁻¹ of the chart over its base, where e is the order of `g`. -/
noncomputable def basis : Module.Basis (Fin g.order.toNat) κ⸨X⸩ (SubstChart κ g) :=
  .mk (linearIndependent_parameter_pow g) (top_le_span_parameter_pow g)

/-- The `i`-th vector of the basis is the `i`-th power of u. -/
@[simp]
theorem basis_apply (i : Fin g.order.toNat) : basis g i = parameter g ^ (i : ℕ) :=
  Module.Basis.mk_apply _ _ i

/-- Any expansion of an element of the chart in 1, u, …, uᵉ⁻¹, where e is the order of `g`, has the
coordinates of the element as coefficients. -/
theorem basis_repr_eq (x : SubstChart κ g) (φ : Fin g.order.toNat → κ⸨X⸩)
    (hx : x.toLaurentSeries =
      ∑ i, substAlgHom (φ := g) Fact.out Fact.out (φ i) * single (i : ℤ) 1) :
    (basis g).repr x = φ := by
  have h : x = ∑ i, φ i • basis g i := SubstChart.ext <| by
    simp only [hx, basis_apply, toLaurentSeries_sum_smul_parameter_pow]
  rw [h, Module.Basis.repr_sum_self]

/-- The chart is finite over its base. -/
instance moduleFinite : Module.Finite κ⸨X⸩ (SubstChart κ g) := .of_basis (basis g)

/-- The degree of the chart over its base is the order of `g`. -/
theorem finrank_eq : Module.finrank κ⸨X⸩ (SubstChart κ g) = g.order.toNat := by
  rw [Module.finrank_eq_card_basis (basis g), Fintype.card_fin]

/-- The basis 1, u, …, uᵉ⁻¹ of the chart over its base, where e is the order of `g`, as a
`PowerBasis` with generator u. -/
@[simps gen dim]
noncomputable def powerBasis : PowerBasis κ⸨X⸩ (SubstChart κ g) where
  gen := parameter g
  dim := g.order.toNat
  basis := basis g
  basis_eq_pow := basis_apply g

/-! ## Traces and norms of power series -/

/-- The coordinates of a power series in u are power series in t. -/
theorem repr_mem_range (h : κ⟦X⟧) (i : Fin g.order.toNat) :
    (basis g).repr (.ofLaurentSeries (h : κ⸨X⸩)) i ∈ Set.range (HahnSeries.ofPowerSeries ℤ κ) := by
  obtain ⟨q, hq⟩ := exists_eq_sum_substAlgHom_mul_X_pow g h
  rw [basis_repr_eq g (.ofLaurentSeries (h : κ⸨X⸩)) (fun i ↦ q i) hq]
  exact ⟨q i, rfl⟩

/-- The matrix of the multiplication by a power series in u has power series in t as entries. -/
theorem leftMulMatrix_mem_range (h : κ⟦X⟧) (i j : Fin g.order.toNat) :
    Algebra.leftMulMatrix (basis g) (.ofLaurentSeries (h : κ⸨X⸩)) i j ∈
      Set.range (HahnSeries.ofPowerSeries ℤ κ) := by
  have hmul : ofLaurentSeries (h : κ⸨X⸩) * basis g j =
      ofLaurentSeries ((h * X ^ (j : ℕ) : κ⟦X⟧) : κ⸨X⸩) := SubstChart.ext <| by
    rw [basis_apply, toLaurentSeries_mul, toLaurentSeries_pow, toLaurentSeries_parameter,
      toLaurentSeries_ofLaurentSeries, toLaurentSeries_ofLaurentSeries, map_mul, map_pow,
      PowerSeries.coe_X]
  rw [Algebra.leftMulMatrix_eq_repr_mul, hmul]
  exact repr_mem_range g _ i

/-- The trace of a power series in u is a power series in t. -/
theorem exists_trace_eq_coe (h : κ⟦X⟧) :
    ∃ q : κ⟦X⟧, Algebra.trace κ⸨X⸩ (SubstChart κ g) (.ofLaurentSeries (h : κ⸨X⸩)) = q := by
  choose M hM using leftMulMatrix_mem_range g h
  refine ⟨∑ i, M i i, ?_⟩
  rw [Algebra.trace_eq_matrix_trace (basis g), Matrix.trace, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (hM i i).symm

/-- The norm of a power series in u is a power series in t. -/
theorem exists_norm_eq_coe (h : κ⟦X⟧) :
    ∃ q : κ⟦X⟧, Algebra.norm κ⸨X⸩ (.ofLaurentSeries (h : κ⸨X⸩) : SubstChart κ g) = q := by
  choose M hM using leftMulMatrix_mem_range g h
  refine ⟨(Matrix.of M).det, ?_⟩
  rw [Algebra.norm_eq_matrix_det (basis g), RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j ↦ (hM i j).symm)

/-- The norm of a unit of the power series ring in u is a unit of the power series ring in t. -/
theorem exists_isUnit_norm_eq_coe {h : κ⟦X⟧} (hu : IsUnit h) :
    ∃ q : κ⟦X⟧, IsUnit q ∧
      Algebra.norm κ⸨X⸩ (.ofLaurentSeries (h : κ⸨X⸩) : SubstChart κ g) = q := by
  obtain ⟨h', hh'⟩ := hu.exists_right_inv
  obtain ⟨q, hq⟩ := exists_norm_eq_coe g h
  obtain ⟨q', hq'⟩ := exists_norm_eq_coe g h'
  refine ⟨q, .of_mul_eq_one q' (ofPowerSeries_injective (Γ := ℤ) ?_), hq⟩
  rw [map_mul, ← hq, ← hq', ← map_mul, map_one, ← map_one (Algebra.norm κ⸨X⸩ (S := SubstChart κ g))]
  refine congrArg _ (SubstChart.ext ?_)
  rw [toLaurentSeries_mul, toLaurentSeries_ofLaurentSeries, toLaurentSeries_ofLaurentSeries,
    ← map_mul, hh', map_one, toLaurentSeries_one]

/-- The norm of the chart variable u has order 1 in t, so it is a uniformizer of the base. Up to
sign it is the constant coefficient of the characteristic polynomial of u, which is an Eisenstein
polynomial ([Serre 1979, Chap. I, §6, Prop. 18][Serre1979]). -/
theorem order_norm_parameter : (Algebra.norm κ⸨X⸩ (parameter g)).order = 1 := by
  have he := PowerSeries.toNat_order_ne_zero (φ := g) Fact.out Fact.out
  -- t = u ^ e ε, with e the order of `g` and ε a unit
  have ht : Algebra.algebraMap κ⸨X⸩ (SubstChart κ g) (single 1 1) =
      parameter g ^ g.order.toNat * ofLaurentSeries (divXPowOrder g : κ⸨X⸩) := SubstChart.ext <| by
    rw [toLaurentSeries_algebraMap, substAlgHom_single_one, toLaurentSeries_mul,
      toLaurentSeries_pow, toLaurentSeries_parameter, toLaurentSeries_ofLaurentSeries,
      ← PowerSeries.coe_X, ← map_pow, ← map_mul, X_pow_order_mul_divXPowOrder]
  obtain ⟨q, hqu, hq⟩ :=
    exists_isUnit_norm_eq_coe g (isUnit_divided_by_X_pow_order (f := g) Fact.out)
  have hnorm := congr((Algebra.norm κ⸨X⸩ $ht).order)
  rw [Algebra.norm_algebraMap_of_basis (basis g), Fintype.card_fin, map_mul, map_pow, hq,
    HahnSeries.order_mul (pow_ne_zero _ (Algebra.norm_ne_zero_iff.mpr (parameter_ne_zero g)))
      ((map_ne_zero_iff _ ofPowerSeries_injective).mpr hqu.ne_zero),
    HahnSeries.order_pow, HahnSeries.order_pow, order_single one_ne_zero, PowerSeries.order_coe,
    order_zero_of_isUnit hqu, ENat.toNat_zero, Nat.cast_zero, add_zero] at hnorm
  exact (nsmul_right_injective he hnorm).symm

end SubstChart

end LocalFieldReconstruction
