module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.RamificationIdeal.ExplicitIdeal

/-!
# Automorphisms of Abrashkin's algebra preserving the explicit ideals

Let `p` be a prime and `k` a finite field with `p ^ N0` elements, `hN : Nat.card k = p ^ N0`. This
file studies the `ℤ_[p]`-algebra automorphisms `f` of Abrashkin's algebra `magnusAlgebra p N0` that
preserve its augmentation filtration and, modulo `filtration 3`, the explicit ideals
`explicitIdeal hN v` for `0 < v`: the hypothesis `PreservesExplicitIdeals hN f`, the compatibility
with the ramification filtration of ([Abrashkin 2010, §5][Abrashkin2010]). The extension of scalars
`baseChange hN f.toAlgHom` of such an `f` to `𝕎 k` is read in the generators `D hN a n`, through the
coefficients `dCoeff hN w`: the coefficient at the letter `DLetter.mk b m` of the image of
`D hN a 0` is `magnusArray hN f a b m`, and its residue in `k` is `residueArray hN f a b m`, the
coefficient of `D hN b m` in the image of `D hN a 0` ([Abrashkin 2010, §2.3][Abrashkin2010]).

The ideals of the word series over `𝕎 k` used here are cut out by conditions on these coefficients:
`dCoeffIdeal hN e hsuf` asks the coefficient at each word `w` to lie in `WittVector.wittKer p k n`
for every `n` with `n ≤ e w`. The ideal `linearIdeal hN w`, for a natural number `w`, asks the
constant coefficient and the coefficient at `DLetter.zero` to vanish and the coefficient at
`DLetter.mk b n` to lie in `WittVector.wittKer p k (powIndex w b)`, where `powIndex w b` is the
least `t` with `w ≤ p ^ t * b`. For `0 < w` it contains the extension of scalars of
`explicitIdeal hN w ⊔ filtration 2` ([Abrashkin 2010, Prop. 4.2][Abrashkin2010]), hence the image of
`D hN a n` when `w` is `a`. This gives the triangularity of the arrays:
`residueArray hN f a b m = 0` for `b < a`.

## Main definitions

* `LocalFieldReconstruction.dCoeffIdeal hN e hsuf`: the ideal of the series whose coefficient at
  each word `w` in the letters `DLetter p N0` lies in `WittVector.wittKer p k n` for `n ≤ e w`.
* `LocalFieldReconstruction.powIndex x b`, `LocalFieldReconstruction.linearIdeal hN w`: the least
  `t` with `x ≤ p ^ t * b`, and the ideal of the series that are linear combinations of the
  generators `D hN b n` with coefficients divisible by `p ^ powIndex w b`, modulo `filtration 2`.
* `LocalFieldReconstruction.PreservesExplicitIdeals hN f`: `f` preserves the augmentation filtration
  and the ideals `explicitIdeal hN v ⊔ filtration 3` for `0 < v`.
* `LocalFieldReconstruction.magnusArray hN f a b m`,
  `LocalFieldReconstruction.residueArray hN f a b m`, `LocalFieldReconstruction.residueMatrix hN f`:
  the coefficients of the image of `D hN a 0`, their residues in `k`, and the array of the residues
  at `m = 0` indexed by natural numbers.

## Main statements

* `LocalFieldReconstruction.extendIdeal_sup`, `LocalFieldReconstruction.extendIdeal_filtration`: the
  extension of scalars commutes with `⊔` and keeps `filtration n`.
* `LocalFieldReconstruction.extendIdeal_explicitIdeal_sup_le`: the extension of scalars of
  `explicitIdeal hN v ⊔ filtration n` lies, modulo every level ideal of level `3`, in each two-sided
  ideal stable under the Frobenius that contains `filtration n` and the `explicitGen hN γ` for
  `v ≤ γ`.
* `LocalFieldReconstruction.extendIdeal_explicitIdeal_sup_two_le_linearIdeal`: the extension of
  scalars of `explicitIdeal hN w ⊔ filtration 2` lies in `linearIdeal hN w`.
* `LocalFieldReconstruction.dCoeff_baseChange_D`: the coefficients of the image of `D hN a n` are
  the Frobenius twists of those of the image of `D hN a 0`.
* `LocalFieldReconstruction.magnusArray_mem_wittKer`,
  `LocalFieldReconstruction.residueArray_eq_zero_of_lt`,
  `LocalFieldReconstruction.dCoeff_zero_baseChange_D`: triangularity, and the image of `D hN a n`
  has coefficient `0` at the letter `DLetter.zero`.

## Implementation notes

* `f` is an algebra automorphism of `magnusAlgebra p N0`, extended to the series over `𝕎 k` by
  `baseChange`. No continuity of `f` is assumed.
* The paper asks `f` to preserve the images modulo `filtration 3` of the ideals of the ramification
  filtration, which are those of the explicit ideals by its Theorem B. That theorem is not used
  here: `PreservesExplicitIdeals` is stated on the explicit ideals, only for `0 < v`, and only the
  inclusions are asked.
* The arrays are the coefficients of the image of `D hN a 0`, as in the paper, which also reads them
  on the image of `explicitGen hN a` divided by `a` ([Abrashkin 2010, §5.3][Abrashkin2010]): the two
  are congruent modulo `filtration 2`, which the extension of scalars of `f` preserves.
* The index `m` lies in `ZMod N0`, as the paper reads it modulo `N0`: the paper's coefficient with
  third index `-m` modulo `N0`, for a natural number `m`, is `residueArray hN f a b (-m)`.
  `residueMatrix hN f` is indexed by natural numbers and vanishes when `p` divides an index, the
  paper's convention ([Abrashkin 2010, §5.3][Abrashkin2010]): the paper's coefficient with indices
  `1`, `1`, `0` is `residueMatrix hN f 1 1`, and no element `1` of `PrimeToPNat p` is declared.
* No topology is put on the series over `𝕎 k`. Where the paper uses that an ideal of them is closed,
  `extendIdeal_explicitIdeal_sup_le` gives membership modulo every level ideal instead, which for an
  ideal cut out by conditions on coefficients is membership (`mem_dCoeffIdeal_of_forall_mem_sup`).

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

namespace LocalFieldReconstruction

open TauCeti (WordSeries)
open TauCeti.WordSeries

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕎" => WittVector p

variable {k : Type*} [Field k] [Finite k] [CharP k p] {N0 : ℕ} (hN : Nat.card k = p ^ N0)

/-! ## Extension of scalars, suprema and the filtration -/

/-- The extension of coefficients of an element of `𝔞` lies in the extension of scalars of `𝔞`. -/
theorem extendCoeff_mem_extendIdeal {ι : Type*} {𝔞 : Ideal (WordSeries ι ℤ_[p])}
    {a : WordSeries ι ℤ_[p]} (ha : a ∈ 𝔞) : extendCoeff ι (𝕎 k) a ∈ extendIdeal hN 𝔞 := by
  rwa [← Ideal.mem_comap, comap_extendCoeff_extendIdeal]

/-- The extension of scalars of a supremum of two ideals is the supremum of their extensions. -/
theorem extendIdeal_sup {ι : Type*} (𝔞 𝔟 : Ideal (WordSeries ι ℤ_[p])) :
    extendIdeal hN (𝔞 ⊔ 𝔟) = extendIdeal hN 𝔞 ⊔ extendIdeal hN 𝔟 := by
  refine le_antisymm (fun g hg ↦ ?_)
    (sup_le (extendIdeal_mono hN le_sup_left) (extendIdeal_mono hN le_sup_right))
  choose a ha b hb hab using fun r ↦ Submodule.mem_sup.1 (hg r)
  rw [← sum_C_mul_extendCoeff_component hN g]
  simp only [← hab, map_add, mul_add, Finset.sum_add_distrib]
  exact add_mem
    (Ideal.mem_sup_left (sum_mem fun r _ ↦
      Ideal.mul_mem_left _ _ (extendCoeff_mem_extendIdeal hN (ha r))))
    (Ideal.mem_sup_right (sum_mem fun r _ ↦
      Ideal.mul_mem_left _ _ (extendCoeff_mem_extendIdeal hN (hb r))))

/-- The extension of scalars of `filtration n` is `filtration n`. -/
theorem extendIdeal_filtration {ι : Type*} (n : ℕ) :
    extendIdeal hN (filtration (ι := ι) (R := ℤ_[p]) n) = filtration n := by
  refine le_antisymm (fun g hg ↦ ?_) (filtration_le_extendIdeal hN le_rfl)
  rw [← sum_C_mul_extendCoeff_component hN g]
  exact sum_mem fun r _ ↦ Ideal.mul_mem_left _ _ (map_mem_filtration _ (hg r))

/-! ## Coefficients in the generators -/

/-- A Witt vector lying in `WittVector.wittKer p R n` for every `n` is zero. -/
private theorem eq_zero_of_forall_mem_wittKer {R : Type*} [CommRing R] {x : 𝕎 R}
    (h : ∀ n, x ∈ WittVector.wittKer p R n) : x = 0 := by
  have hx : x ∈ ⨅ n, WittVector.wittKer p R n := (Submodule.mem_iInf _).2 h
  rwa [WittVector.iInf_wittKer, Submodule.mem_bot] at hx

/-- Every Witt vector lies in `WittVector.wittKer p R n` when `n` is at most `0` in `ℕ∞`. -/
private theorem mem_wittKer_of_natCast_le_zero {R : Type*} [CommRing R] {n : ℕ}
    (hn : (n : ℕ∞) ≤ 0) (x : 𝕎 R) : x ∈ WittVector.wittKer p R n := by
  obtain rfl : n = 0 := Nat.cast_eq_zero.1 (nonpos_iff_eq_zero.1 hn)
  rw [WittVector.wittKer_zero]
  exact Submodule.mem_top

/-- The coefficients of `0` vanish. -/
theorem dCoeff_zero (w : FreeMonoid (DLetter p N0)) : dCoeff hN w 0 = 0 := by
  rw [dCoeff, map_zero, coeff_zero]

/-- The coefficients are additive. -/
theorem dCoeff_add (w : FreeMonoid (DLetter p N0)) (g h : WordSeries (MagnusLetter p N0) (𝕎 k)) :
    dCoeff hN w (g + h) = dCoeff hN w g + dCoeff hN w h := by
  rw [dCoeff, map_add, coeff_add]
  rfl

/-- The coefficients of `-g` are the negatives of those of `g`. -/
theorem dCoeff_neg (w : FreeMonoid (DLetter p N0)) (g : WordSeries (MagnusLetter p N0) (𝕎 k)) :
    dCoeff hN w (-g) = -dCoeff hN w g := by
  rw [dCoeff, map_neg, coeff_neg]
  rfl

/-- The coefficients of a difference are the differences of the coefficients. -/
theorem dCoeff_sub (w : FreeMonoid (DLetter p N0)) (g h : WordSeries (MagnusLetter p N0) (𝕎 k)) :
    dCoeff hN w (g - h) = dCoeff hN w g - dCoeff hN w h := by
  rw [dCoeff, map_sub, coeff_sub]
  rfl

/-- The coefficients of a finite sum are the sums of the coefficients. -/
theorem dCoeff_finset_sum {α : Type*} (w : FreeMonoid (DLetter p N0)) (s : Finset α)
    (g : α → WordSeries (MagnusLetter p N0) (𝕎 k)) :
    dCoeff hN w (∑ i ∈ s, g i) = ∑ i ∈ s, dCoeff hN w (g i) := by
  rw [dCoeff, map_sum, coeff_sum]
  rfl

/-- The coefficients of `C x * g` are `x` times those of `g`. -/
theorem dCoeff_C_mul (w : FreeMonoid (DLetter p N0)) (x : 𝕎 k)
    (g : WordSeries (MagnusLetter p N0) (𝕎 k)) : dCoeff hN w (C x * g) = x * dCoeff hN w g := by
  rw [dCoeff, map_mul, dEquiv_symm_C, coeff_C_mul]
  rfl

open Classical in
/-- The coefficient of the generator `D hN a n` is `1` at the letter `DLetter.mk a n` and `0` at
every other word. -/
theorem dCoeff_D (w : FreeMonoid (DLetter p N0)) (a : PrimeToPNat p) (n : ZMod N0) :
    dCoeff hN w (D hN a n) = if w = FreeMonoid.of (DLetter.mk a n) then 1 else 0 := by
  rw [dCoeff, dEquiv_symm_D, coeff_X]

/-- For series `g` and `h` with constant coefficient `0`, that is with `dCoeff hN 1 g = 0` and
`dCoeff hN 1 h = 0`, the coefficient of `g * h` at a word of two letters `x`, `y` is the product of
the coefficients of `g` at `x` and of `h` at `y`. -/
theorem dCoeff_of_mul_of_mul_of_dCoeff_one {g h : WordSeries (MagnusLetter p N0) (𝕎 k)}
    (hg : dCoeff hN 1 g = 0) (hh : dCoeff hN 1 h = 0) {x y : DLetter p N0} :
    dCoeff hN (FreeMonoid.of x * FreeMonoid.of y) (g * h) =
      dCoeff hN (FreeMonoid.of x) g * dCoeff hN (FreeMonoid.of y) h := by
  rw [dCoeff] at hg hh
  rw [dCoeff, map_mul, coeff_of_mul_of_mul, constantCoeff_apply, constantCoeff_apply, hg, hh,
    zero_mul, mul_zero, zero_add, add_zero]
  rfl

/-- If `g` lies in the level ideal of level `n` in the letters of level at most `c₀` modulo
`WittVector.wittKer p k M`, then its coefficient at a word `w` of length less than `n` in the
letters of `dLevel c₀` lies in `WittVector.wittKer p k M`. -/
theorem dCoeff_mem_wittKer_of_mem_levelIdeal {c₀ M n : ℕ}
    {g : WordSeries (MagnusLetter p N0) (𝕎 k)}
    (hg : g ∈ levelIdeal (levelLetters c₀) (WittVector.wittKer p k M) n)
    {w : FreeMonoid (DLetter p N0)} (hw : w.toList.length < n)
    (hS : ∀ x ∈ w.toList, x ∈ dLevel c₀) : dCoeff hN w g ∈ WittVector.wittKer p k M := by
  have h : (dEquiv hN).symm g ∈ levelIdeal (dLevel c₀) (WittVector.wittKer p k M) n := by
    rwa [← comap_dEquiv_levelIdeal hN, Ideal.mem_comap, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply]
  exact h w hw hS

/-! ## Ideals cut out by conditions on the coefficients -/

section CoeffIdeal

variable (e : FreeMonoid (DLetter p N0) → ℕ∞) (hsuf : ∀ u w, e (u * w) ≤ e w)

/-- The ideal of the word series `g` over `𝕎 k` whose coefficient `dCoeff hN w g` at each word `w`
in the letters `DLetter p N0` lies in `WittVector.wittKer p k n` for every `n` with `n ≤ e w`: the
coefficient vanishes when `e w = ⊤`, and is unrestricted when `e w = 0`. It is a left ideal as soon
as `e (u * w) ≤ e w` for all words `u` and `w`, the hypothesis `hsuf`. -/
def dCoeffIdeal : Ideal (WordSeries (MagnusLetter p N0) (𝕎 k)) where
  carrier := {g | ∀ (w : FreeMonoid (DLetter p N0)) (n : ℕ), (n : ℕ∞) ≤ e w →
    dCoeff hN w g ∈ WittVector.wittKer p k n}
  zero_mem' w n _ := by rw [dCoeff_zero]; exact zero_mem _
  add_mem' hg hh w n hn := by rw [dCoeff_add]; exact add_mem (hg w n hn) (hh w n hn)
  smul_mem' c g hg w n hn := by
    rw [smul_eq_mul, dCoeff, map_mul, coeff_mul]
    refine sum_mem fun q hq ↦ Ideal.mul_mem_left _ _ (hg q.2 n (hn.trans ?_))
    rw [← Finset.HasMulAntidiagonal.mem_mulAntidiagonal.mp hq]
    exact hsuf q.1 q.2

variable {hN e hsuf} in
/-- A series lies in `dCoeffIdeal hN e hsuf` if and only if its coefficient at each word `w` lies in
`WittVector.wittKer p k n` for every `n` with `n ≤ e w`. -/
theorem mem_dCoeffIdeal {g : WordSeries (MagnusLetter p N0) (𝕎 k)} :
    g ∈ dCoeffIdeal hN e hsuf ↔ ∀ (w : FreeMonoid (DLetter p N0)) (n : ℕ), (n : ℕ∞) ≤ e w →
      dCoeff hN w g ∈ WittVector.wittKer p k n :=
  Iff.rfl

/-- `dCoeffIdeal hN e hsuf` is two-sided if `e (u * w) ≤ e u` for all words `u` and `w`. -/
theorem isTwoSided_dCoeffIdeal (hpre : ∀ u w, e (u * w) ≤ e u) :
    (dCoeffIdeal hN e hsuf).IsTwoSided where
  mul_mem_of_left b ha w n hn := by
    rw [dCoeff, map_mul, coeff_mul]
    refine sum_mem fun q hq ↦ Ideal.mul_mem_right _ _ (ha q.1 n (hn.trans ?_))
    rw [← Finset.HasMulAntidiagonal.mem_mulAntidiagonal.mp hq]
    exact hpre q.1 q.2

/-- `dCoeffIdeal hN e hsuf` is stable under the coefficientwise Frobenius if `e` is invariant under
the shift of the letters, `e (FreeMonoid.map DLetter.shift w) = e w` for every word `w`. -/
theorem coeffFrobenius_mem_dCoeffIdeal (hsh : ∀ w, e (FreeMonoid.map DLetter.shift w) = e w)
    {g : WordSeries (MagnusLetter p N0) (𝕎 k)} (hg : g ∈ dCoeffIdeal hN e hsuf) :
    coeffFrobenius _ k g ∈ dCoeffIdeal hN e hsuf := by
  intro w n hn
  obtain ⟨w, rfl⟩ : ∃ w', FreeMonoid.map DLetter.shift w' = w :=
    ⟨FreeMonoid.map DLetter.shift.symm w, FreeMonoid.map_symm_apply_map_eq DLetter.shift.symm⟩
  rw [hsh] at hn
  rw [dCoeff_coeffFrobenius]
  exact WittVector.frobenius_mem_wittKer (hg w n hn)

/-- `dCoeffIdeal hN e hsuf` contains `filtration n` if `e w = 0` for every word `w` of length at
least `n`. -/
theorem filtration_le_dCoeffIdeal {n : ℕ} (h : ∀ w, n ≤ w.toList.length → e w = 0) :
    filtration n ≤ dCoeffIdeal hN e hsuf := by
  intro g hg w m hm
  have hg' : (dEquiv hN).symm g ∈ filtration n :=
    (dEquiv_mem_filtration_iff hN).1 (by rwa [RingEquiv.apply_symm_apply])
  by_cases hw : w.toList.length < n
  · rw [dCoeff, (WordSeries.mem_filtration _ _).1 hg' w hw]; exact zero_mem _
  · exact mem_wittKer_of_natCast_le_zero (h w (not_lt.1 hw) ▸ hm) _

/-- A series lying in `dCoeffIdeal hN e hsuf ⊔ L` for every level ideal `L` of level `3`, in the
letters of level at most `c₀` modulo `WittVector.wittKer p k M`, lies in `dCoeffIdeal hN e hsuf`, if
`e w = 0` for every word `w` of length at least `3`. -/
theorem mem_dCoeffIdeal_of_forall_mem_sup (h3 : ∀ w, 3 ≤ w.toList.length → e w = 0)
    {g : WordSeries (MagnusLetter p N0) (𝕎 k)}
    (hg : ∀ c₀ M : ℕ, g ∈ dCoeffIdeal hN e hsuf ⊔
      levelIdeal (levelLetters c₀) (WittVector.wittKer p k M) 3) :
    g ∈ dCoeffIdeal hN e hsuf := by
  intro w n hn
  by_cases hw : w.toList.length < 3
  · obtain ⟨t, ht, l, hl, rfl⟩ := Submodule.mem_sup.1
      (hg (w.toList.toFinset.sup (Sum.elim (fun an ↦ (an.1 : ℕ)) fun _ ↦ 0)) n)
    rw [dCoeff_add]
    refine add_mem (ht w n hn) (dCoeff_mem_wittKer_of_mem_levelIdeal hN hl hw ?_)
    rintro (⟨a, m⟩ | ⟨⟨⟩⟩) hx
    · exact mk_mem_dLevel.2 (Finset.le_sup (f := Sum.elim (fun an : PrimeToPNat p × ZMod N0 ↦
        (an.1 : ℕ)) fun _ ↦ 0) (List.mem_toFinset.2 hx))
    · exact zero_mem_dLevel _
  · exact mem_wittKer_of_natCast_le_zero (h3 w (not_lt.1 hw) ▸ hn) _

end CoeffIdeal

/-! ## The explicit ideals modulo the level ideals -/

/-- Let `T` be a two-sided ideal of the word series over `𝕎 k` that is stable under the
coefficientwise Frobenius (`hσ`) and contains `filtration n` (`hn`) and the elements
`explicitGen hN γ` for all rational `γ` with `v ≤ γ` (`hF`). Then the extension of scalars of
`explicitIdeal hN v ⊔ filtration n` lies in the supremum of `T` and the level ideal of level `3` in
the letters of level at most `c₀` modulo `WittVector.wittKer p k M`, for all `c₀` and `M`: the
intersection of this supremum with Abrashkin's algebra is closed, since it contains a level
ideal. -/
theorem extendIdeal_explicitIdeal_sup_le {v : ℝ} {n : ℕ}
    (T : Ideal (WordSeries (MagnusLetter p N0) (𝕎 k))) [T.IsTwoSided]
    (hσ : ∀ g ∈ T, coeffFrobenius _ k g ∈ T) (hn : filtration n ≤ T)
    (hF : ∀ γ : ℚ, v ≤ γ → explicitGen hN γ ∈ T) (c₀ M : ℕ) :
    extendIdeal hN (explicitIdeal hN v ⊔ filtration n) ≤
      T ⊔ levelIdeal (levelLetters c₀) (WittVector.wittKer p k M) 3 := by
  have hσ' : ∀ g ∈ T ⊔ levelIdeal (levelLetters c₀) (WittVector.wittKer p k M) 3,
      coeffFrobenius _ k g ∈ T ⊔ levelIdeal (levelLetters c₀) (WittVector.wittKer p k M) 3 := by
    intro g hg
    obtain ⟨t, ht, l, hl, rfl⟩ := Submodule.mem_sup.1 hg
    rw [map_add]
    refine add_mem (Ideal.mem_sup_left (hσ t ht)) (Ideal.mem_sup_right ?_)
    rw [← extendIdeal_levelIdeal hN] at hl ⊢
    exact coeffFrobenius_mem_extendIdeal hN hl
  have hext := extendIdeal_comap_extendCoeff hN _ hσ'
  have hlev : magnusLevelIdeal c₀ M 3 ≤
      (T ⊔ levelIdeal (levelLetters c₀) (WittVector.wittKer p k M) 3).comap
        (extendCoeff _ (𝕎 k)) := fun x hx ↦
    Ideal.mem_comap.2 (Ideal.mem_sup_right (extendCoeff_mem_levelIdeal_iff.2 hx))
  refine (extendIdeal_mono hN (sup_le ?_ fun x hx ↦ ?_)).trans hext.le
  · refine explicitIdeal_le hN (isClosed_of_magnusLevelIdeal_le hlev) fun γ hγ ↦ ?_
    rw [hext]
    exact Ideal.mem_sup_left (hF γ hγ)
  · exact Ideal.mem_comap.2 (Ideal.mem_sup_left (hn (map_mem_filtration _ hx)))

/-! ## The linear ideal -/

/-- For every rational `x` and every `b` in Z(p), some `p ^ t * b` is at least `x`. -/
theorem PrimeToPNat.exists_le_pow_mul (x : ℚ) (b : PrimeToPNat p) :
    ∃ t : ℕ, x ≤ (p : ℚ) ^ t * ((b : ℕ) : ℚ) := by
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt x (by exact_mod_cast hp.out.one_lt : (1 : ℚ) < p)
  exact ⟨t, ht.le.trans (le_mul_of_one_le_right (by positivity) (by exact_mod_cast b.coe_pos))⟩

/-- The least `t` with `x ≤ p ^ t * b`: the least power of `p` by which the generators `D hN b n`
are multiplied in the ideal of index `x` of the ramification filtration, modulo `filtration 2`
([Abrashkin 2010, Prop. 4.2][Abrashkin2010]). -/
def powIndex (x : ℚ) (b : PrimeToPNat p) : ℕ :=
  Nat.find (PrimeToPNat.exists_le_pow_mul x b)

/-- `powIndex x b ≤ t` if and only if `x ≤ p ^ t * b`. -/
theorem powIndex_le_iff {x : ℚ} {b : PrimeToPNat p} {t : ℕ} :
    powIndex x b ≤ t ↔ x ≤ (p : ℚ) ^ t * ((b : ℕ) : ℚ) := by
  rw [powIndex, Nat.find_le_iff]
  refine ⟨fun ⟨m, hm, h⟩ ↦ h.trans ?_, fun h ↦ ⟨t, le_rfl, h⟩⟩
  have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp1 hm) (Nat.cast_nonneg _)

/-- `powIndex x b = 0` if and only if `x ≤ b`. -/
theorem powIndex_eq_zero_iff {x : ℚ} {b : PrimeToPNat p} :
    powIndex x b = 0 ↔ x ≤ ((b : ℕ) : ℚ) := by
  rw [← Nat.le_zero, powIndex_le_iff, pow_zero, one_mul]

/-- The exponents defining `linearIdeal hN w`: `⊤` at the empty word and at the letter
`DLetter.zero`, `powIndex w b` at the letter `DLetter.mk b n`, and `0` at the words of length at
least `2`. -/
def linearExponent (w : ℕ) (u : FreeMonoid (DLetter p N0)) : ℕ∞ :=
  match u.toList with
  | [] => ⊤
  | [Sum.inl (b, _)] => (powIndex (w : ℚ) b : ℕ)
  | [Sum.inr _] => ⊤
  | _ :: _ :: _ => 0

/-- `linearExponent w` is `0` at the words of length at least `2`. -/
private theorem linearExponent_eq_zero_of_two_le {w : ℕ} {u : FreeMonoid (DLetter p N0)}
    (h : 2 ≤ u.toList.length) : linearExponent w u = 0 := by
  unfold linearExponent
  split <;> simp_all

/-- `linearExponent w` at a product is at most its values at the two factors. -/
theorem linearExponent_mul_le (w : ℕ) (u u' : FreeMonoid (DLetter p N0)) :
    linearExponent w (u * u') ≤ linearExponent w u ∧
      linearExponent w (u * u') ≤ linearExponent w u' := by
  cases u with
  | one => exact ⟨le_top, by rw [one_mul]⟩
  | of_mul x u =>
    cases u' with
    | one => exact ⟨by rw [mul_one], le_top⟩
    | of_mul y u' =>
      rw [linearExponent_eq_zero_of_two_le (by simp; omega)]
      exact ⟨zero_le, zero_le⟩

/-- `linearExponent w` is invariant under the shift of the letters. -/
private theorem linearExponent_map_shift (w : ℕ) (u : FreeMonoid (DLetter p N0)) :
    linearExponent w (FreeMonoid.map DLetter.shift u) = linearExponent w u := by
  cases u with
  | one => rw [map_one]
  | of_mul x u =>
    cases u with
    | one =>
      rw [mul_one, FreeMonoid.map_of]
      rcases x with ⟨b, n⟩ | ⟨⟨⟩⟩ <;> rfl
    | of_mul y u =>
      rw [linearExponent_eq_zero_of_two_le (by simp), linearExponent_eq_zero_of_two_le (by simp)]

/-- The ideal of the word series over `𝕎 k` with constant coefficient `0`, coefficient `0` at the
letter `DLetter.zero`, and coefficient at each letter `DLetter.mk b n` in
`WittVector.wittKer p k (powIndex w b)`; the coefficients at the words of length at least `2` are
unrestricted. For `0 < w` it contains the extension of scalars of
`explicitIdeal hN w ⊔ filtration 2` ([Abrashkin 2010, Prop. 4.2][Abrashkin2010]). -/
def linearIdeal (w : ℕ) : Ideal (WordSeries (MagnusLetter p N0) (𝕎 k)) :=
  dCoeffIdeal hN (linearExponent w) fun u u' ↦ (linearExponent_mul_le w u u').2

/-- `linearIdeal hN w` is two-sided. -/
instance instIsTwoSidedLinearIdeal (w : ℕ) : (linearIdeal hN w).IsTwoSided :=
  isTwoSided_dCoeffIdeal hN _ _ fun u u' ↦ (linearExponent_mul_le w u u').1

variable {hN} in
/-- A series lies in `linearIdeal hN w` if and only if its constant coefficient and its coefficient
at the letter `DLetter.zero` vanish and its coefficient at each letter `DLetter.mk b n` lies in
`WittVector.wittKer p k (powIndex w b)`. -/
theorem mem_linearIdeal {w : ℕ} {g : WordSeries (MagnusLetter p N0) (𝕎 k)} :
    g ∈ linearIdeal hN w ↔ dCoeff hN 1 g = 0 ∧ dCoeff hN (FreeMonoid.of DLetter.zero) g = 0 ∧
      ∀ (b : PrimeToPNat p) (n : ZMod N0), dCoeff hN (FreeMonoid.of (DLetter.mk b n)) g ∈
        WittVector.wittKer p k (powIndex w b) := by
  refine ⟨fun hg ↦ ⟨eq_zero_of_forall_mem_wittKer fun n ↦ hg 1 n le_top,
    eq_zero_of_forall_mem_wittKer fun n ↦ hg (FreeMonoid.of DLetter.zero) n le_top,
    fun b n ↦ hg (FreeMonoid.of (DLetter.mk b n)) _ le_rfl⟩, ?_⟩
  rintro ⟨h1, h0, hb⟩ u n hn
  cases u with
  | one => rw [h1]; exact zero_mem _
  | of_mul x u =>
    cases u with
    | one =>
      rw [mul_one] at hn ⊢
      rcases x with ⟨b, m⟩ | ⟨⟨⟩⟩
      · exact WittVector.wittKer_antitone p k (Nat.cast_le.1 hn) (hb b m)
      · rw [h0]; exact zero_mem _
    | of_mul y u =>
      rw [linearExponent_eq_zero_of_two_le (by simp)] at hn
      exact mem_wittKer_of_natCast_le_zero hn _

/-- `linearIdeal hN w` is stable under the coefficientwise Frobenius. -/
theorem coeffFrobenius_mem_linearIdeal {w : ℕ} {g : WordSeries (MagnusLetter p N0) (𝕎 k)}
    (hg : g ∈ linearIdeal hN w) : coeffFrobenius _ k g ∈ linearIdeal hN w :=
  coeffFrobenius_mem_dCoeffIdeal hN _ _ (linearExponent_map_shift w) hg

/-- `linearIdeal hN w` contains `filtration 2`. -/
theorem filtration_two_le_linearIdeal (w : ℕ) : filtration 2 ≤ linearIdeal hN w :=
  filtration_le_dCoeffIdeal hN _ _ fun _ h ↦ linearExponent_eq_zero_of_two_le h

/-- `C x * D hN a n` lies in `linearIdeal hN w` if `x` lies in
`WittVector.wittKer p k (powIndex w a)`. -/
theorem C_mul_D_mem_linearIdeal {w : ℕ} {x : 𝕎 k} {a : PrimeToPNat p}
    (hx : x ∈ WittVector.wittKer p k (powIndex w a)) (n : ZMod N0) :
    C x * D hN a n ∈ linearIdeal hN w := by
  refine mem_linearIdeal.2 ⟨?_, ?_, fun b m ↦ ?_⟩
  · rw [dCoeff_C_mul, dCoeff_D, ite_eq_right (FreeMonoid.one_ne_of _), mul_zero]
  · rw [dCoeff_C_mul, dCoeff_D, ite_eq_right fun h ↦ Sum.inr_ne_inl (FreeMonoid.of_injective h),
      mul_zero]
  · rw [dCoeff_C_mul, dCoeff_D]
    split_ifs with h
    · obtain rfl : b = a := (Prod.ext_iff.1 (Sum.inl_injective (FreeMonoid.of_injective h))).1
      rwa [mul_one]
    · rw [mul_zero]; exact zero_mem _

/-- `explicitGen hN γ` lies in `linearIdeal hN w` for `w ≤ γ` and `0 < γ`: modulo `filtration 2` it
is `0`, or `C (p ^ s * a) * D hN a s` when `γ` is the natural number `p ^ s * a`. -/
theorem explicitGen_mem_linearIdeal {w : ℕ} {γ : ℚ} (hw : (w : ℚ) ≤ γ) (hγ : 0 < γ) :
    explicitGen hN γ ∈ linearIdeal hN w := by
  by_cases hγn : γ ∈ Set.range (Nat.cast : ℕ → ℚ)
  · obtain ⟨m, rfl⟩ := hγn
    obtain ⟨a, s, rfl⟩ := PrimeToPNat.exists_eq_mul_pow p m (by rintro rfl; simp at hγ)
    have hγ' : (((a : ℕ) * p ^ s : ℕ) : ℚ) = (p : ℚ) ^ s * ((a : ℕ) : ℚ) := by push_cast; ring
    rw [hγ'] at hw
    have h := add_mem
      (filtration_two_le_linearIdeal hN w (explicitGen_sub_mem_filtration_two hN (k := k) hγ'))
      (C_mul_D_mem_linearIdeal hN (WittVector.wittKer_antitone p k (powIndex_le_iff.2 hw)
        (Ideal.mul_mem_right ((a : ℕ) : 𝕎 k) _ (WittVector.p_pow_mem_wittKer s))) s)
    rwa [sub_add_cancel] at h
  · exact filtration_two_le_linearIdeal hN w (explicitGen_mem_filtration_two_of_not_nat hN hγn)

/-- For a natural number `0 < w`, the extension of scalars of `explicitIdeal hN w ⊔ filtration 2`
lies in `linearIdeal hN w`: modulo `filtration 2`, the elements of the ideal of index `w` are
combinations of the `C (p ^ s) * D hN a n` with `w ≤ p ^ s * a`
([Abrashkin 2010, Prop. 4.2][Abrashkin2010]). -/
theorem extendIdeal_explicitIdeal_sup_two_le_linearIdeal {w : ℕ} (hw : 0 < w) :
    extendIdeal hN (explicitIdeal hN (w : ℝ) ⊔ filtration 2) ≤ linearIdeal hN w := by
  have hw' : (0 : ℝ) < w := Nat.cast_pos.2 hw
  refine fun g hg ↦ mem_dCoeffIdeal_of_forall_mem_sup hN _ _
    (fun u hu ↦ linearExponent_eq_zero_of_two_le (by omega)) fun c₀ M ↦
    extendIdeal_explicitIdeal_sup_le hN (linearIdeal hN w)
      (fun _ ↦ coeffFrobenius_mem_linearIdeal hN) (filtration_two_le_linearIdeal hN w)
      (fun γ hγ ↦ explicitGen_mem_linearIdeal hN (by exact_mod_cast hγ)
        (by exact_mod_cast hw'.trans_le hγ)) c₀ M hg

/-! ## Automorphisms preserving the explicit ideals and their arrays -/

/-- A `ℤ_[p]`-algebra automorphism `f` of Abrashkin's algebra preserves the explicit ideals if it
maps each `filtration n` into itself and, for each `0 < v`, the ideal
`explicitIdeal hN v ⊔ filtration 3` into itself. By the paper's Theorem B, the second condition is
the compatibility of `f` with the ramification filtration modulo `filtration 3`, of which only the
inclusions for `0 < v` are asked ([Abrashkin 2010, §5][Abrashkin2010]). -/
structure PreservesExplicitIdeals (f : magnusAlgebra p N0 ≃ₐ[ℤ_[p]] magnusAlgebra p N0) :
    Prop where
  /-- `f` maps `filtration n` into itself. -/
  mem_filtration : ∀ (n : ℕ), ∀ x ∈ filtration (ι := MagnusLetter p N0) (R := ℤ_[p]) n,
    f x ∈ filtration n
  /-- `f` maps `explicitIdeal hN v ⊔ filtration 3` into itself for `0 < v`. -/
  mem_explicitIdeal_sup : ∀ v : ℝ, 0 < v → ∀ x ∈ explicitIdeal hN v ⊔ filtration 3,
    f x ∈ explicitIdeal hN v ⊔ filtration 3

/-- The identity preserves the explicit ideals. -/
theorem PreservesExplicitIdeals.refl : PreservesExplicitIdeals hN AlgEquiv.refl :=
  ⟨fun _ _ hx ↦ hx, fun _ _ _ hx ↦ hx⟩

section Array

variable (f : magnusAlgebra p N0 ≃ₐ[ℤ_[p]] magnusAlgebra p N0)

/-- The coefficient at the letter `DLetter.mk b m` of the image of the generator `D hN a 0` under
the extension of scalars of `f`: a lift to `𝕎 k` of the paper's coefficient, in `k`, of `D hN b m`
in the image of `D hN a 0` ([Abrashkin 2010, §5][Abrashkin2010]). -/
def magnusArray (a b : PrimeToPNat p) (m : ZMod N0) : 𝕎 k :=
  dCoeff hN (FreeMonoid.of (DLetter.mk b m)) (baseChange hN f.toAlgHom (D hN a 0))

/-- The coefficient in `k` of `D hN b m` in the image of `D hN a 0` under `f`, the residue of
`magnusArray hN f a b m` ([Abrashkin 2010, §5][Abrashkin2010]). -/
def residueArray (a b : PrimeToPNat p) (m : ZMod N0) : k :=
  (magnusArray hN f a b m).coeff 0

/-- The array of the `residueArray hN f a b 0` indexed by natural numbers, with value `0` when `a`
or `b` is not a positive integer prime to `p` ([Abrashkin 2010, §5.3][Abrashkin2010]). -/
def residueMatrix : ℕ → ℕ → k := fun a b ↦
  if h : (0 < a ∧ ¬p ∣ a) ∧ (0 < b ∧ ¬p ∣ b) then residueArray hN f ⟨a, h.1⟩ ⟨b, h.2⟩ 0 else 0

/-- At indices in Z(p), `residueMatrix hN f` is `residueArray hN f` at `m = 0`. -/
theorem residueMatrix_coe (a b : PrimeToPNat p) :
    residueMatrix hN f a b = residueArray hN f a b 0 := by
  rw [residueMatrix, dite_eq_left ⟨a.property, b.property⟩]
  rfl

/-- The entry of `residueMatrix hN f` at `1`, `1` is `residueArray hN f` at the element `1` of Z(p)
and `m = 0`. -/
theorem residueMatrix_one_one :
    residueMatrix hN f 1 1 = residueArray hN f ⟨1, Nat.one_pos, hp.out.not_dvd_one⟩
      ⟨1, Nat.one_pos, hp.out.not_dvd_one⟩ 0 :=
  residueMatrix_coe hN f ⟨1, Nat.one_pos, hp.out.not_dvd_one⟩ ⟨1, Nat.one_pos, hp.out.not_dvd_one⟩

/-- The coefficient at the letter `DLetter.mk b μ` of the image of `D hN a n`, for a natural number
`n`, is the `n`-th Frobenius twist of `magnusArray hN f a b (μ - n)`: the extension of scalars of
`f` commutes with the coefficientwise Frobenius ([Abrashkin 2010, §2.3][Abrashkin2010]). -/
theorem dCoeff_baseChange_D_natCast (a b : PrimeToPNat p) (n : ℕ) (μ : ZMod N0) :
    dCoeff hN (FreeMonoid.of (DLetter.mk b μ)) (baseChange hN f.toAlgHom (D hN a n)) =
      WittVector.frobenius^[n] (magnusArray hN f a b (μ - n)) := by
  induction n generalizing μ with
  | zero => rw [Nat.cast_zero, sub_zero, Function.iterate_zero, id, magnusArray]
  | succ n ih =>
    have h := dCoeff_coeffFrobenius hN (FreeMonoid.of (DLetter.mk b (μ - 1)))
      (baseChange hN f.toAlgHom (D hN a n))
    rw [FreeMonoid.map_of, DLetter.shift_mk, sub_add_cancel, ih] at h
    rw [Nat.cast_succ, ← coeffFrobenius_D, baseChange_coeffFrobenius, h,
      Function.iterate_succ_apply', sub_sub, add_comm 1]

/-- The coefficient at the letter `DLetter.mk b μ` of the image of `D hN a n` is the Frobenius twist
`n.val` times of `magnusArray hN f a b (μ - n)` ([Abrashkin 2010, §2.3][Abrashkin2010]). -/
theorem dCoeff_baseChange_D (a b : PrimeToPNat p) (n μ : ZMod N0) :
    dCoeff hN (FreeMonoid.of (DLetter.mk b μ)) (baseChange hN f.toAlgHom (D hN a n)) =
      WittVector.frobenius^[n.val] (magnusArray hN f a b (μ - n)) := by
  have := neZero_N0 hN
  have h := dCoeff_baseChange_D_natCast hN f a b n.val μ
  rwa [ZMod.natCast_zmod_val] at h

/-- The residue of the coefficient at the letter `DLetter.mk b μ` of the image of `D hN a n`, for a
natural number `n`, is `residueArray hN f a b (μ - n) ^ p ^ n`
([Abrashkin 2010, §2.3][Abrashkin2010]). -/
theorem coeff_zero_dCoeff_baseChange_D (a b : PrimeToPNat p) (n : ℕ) (μ : ZMod N0) :
    (dCoeff hN (FreeMonoid.of (DLetter.mk b μ))
      (baseChange hN f.toAlgHom (D hN a n))).coeff 0 = residueArray hN f a b (μ - n) ^ p ^ n := by
  rw [dCoeff_baseChange_D_natCast, WittVector.iterate_frobenius_coeff, residueArray]

end Array

variable {hN} {f g : magnusAlgebra p N0 ≃ₐ[ℤ_[p]] magnusAlgebra p N0}

/-- If `f` and `g` preserve the explicit ideals, so does `f.trans g`. -/
theorem PreservesExplicitIdeals.trans (hf : PreservesExplicitIdeals hN f)
    (hg : PreservesExplicitIdeals hN g) : PreservesExplicitIdeals hN (f.trans g) :=
  ⟨fun n x hx ↦ hg.mem_filtration n _ (hf.mem_filtration n x hx), fun v hv x hx ↦
    hg.mem_explicitIdeal_sup v hv _ (hf.mem_explicitIdeal_sup v hv x hx)⟩

/-- If `f` preserves the explicit ideals, it maps `explicitIdeal hN v ⊔ filtration n` into itself
for `0 < v` and `n ≤ 3`. -/
theorem PreservesExplicitIdeals.mem_explicitIdeal_sup_of_le (hf : PreservesExplicitIdeals hN f)
    {v : ℝ} (hv : 0 < v) {n : ℕ} (hn : n ≤ 3) {x : magnusAlgebra p N0}
    (hx : x ∈ explicitIdeal hN v ⊔ filtration n) : f x ∈ explicitIdeal hN v ⊔ filtration n := by
  obtain ⟨a, ha, j, hj, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  exact add_mem (sup_le_sup_left (filtration_antitone hn) _
      (hf.mem_explicitIdeal_sup v hv a (Ideal.mem_sup_left ha)))
    (Ideal.mem_sup_right (hf.mem_filtration n j hj))

/-- If `f` preserves the explicit ideals, its extension of scalars to `𝕎 k` maps `filtration n` into
itself. -/
theorem PreservesExplicitIdeals.baseChange_mem_filtration (hf : PreservesExplicitIdeals hN f)
    {n : ℕ} {x : WordSeries (MagnusLetter p N0) (𝕎 k)} (hx : x ∈ filtration n) :
    baseChange hN f.toAlgHom x ∈ filtration n :=
  LocalFieldReconstruction.baseChange_mem_filtration hN f.toAlgHom (hf.mem_filtration n) hx

/-- If `f` preserves the explicit ideals, its extension of scalars to `𝕎 k` maps the extension of
scalars of `explicitIdeal hN v ⊔ filtration n` into itself for `0 < v` and `n ≤ 3`. -/
theorem PreservesExplicitIdeals.baseChange_mem_extendIdeal_explicitIdeal_sup
    (hf : PreservesExplicitIdeals hN f) {v : ℝ} (hv : 0 < v) {n : ℕ} (hn : n ≤ 3)
    {x : WordSeries (MagnusLetter p N0) (𝕎 k)}
    (hx : x ∈ extendIdeal hN (explicitIdeal hN v ⊔ filtration n)) :
    baseChange hN f.toAlgHom x ∈ extendIdeal hN (explicitIdeal hN v ⊔ filtration n) :=
  baseChange_mem_extendIdeal hN f.toAlgHom (fun _ ha ↦ hf.mem_explicitIdeal_sup_of_le hv hn ha) hx

/-! ## Triangularity -/

/-- If `f` preserves the explicit ideals, the image of the generator `D hN a n` has constant
coefficient `0`. -/
theorem dCoeff_one_baseChange_D (hf : PreservesExplicitIdeals hN f) (a : PrimeToPNat p)
    (n : ZMod N0) : dCoeff hN 1 (baseChange hN f.toAlgHom (D hN a n)) = 0 := by
  rw [dCoeff_one, constantCoeff_apply]
  exact (WordSeries.mem_filtration _ _).1
    (hf.baseChange_mem_filtration (D_mem_filtration_one hN a n)) 1 Nat.one_pos

/-- If `f` preserves the explicit ideals, the image of the generator `D hN a n` lies in
`linearIdeal hN a`: the generator lies in the extension of scalars of
`explicitIdeal hN a ⊔ filtration 2`. -/
theorem baseChange_D_mem_linearIdeal (hf : PreservesExplicitIdeals hN f) (a : PrimeToPNat p)
    (n : ZMod N0) : baseChange hN f.toAlgHom (D hN a n) ∈ linearIdeal hN a := by
  have hD : D hN a n ∈ extendIdeal hN (explicitIdeal hN ((a : ℕ) : ℝ) ⊔ filtration 2) := by
    have h := C_p_pow_mul_D_mem hN (v := ((a : ℕ) : ℝ)) (a := a) (s := 0)
      (by rw [pow_zero, one_mul]) n
    rwa [pow_zero, map_one, one_mul] at h
  exact extendIdeal_explicitIdeal_sup_two_le_linearIdeal hN a.coe_pos
    (hf.baseChange_mem_extendIdeal_explicitIdeal_sup (Nat.cast_pos.2 a.coe_pos) (by norm_num) hD)

/-- If `f` preserves the explicit ideals, `magnusArray hN f a b m` lies in
`WittVector.wittKer p k (powIndex a b)`: it is divisible by `p ^ t` for the least `t` with
`a ≤ p ^ t * b`. -/
theorem magnusArray_mem_wittKer (hf : PreservesExplicitIdeals hN f) (a b : PrimeToPNat p)
    (m : ZMod N0) : magnusArray hN f a b m ∈ WittVector.wittKer p k (powIndex (a : ℕ) b) :=
  (mem_linearIdeal.1 (baseChange_D_mem_linearIdeal hf a 0)).2.2 b m

/-- Triangularity: if `f` preserves the explicit ideals, `residueArray hN f a b m = 0` for `b < a`.
This is the compatibility of `f` with the submodules generated by the `D hN b n` with `b` at least a
given bound, the images of the ramification filtration ([Abrashkin 2010, §2.3][Abrashkin2010]). -/
theorem residueArray_eq_zero_of_lt (hf : PreservesExplicitIdeals hN f) {a b : PrimeToPNat p}
    (h : (b : ℕ) < a) (m : ZMod N0) : residueArray hN f a b m = 0 := by
  have h1 : 1 ≤ powIndex ((a : ℕ) : ℚ) b := Nat.one_le_iff_ne_zero.2 fun h0 ↦
    absurd (Nat.cast_le.1 (powIndex_eq_zero_iff.1 h0)) (not_le.2 h)
  exact WittVector.mem_wittKer_one_iff.1
    (WittVector.wittKer_antitone p k h1 (magnusArray_mem_wittKer hf a b m))

/-- If `f` preserves the explicit ideals, the image of the generator `D hN a n` has coefficient `0`
at the letter `DLetter.zero`: it has no term in the generator `X MagnusLetter.zero`. -/
theorem dCoeff_zero_baseChange_D (hf : PreservesExplicitIdeals hN f) (a : PrimeToPNat p)
    (n : ZMod N0) :
    dCoeff hN (FreeMonoid.of DLetter.zero) (baseChange hN f.toAlgHom (D hN a n)) = 0 :=
  (mem_linearIdeal.1 (baseChange_D_mem_linearIdeal hf a n)).2.1

end LocalFieldReconstruction
