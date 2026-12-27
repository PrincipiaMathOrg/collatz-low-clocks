import Mathlib.InformationTheory.Coding.Kraft
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Kraft equivalence and average depth (abstract core)

Formalization of jackrichardson's findings note `n-67379a524b`
(Theorems 1--3), abstract form only.  This is verification /
formalization of a known argument (Kraft's inequality itself is
classical and imported from Mathlib), not a new mechanism.

* A prefix-free binary code on a finite set `S` with all depths
  `≤ D` forces `|S| ≤ 2 ^ D`, and `Nat.clog 2 |S| ≤ D`.
* Conversely `|S| ≤ 2 ^ D` gives an injective code with every
  depth exactly `D`; in particular a balanced code at depth
  `Nat.clog 2 |S| = ⌈log₂ |S|⌉`.
* A Kraft sum `∑ 2 ^ (-d) ≤ 1` forces average depth
  `≥ log₂ |S|` (AM--GM).
* Fibre form: a map injective on `S` with values in a finite set
  `P` forces `|S| ≤ |P|`; hence a licence with at most `M`
  fibres injective on Source points is exactly a counting bound
  `|S| ≤ M`.

Explicit remaining links, not proved here: identification of `S`
with Source points `U_s ∩ [0,H]`, any independently defined
transport licence (L1--L4 of the note), fibre anti-concentration,
and composition toward `Remaining` / either row-314 callback.
A counting bound alone discharges neither callback; Collatz is
not proved.
-/

namespace KraftEquivalence

open Finset InformationTheory

variable {ι β : Type*} {S : Finset ι}

/-- Kraft sum of an injective prefix-free binary code is at most 1. -/
theorem kraft_sum_le_one (code : ι → List Bool)
    (hinj : Set.InjOn code S)
    (hpf : IsPrefixFree (code '' (S : Set ι))) :
    ∑ i ∈ S, (1 / 2 : ℝ) ^ (code i).length ≤ 1 := by
  have h := IsPrefixFree.finsetSum_one_div_card_pow_length_le_one
    (S := S.image code) (by
      rwa [Finset.coe_image] )
  rw [Finset.sum_image] at h
  · simpa using h
  · intro x hx y hy hxy
    exact hinj (by exact_mod_cast hx) (by exact_mod_cast hy) hxy

/-- Distinct prefix-free leaves at depth at most `D` number at
most `2 ^ D`. -/
theorem card_le_pow_of_code (code : ι → List Bool) (D : ℕ)
    (hinj : Set.InjOn code S)
    (hpf : IsPrefixFree (code '' (S : Set ι)))
    (hD : ∀ i ∈ S, (code i).length ≤ D) :
    S.card ≤ 2 ^ D := by
  have hsum := kraft_sum_le_one code hinj hpf
  have hterm : ∀ i ∈ S, (1 / 2 : ℝ) ^ D ≤ (1 / 2 : ℝ) ^ (code i).length := by
    intro i hi
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num) (hD i hi)
  have hcard : (S.card : ℝ) * (1 / 2 : ℝ) ^ D ≤ 1 := by
    calc (S.card : ℝ) * (1 / 2 : ℝ) ^ D
        = ∑ _i ∈ S, (1 / 2 : ℝ) ^ D := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, (1 / 2 : ℝ) ^ (code i).length :=
          Finset.sum_le_sum hterm
      _ ≤ 1 := hsum
  have hpos : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
  have : (S.card : ℝ) ≤ (2 : ℝ) ^ D := by
    rw [div_pow, one_pow] at hcard
    have h2 : (S.card : ℝ) ≤ 1 / (1 / (2 : ℝ) ^ D) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [hcard]
    simpa using h2
  exact_mod_cast this

/-- Hence max depth is at least `⌈log₂ |S|⌉`. -/
theorem clog_le_of_code (code : ι → List Bool) (D : ℕ)
    (hinj : Set.InjOn code S)
    (hpf : IsPrefixFree (code '' (S : Set ι)))
    (hD : ∀ i ∈ S, (code i).length ≤ D) :
    Nat.clog 2 S.card ≤ D :=
  Nat.clog_le_of_le_pow (card_le_pow_of_code code D hinj hpf hD)

/-- Converse: `|S| ≤ 2 ^ D` gives an injective code with every
depth exactly `D` (balanced code). -/
theorem exists_code_of_card_le (D : ℕ) (h : S.card ≤ 2 ^ D) :
    ∃ code : ι → List Bool, Set.InjOn code S ∧
      ∀ i ∈ S, (code i).length = D := by
  classical
  -- `↥S ≃ Fin |S|`, embed into `Fin (2^D)`, identify with words.
  let e1 : S ≃ Fin S.card := Fintype.equivFinOfCardEq (by simp)
  let e2 : (Fin D → Bool) ≃ Fin (2 ^ D) :=
    Fintype.equivFinOfCardEq (by simp)
  let word : S → List Bool := fun x =>
    List.ofFn (e2.symm ⟨(e1 x : ℕ), lt_of_lt_of_le (e1 x).isLt h⟩)
  have hword_inj : Function.Injective word := by
    intro x y hxy
    have h1 : e2.symm ⟨(e1 x : ℕ), lt_of_lt_of_le (e1 x).isLt h⟩
        = e2.symm ⟨(e1 y : ℕ), lt_of_lt_of_le (e1 y).isLt h⟩ := by
      exact List.ofFn_injective hxy
    have h2 : (e1 x : ℕ) = (e1 y : ℕ) := by
      have h3 := congrArg Fin.val (e2.symm.injective h1)
      simpa using h3
    exact e1.injective (Fin.ext h2)
  refine ⟨fun i => if hi : i ∈ S then word ⟨i, hi⟩ else [], ?_, ?_⟩
  · intro x hx y hy hxy
    dsimp only at hxy
    rw [dite_eq_left (show x ∈ S from hx), dite_eq_left (show y ∈ S from hy)] at hxy
    exact congrArg Subtype.val (hword_inj hxy)
  · intro i hi
    simp [hi, word]

/-- Balanced code at depth `Nat.clog 2 |S|`. -/
theorem exists_code_clog :
    ∃ code : ι → List Bool, Set.InjOn code S ∧
      ∀ i ∈ S, (code i).length = Nat.clog 2 S.card :=
  exists_code_of_card_le _ (Nat.le_pow_clog (by norm_num) _)

/-- Average depth bound: a Kraft sum at most 1 forces
`log₂ |S| ≤ average depth`. -/
theorem logb_card_le_average_depth (d : ι → ℕ) (hS : S.Nonempty)
    (hkraft : ∑ i ∈ S, (1 / 2 : ℝ) ^ d i ≤ 1) :
    Real.logb 2 (S.card : ℝ) ≤ (∑ i ∈ S, (d i : ℝ)) / (S.card : ℝ) := by
  set N : ℝ := (S.card : ℝ) with hN
  have hNpos : 0 < N := by
    rw [hN]; exact_mod_cast Finset.card_pos.mpr hS
  -- AM--GM with constant weights `1 / N`.
  have hamgm := Real.geom_mean_le_arith_mean_weighted
    (s := S) (fun _ => 1 / N) (fun i => (1 / 2 : ℝ) ^ d i)
    (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul, ← hN]; exact mul_one_div_cancel hNpos.ne')
    (fun _ _ => by positivity)
  -- Left side is `(1/2) ^ average`.
  have hprod : ∏ i ∈ S, ((1 / 2 : ℝ) ^ d i) ^ (1 / N)
      = (1 / 2 : ℝ) ^ ((∑ i ∈ S, (d i : ℝ)) / N) := by
    have hfactor : ∀ i ∈ S, ((1 / 2 : ℝ) ^ d i) ^ (1 / N)
        = (1 / 2 : ℝ) ^ ((d i : ℝ) / N) := by
      intro i _
      rw [← Real.rpow_natCast (1 / 2 : ℝ) (d i),
        ← Real.rpow_mul (by norm_num)]
      congr 1
      field_simp
    rw [Finset.prod_congr rfl hfactor,
      ← Real.rpow_sum_of_pos (by norm_num : (0:ℝ) < 1 / 2) _ S,
      Finset.sum_div]
  rw [hprod] at hamgm
  have hrhs : ∑ i ∈ S, (1 / N) * (1 / 2 : ℝ) ^ d i ≤ 1 / N := by
    rw [← Finset.mul_sum]
    have : (1 / N) * ∑ i ∈ S, (1 / 2 : ℝ) ^ d i ≤ (1 / N) * 1 :=
      mul_le_mul_of_nonneg_left hkraft (by positivity)
    simpa using this
  have hle : (1 / 2 : ℝ) ^ ((∑ i ∈ S, (d i : ℝ)) / N) ≤ 1 / N :=
    le_trans hamgm hrhs
  -- Exponentiate: `N ≤ 2 ^ average`, then take `logb 2`.
  have hNle : N ≤ (2 : ℝ) ^ ((∑ i ∈ S, (d i : ℝ)) / N) := by
    have h1 : (1 / 2 : ℝ) ^ ((∑ i ∈ S, (d i : ℝ)) / N)
        = ((2 : ℝ) ^ ((∑ i ∈ S, (d i : ℝ)) / N))⁻¹ := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
        Real.inv_rpow (by norm_num)]
    rw [h1] at hle
    have h2 : (0 : ℝ) < (2 : ℝ) ^ ((∑ i ∈ S, (d i : ℝ)) / N) := by positivity
    rw [inv_le_iff_one_le_mul₀ h2] at hle
    -- hle : 1 ≤ (1 / N) * 2 ^ average
    have h3 := mul_le_mul_of_nonneg_left hle hNpos.le
    rwa [mul_one, ← mul_assoc, mul_one_div_cancel hNpos.ne', one_mul] at h3
  rw [Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) hNpos]
  exact hNle

/-- Fibre form: a map injective on `S` with values in `P` forces
`|S| ≤ |P|`.  A licence with at most `M` fibres injective on
Source points is therefore exactly the counting bound `|S| ≤ M`. -/
theorem card_le_of_injOn_fibre (f : ι → β) (P : Finset β)
    (hinj : Set.InjOn f S) (hP : ∀ i ∈ S, f i ∈ P) :
    S.card ≤ P.card :=
  Finset.card_le_card_of_injOn f hP hinj

theorem card_le_of_injOn_fibre_bound (f : ι → β) (P : Finset β) (M : ℕ)
    (hinj : Set.InjOn f S) (hP : ∀ i ∈ S, f i ∈ P) (hM : P.card ≤ M) :
    S.card ≤ M :=
  le_trans (card_le_of_injOn_fibre f P hinj hP) hM

#print axioms kraft_sum_le_one
#print axioms card_le_pow_of_code
#print axioms exists_code_of_card_le
#print axioms exists_code_clog
#print axioms logb_card_le_average_depth
#print axioms card_le_of_injOn_fibre

end KraftEquivalence
