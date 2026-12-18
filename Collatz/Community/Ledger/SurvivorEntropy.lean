import Mathlib
import Collatz.Community.Ledger.EdgeCellRefutation

/-! Survivor entropy upper bound (note n-563aa7aa0e), on the landed
`EdgeCellRefutation` vocabulary.

Survivors of length `s` have odd count `o` with `2^s < 3^o` (the final
prefix height), i.e. `o/s > log 2 / log 3 =: p0`. Hence the survivor
count is bounded by the explicit binomial tail
`sum_{o : 2^s < 3^o} C(s,o)`, and each term satisfies the entropy bound
`C(s,o) <= (s/o)^o * (s/(s-o))^(s-o) = 2^(s * H2(o/s))`
(single term of `(p + (1-p))^s = 1` at `p = o/s`).

Not proved here (named remainders): monotonicity of `H2` on `[1/2, 1]`
to collapse the tail to the rate form `exp(s * H(p0))`; the matching
lower bound (ballot/cycle-lemma direction, cf. n-5af14a6dbc §1). -/

namespace CollatzConjecture.SurvivorEntropy

open Finset
open CollatzConjecture.EdgeCellRefutation (oddCount survives survSet wCount
  oddCount_le wCount_le_choose)

/-- Binary entropy `H2(p) = -p log2 p - (1-p) log2 (1-p)`. -/
noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  -(p * Real.logb 2 p + (1 - p) * Real.logb 2 (1 - p))

/-- No survivors of length `s >= 1` have odd count `o` unless
`2^s < 3^o` (final prefix height). -/
theorem wCount_eq_zero_of_not_lt {s o : ℕ} (hs : 1 ≤ s) (h : ¬ 2 ^ s < 3 ^ o) :
    wCount s o = 0 := by
  unfold wCount
  rw [Finset.card_eq_zero, Finset.filter_false_of_mem]
  intro a ha hoc
  have hsurv : survives s a := by
    have h2 : a ∈ (Finset.range (2 ^ s)).filter (fun a => survives s a) := ha
    exact (Finset.mem_filter.mp h2).2
  have hfin := hsurv s (Finset.mem_Icc.mpr ⟨hs, le_rfl⟩)
  rw [hoc] at hfin
  exact h hfin

/-- Explicit binomial tail bound for the survivor count. -/
theorem survSet_card_le_binom_tail {s : ℕ} (hs : 1 ≤ s) :
    (survSet s).card ≤
      ∑ o ∈ (Finset.range (s + 1)).filter (fun o => 2 ^ s < 3 ^ o),
        Nat.choose s o := by
  have hcard : (survSet s).card = ∑ o ∈ Finset.range (s + 1), wCount s o := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun a => oddCount s a) (t := Finset.range (s + 1)) ?h]
    · apply Finset.sum_congr rfl
      intro o _
      rfl
    · intro a _
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (oddCount_le s a))
  rw [hcard, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro o _
  by_cases h : 2 ^ s < 3 ^ o
  · rw [if_pos h]; exact wCount_le_choose s o
  · rw [if_neg h, wCount_eq_zero_of_not_lt hs h]

/-- Per-term entropy bound in product form: the `o`-th term of
`(p + q)^s = 1` at `p = o/s`, `q = (s-o)/s` is at most `1`. -/
theorem choose_le_entropy_prod {s o : ℕ} (ho0 : 0 < o) (hos : o < s) :
    (Nat.choose s o : ℝ) ≤
      ((s : ℝ) / (o : ℝ)) ^ o * ((s : ℝ) / ((s - o : ℕ) : ℝ)) ^ (s - o) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (lt_trans ho0 hos)
  set p : ℝ := (o : ℝ) / s with hpdef
  set q : ℝ := ((s - o : ℕ) : ℝ) / s with hqdef
  have hpq : p + q = 1 := by
    rw [hpdef, hqdef, ← add_div]
    have hcast : ((s - o : ℕ) : ℝ) = (s : ℝ) - o :=
      Nat.cast_sub (le_of_lt hos)
    rw [hcast]
    have hsum : (o : ℝ) + ((s : ℝ) - o) = s := by ring
    rw [hsum, div_self (ne_of_gt hs0)]
  have hppos : 0 < p := div_pos (by exact_mod_cast ho0) hs0
  have hqpos : 0 < q := div_pos (by exact_mod_cast (Nat.sub_pos_of_lt hos)) hs0
  have hsum : (∑ k ∈ Finset.range (s + 1),
      (Nat.choose s k : ℝ) * p ^ k * q ^ (s - k)) = 1 := by
    have h := add_pow p q s
    rw [hpq, one_pow] at h
    have h2 : (∑ k ∈ Finset.range (s + 1),
          (Nat.choose s k : ℝ) * p ^ k * q ^ (s - k)) =
        ∑ k ∈ Finset.range (s + 1), p ^ k * q ^ (s - k) * (Nat.choose s k : ℝ) :=
      Finset.sum_congr rfl (fun k _ => by ring)
    rw [h2, ← h]
  have hterm : (Nat.choose s o : ℝ) * p ^ o * q ^ (s - o) ≤ 1 := by
    rw [← hsum]
    apply Finset.single_le_sum _ (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_of_lt hos)))
    intro k _
    exact mul_nonneg (mul_nonneg (by exact_mod_cast Nat.zero_le _)
      (pow_nonneg hppos.le _)) (pow_nonneg hqpos.le _)
  have hpos : (0 : ℝ) < p ^ o * q ^ (s - o) :=
    mul_pos (pow_pos hppos o) (pow_pos hqpos _)
  have e1 : ((s : ℝ) / (o : ℝ)) = p⁻¹ := by rw [hpdef, inv_div]
  have e2 : ((s : ℝ) / ((s - o : ℕ) : ℝ)) = q⁻¹ := by rw [hqdef, inv_div]
  have hfact : (((s : ℝ) / (o : ℝ)) ^ o * ((s : ℝ) / ((s - o : ℕ) : ℝ)) ^ (s - o)) *
      (p ^ o * q ^ (s - o)) = 1 := by
    have hne1 : p ^ o ≠ 0 := (pow_pos hppos o).ne'
    have hne2 : q ^ (s - o) ≠ 0 := (pow_pos hqpos _).ne'
    rw [e1, e2, inv_pow, inv_pow]
    field_simp [hne1, hne2]
  have hRhsPos : (0 : ℝ) ≤ ((s : ℝ) / (o : ℝ)) ^ o *
      ((s : ℝ) / ((s - o : ℕ) : ℝ)) ^ (s - o) :=
    mul_nonneg (pow_nonneg (div_nonneg (by exact_mod_cast Nat.zero_le s)
      (by exact_mod_cast Nat.zero_le o)) _)
      (pow_nonneg (div_nonneg (by exact_mod_cast Nat.zero_le s)
        (by exact_mod_cast Nat.zero_le _)) _)
  have key : (Nat.choose s o : ℝ) * (p ^ o * q ^ (s - o)) ≤ 1 := by
    calc (Nat.choose s o : ℝ) * (p ^ o * q ^ (s - o))
        = (Nat.choose s o : ℝ) * p ^ o * q ^ (s - o) := by ring
      _ ≤ 1 := hterm
  calc (Nat.choose s o : ℝ) =
        ((Nat.choose s o : ℝ) * (p ^ o * q ^ (s - o))) *
          (((s : ℝ) / (o : ℝ)) ^ o * ((s : ℝ) / ((s - o : ℕ) : ℝ)) ^ (s - o)) := by
        rw [mul_assoc, mul_comm (p ^ o * q ^ (s - o))
          (((s : ℝ) / (o : ℝ)) ^ o * ((s : ℝ) / ((s - o : ℕ) : ℝ)) ^ (s - o)), hfact, mul_one]
    _ ≤ 1 * (((s : ℝ) / (o : ℝ)) ^ o * ((s : ℝ) / ((s - o : ℕ) : ℝ)) ^ (s - o)) :=
        mul_le_mul_of_nonneg_right key hRhsPos
    _ = ((s : ℝ) / (o : ℝ)) ^ o * ((s : ℝ) / ((s - o : ℕ) : ℝ)) ^ (s - o) := one_mul _

/-- `(x^n)⁻¹` as a power of two: `2^(-(n * log2 x))`. -/
theorem rpow_entropy_factor {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (x ^ n)⁻¹ = (2 : ℝ) ^ (-((n : ℝ) * Real.logb 2 x)) := by
  have h2ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    show Real.logb 2 x = Real.log x / Real.log 2 from rfl]
  have hexp : Real.log 2 * (-((n : ℝ) * (Real.log x / Real.log 2))) =
      -Real.log (x ^ n) := by
    calc Real.log 2 * (-((n : ℝ) * (Real.log x / Real.log 2)))
        = -((n : ℝ) * (Real.log 2 * (Real.log x / Real.log 2))) := by ring
      _ = -((n : ℝ) * Real.log x) := by field_simp [h2ne]
      _ = -Real.log (x ^ n) := by rw [Real.log_pow]
  rw [hexp, Real.exp_neg, Real.exp_log (pow_pos hx n)]

/-- Per-term entropy bound: `C(s,o) <= 2^(s * H2(o/s))`. -/
theorem choose_le_entropy {s o : ℕ} (ho0 : 0 < o) (hos : o < s) :
    (Nat.choose s o : ℝ) ≤ (2 : ℝ) ^ ((s : ℝ) * binaryEntropy ((o : ℝ) / s)) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (lt_trans ho0 hos)
  set p : ℝ := (o : ℝ) / s with hpdef
  have hppos : 0 < p := div_pos (by exact_mod_cast ho0) hs0
  have hqpos : 0 < ((s - o : ℕ) : ℝ) / s :=
    div_pos (by exact_mod_cast (Nat.sub_pos_of_lt hos)) hs0
  have hqdef' : (1 : ℝ) - p = ((s - o : ℕ) : ℝ) / s := by
    have hcast : ((s - o : ℕ) : ℝ) = (s : ℝ) - o := Nat.cast_sub (le_of_lt hos)
    rw [hpdef, hcast, sub_div, div_self (ne_of_gt hs0)]
  have hfact1 : ((s : ℝ) / (o : ℝ)) ^ o = (p ^ o)⁻¹ := by
    rw [show ((s : ℝ) / (o : ℝ)) = p⁻¹ from by rw [hpdef, inv_div], inv_pow]
  have hfact2 : ((s : ℝ) / ((s - o : ℕ) : ℝ)) ^ (s - o) =
      ((((s - o : ℕ) : ℝ) / s) ^ (s - o))⁻¹ := by
    rw [show ((s : ℝ) / ((s - o : ℕ) : ℝ)) = (((s - o : ℕ) : ℝ) / s)⁻¹ from by
      rw [inv_div], inv_pow]
  have hexp_sum : (s : ℝ) * binaryEntropy p =
      (-((o : ℝ) * Real.logb 2 p)) +
        (-(((s - o : ℕ) : ℝ) * Real.logb 2 (((s - o : ℕ) : ℝ) / s))) := by
    unfold binaryEntropy
    rw [hqdef']
    have hsp : (s : ℝ) * p = (o : ℝ) := by
      rw [hpdef]; field_simp [ne_of_gt hs0]
    have hsq : (s : ℝ) * (((s - o : ℕ) : ℝ) / s) = ((s - o : ℕ) : ℝ) := by
      field_simp [ne_of_gt hs0]
    linear_combination -(Real.logb 2 p) * hsp -
      (Real.logb 2 (((s - o : ℕ) : ℝ) / s)) * hsq
  calc (Nat.choose s o : ℝ) ≤
        ((s : ℝ) / (o : ℝ)) ^ o * ((s : ℝ) / ((s - o : ℕ) : ℝ)) ^ (s - o) :=
      choose_le_entropy_prod ho0 hos
    _ = (p ^ o)⁻¹ * ((((s - o : ℕ) : ℝ) / s) ^ (s - o))⁻¹ := by rw [hfact1, hfact2]
    _ = (2 : ℝ) ^ (-((o : ℝ) * Real.logb 2 p)) *
          (2 : ℝ) ^ (-(((s - o : ℕ) : ℝ) * Real.logb 2 (((s - o : ℕ) : ℝ) / s))) := by
        rw [rpow_entropy_factor hppos o, rpow_entropy_factor hqpos (s - o)]
    _ = (2 : ℝ) ^ ((s : ℝ) * binaryEntropy p) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← hexp_sum]

end CollatzConjecture.SurvivorEntropy
