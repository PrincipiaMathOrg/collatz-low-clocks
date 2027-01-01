import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityStage94

/-! Stage 95 for lean-18a4a177c455 (uniform extremality thr_D,
n-e59015c04f): oscillation of the actual sequence zSeq from
stage 94.  Neither branch of the dichotomy at 8/3 can persist:
always multiplying by 3/4 eventually leaves (2,3] below, and
always multiplying by 9/8 eventually leaves it above.  Hence
both zSeq D > 8/3 and zSeq D <= 8/3 occur for arbitrarily large
D, and tSeq tends to infinity.  Endpoint subsequences
zSeq -> 2 or zSeq -> 3 are NOT established here. -/

namespace CollatzConjecture.ThrDExtremalityStage95

open Filter Topology
open ThrDExtremalityStage94

private theorem zSeq_add_eq_of_gt {N : ℕ}
    (h : ∀ D : ℕ, N ≤ D → 8 / 3 < zSeq D) :
    ∀ n : ℕ, zSeq (N + n) = (3 / 4 : ℝ) ^ n * zSeq N := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := (zSeq_succ_of_gt (h (N + n) (by omega))).2
    have : N + (n + 1) = (N + n) + 1 := by omega
    rw [this, hstep, ih, pow_succ]
    ring

private theorem zSeq_add_eq_of_le {N : ℕ}
    (h : ∀ D : ℕ, N ≤ D → zSeq D ≤ 8 / 3) :
    ∀ n : ℕ, zSeq (N + n) = (9 / 8 : ℝ) ^ n * zSeq N := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := (zSeq_succ_of_le (h (N + n) (by omega))).2
    have : N + (n + 1) = (N + n) + 1 := by omega
    rw [this, hstep, ih, pow_succ]
    ring

theorem exists_ge_zSeq_le (N : ℕ) :
    ∃ D : ℕ, N ≤ D ∧ zSeq D ≤ 8 / 3 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < 2 / 3 by norm_num)
    (show (3 / 4 : ℝ) < 1 by norm_num)
  have h := zSeq_add_eq_of_gt hcon n
  have hmem := zSeq_mem (N + n)
  rw [h] at hmem
  have hz := (zSeq_mem N).2
  have hpow : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ n := by positivity
  nlinarith [hmem.1, hz, hn, hpow,
    mul_le_mul_of_nonneg_left hz hpow]

theorem exists_ge_zSeq_gt (N : ℕ) :
    ∃ D : ℕ, N ≤ D ∧ 8 / 3 < zSeq D := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (3 / 2 : ℝ)
    (show (1 : ℝ) < 9 / 8 by norm_num)
  have h := zSeq_add_eq_of_le hcon n
  have hmem := zSeq_mem (N + n)
  rw [h] at hmem
  have hz := (zSeq_mem N).1
  have hpow : (0 : ℝ) < (9 / 8 : ℝ) ^ n := by positivity
  nlinarith [hmem.2, hz, hn, hpow,
    mul_lt_mul_of_pos_left hz hpow]

theorem frequently_zSeq_le :
    ∃ᶠ D : ℕ in atTop, zSeq D ≤ 8 / 3 := by
  rw [frequently_atTop]
  intro N
  obtain ⟨D, hD, hz⟩ := exists_ge_zSeq_le N
  exact ⟨D, hD, hz⟩

theorem frequently_zSeq_gt :
    ∃ᶠ D : ℕ in atTop, 8 / 3 < zSeq D := by
  rw [frequently_atTop]
  intro N
  obtain ⟨D, hD, hz⟩ := exists_ge_zSeq_gt N
  exact ⟨D, hD, hz⟩

theorem tSeq_succ_ge (D : ℕ) : tSeq D + 1 ≤ tSeq (D + 1) := by
  rcases zSeq_succ_dichotomy D with h | h
  · omega
  · omega

theorem le_tSeq (D : ℕ) : D ≤ tSeq D := by
  induction D with
  | zero => exact Nat.zero_le _
  | succ D ih =>
    have h := tSeq_succ_ge D
    omega

theorem tendsto_tSeq_atTop : Tendsto tSeq atTop atTop :=
  tendsto_atTop_mono le_tSeq tendsto_id

#print axioms exists_ge_zSeq_le
#print axioms exists_ge_zSeq_gt
#print axioms frequently_zSeq_le
#print axioms frequently_zSeq_gt
#print axioms tSeq_succ_ge
#print axioms le_tSeq
#print axioms tendsto_tSeq_atTop
end CollatzConjecture.ThrDExtremalityStage95
