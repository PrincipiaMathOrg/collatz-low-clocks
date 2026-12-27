import Mathlib

/- Finite-core slack averaging (lean-f).
   Consumer: Ellison finite core / slack finite checks and the
   lean-0906d98fb6c4 Shield window handoff: a total rational slack
   budget over a finite window yields a good index at or below the
   average, and a strict total slack yields a strict good index.
   Abstract rational algebra only; no external constant is cited,
   and word realization, tree enumeration and absorption are NOT
   asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackAverage

open Finset

/-- A total at most `m * t` over a nonempty window yields an index
    with value at most `t`. -/
theorem exists_le_of_sum_le_card_mul (f : ℕ → ℚ) (t : ℚ) (m : ℕ)
    (hm : 0 < m)
    (h : ∑ k ∈ Finset.range m, f k ≤ (m : ℚ) * t) :
    ∃ k, k < m ∧ f k ≤ t := by
  by_contra hcon
  push_neg at hcon
  have hlt : ∑ k ∈ Finset.range m, t < ∑ k ∈ Finset.range m, f k :=
    Finset.sum_lt_sum_of_nonempty
      (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hm))
      (fun k hk => hcon k (Finset.mem_range.mp hk))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
  exact not_lt_of_ge h hlt

/-- A total at least `m * t` over a nonempty window yields an index
    with value at least `t`. -/
theorem exists_ge_of_card_mul_le_sum (f : ℕ → ℚ) (t : ℚ) (m : ℕ)
    (hm : 0 < m)
    (h : (m : ℚ) * t ≤ ∑ k ∈ Finset.range m, f k) :
    ∃ k, k < m ∧ t ≤ f k := by
  by_contra hcon
  push_neg at hcon
  have hlt : ∑ k ∈ Finset.range m, f k < ∑ k ∈ Finset.range m, t :=
    Finset.sum_lt_sum_of_nonempty
      (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hm))
      (fun k hk => hcon k (Finset.mem_range.mp hk))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
  exact not_lt_of_ge h hlt

/-- Some index is at or below the window average. -/
theorem exists_le_average (f : ℕ → ℚ) (m : ℕ) (hm : 0 < m) :
    ∃ k, k < m ∧ f k ≤ (∑ j ∈ Finset.range m, f j) / (m : ℚ) := by
  apply exists_le_of_sum_le_card_mul f _ m hm
  rw [mul_div_cancel₀]
  exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)

/-- Some index is at or above the window average. -/
theorem exists_ge_average (f : ℕ → ℚ) (m : ℕ) (hm : 0 < m) :
    ∃ k, k < m ∧ (∑ j ∈ Finset.range m, f j) / (m : ℚ) ≤ f k := by
  apply exists_ge_of_card_mul_le_sum f _ m hm
  rw [mul_div_cancel₀]
  exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)

/-- Strict total slack `δ > 0` below `m * t` yields an index with
    value at most `t - δ / m`, in particular strictly below `t`. -/
theorem exists_le_sub_slack_div (f : ℕ → ℚ) (t δ : ℚ) (m : ℕ)
    (hm : 0 < m)
    (h : ∑ k ∈ Finset.range m, f k ≤ (m : ℚ) * t - δ) :
    ∃ k, k < m ∧ f k ≤ t - δ / (m : ℚ) := by
  apply exists_le_of_sum_le_card_mul f _ m hm
  have hm' : (m : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
  rw [mul_sub, mul_div_cancel₀ δ hm']
  exact h

/-- Strict total slack yields a strictly good index. -/
theorem exists_lt_of_sum_le_card_mul_sub (f : ℕ → ℚ) (t δ : ℚ) (m : ℕ)
    (hm : 0 < m) (hδ : 0 < δ)
    (h : ∑ k ∈ Finset.range m, f k ≤ (m : ℚ) * t - δ) :
    ∃ k, k < m ∧ f k < t := by
  obtain ⟨k, hk, hkle⟩ := exists_le_sub_slack_div f t δ m hm h
  refine ⟨k, hk, lt_of_le_of_lt hkle ?_⟩
  have hm' : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
  have : 0 < δ / (m : ℚ) := div_pos hδ hm'
  linarith

/-- Pointwise bounds sum to the window bound. -/
theorem sum_le_card_mul_of_forall_le (f : ℕ → ℚ) (t : ℚ) (m : ℕ)
    (h : ∀ k, k < m → f k ≤ t) :
    ∑ k ∈ Finset.range m, f k ≤ (m : ℚ) * t := by
  calc ∑ k ∈ Finset.range m, f k
      ≤ ∑ _k ∈ Finset.range m, t :=
        Finset.sum_le_sum (fun k hk => h k (Finset.mem_range.mp hk))
    _ = (m : ℚ) * t := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Pointwise lower bounds sum to the window lower bound. -/
theorem card_mul_le_sum_of_forall_ge (f : ℕ → ℚ) (t : ℚ) (m : ℕ)
    (h : ∀ k, k < m → t ≤ f k) :
    (m : ℚ) * t ≤ ∑ k ∈ Finset.range m, f k := by
  calc (m : ℚ) * t
      = ∑ _k ∈ Finset.range m, t := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range m, f k :=
        Finset.sum_le_sum (fun k hk => h k (Finset.mem_range.mp hk))

end Collatz.Community.Ledger.FiniteCoreSlackAverage
