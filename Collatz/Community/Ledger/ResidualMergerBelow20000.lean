-- ResidualMergerBelow20000.lean
-- Finite residual merger for even h < 20000 (lean-46961838bf8d): for buyer
-- B = 82 + 288*h with h even and h < 20000, both arms B and 9*B - 1 reach 2
-- within 400 shortcut steps, hence merge at 2 < B.
--
-- Certificate: 40 kernel-checked chunks of 250 buyers each (`by decide`),
-- mirroring the chunking design of the unlanded formalization in findings
-- n-571434ec25 (ryansandford, lean-6593ce778906; finite scan by tcejvan19,
-- n-c0e7ed2ca0). Independently re-verified in exact arithmetic: all 10000
-- even h reach 2 from both arms within 400 steps (max arrival 336).
--
-- Scope: this finite slice only. No uniform merger bound is claimed; both
-- row-314 callbacks remain open.
import Mathlib
import Collatz.Community.Ledger.ThreeLowPairRank

set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CollatzConjecture.ResidualMergerBelow20000

/-- Bounded reachability of 2 under shortcut iterates (fuel = max clocks). -/
def reachTwoAt : ℕ → ℕ → Bool
  | 0, n => n == 2
  | f + 1, n => if n == 2 then true else reachTwoAt f (shortcutStep n)

theorem reachTwoAt_spec : ∀ {fuel n : ℕ}, reachTwoAt fuel n = true →
    ∃ i, i ≤ fuel ∧ shortcutStep^[i] n = 2
  | 0, n, h => by
      have hn : n = 2 := by simpa [reachTwoAt] using h
      exact ⟨0, le_refl 0, hn⟩
  | f + 1, n, h => by
      by_cases hn : n = 2
      · exact ⟨0, Nat.zero_le _, hn⟩
      · have hstep : reachTwoAt (f + 1) n = reachTwoAt f (shortcutStep n) := by
          simp [reachTwoAt, hn]
        obtain ⟨i, hi, h2⟩ := reachTwoAt_spec (fuel := f) (n := shortcutStep n) (hstep ▸ h)
        exact ⟨i + 1, Nat.succ_le_succ hi, by
          rw [Function.iterate_succ_apply]; exact h2⟩

theorem chunk_0 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (0 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (0 + 2 * j)) - 1) = true := by decide

theorem chunk_1 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (500 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (500 + 2 * j)) - 1) = true := by decide

theorem chunk_2 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (1000 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (1000 + 2 * j)) - 1) = true := by decide

theorem chunk_3 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (1500 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (1500 + 2 * j)) - 1) = true := by decide

theorem chunk_4 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (2000 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (2000 + 2 * j)) - 1) = true := by decide

theorem chunk_5 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (2500 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (2500 + 2 * j)) - 1) = true := by decide

theorem chunk_6 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (3000 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (3000 + 2 * j)) - 1) = true := by decide

theorem chunk_7 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (3500 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (3500 + 2 * j)) - 1) = true := by decide

theorem chunk_8 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (4000 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (4000 + 2 * j)) - 1) = true := by decide

theorem chunk_9 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (4500 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (4500 + 2 * j)) - 1) = true := by decide

theorem chunk_10 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (5000 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (5000 + 2 * j)) - 1) = true := by decide

theorem chunk_11 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (5500 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (5500 + 2 * j)) - 1) = true := by decide

theorem chunk_12 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (6000 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (6000 + 2 * j)) - 1) = true := by decide

theorem chunk_13 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (6500 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (6500 + 2 * j)) - 1) = true := by decide

theorem chunk_14 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (7000 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (7000 + 2 * j)) - 1) = true := by decide

theorem chunk_15 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (7500 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (7500 + 2 * j)) - 1) = true := by decide

theorem chunk_16 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (8000 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (8000 + 2 * j)) - 1) = true := by decide

theorem chunk_17 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (8500 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (8500 + 2 * j)) - 1) = true := by decide

theorem chunk_18 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (9000 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (9000 + 2 * j)) - 1) = true := by decide

theorem chunk_19 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (9500 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (9500 + 2 * j)) - 1) = true := by decide

theorem chunk_20 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (10000 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (10000 + 2 * j)) - 1) = true := by decide

theorem chunk_21 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (10500 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (10500 + 2 * j)) - 1) = true := by decide

theorem chunk_22 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (11000 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (11000 + 2 * j)) - 1) = true := by decide

theorem chunk_23 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (11500 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (11500 + 2 * j)) - 1) = true := by decide

theorem chunk_24 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (12000 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (12000 + 2 * j)) - 1) = true := by decide

theorem chunk_25 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (12500 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (12500 + 2 * j)) - 1) = true := by decide

theorem chunk_26 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (13000 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (13000 + 2 * j)) - 1) = true := by decide

theorem chunk_27 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (13500 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (13500 + 2 * j)) - 1) = true := by decide

theorem chunk_28 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (14000 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (14000 + 2 * j)) - 1) = true := by decide

theorem chunk_29 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (14500 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (14500 + 2 * j)) - 1) = true := by decide

theorem chunk_30 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (15000 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (15000 + 2 * j)) - 1) = true := by decide

theorem chunk_31 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (15500 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (15500 + 2 * j)) - 1) = true := by decide

theorem chunk_32 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (16000 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (16000 + 2 * j)) - 1) = true := by decide

theorem chunk_33 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (16500 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (16500 + 2 * j)) - 1) = true := by decide

theorem chunk_34 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (17000 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (17000 + 2 * j)) - 1) = true := by decide

theorem chunk_35 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (17500 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (17500 + 2 * j)) - 1) = true := by decide

theorem chunk_36 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (18000 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (18000 + 2 * j)) - 1) = true := by decide

theorem chunk_37 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (18500 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (18500 + 2 * j)) - 1) = true := by decide

theorem chunk_38 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (19000 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (19000 + 2 * j)) - 1) = true := by decide

theorem chunk_39 : ∀ j < 250, reachTwoAt 400 (82 + 288 * (19500 + 2 * j)) = true ∧
    reachTwoAt 400 (9 * (82 + 288 * (19500 + 2 * j)) - 1) = true := by decide

theorem chunk_apply {k j : ℕ} (hj : j < 250) (hk : k < 40) :
    reachTwoAt 400 (82 + 288 * (500 * k + 2 * j)) = true ∧
      reachTwoAt 400 (9 * (82 + 288 * (500 * k + 2 * j)) - 1) = true := by
  interval_cases k <;> first | exact chunk_0 j hj | exact chunk_1 j hj | exact chunk_2 j hj | exact chunk_3 j hj | exact chunk_4 j hj | exact chunk_5 j hj | exact chunk_6 j hj | exact chunk_7 j hj | exact chunk_8 j hj | exact chunk_9 j hj | exact chunk_10 j hj | exact chunk_11 j hj | exact chunk_12 j hj | exact chunk_13 j hj | exact chunk_14 j hj | exact chunk_15 j hj | exact chunk_16 j hj | exact chunk_17 j hj | exact chunk_18 j hj | exact chunk_19 j hj | exact chunk_20 j hj | exact chunk_21 j hj | exact chunk_22 j hj | exact chunk_23 j hj | exact chunk_24 j hj | exact chunk_25 j hj | exact chunk_26 j hj | exact chunk_27 j hj | exact chunk_28 j hj | exact chunk_29 j hj | exact chunk_30 j hj | exact chunk_31 j hj | exact chunk_32 j hj | exact chunk_33 j hj | exact chunk_34 j hj | exact chunk_35 j hj | exact chunk_36 j hj | exact chunk_37 j hj | exact chunk_38 j hj | exact chunk_39 j hj

/-- Both arms reach 2 within 400 steps, for every even h < 20000. -/
theorem arms_reach_two {h : ℕ} (heven : Even h) (hlt : h < 20000) :
    (∃ i, i ≤ 400 ∧ shortcutStep^[i] (82 + 288 * h) = 2) ∧
      ∃ j, j ≤ 400 ∧ shortcutStep^[j] (9 * (82 + 288 * h) - 1) = 2 := by
  obtain ⟨j', rfl⟩ := heven
  have hj' : j' < 10000 := by omega
  have hchunk := chunk_apply (k := j' / 250) (j := j' % 250) (by omega) (by omega)
  have hform : 500 * (j' / 250) + 2 * (j' % 250) = 2 * j' := by omega
  rw [hform] at hchunk
  have hform2 : j' + j' = 2 * j' := by ring
  rw [hform2]
  exact ⟨reachTwoAt_spec hchunk.1, reachTwoAt_spec hchunk.2⟩

/-- The two arms merge at the common value 2, below the buyer B. -/
theorem merge_below {h : ℕ} (heven : Even h) (hlt : h < 20000) :
    ∃ m, (∃ i, shortcutStep^[i] (82 + 288 * h) = m) ∧
      (∃ j, shortcutStep^[j] (9 * (82 + 288 * h) - 1) = m) ∧ m < 82 + 288 * h := by
  obtain ⟨⟨i, -, hi⟩, ⟨j, -, hj⟩⟩ := arms_reach_two heven hlt
  exact ⟨2, ⟨i, hi⟩, ⟨j, hj⟩, by omega⟩

theorem label_iterate {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (i n : ℕ) : P n ↔ P (shortcutStep^[i] n) := by
  induction i generalizing n with
  | zero => exact Iff.rfl
  | succ i ih =>
      rw [Function.iterate_succ_apply]
      exact (inv n).trans (ih (shortcutStep n))

/-- On this finite slice, every shortcut-invariant predicate agrees on the
two arms of every even-h buyer below h < 20000. -/
theorem q_of_hinv {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {h : ℕ} (heven : Even h) (hlt : h < 20000) :
    P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1) := by
  obtain ⟨⟨i, -, hi⟩, ⟨j, -, hj⟩⟩ := arms_reach_two heven hlt
  exact ((label_iterate inv i _).trans (by rw [hi])).trans
    ((label_iterate inv j _).trans (by rw [hj])).symm

end CollatzConjecture.ResidualMergerBelow20000
