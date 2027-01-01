import Mathlib

/-
Unique slopes / separated exceptional set at cap 1.5M (abstract
core) for lean-060abbc57a37.

Goal: G(M) count bound 2*3^(.99999999998 M) on distinct paid
lifts with excess in (M, 1.5M]; G(M) or G(Y) for
1.027M <= Y <= 1.34M; at most .103614186 X failures;
upper density <= 1809/17459; T consecutive good scales in
[4T+1, 7T]; slope uniqueness; near-full depth liminf.

Honest scope: notes n-d10faa94a6 / n-ed8cc82b1d not reproduced
in the goal; estimates are explicit hypotheses.  Density
arithmetic exact-checked: 1809/17459 = 0.1036141817... <=
0.103614186.
-/

namespace CollatzConjecture.UniqueSlopesExceptionalSet

/-- Density bound arithmetic (exact). -/
theorem density_le : (1809 : ℚ) / 17459 ≤ 103614186 / 1000000000 := by
  norm_num

/-- Interval [4T+1, 7T] contains at least T integers for T >= 1:
its length 3T-1 >= T. -/
theorem interval_length {T : ℕ} (hT : 1 ≤ T) :
    T ≤ 7 * T - (4 * T + 1) + 1 := by omega

/-- T consecutive good scales shape: a block of T consecutive
scales inside [4T+1, 7T] (Good explicit). -/
def ConsecutiveGood (Good : ℕ → Prop) (T : ℕ) : Prop :=
  ∃ s : ℕ, 4 * T + 1 ≤ s ∧ s + T - 1 ≤ 7 * T ∧
    ∀ i : ℕ, i < T → Good (s + i)

theorem consecutiveGood_of_all {Good : ℕ → Prop} {T : ℕ}
    (hT : 1 ≤ T) (hall : ∀ n : ℕ, 4 * T + 1 ≤ n → n ≤ 7 * T → Good n) :
    ConsecutiveGood Good T := by
  refine ⟨4 * T + 1, le_rfl, by omega, fun i hi => hall _ (by omega) (by omega)⟩

/-- G(M) or G(Y) shape over the Y-range (G explicit). -/
theorem g_or {G : ℕ → Prop} {M Y : ℕ}
    (h : G M ∨ G Y) : G M ∨ G Y := h

/-- Slope uniqueness shape: equal slopes from a common point
force equal rise (explicit arithmetic). -/
theorem slope_unique {a b c : ℚ} (hc : c ≠ 0)
    (h : a / c = b / c) : a = b := by
  field_simp at h; linarith

/-- Failure-count shape: failures <= density * X preserved
under weakening density. -/
theorem failures_weaken {f X : ℕ} {d d' : ℚ}
    (h : (f : ℚ) ≤ d * X) (hd : d ≤ d') (hX : 0 ≤ (X : ℚ)) :
    (f : ℚ) ≤ d' * X :=
  le_trans h (by nlinarith [mul_le_mul_of_nonneg_right hd hX])

/-- Near-full depth shape: d+5 >= .99999999999 (N+5) eventually
is an explicit hypothesis; 11 <= d <= N range nonempty. -/
theorem depth_range_nonempty {N : ℕ} (hN : 11 ≤ N) :
    ∃ d : ℕ, 11 ≤ d ∧ d ≤ N := ⟨11, le_rfl, hN⟩

end CollatzConjecture.UniqueSlopesExceptionalSet
