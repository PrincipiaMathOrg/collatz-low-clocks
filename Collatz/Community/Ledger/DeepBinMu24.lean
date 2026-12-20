import Mathlib

/-! Deep-bin potential mu = 6/25, Gamma < 1.57526
(delegate lean-f26d2afb7ed0; source n-6116ce17b6, exact integer
scale 1300, paper + finite check).
Abstract conditional only: V-bin classification (layers V>=-13: 45940,
V>=-18: 121274, V>=-24: 931498) and the finite candidate check
(121274 starts, 5306188 candidates, 0 blockers) are explicit
hypotheses, NOT proved here. Proved: exact Phi table bounds, deep
bins V<=-19 analytic margin, telescoping ratio A/S <= 144/625,
Gamma arithmetic 15625/9919 < 1.57526.
Unattainable V -5,-6,-11,-12 (and V>0) assigned maxPhi 100/13. -/

namespace DeepBinMu24

def phi1300 (v : ℤ) : ℤ :=
    if v ≤ -25 then -14300
    else if v ≤ -19 then -7150
    else if v ≤ -14 then -2210
    else if v = -13 then 390
    else if v = -10 then 0
    else if v = -9 then 5000
    else if v = -8 then 7500
    else if v = -7 then 7111
    else if v = -4 then 5000
    else if v = -3 then 7500
    else if v = -2 then 9867
    else 10000

def phi (v : ℤ) : ℚ := phi1300 v / 1300

theorem phi1300_bounds (v : ℤ) :
    -14300 ≤ phi1300 v ∧ phi1300 v ≤ 10000 := by
  unfold phi1300
  split_ifs <;> omega

theorem phi_bounds (v : ℤ) :
    -11 ≤ phi v ∧ phi v ≤ 100 / 13 := by
  obtain ⟨h1, h2⟩ := phi1300_bounds v
  have h1q : ((-14300 : ℤ) : ℚ) ≤ (phi1300 v : ℚ) := by exact_mod_cast h1
  have h2q : (phi1300 v : ℚ) ≤ ((10000 : ℤ) : ℚ) := by exact_mod_cast h2
  push_cast at h1q h2q
  unfold phi
  constructor <;> linarith

theorem phi_range (u v : ℤ) : phi u - phi v ≤ 243 / 13 := by
  have hu := (phi_bounds u).2
  have hv := (phi_bounds v).1
  linarith

/-- Deep bins are analytic: for V ≤ -19 the optimal returning word
(score ≤ -25 resp. ≤ -19, S ∈ [8,25]) beats the potential by
at least 31/650, using attainability of score = 25A - 6S. -/
theorem deep_block_le {v w A S : ℤ} (hv : v ≤ -19)
    (hS8 : 8 ≤ S) (hS25 : S ≤ 25) (hA0 : 0 ≤ A) (hA25 : A ≤ 25)
    (hscore : 25 * A - 6 * S ≤ (if v ≤ -25 then -25 else -19)) :
    (25 * A - 6 * S : ℚ) + 6 / 25 * S + phi w - phi v ≤ -31 / 650 := by
  have hw := (phi_bounds w).2
  suffices h : (25 * A - 6 * S : ℚ) + 6 / 25 * S
      + 100 / 13 - phi v ≤ -31 / 650 by linarith
  have key : 1300 * (25 * A - 6 * S) + 312 * S + 10000 - phi1300 v ≤ -62 := by
    have hS : S = 8 ∨ S = 9 ∨ S = 10 ∨ S = 11 ∨ S = 12 ∨ S = 13 ∨
        S = 14 ∨ S = 15 ∨ S = 16 ∨ S = 17 ∨ S = 18 ∨ S = 19 ∨
        S = 20 ∨ S = 21 ∨ S = 22 ∨ S = 23 ∨ S = 24 ∨ S = 25 := by omega
    by_cases h1 : v ≤ -25
    · rw [if_pos h1] at hscore
      have hp : phi1300 v = -14300 := by
        unfold phi1300; rw [if_pos h1]
      rw [hp]
      rcases hS with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    · rw [if_neg h1] at hscore
      have hp : phi1300 v = -7150 := by
        unfold phi1300; rw [if_neg h1, if_pos hv]
      rw [hp]
      rcases hS with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have keyq : ((1300 * (25 * A - 6 * S) + 312 * S + 10000 - phi1300 v : ℤ) : ℚ)
      ≤ -62 := by exact_mod_cast key
  push_cast at keyq
  have hphiv : phi v = phi1300 v / 1300 := rfl
  rw [hphiv]
  linarith [keyq]

/-- Telescoping over n blocks: block inequality implies ratio bound. -/
theorem telescope {n : ℕ} {A S : ℕ → ℤ} {v : ℕ → ℤ}
    (h : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 6 / 25 * S i
      + phi (v (i+1)) - phi (v i) ≤ 0) :
    25 * (∑ i ∈ Finset.range n, (A i : ℚ)) ≤
      144 / 25 * (∑ i ∈ Finset.range n, (S i : ℚ))
      + phi (v 0) - phi (v n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hn := h n (Nat.lt_succ_self n)
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith [ih', hn]

theorem gamma_lt : (1 : ℚ) / (1 - 144 / 625 * (317 / 200))
    = 15625 / 9919 ∧ (15625 : ℚ) / 9919 < 157526 / 100000 := by
  constructor <;> norm_num

theorem ratio_le {a s : ℚ} (hs : 0 < s)
    (h : 25 * a ≤ 144 / 25 * s) : a / s ≤ 144 / 625 := by
  rw [div_le_iff₀ hs]
  linarith

end DeepBinMu24
