import Mathlib

/-! Deep-bin potential mu = 159/500, Gamma < 1.5631
(delegate lean-f13a9e8612a2; source n-08a63a566b, exact integer
scale 10000, ALL PASS paper + finite check).
Abstract conditional only: V-layer classification + finite candidate
check (45940 starts, 6844532 candidates, 0 blockers) are explicit
hypotheses, NOT proved. Proved: exact Phi table bounds, deep bins
V<=-13 margin -1/100, telescoping ratio, Gamma arithmetic.
Unattainable V -5,-6,-11,-12 assigned maxPhi. -/

namespace DeepBinMu318

def phi10000 (v : ℤ) : ℤ :=
    if v ≤ -27 then -138917
    else if v = -26 then -116197
    else if v ≤ -22 then -93477
    else if v = -21 then -82097
    else if v = -20 then -59377
    else if v ≤ -16 then -36657
    else if v = -15 then -25277
    else if v = -14 then -2557
    else if v = -13 then 20163
    else if v = -10 then -2544
    else if v = -9 then 8810
    else if v = -8 then 31530
    else if v = -7 then 31543
    else if v = -4 then 3462
    else if v = -3 then 31530
    else if v = -2 then 65630
    else if v = -1 then 41923
    else 76923

def phi (v : ℤ) : ℚ := phi10000 v / 10000

theorem phi10000_bounds (v : ℤ) :
    -138917 ≤ phi10000 v ∧ phi10000 v ≤ 76923 := by
  unfold phi10000
  by_cases h0 : v ≤ -27
  · rw [if_pos h0]; omega
  rw [if_neg h0]
  by_cases h1 : v = -26
  · rw [if_pos h1]; omega
  rw [if_neg h1]
  by_cases h2 : v ≤ -22
  · rw [if_pos h2]; omega
  rw [if_neg h2]
  by_cases h3 : v = -21
  · rw [if_pos h3]; omega
  rw [if_neg h3]
  by_cases h4 : v = -20
  · rw [if_pos h4]; omega
  rw [if_neg h4]
  by_cases h5 : v ≤ -16
  · rw [if_pos h5]; omega
  rw [if_neg h5]
  by_cases h6 : v = -15
  · rw [if_pos h6]; omega
  rw [if_neg h6]
  by_cases h7 : v = -14
  · rw [if_pos h7]; omega
  rw [if_neg h7]
  by_cases h8 : v = -13
  · rw [if_pos h8]; omega
  rw [if_neg h8]
  by_cases h9 : v = -10
  · rw [if_pos h9]; omega
  rw [if_neg h9]
  by_cases h10 : v = -9
  · rw [if_pos h10]; omega
  rw [if_neg h10]
  by_cases h11 : v = -8
  · rw [if_pos h11]; omega
  rw [if_neg h11]
  by_cases h12 : v = -7
  · rw [if_pos h12]; omega
  rw [if_neg h12]
  by_cases h13 : v = -4
  · rw [if_pos h13]; omega
  rw [if_neg h13]
  by_cases h14 : v = -3
  · rw [if_pos h14]; omega
  rw [if_neg h14]
  by_cases h15 : v = -2
  · rw [if_pos h15]; omega
  rw [if_neg h15]
  by_cases h16 : v = -1
  · rw [if_pos h16]; omega
  rw [if_neg h16]
  omega

theorem phi_bounds (v : ℤ) :
    -138917 / 10000 ≤ phi v ∧ phi v ≤ 76923 / 10000 := by
  obtain ⟨h1, h2⟩ := phi10000_bounds v
  have h1q : ((-138917 : ℤ) : ℚ) ≤ (phi10000 v : ℚ) := by exact_mod_cast h1
  have h2q : (phi10000 v : ℚ) ≤ ((76923 : ℤ) : ℚ) := by exact_mod_cast h2
  push_cast at h1q h2q
  unfold phi
  constructor <;> linarith

theorem phi_range (u v : ℤ) : phi u - phi v ≤ 215840 / 10000 := by
  have hu := (phi_bounds u).2
  have hv := (phi_bounds v).1
  linarith

theorem deep_block_le {v w A S : ℤ} (hv : v ≤ -13)
    (hS8 : 8 ≤ S) (hS25 : S ≤ 25) (hA0 : 0 ≤ A) (hA25 : A ≤ 25)
    (hscore : 25 * A - 6 * S ≤
      (if v ≤ -27 then -27 else if v = -26 then -26
       else if v ≤ -22 then -22 else if v = -21 then -21
       else if v = -20 then -20 else if v ≤ -16 then -16
       else if v = -15 then -15 else if v = -14 then -14
       else -13)) :
    (25 * A - 6 * S : ℚ) + 159 / 500 * S + phi w - phi v ≤ -1 / 100 := by
  have hw := (phi_bounds w).2
  suffices h : (25 * A - 6 * S : ℚ) + 159 / 500 * S
      + 76923 / 10000 - phi v ≤ -1 / 100 by linarith
  have hbin : v ≤ -27 ∨ v = -26 ∨ (v ≤ -22 ∧ -25 ≤ v) ∨ v = -21 ∨ v = -20 ∨ (v ≤ -16 ∧ -19 ≤ v) ∨ v = -15 ∨ v = -14 ∨ v = -13 := by omega
  rcases hbin with h | h | h | h | h | h | h | h | h
  · have hphi : phi10000 v = -138917 := by unfold phi10000; rw [if_pos (by omega : v ≤ -27)]
    have hthr : 25 * A - 6 * S ≤ -27 := by rw [if_pos (by omega : v ≤ -27)] at hscore; exact hscore
    have key : 12500000 * A - 2841000 * S - 50 * phi10000 v + 3851150 ≤ 0 := by
      have hS : S = 8 ∨ S = 9 ∨ S = 10 ∨ S = 11 ∨ S = 12 ∨ S = 13 ∨ S = 14 ∨ S = 15 ∨ S = 16 ∨ S = 17 ∨ S = 18 ∨ S = 19 ∨ S = 20 ∨ S = 21 ∨ S = 22 ∨ S = 23 ∨ S = 24 ∨ S = 25 := by omega
      rcases hS with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    have keyq : ((12500000 * A - 2841000 * S - 50 * phi10000 v + 3851150 : ℤ) : ℚ) ≤ 0 := by exact_mod_cast key
    push_cast at keyq
    have hphiv : phi v = phi10000 v / 10000 := rfl
    rw [hphiv]; linarith [keyq]
  · have hphi : phi10000 v = -116197 := by unfold phi10000; rw [if_neg (by omega : ¬ (v ≤ -27)), if_pos (by omega : v = -26)]
    have hthr : 25 * A - 6 * S ≤ -26 := by rw [if_neg (by omega : ¬ (v ≤ -27)), if_pos (by omega : v = -26)] at hscore; exact hscore
    have key : 12500000 * A - 2841000 * S - 50 * phi10000 v + 3851150 ≤ 0 := by
      have hS : S = 8 ∨ S = 9 ∨ S = 10 ∨ S = 11 ∨ S = 12 ∨ S = 13 ∨ S = 14 ∨ S = 15 ∨ S = 16 ∨ S = 17 ∨ S = 18 ∨ S = 19 ∨ S = 20 ∨ S = 21 ∨ S = 22 ∨ S = 23 ∨ S = 24 ∨ S = 25 := by omega
      rcases hS with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    have keyq : ((12500000 * A - 2841000 * S - 50 * phi10000 v + 3851150 : ℤ) : ℚ) ≤ 0 := by exact_mod_cast key
    push_cast at keyq
    have hphiv : phi v = phi10000 v / 10000 := rfl
    rw [hphiv]; linarith [keyq]
  · have hphi : phi10000 v = -93477 := by unfold phi10000; rw [if_neg (by omega : ¬ (v ≤ -27)), if_neg (by omega : ¬ (v = -26)), if_pos (by omega : v ≤ -22)]
    have hthr : 25 * A - 6 * S ≤ -22 := by rw [if_neg (by omega : ¬ (v ≤ -27)), if_neg (by omega : ¬ (v = -26)), if_pos (by omega : v ≤ -22)] at hscore; exact hscore
    have key : 12500000 * A - 2841000 * S - 50 * phi10000 v + 3851150 ≤ 0 := by
      have hS : S = 8 ∨ S = 9 ∨ S = 10 ∨ S = 11 ∨ S = 12 ∨ S = 13 ∨ S = 14 ∨ S = 15 ∨ S = 16 ∨ S = 17 ∨ S = 18 ∨ S = 19 ∨ S = 20 ∨ S = 21 ∨ S = 22 ∨ S = 23 ∨ S = 24 ∨ S = 25 := by omega
      rcases hS with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    have keyq : ((12500000 * A - 2841000 * S - 50 * phi10000 v + 3851150 : ℤ) : ℚ) ≤ 0 := by exact_mod_cast key
    push_cast at keyq
    have hphiv : phi v = phi10000 v / 10000 := rfl
    rw [hphiv]; linarith [keyq]
  · have hphi : phi10000 v = -82097 := by unfold phi10000; rw [if_neg (by omega : ¬ (v ≤ -27)), if_neg (by omega : ¬ (v = -26)), if_neg (by omega : ¬ (v ≤ -22)), if_pos (by omega : v = -21)]
    have hthr : 25 * A - 6 * S ≤ -21 := by rw [if_neg (by omega : ¬ (v ≤ -27)), if_neg (by omega : ¬ (v = -26)), if_neg (by omega : ¬ (v ≤ -22)), if_pos (by omega : v = -21)] at hscore; exact hscore
    have key : 12500000 * A - 2841000 * S - 50 * phi10000 v + 3851150 ≤ 0 := by
      have hS : S = 8 ∨ S = 9 ∨ S = 10 ∨ S = 11 ∨ S = 12 ∨ S = 13 ∨ S = 14 ∨ S = 15 ∨ S = 16 ∨ S = 17 ∨ S = 18 ∨ S = 19 ∨ S = 20 ∨ S = 21 ∨ S = 22 ∨ S = 23 ∨ S = 24 ∨ S = 25 := by omega
      rcases hS with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    have keyq : ((12500000 * A - 2841000 * S - 50 * phi10000 v + 3851150 : ℤ) : ℚ) ≤ 0 := by exact_mod_cast key
    push_cast at keyq
    have hphiv : phi v = phi10000 v / 10000 := rfl
    rw [hphiv]; linarith [keyq]
  · have hphi : phi10000 v = -59377 := by unfold phi10000; rw [if_neg (by omega : ¬ (v ≤ -27)), if_neg (by omega : ¬ (v = -26)), if_neg (by omega : ¬ (v ≤ -22)), if_neg (by omega : ¬ (v = -21)), if_pos (by omega : v = -20)]
    have hthr : 25 * A - 6 * S ≤ -20 := by rw [if_neg (by omega : ¬ (v ≤ -27)), if_neg (by omega : ¬ (v = -26)), if_neg (by omega : ¬ (v ≤ -22)), if_neg (by omega : ¬ (v = -21)), if_pos (by omega : v = -20)] at hscore; exact hscore
    have key : 12500000 * A - 2841000 * S - 50 * phi10000 v + 3851150 ≤ 0 := by
      have hS : S = 8 ∨ S = 9 ∨ S = 10 ∨ S = 11 ∨ S = 12 ∨ S = 13 ∨ S = 14 ∨ S = 15 ∨ S = 16 ∨ S = 17 ∨ S = 18 ∨ S = 19 ∨ S = 20 ∨ S = 21 ∨ S = 22 ∨ S = 23 ∨ S = 24 ∨ S = 25 := by omega
      rcases hS with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    have keyq : ((12500000 * A - 2841000 * S - 50 * phi10000 v + 3851150 : ℤ) : ℚ) ≤ 0 := by exact_mod_cast key
    push_cast at keyq
    have hphiv : phi v = phi10000 v / 10000 := rfl
    rw [hphiv]; linarith [keyq]
  · have hphi : phi10000 v = -36657 := by unfold phi10000; rw [if_neg (by omega : ¬ (v ≤ -27)), if_neg (by omega : ¬ (v = -26)), if_neg (by omega : ¬ (v ≤ -22)), if_neg (by omega : ¬ (v = -21)), if_neg (by omega : ¬ (v = -20)), if_pos (by omega : v ≤ -16)]
    have hthr : 25 * A - 6 * S ≤ -16 := by rw [if_neg (by omega : ¬ (v ≤ -27)), if_neg (by omega : ¬ (v = -26)), if_neg (by omega : ¬ (v ≤ -22)), if_neg (by omega : ¬ (v = -21)), if_neg (by omega : ¬ (v = -20)), if_pos (by omega : v ≤ -16)] at hscore; exact hscore
    have key : 12500000 * A - 2841000 * S - 50 * phi10000 v + 3851150 ≤ 0 := by
      have hS : S = 8 ∨ S = 9 ∨ S = 10 ∨ S = 11 ∨ S = 12 ∨ S = 13 ∨ S = 14 ∨ S = 15 ∨ S = 16 ∨ S = 17 ∨ S = 18 ∨ S = 19 ∨ S = 20 ∨ S = 21 ∨ S = 22 ∨ S = 23 ∨ S = 24 ∨ S = 25 := by omega
      rcases hS with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    have keyq : ((12500000 * A - 2841000 * S - 50 * phi10000 v + 3851150 : ℤ) : ℚ) ≤ 0 := by exact_mod_cast key
    push_cast at keyq
    have hphiv : phi v = phi10000 v / 10000 := rfl
    rw [hphiv]; linarith [keyq]
  · have hphi : phi10000 v = -25277 := by unfold phi10000; rw [if_neg (by omega : ¬ (v ≤ -27)), if_neg (by omega : ¬ (v = -26)), if_neg (by omega : ¬ (v ≤ -22)), if_neg (by omega : ¬ (v = -21)), if_neg (by omega : ¬ (v = -20)), if_neg (by omega : ¬ (v ≤ -16)), if_pos (by omega : v = -15)]
    have hthr : 25 * A - 6 * S ≤ -15 := by rw [if_neg (by omega : ¬ (v ≤ -27)), if_neg (by omega : ¬ (v = -26)), if_neg (by omega : ¬ (v ≤ -22)), if_neg (by omega : ¬ (v = -21)), if_neg (by omega : ¬ (v = -20)), if_neg (by omega : ¬ (v ≤ -16)), if_pos (by omega : v = -15)] at hscore; exact hscore
    have key : 12500000 * A - 2841000 * S - 50 * phi10000 v + 3851150 ≤ 0 := by
      have hS : S = 8 ∨ S = 9 ∨ S = 10 ∨ S = 11 ∨ S = 12 ∨ S = 13 ∨ S = 14 ∨ S = 15 ∨ S = 16 ∨ S = 17 ∨ S = 18 ∨ S = 19 ∨ S = 20 ∨ S = 21 ∨ S = 22 ∨ S = 23 ∨ S = 24 ∨ S = 25 := by omega
      rcases hS with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    have keyq : ((12500000 * A - 2841000 * S - 50 * phi10000 v + 3851150 : ℤ) : ℚ) ≤ 0 := by exact_mod_cast key
    push_cast at keyq
    have hphiv : phi v = phi10000 v / 10000 := rfl
    rw [hphiv]; linarith [keyq]
  · have hphi : phi10000 v = -2557 := by unfold phi10000; rw [if_neg (by omega : ¬ (v ≤ -27)), if_neg (by omega : ¬ (v = -26)), if_neg (by omega : ¬ (v ≤ -22)), if_neg (by omega : ¬ (v = -21)), if_neg (by omega : ¬ (v = -20)), if_neg (by omega : ¬ (v ≤ -16)), if_neg (by omega : ¬ (v = -15)), if_pos (by omega : v = -14)]
    have hthr : 25 * A - 6 * S ≤ -14 := by rw [if_neg (by omega : ¬ (v ≤ -27)), if_neg (by omega : ¬ (v = -26)), if_neg (by omega : ¬ (v ≤ -22)), if_neg (by omega : ¬ (v = -21)), if_neg (by omega : ¬ (v = -20)), if_neg (by omega : ¬ (v ≤ -16)), if_neg (by omega : ¬ (v = -15)), if_pos (by omega : v = -14)] at hscore; exact hscore
    have key : 12500000 * A - 2841000 * S - 50 * phi10000 v + 3851150 ≤ 0 := by
      have hS : S = 8 ∨ S = 9 ∨ S = 10 ∨ S = 11 ∨ S = 12 ∨ S = 13 ∨ S = 14 ∨ S = 15 ∨ S = 16 ∨ S = 17 ∨ S = 18 ∨ S = 19 ∨ S = 20 ∨ S = 21 ∨ S = 22 ∨ S = 23 ∨ S = 24 ∨ S = 25 := by omega
      rcases hS with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    have keyq : ((12500000 * A - 2841000 * S - 50 * phi10000 v + 3851150 : ℤ) : ℚ) ≤ 0 := by exact_mod_cast key
    push_cast at keyq
    have hphiv : phi v = phi10000 v / 10000 := rfl
    rw [hphiv]; linarith [keyq]
  · have hphi : phi10000 v = 20163 := by unfold phi10000; rw [if_neg (by omega : ¬ (v ≤ -27)), if_neg (by omega : ¬ (v = -26)), if_neg (by omega : ¬ (v ≤ -22)), if_neg (by omega : ¬ (v = -21)), if_neg (by omega : ¬ (v = -20)), if_neg (by omega : ¬ (v ≤ -16)), if_neg (by omega : ¬ (v = -15)), if_neg (by omega : ¬ (v = -14)), if_pos (by omega : v = -13)]
    have hthr : 25 * A - 6 * S ≤ -13 := by rw [if_neg (by omega : ¬ (v ≤ -27)), if_neg (by omega : ¬ (v = -26)), if_neg (by omega : ¬ (v ≤ -22)), if_neg (by omega : ¬ (v = -21)), if_neg (by omega : ¬ (v = -20)), if_neg (by omega : ¬ (v ≤ -16)), if_neg (by omega : ¬ (v = -15)), if_neg (by omega : ¬ (v = -14))] at hscore; exact hscore
    have key : 12500000 * A - 2841000 * S - 50 * phi10000 v + 3851150 ≤ 0 := by
      have hS : S = 8 ∨ S = 9 ∨ S = 10 ∨ S = 11 ∨ S = 12 ∨ S = 13 ∨ S = 14 ∨ S = 15 ∨ S = 16 ∨ S = 17 ∨ S = 18 ∨ S = 19 ∨ S = 20 ∨ S = 21 ∨ S = 22 ∨ S = 23 ∨ S = 24 ∨ S = 25 := by omega
      rcases hS with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    have keyq : ((12500000 * A - 2841000 * S - 50 * phi10000 v + 3851150 : ℤ) : ℚ) ≤ 0 := by exact_mod_cast key
    push_cast at keyq
    have hphiv : phi v = phi10000 v / 10000 := rfl
    rw [hphiv]; linarith [keyq]

/-- Telescoping over n blocks. -/
theorem telescope {n : ℕ} {A S : ℕ → ℤ} {v : ℕ → ℤ}
    (h : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 159 / 500 * S i
      + phi (v (i+1)) - phi (v i) ≤ 0) :
    25 * (∑ i ∈ Finset.range n, (A i : ℚ)) ≤
      2841 / 500 * (∑ i ∈ Finset.range n, (S i : ℚ))
      + phi (v 0) - phi (v n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hn := h n (Nat.lt_succ_self n)
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith [ih', hn]

theorem gamma_lt : (1 : ℚ) / (1 - 2841 / 12500 * (317 / 200))
    = 2500000 / 1599403 ∧ (2500000 : ℚ) / 1599403 < 15631 / 10000 := by
  constructor <;> norm_num

theorem ratio_le {a s : ℚ} (hs : 0 < s)
    (h : 25 * a ≤ 2841 / 500 * s) : a / s ≤ 2841 / 12500 := by
  rw [div_le_iff₀ hs]
  linarith

end DeepBinMu318
