import Collatz.Community.Ledger.WindowGuardSmallSep

namespace CollatzConjecture.WindowGuardSmallSepMore

set_option maxRecDepth 10000 in
/-- Hit at separation two, depth 41: `T^41 (7570 + 9 * 2^43 * 3) ≡ 82 (mod 288)`. -/
theorem hit_k41 :
    shortcutStep^[41] (7570 + 9 * 2 ^ 43 * (2 * 1 + 1)) % 288 = 82 := by decide

set_option maxRecDepth 10000 in
/-- Hit at separation one, depth 70: `T^70 (7570 + 9 * 2^71 * 13) ≡ 82 (mod 288)`. -/
theorem hit_k70 :
    shortcutStep^[70] (7570 + 9 * 2 ^ 71 * (2 * 6 + 1)) % 288 = 82 := by decide

set_option maxRecDepth 10000 in
/-- Hit at separation two, depth 74: `T^74 (7570 + 9 * 2^76) ≡ 82 (mod 288)`. -/
theorem hit_k74 :
    shortcutStep^[74] (7570 + 9 * 2 ^ 76 * (2 * 0 + 1)) % 288 = 82 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
/-- Hit at separation three, depth 81: `T^81 (7570 + 9 * 2^84 * 3) ≡ 82 (mod 288)`. -/
theorem hit_k81 :
    shortcutStep^[81] (7570 + 9 * 2 ^ 84 * (2 * 1 + 1)) % 288 = 82 := by decide

/-- The universal exclusion is false at separation one inside the window
range `j ≥ 14`, `k ≥ 1` (witness `j = 71`, `t = 6`, `k = 70`). -/
theorem not_universal_sep_one :
    ¬ ∀ j t k : ℕ, 14 ≤ j → 1 ≤ k → j - k = 1 →
      shortcutStep^[k] (7570 + 9 * 2 ^ j * (2 * t + 1)) % 288 ≠ 82 := by
  intro h
  exact (h 71 6 70 (by norm_num) (by norm_num) (by norm_num)) hit_k70

/-- The universal exclusion is false at separation three inside the window
range `j ≥ 14`, `k ≥ 1` (witness `j = 84`, `t = 1`, `k = 81`). -/
theorem not_universal_sep_three :
    ¬ ∀ j t k : ℕ, 14 ≤ j → 1 ≤ k → j - k = 3 →
      shortcutStep^[k] (7570 + 9 * 2 ^ j * (2 * t + 1)) % 288 ≠ 82 := by
  intro h
  exact (h 84 1 81 (by norm_num) (by norm_num) (by norm_num)) hit_k81

#print axioms hit_k41
#print axioms hit_k70
#print axioms hit_k74
#print axioms hit_k81
#print axioms not_universal_sep_one
#print axioms not_universal_sep_three

end CollatzConjecture.WindowGuardSmallSepMore
