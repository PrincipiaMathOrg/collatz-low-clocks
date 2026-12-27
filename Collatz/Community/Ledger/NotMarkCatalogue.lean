import Mathlib.Tactic

namespace NotMarkCatalogue

theorem residues : (1614 : ℕ) % 262144 = 1614 ∧ 148 % 1024 = 148 ∧
    3325 % 2097152 = 3325 ∧ 400 % 1024 = 400 := by norm_num
theorem moduli : (262144 : ℕ) = 2 ^ 18 ∧ 2097152 = 2 ^ 21 ∧ 1024 = 2 ^ 10 := by norm_num
theorem hits : (3 : ℕ) + 0 + 0 + 0 = 3 := by norm_num

end NotMarkCatalogue
