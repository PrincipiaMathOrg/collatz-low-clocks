import Mathlib

namespace CollatzConjecture.SignedH2Contact8

/-- The shortcut map: halve if even, otherwise `(3n+1)/2`. -/
def T (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem T_even {n : ℕ} (h : n % 2 = 0) : T n = n / 2 := by
  simp [T, h]

theorem T_odd {n : ℕ} (h : n % 2 = 1) : T n = (3 * n + 1) / 2 := by
  have hn : ¬ (n % 2 = 0) := by omega
  simp [T, hn]

/-- Left orbit: `665 + 729v` with `v = 137 + 256w` follows the parity word
`01001100` and reaches `10604 + 19683w` after 8 steps. -/
theorem left_iterate (w : ℕ) :
    T^[8] (665 + 729 * (137 + 256 * w)) = 10604 + 19683 * w := by
  have s0 : 665 + 729 * (137 + 256 * w) = 100538 + 186624 * w := by ring
  have s1 : T (100538 + 186624 * w) = 50269 + 93312 * w := by
    rw [T_even (by omega)]; omega
  have s2 : T (50269 + 93312 * w) = 75404 + 139968 * w := by
    rw [T_odd (by omega)]; omega
  have s3 : T (75404 + 139968 * w) = 37702 + 69984 * w := by
    rw [T_even (by omega)]; omega
  have s4 : T (37702 + 69984 * w) = 18851 + 34992 * w := by
    rw [T_even (by omega)]; omega
  have s5 : T (18851 + 34992 * w) = 28277 + 52488 * w := by
    rw [T_odd (by omega)]; omega
  have s6 : T (28277 + 52488 * w) = 42416 + 78732 * w := by
    rw [T_odd (by omega)]; omega
  have s7 : T (42416 + 78732 * w) = 21208 + 39366 * w := by
    rw [T_even (by omega)]; omega
  have s8 : T (21208 + 39366 * w) = 10604 + 19683 * w := by
    rw [T_even (by omega)]; omega
  simp only [Function.iterate_succ_apply]
  rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, Function.iterate_zero_apply]

/-- Right orbit: `5975 + 6561v` with `v = 137 + 256w` follows the parity word
`00000001` and reaches the same value `10604 + 19683w` after 8 steps. -/
theorem right_iterate (w : ℕ) :
    T^[8] (5975 + 6561 * (137 + 256 * w)) = 10604 + 19683 * w := by
  have s0 : 5975 + 6561 * (137 + 256 * w) = 904832 + 1679616 * w := by ring
  have s1 : T (904832 + 1679616 * w) = 452416 + 839808 * w := by
    rw [T_even (by omega)]; omega
  have s2 : T (452416 + 839808 * w) = 226208 + 419904 * w := by
    rw [T_even (by omega)]; omega
  have s3 : T (226208 + 419904 * w) = 113104 + 209952 * w := by
    rw [T_even (by omega)]; omega
  have s4 : T (113104 + 209952 * w) = 56552 + 104976 * w := by
    rw [T_even (by omega)]; omega
  have s5 : T (56552 + 104976 * w) = 28276 + 52488 * w := by
    rw [T_even (by omega)]; omega
  have s6 : T (28276 + 52488 * w) = 14138 + 26244 * w := by
    rw [T_even (by omega)]; omega
  have s7 : T (14138 + 26244 * w) = 7069 + 13122 * w := by
    rw [T_even (by omega)]; omega
  have s8 : T (7069 + 13122 * w) = 10604 + 19683 * w := by
    rw [T_odd (by omega)]; omega
  simp only [Function.iterate_succ_apply]
  rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, Function.iterate_zero_apply]

/-- The Δ=8 signed H2 contact identity: for every `v` with `v % 256 = 137`,
the two level-8 signed starts meet after exactly 8 shortcut steps. -/
theorem contact8 {v : ℕ} (hv : v % 256 = 137) :
    T^[8] (665 + 729 * v) = T^[8] (5975 + 6561 * v) := by
  have hdecomp := Nat.div_add_mod v 256
  obtain ⟨w, hw⟩ : ∃ w, v = 137 + 256 * w := ⟨v / 256, by omega⟩
  rw [hw, left_iterate, right_iterate]

end CollatzConjecture.SignedH2Contact8

#print axioms CollatzConjecture.SignedH2Contact8.contact8
