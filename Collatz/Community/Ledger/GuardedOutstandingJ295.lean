set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 295.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 295, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 295 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 295.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ295

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `iter k n` is the k-fold shortcut iterate. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T (iter k n)

theorem iter_succ (k n : Nat) : iter (k + 1) n = T (iter k n) := rfl

theorem iter_add (m k n : Nat) : iter (m + k) n = iter m (iter k n) := by
  induction m with
  | zero => simp [iter]
  | succ m ih =>
      have e : m + 1 + k = (m + k) + 1 := by omega
      rw [e, iter_succ, ih, ← iter_succ]

theorem iter_one_even (t : Nat) : iter (2 * t) 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have h : 2 * (t + 1) = 2 + 2 * t := by omega
      rw [h, iter_add, ih]
      rfl

theorem iter_one_odd (t : Nat) : iter (2 * t + 1) 1 = 2 := by
  have h : 2 * t + 1 = 1 + 2 * t := by omega
  rw [h, iter_add, iter_one_even]
  rfl

theorem iter_one_eq (s : Nat) :
    iter s 1 = if s % 2 = 0 then 1 else 2 := by
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · have hs : s = 2 * (s / 2) := by omega
    rw [hs, iter_one_even]
    simp [h]
  · have hs : s = 2 * (s / 2) + 1 := by omega
    rw [hs, iter_one_odd]
    simp [h]

/-- Opposite-parity arrivals at 1 never meet at equal clocks. -/
theorem never_meet_of_arrivals {x y a b : Nat}
    (hx : iter a x = 1) (hy : iter b y = 1) (hpar : a % 2 ≠ b % 2) :
    ∀ k, iter k x ≠ iter k y := by
  intro k hk
  have hK : iter (a + b + k) x = iter (a + b + k) y := by
    calc iter (a + b + k) x = iter (a + b) (iter k x) := iter_add (a + b) k x
      _ = iter (a + b) (iter k y) := by rw [hk]
      _ = iter (a + b + k) y := (iter_add (a + b) k y).symm
  have ex : iter (a + b + k) x = iter (b + k) 1 := by
    have e : a + b + k = (b + k) + a := by omega
    rw [e, iter_add, hx]
  have ey : iter (a + b + k) y = iter (a + k) 1 := by
    have e : a + b + k = (a + k) + b := by omega
    rw [e, iter_add, hy]
  rw [ex, ey, iter_one_eq, iter_one_eq] at hK
  have hpar' : (b + k) % 2 ≠ (a + k) % 2 := by omega
  by_cases hb : (b + k) % 2 = 0 <;> by_cases ha : (a + k) % 2 = 0 <;>
    simp [hb, ha] at hK
  · exact hpar' (by rw [hb, ha])
  · exact hpar' (by omega)

/-- Explicit-hinv Q transfer from unequal-clock meeting at 1. -/
theorem q_of_arrivals {P : Nat → Prop} {x y a b : Nat}
    (hinv : ∀ n, P n ↔ P (T n))
    (hx : iter a x = 1) (hy : iter b y = 1) : P x ↔ P y := by
  have key : ∀ (k n : Nat), P n ↔ P (iter k n) := by
    intro k
    induction k with
    | zero => intro n; exact Iff.rfl
    | succ k ih =>
        intro n
        exact (ih n).trans (hinv (iter k n))
  exact (key a x).trans (by rw [hx, ← hy]; exact (key b y).symm)










/-- Cell 0 at j = 295: u = 0 + 295*2 = 590, B = 339922, arrivals 74/71. -/
theorem cell0_arrivals :
    iter 74 339922 = 1 ∧ iter 71 3059297 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 339922 ↔ P 3059297 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 339922 ≠ iter k 3059297 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 295: u = 1 + 295*4 = 1181, B = 680338, arrivals 48/83. -/
theorem cell1_arrivals :
    iter 48 680338 = 1 ∧ iter 83 6123041 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 680338 ↔ P 6123041 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 680338 ≠ iter k 6123041 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 295: u = 7 + 295*8 = 2367, B = 1363474, arrivals 73/122. -/
theorem cell2_arrivals :
    iter 73 1363474 = 1 ∧ iter 122 12271265 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1363474 ↔ P 12271265 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1363474 ≠ iter k 12271265 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 295: u = 11 + 295*16 = 4731, B = 2725138, arrivals 66/66. -/
theorem cell3_arrivals :
    iter 66 2725138 = 1 ∧ iter 66 24526241 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2725138 ↔ P 24526241 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 28, value 48557. -/
theorem cell3_meet : iter 28 2725138 = iter 28 24526241 := by
  decide +kernel
/-- Cell 4 at j = 295: u = 19 + 295*32 = 9459, B = 5448466, arrivals 151/51. -/
theorem cell4_arrivals :
    iter 151 5448466 = 1 ∧ iter 51 49036193 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5448466 ↔ P 49036193 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 150, value 2. -/
theorem cell4_meet : iter 150 5448466 = iter 150 49036193 := by
  decide +kernel
/-- Cell 5 at j = 295: u = 3 + 295*64 = 18883, B = 10876690, arrivals 98/152. -/
theorem cell5_arrivals :
    iter 98 10876690 = 1 ∧ iter 152 97890209 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10876690 ↔ P 97890209 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 151, value 2. -/
theorem cell5_meet : iter 151 10876690 = iter 151 97890209 := by
  decide +kernel
/-- Cell 6 at j = 295: u = 99 + 295*128 = 37859, B = 21806866, arrivals 129/134. -/
theorem cell6_arrivals :
    iter 129 21806866 = 1 ∧ iter 134 196261793 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21806866 ↔ P 196261793 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 21806866 ≠ iter k 196261793 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 295: u = 35 + 295*256 = 75555, B = 43519762, arrivals 89/78. -/
theorem cell7_arrivals :
    iter 89 43519762 = 1 ∧ iter 78 391677857 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43519762 ↔ P 391677857 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 43519762 ≠ iter k 391677857 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 295: u = 419 + 295*512 = 151459, B = 87240466, arrivals 98/98. -/
theorem cell8_arrivals :
    iter 98 87240466 = 1 ∧ iter 98 785164193 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87240466 ↔ P 785164193 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 33, value 145730. -/
theorem cell8_meet : iter 33 87240466 = iter 33 785164193 := by
  decide +kernel
/-- Cell 9 at j = 295: u = 675 + 295*1024 = 302755, B = 174386962, arrivals 137/129. -/
theorem cell9_arrivals :
    iter 137 174386962 = 1 ∧ iter 129 1569482657 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174386962 ↔ P 1569482657 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 136, value 2. -/
theorem cell9_meet : iter 136 174386962 = iter 136 1569482657 := by
  decide +kernel
/-- Cell 10 at j = 295: u = 163 + 295*2048 = 604323, B = 348090130, arrivals 100/84. -/
theorem cell10_arrivals :
    iter 100 348090130 = 1 ∧ iter 84 3132811169 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 348090130 ↔ P 3132811169 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 99, value 2. -/
theorem cell10_meet : iter 99 348090130 = iter 99 3132811169 := by
  decide +kernel
/-- Cell 11 at j = 295: u = 1187 + 295*4096 = 1209507, B = 696676114, arrivals 196/104. -/
theorem cell11_arrivals :
    iter 196 696676114 = 1 ∧ iter 104 6270085025 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 696676114 ↔ P 6270085025 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 195, value 2. -/
theorem cell11_meet : iter 195 696676114 = iter 195 6270085025 := by
  decide +kernel
/-- Cell 12 at j = 295: u = 7331 + 295*8192 = 2423971, B = 1396207378, arrivals 159/159. -/
theorem cell12_arrivals :
    iter 159 1396207378 = 1 ∧ iter 159 12565866401 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1396207378 ↔ P 12565866401 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 153, value 20. -/
theorem cell12_meet : iter 153 1396207378 = iter 153 12565866401 := by
  decide +kernel
/-- Cell 13 at j = 295: u = 3235 + 295*16384 = 4836515, B = 2785832722, arrivals 168/141. -/
theorem cell13_arrivals :
    iter 168 2785832722 = 1 ∧ iter 141 25072494497 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2785832722 ↔ P 25072494497 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2785832722 ≠ iter k 25072494497 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 295: u = 11427 + 295*32768 = 9677987, B = 5574520594, arrivals 123/123. -/
theorem cell14_arrivals :
    iter 123 5574520594 = 1 ∧ iter 123 50170685345 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5574520594 ↔ P 50170685345 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 101, value 4736. -/
theorem cell14_meet : iter 101 5574520594 = iter 101 50170685345 := by
  decide +kernel
/-- Cell 16 at j = 295: u = 27811 + 295*131072 = 38694051, B = 22287773458, arrivals 182/182. -/
theorem cell16_arrivals :
    iter 182 22287773458 = 1 ∧ iter 182 200589961121 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22287773458 ↔ P 200589961121 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 33093533. -/
theorem cell16_meet : iter 30 22287773458 = iter 30 200589961121 := by
  decide +kernel
/-- Cell 17 at j = 295: u = 224419 + 295*262144 = 77556899, B = 44672773906, arrivals 140/164. -/
theorem cell17_arrivals :
    iter 140 44672773906 = 1 ∧ iter 164 402054965153 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44672773906 ↔ P 402054965153 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 163, value 2. -/
theorem cell17_meet : iter 163 44672773906 = iter 163 402054965153 := by
  decide +kernel
/-- Cell 18 at j = 295: u = 93347 + 295*524288 = 154758307, B = 89140784914, arrivals 203/146. -/
theorem cell18_arrivals :
    iter 203 89140784914 = 1 ∧ iter 146 802267064225 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89140784914 ↔ P 802267064225 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 89140784914 ≠ iter k 802267064225 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 295: u = 409824419 + 295*452984832 = 134040349859, B = 77207241518866, arrivals 132/300. -/
theorem cell28_arrivals :
    iter 132 77207241518866 = 1 ∧ iter 300 694865173669793 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77207241518866 ↔ P 694865173669793 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 299, value 2. -/
theorem cell28_meet : iter 299 77207241518866 = iter 299 694865173669793 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 295: [0, 1, 2, 6, 7, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 339922 ≠ iter k 3059297 ∧
    iter k 680338 ≠ iter k 6123041 ∧
    iter k 1363474 ≠ iter k 12271265 ∧
    iter k 21806866 ≠ iter k 196261793 ∧
    iter k 43519762 ≠ iter k 391677857 ∧
    iter k 2785832722 ≠ iter k 25072494497 ∧
    iter k 89140784914 ≠ iter k 802267064225 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell7_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ295
