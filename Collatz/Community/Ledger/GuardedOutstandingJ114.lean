set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 114.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 114, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 114 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 114.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ114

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










/-- Cell 0 at j = 114: u = 0 + 114*2 = 228, B = 131410, arrivals 68/87. -/
theorem cell0_arrivals :
    iter 68 131410 = 1 ∧ iter 87 1182689 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131410 ↔ P 1182689 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 131410 ≠ iter k 1182689 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 114: u = 1 + 114*4 = 457, B = 263314, arrivals 107/107. -/
theorem cell1_arrivals :
    iter 107 263314 = 1 ∧ iter 107 2369825 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263314 ↔ P 2369825 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 41, value 47. -/
theorem cell1_meet : iter 41 263314 = iter 41 2369825 := by
  decide +kernel
/-- Cell 2 at j = 114: u = 7 + 114*8 = 919, B = 529426, arrivals 81/100. -/
theorem cell2_arrivals :
    iter 81 529426 = 1 ∧ iter 100 4764833 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 529426 ↔ P 4764833 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 529426 ≠ iter k 4764833 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 114: u = 11 + 114*16 = 1835, B = 1057042, arrivals 101/117. -/
theorem cell3_arrivals :
    iter 101 1057042 = 1 ∧ iter 117 9513377 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1057042 ↔ P 9513377 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 116, value 2. -/
theorem cell3_meet : iter 116 1057042 = iter 116 9513377 := by
  decide +kernel
/-- Cell 4 at j = 114: u = 19 + 114*32 = 3667, B = 2112274, arrivals 110/213. -/
theorem cell4_arrivals :
    iter 110 2112274 = 1 ∧ iter 213 19010465 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2112274 ↔ P 19010465 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 2112274 ≠ iter k 19010465 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 114: u = 3 + 114*64 = 7299, B = 4204306, arrivals 119/65. -/
theorem cell5_arrivals :
    iter 119 4204306 = 1 ∧ iter 65 37838753 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4204306 ↔ P 37838753 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 118, value 2. -/
theorem cell5_meet : iter 118 4204306 = iter 118 37838753 := by
  decide +kernel
/-- Cell 6 at j = 114: u = 99 + 114*128 = 14691, B = 8462098, arrivals 120/120. -/
theorem cell6_arrivals :
    iter 120 8462098 = 1 ∧ iter 120 76158881 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8462098 ↔ P 76158881 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 69, value 2153. -/
theorem cell6_meet : iter 69 8462098 = iter 69 76158881 := by
  decide +kernel
/-- Cell 7 at j = 114: u = 35 + 114*256 = 29219, B = 16830226, arrivals 121/121. -/
theorem cell7_arrivals :
    iter 121 16830226 = 1 ∧ iter 121 151472033 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16830226 ↔ P 151472033 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 36, value 284654. -/
theorem cell7_meet : iter 36 16830226 = iter 36 151472033 := by
  decide +kernel
/-- Cell 8 at j = 114: u = 419 + 114*512 = 58787, B = 33861394, arrivals 179/179. -/
theorem cell8_arrivals :
    iter 179 33861394 = 1 ∧ iter 179 304752545 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33861394 ↔ P 304752545 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 5720564. -/
theorem cell8_meet : iter 20 33861394 = iter 20 304752545 := by
  decide +kernel
/-- Cell 9 at j = 114: u = 675 + 114*1024 = 117411, B = 67628818, arrivals 107/134. -/
theorem cell9_arrivals :
    iter 107 67628818 = 1 ∧ iter 134 608659361 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67628818 ↔ P 608659361 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 67628818 ≠ iter k 608659361 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 114: u = 163 + 114*2048 = 233635, B = 134573842, arrivals 97/108. -/
theorem cell10_arrivals :
    iter 97 134573842 = 1 ∧ iter 108 1211164577 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134573842 ↔ P 1211164577 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 134573842 ≠ iter k 1211164577 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 114: u = 1187 + 114*4096 = 468131, B = 269643538, arrivals 109/274. -/
theorem cell11_arrivals :
    iter 109 269643538 = 1 ∧ iter 274 2426791841 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269643538 ↔ P 2426791841 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 269643538 ≠ iter k 2426791841 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 114: u = 7331 + 114*8192 = 941219, B = 542142226, arrivals 126/110. -/
theorem cell12_arrivals :
    iter 126 542142226 = 1 ∧ iter 110 4879280033 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 542142226 ↔ P 4879280033 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 125, value 2. -/
theorem cell12_meet : iter 125 542142226 = iter 125 4879280033 := by
  decide +kernel
/-- Cell 13 at j = 114: u = 3235 + 114*16384 = 1871011, B = 1077702418, arrivals 95/95. -/
theorem cell13_arrivals :
    iter 95 1077702418 = 1 ∧ iter 95 9699321761 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1077702418 ↔ P 9699321761 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 34, value 24303098. -/
theorem cell13_meet : iter 34 1077702418 = iter 34 9699321761 := by
  decide +kernel
/-- Cell 14 at j = 114: u = 11427 + 114*32768 = 3746979, B = 2158259986, arrivals 112/101. -/
theorem cell14_arrivals :
    iter 112 2158259986 = 1 ∧ iter 101 19424339873 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2158259986 ↔ P 19424339873 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 2158259986 ≠ iter k 19424339873 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 114: u = 27811 + 114*131072 = 14970019, B = 8622731026, arrivals 149/149. -/
theorem cell16_arrivals :
    iter 149 8622731026 = 1 ∧ iter 149 77604579233 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8622731026 ↔ P 77604579233 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 39, value 6076559. -/
theorem cell16_meet : iter 39 8622731026 = iter 39 77604579233 := by
  decide +kernel
/-- Cell 17 at j = 114: u = 224419 + 114*262144 = 30108835, B = 17342689042, arrivals 115/188. -/
theorem cell17_arrivals :
    iter 115 17342689042 = 1 ∧ iter 188 156084201377 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17342689042 ↔ P 156084201377 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 17342689042 ≠ iter k 156084201377 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 114: u = 93347 + 114*524288 = 59862179, B = 34480615186, arrivals 200/200. -/
theorem cell18_arrivals :
    iter 200 34480615186 = 1 ∧ iter 200 310325536673 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34480615186 ↔ P 310325536673 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 54, value 14595842. -/
theorem cell18_meet : iter 54 34480615186 = iter 54 310325536673 := by
  decide +kernel
/-- Cell 28 at j = 114: u = 409824419 + 114*452984832 = 52050095267, B = 29980854873874, arrivals 140/140. -/
theorem cell28_arrivals :
    iter 140 29980854873874 = 1 ∧ iter 140 269827693864865 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29980854873874 ↔ P 269827693864865 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 58, value 264397223. -/
theorem cell28_meet : iter 58 29980854873874 = iter 58 269827693864865 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 114: [0, 2, 4, 9, 10, 11, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 131410 ≠ iter k 1182689 ∧
    iter k 529426 ≠ iter k 4764833 ∧
    iter k 2112274 ≠ iter k 19010465 ∧
    iter k 67628818 ≠ iter k 608659361 ∧
    iter k 134573842 ≠ iter k 1211164577 ∧
    iter k 269643538 ≠ iter k 2426791841 ∧
    iter k 2158259986 ≠ iter k 19424339873 ∧
    iter k 17342689042 ≠ iter k 156084201377 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ114
