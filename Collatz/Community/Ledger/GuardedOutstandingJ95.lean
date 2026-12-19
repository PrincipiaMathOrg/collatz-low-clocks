set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 95.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 95, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 95 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 95.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ95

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










/-- Cell 0 at j = 95: u = 0 + 95*2 = 190, B = 109522, arrivals 139/139. -/
theorem cell0_arrivals :
    iter 139 109522 = 1 ∧ iter 139 985697 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109522 ↔ P 985697 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 57, value 470. -/
theorem cell0_meet : iter 57 109522 = iter 57 985697 := by
  decide +kernel
/-- Cell 1 at j = 95: u = 1 + 95*4 = 381, B = 219538, arrivals 83/64. -/
theorem cell1_arrivals :
    iter 83 219538 = 1 ∧ iter 64 1975841 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219538 ↔ P 1975841 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 219538 ≠ iter k 1975841 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 95: u = 7 + 95*8 = 767, B = 441874, arrivals 103/49. -/
theorem cell2_arrivals :
    iter 103 441874 = 1 ∧ iter 49 3976865 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 441874 ↔ P 3976865 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 102, value 2. -/
theorem cell2_meet : iter 102 441874 = iter 102 3976865 := by
  decide +kernel
/-- Cell 3 at j = 95: u = 11 + 95*16 = 1531, B = 881938, arrivals 96/96. -/
theorem cell3_arrivals :
    iter 96 881938 = 1 ∧ iter 96 7937441 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 881938 ↔ P 7937441 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 36, value 1658. -/
theorem cell3_meet : iter 36 881938 = iter 36 7937441 := by
  decide +kernel
/-- Cell 4 at j = 95: u = 19 + 95*32 = 3059, B = 1762066, arrivals 124/116. -/
theorem cell4_arrivals :
    iter 124 1762066 = 1 ∧ iter 116 15858593 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1762066 ↔ P 15858593 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 123, value 2. -/
theorem cell4_meet : iter 123 1762066 = iter 123 15858593 := by
  decide +kernel
/-- Cell 5 at j = 95: u = 3 + 95*64 = 6083, B = 3503890, arrivals 79/125. -/
theorem cell5_arrivals :
    iter 79 3503890 = 1 ∧ iter 125 31535009 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3503890 ↔ P 31535009 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 124, value 2. -/
theorem cell5_meet : iter 124 3503890 = iter 124 31535009 := by
  decide +kernel
/-- Cell 6 at j = 95: u = 99 + 95*128 = 12259, B = 7061266, arrivals 145/88. -/
theorem cell6_arrivals :
    iter 145 7061266 = 1 ∧ iter 88 63551393 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7061266 ↔ P 63551393 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 7061266 ≠ iter k 63551393 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 95: u = 35 + 95*256 = 24355, B = 14028562, arrivals 127/127. -/
theorem cell7_arrivals :
    iter 127 14028562 = 1 ∧ iter 127 126257057 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14028562 ↔ P 126257057 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 3159992. -/
theorem cell7_meet : iter 18 14028562 = iter 18 126257057 := by
  decide +kernel
/-- Cell 8 at j = 95: u = 419 + 95*512 = 49059, B = 28258066, arrivals 71/71. -/
theorem cell8_arrivals :
    iter 71 28258066 = 1 ∧ iter 71 254322593 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28258066 ↔ P 254322593 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 45, value 2801. -/
theorem cell8_meet : iter 45 28258066 = iter 45 254322593 := by
  decide +kernel
/-- Cell 9 at j = 95: u = 675 + 95*1024 = 97955, B = 56422162, arrivals 91/91. -/
theorem cell9_arrivals :
    iter 91 56422162 = 1 ∧ iter 91 507799457 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56422162 ↔ P 507799457 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 33, value 94250. -/
theorem cell9_meet : iter 33 56422162 = iter 33 507799457 := by
  decide +kernel
/-- Cell 10 at j = 95: u = 163 + 95*2048 = 194723, B = 112160530, arrivals 92/176. -/
theorem cell10_arrivals :
    iter 92 112160530 = 1 ∧ iter 176 1009444769 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112160530 ↔ P 1009444769 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 175, value 2. -/
theorem cell10_meet : iter 175 112160530 = iter 175 1009444769 := by
  decide +kernel
/-- Cell 11 at j = 95: u = 1187 + 95*4096 = 390307, B = 224816914, arrivals 107/139. -/
theorem cell11_arrivals :
    iter 107 224816914 = 1 ∧ iter 139 2023352225 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224816914 ↔ P 2023352225 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 138, value 2. -/
theorem cell11_meet : iter 138 224816914 = iter 138 2023352225 := by
  decide +kernel
/-- Cell 12 at j = 95: u = 7331 + 95*8192 = 785571, B = 452488978, arrivals 121/159. -/
theorem cell12_arrivals :
    iter 121 452488978 = 1 ∧ iter 159 4072400801 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 452488978 ↔ P 4072400801 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 158, value 2. -/
theorem cell12_meet : iter 158 452488978 = iter 158 4072400801 := by
  decide +kernel
/-- Cell 13 at j = 95: u = 3235 + 95*16384 = 1559715, B = 898395922, arrivals 125/125. -/
theorem cell13_arrivals :
    iter 125 898395922 = 1 ∧ iter 125 8085563297 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 898395922 ↔ P 8085563297 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 35, value 1125533. -/
theorem cell13_meet : iter 35 898395922 = iter 35 8085563297 := by
  decide +kernel
/-- Cell 14 at j = 95: u = 11427 + 95*32768 = 3124387, B = 1799646994, arrivals 77/110. -/
theorem cell14_arrivals :
    iter 77 1799646994 = 1 ∧ iter 110 16196822945 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1799646994 ↔ P 16196822945 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 1799646994 ≠ iter k 16196822945 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 95: u = 27811 + 95*131072 = 12479651, B = 7188279058, arrivals 98/228. -/
theorem cell16_arrivals :
    iter 98 7188279058 = 1 ∧ iter 228 64694511521 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7188279058 ↔ P 64694511521 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 227, value 2. -/
theorem cell16_meet : iter 227 7188279058 = iter 227 64694511521 := by
  decide +kernel
/-- Cell 17 at j = 95: u = 224419 + 95*262144 = 25128099, B = 14473785106, arrivals 164/164. -/
theorem cell17_arrivals :
    iter 164 14473785106 = 1 ∧ iter 164 130264065953 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14473785106 ↔ P 130264065953 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 128, value 1316. -/
theorem cell17_meet : iter 128 14473785106 = iter 128 130264065953 := by
  decide +kernel
/-- Cell 18 at j = 95: u = 93347 + 95*524288 = 49900707, B = 28742807314, arrivals 114/165. -/
theorem cell18_arrivals :
    iter 114 28742807314 = 1 ∧ iter 165 258685265825 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28742807314 ↔ P 258685265825 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 28742807314 ≠ iter k 258685265825 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 95: u = 409824419 + 95*452984832 = 43443383459, B = 25023388872466, arrivals 246/200. -/
theorem cell28_arrivals :
    iter 246 25023388872466 = 1 ∧ iter 200 225210499852193 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25023388872466 ↔ P 225210499852193 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 245, value 2. -/
theorem cell28_meet : iter 245 25023388872466 = iter 245 225210499852193 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 95: [1, 6, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 219538 ≠ iter k 1975841 ∧
    iter k 7061266 ≠ iter k 63551393 ∧
    iter k 1799646994 ≠ iter k 16196822945 ∧
    iter k 28742807314 ≠ iter k 258685265825 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ95
