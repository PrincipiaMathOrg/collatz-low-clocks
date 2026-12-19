set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 381.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 381, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 381 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 381.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ381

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










/-- Cell 0 at j = 381: u = 0 + 381*2 = 762, B = 438994, arrivals 65/114. -/
theorem cell0_arrivals :
    iter 65 438994 = 1 ∧ iter 114 3950945 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 438994 ↔ P 3950945 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 438994 ≠ iter k 3950945 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 381: u = 1 + 381*4 = 1525, B = 878482, arrivals 50/115. -/
theorem cell1_arrivals :
    iter 50 878482 = 1 ∧ iter 115 7906337 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 878482 ↔ P 7906337 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 878482 ≠ iter k 7906337 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 381: u = 7 + 381*8 = 3055, B = 1759762, arrivals 113/113. -/
theorem cell2_arrivals :
    iter 113 1759762 = 1 ∧ iter 113 15837857 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1759762 ↔ P 15837857 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 47, value 10595. -/
theorem cell2_meet : iter 47 1759762 = iter 47 15837857 := by
  decide +kernel
/-- Cell 3 at j = 381: u = 11 + 381*16 = 6107, B = 3517714, arrivals 71/71. -/
theorem cell3_arrivals :
    iter 71 3517714 = 1 ∧ iter 71 31659425 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3517714 ↔ P 31659425 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 54, value 497. -/
theorem cell3_meet : iter 54 3517714 = iter 54 31659425 := by
  decide +kernel
/-- Cell 4 at j = 381: u = 19 + 381*32 = 12211, B = 7033618, arrivals 199/88. -/
theorem cell4_arrivals :
    iter 199 7033618 = 1 ∧ iter 88 63302561 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7033618 ↔ P 63302561 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 7033618 ≠ iter k 63302561 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 381: u = 3 + 381*64 = 24387, B = 14046994, arrivals 154/119. -/
theorem cell5_arrivals :
    iter 154 14046994 = 1 ∧ iter 119 126422945 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14046994 ↔ P 126422945 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 14046994 ≠ iter k 126422945 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 381: u = 99 + 381*128 = 48867, B = 28147474, arrivals 71/71. -/
theorem cell6_arrivals :
    iter 71 28147474 = 1 ∧ iter 71 253327265 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28147474 ↔ P 253327265 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 2674829. -/
theorem cell6_meet : iter 24 28147474 = iter 24 253327265 := by
  decide +kernel
/-- Cell 7 at j = 381: u = 35 + 381*256 = 97571, B = 56200978, arrivals 194/105. -/
theorem cell7_arrivals :
    iter 194 56200978 = 1 ∧ iter 105 505808801 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56200978 ↔ P 505808801 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 56200978 ≠ iter k 505808801 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 381: u = 419 + 381*512 = 195491, B = 112602898, arrivals 92/122. -/
theorem cell8_arrivals :
    iter 92 112602898 = 1 ∧ iter 122 1013426081 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112602898 ↔ P 1013426081 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 121, value 2. -/
theorem cell8_meet : iter 121 112602898 = iter 121 1013426081 := by
  decide +kernel
/-- Cell 9 at j = 381: u = 675 + 381*1024 = 390819, B = 225111826, arrivals 77/77. -/
theorem cell9_arrivals :
    iter 77 225111826 = 1 ∧ iter 77 2026006433 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225111826 ↔ P 2026006433 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 60, value 497. -/
theorem cell9_meet : iter 60 225111826 = iter 60 2026006433 := by
  decide +kernel
/-- Cell 10 at j = 381: u = 163 + 381*2048 = 780451, B = 449539858, arrivals 105/197. -/
theorem cell10_arrivals :
    iter 105 449539858 = 1 ∧ iter 197 4045858721 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 449539858 ↔ P 4045858721 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 196, value 2. -/
theorem cell10_meet : iter 196 449539858 = iter 196 4045858721 := by
  decide +kernel
/-- Cell 11 at j = 381: u = 1187 + 381*4096 = 1561763, B = 899575570, arrivals 133/133. -/
theorem cell11_arrivals :
    iter 133 899575570 = 1 ∧ iter 133 8096180129 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 899575570 ↔ P 8096180129 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 24042887. -/
theorem cell11_meet : iter 29 899575570 = iter 29 8096180129 := by
  decide +kernel
/-- Cell 12 at j = 381: u = 7331 + 381*8192 = 3128483, B = 1802006290, arrivals 134/110. -/
theorem cell12_arrivals :
    iter 134 1802006290 = 1 ∧ iter 110 16218056609 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1802006290 ↔ P 16218056609 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 133, value 2. -/
theorem cell12_meet : iter 133 1802006290 = iter 133 16218056609 := by
  decide +kernel
/-- Cell 13 at j = 381: u = 3235 + 381*16384 = 6245539, B = 3597430546, arrivals 111/127. -/
theorem cell13_arrivals :
    iter 111 3597430546 = 1 ∧ iter 127 32376874913 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3597430546 ↔ P 32376874913 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 126, value 2. -/
theorem cell13_meet : iter 126 3597430546 = iter 126 32376874913 := by
  decide +kernel
/-- Cell 14 at j = 381: u = 11427 + 381*32768 = 12496035, B = 7197716242, arrivals 112/112. -/
theorem cell14_arrivals :
    iter 112 7197716242 = 1 ∧ iter 112 64779446177 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7197716242 ↔ P 64779446177 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 76, value 42896. -/
theorem cell14_meet : iter 76 7197716242 = iter 76 64779446177 := by
  decide +kernel
/-- Cell 16 at j = 381: u = 27811 + 381*131072 = 49966243, B = 28780556050, arrivals 100/114. -/
theorem cell16_arrivals :
    iter 100 28780556050 = 1 ∧ iter 114 259025004449 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28780556050 ↔ P 259025004449 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 113, value 2. -/
theorem cell16_meet : iter 113 28780556050 = iter 113 259025004449 := by
  decide +kernel
/-- Cell 17 at j = 381: u = 224419 + 381*262144 = 100101283, B = 57658339090, arrivals 128/131. -/
theorem cell17_arrivals :
    iter 128 57658339090 = 1 ∧ iter 131 518925051809 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57658339090 ↔ P 518925051809 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 57658339090 ≠ iter k 518925051809 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 381: u = 93347 + 381*524288 = 199847075, B = 115111915282, arrivals 132/132. -/
theorem cell18_arrivals :
    iter 132 115111915282 = 1 ∧ iter 132 1036007237537 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115111915282 ↔ P 1036007237537 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 51, value 4812596. -/
theorem cell18_meet : iter 51 115111915282 = iter 51 1036007237537 := by
  decide +kernel
/-- Cell 28 at j = 381: u = 409824419 + 381*452984832 = 172997045411, B = 99646298156818, arrivals 229/229. -/
theorem cell28_arrivals :
    iter 229 99646298156818 = 1 ∧ iter 229 896816683411361 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99646298156818 ↔ P 896816683411361 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 127, value 223445. -/
theorem cell28_meet : iter 127 99646298156818 = iter 127 896816683411361 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 381: [0, 1, 4, 5, 7, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 438994 ≠ iter k 3950945 ∧
    iter k 878482 ≠ iter k 7906337 ∧
    iter k 7033618 ≠ iter k 63302561 ∧
    iter k 14046994 ≠ iter k 126422945 ∧
    iter k 56200978 ≠ iter k 505808801 ∧
    iter k 57658339090 ≠ iter k 518925051809 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ381
