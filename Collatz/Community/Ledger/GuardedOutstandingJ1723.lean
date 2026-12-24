set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1723.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1723, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1723 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1723.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1723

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










/-- Cell 0 at j = 1723: u = 0 + 1723*2 = 3446, B = 1984978, arrivals 121/113. -/
theorem cell0_arrivals :
    iter 121 1984978 = 1 ∧ iter 113 17864801 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1984978 ↔ P 17864801 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 120, value 2. -/
theorem cell0_meet : iter 120 1984978 = iter 120 17864801 := by
  decide +kernel
/-- Cell 1 at j = 1723: u = 1 + 1723*4 = 6893, B = 3970450, arrivals 103/84. -/
theorem cell1_arrivals :
    iter 103 3970450 = 1 ∧ iter 84 35734049 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3970450 ↔ P 35734049 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3970450 ≠ iter k 35734049 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1723: u = 7 + 1723*8 = 13791, B = 7943698, arrivals 85/85. -/
theorem cell2_arrivals :
    iter 85 7943698 = 1 ∧ iter 85 71493281 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7943698 ↔ P 71493281 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 55, value 1682. -/
theorem cell2_meet : iter 55 7943698 = iter 55 71493281 := by
  decide +kernel
/-- Cell 3 at j = 1723: u = 11 + 1723*16 = 27579, B = 15885586, arrivals 116/135. -/
theorem cell3_arrivals :
    iter 116 15885586 = 1 ∧ iter 135 142970273 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15885586 ↔ P 142970273 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 15885586 ≠ iter k 142970273 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1723: u = 19 + 1723*32 = 55155, B = 31769362, arrivals 87/171. -/
theorem cell4_arrivals :
    iter 87 31769362 = 1 ∧ iter 171 285924257 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31769362 ↔ P 285924257 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 170, value 2. -/
theorem cell4_meet : iter 170 31769362 = iter 170 285924257 := by
  decide +kernel
/-- Cell 5 at j = 1723: u = 3 + 1723*64 = 110275, B = 63518482, arrivals 88/88. -/
theorem cell5_arrivals :
    iter 88 63518482 = 1 ∧ iter 88 571666337 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63518482 ↔ P 571666337 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 65, value 1064. -/
theorem cell5_meet : iter 65 63518482 = iter 65 571666337 := by
  decide +kernel
/-- Cell 6 at j = 1723: u = 99 + 1723*128 = 220643, B = 127090450, arrivals 230/89. -/
theorem cell6_arrivals :
    iter 230 127090450 = 1 ∧ iter 89 1143814049 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127090450 ↔ P 1143814049 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 127090450 ≠ iter k 1143814049 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1723: u = 35 + 1723*256 = 441123, B = 254086930, arrivals 117/128. -/
theorem cell7_arrivals :
    iter 117 254086930 = 1 ∧ iter 128 2286782369 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254086930 ↔ P 2286782369 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 254086930 ≠ iter k 2286782369 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1723: u = 419 + 1723*512 = 882595, B = 508374802, arrivals 91/202. -/
theorem cell8_arrivals :
    iter 91 508374802 = 1 ∧ iter 202 4575373217 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 508374802 ↔ P 4575373217 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 508374802 ≠ iter k 4575373217 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1723: u = 675 + 1723*1024 = 1765027, B = 1016655634, arrivals 103/92. -/
theorem cell9_arrivals :
    iter 103 1016655634 = 1 ∧ iter 92 9149900705 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1016655634 ↔ P 9149900705 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1016655634 ≠ iter k 9149900705 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1723: u = 163 + 1723*2048 = 3528867, B = 2032627474, arrivals 120/120. -/
theorem cell10_arrivals :
    iter 120 2032627474 = 1 ∧ iter 120 18293647265 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2032627474 ↔ P 18293647265 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 75, value 2693. -/
theorem cell10_meet : iter 75 2032627474 = iter 75 18293647265 := by
  decide +kernel
/-- Cell 11 at j = 1723: u = 1187 + 1723*4096 = 7058595, B = 4065750802, arrivals 189/189. -/
theorem cell11_arrivals :
    iter 189 4065750802 = 1 ∧ iter 189 36591757217 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4065750802 ↔ P 36591757217 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 54, value 5163167. -/
theorem cell11_meet : iter 54 4065750802 = iter 54 36591757217 := by
  decide +kernel
/-- Cell 12 at j = 1723: u = 7331 + 1723*8192 = 14122147, B = 8134356754, arrivals 125/141. -/
theorem cell12_arrivals :
    iter 125 8134356754 = 1 ∧ iter 141 73209210785 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8134356754 ↔ P 73209210785 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 140, value 2. -/
theorem cell12_meet : iter 140 8134356754 = iter 140 73209210785 := by
  decide +kernel
/-- Cell 13 at j = 1723: u = 3235 + 1723*16384 = 28232867, B = 16262131474, arrivals 134/199. -/
theorem cell13_arrivals :
    iter 134 16262131474 = 1 ∧ iter 199 146359183265 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16262131474 ↔ P 146359183265 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 16262131474 ≠ iter k 146359183265 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1723: u = 11427 + 1723*32768 = 56470691, B = 32527118098, arrivals 97/181. -/
theorem cell14_arrivals :
    iter 97 32527118098 = 1 ∧ iter 181 292744062881 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32527118098 ↔ P 292744062881 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 180, value 2. -/
theorem cell14_meet : iter 180 32527118098 = iter 180 292744062881 := by
  decide +kernel
/-- Cell 16 at j = 1723: u = 27811 + 1723*131072 = 225864867, B = 130098163474, arrivals 126/126. -/
theorem cell16_arrivals :
    iter 126 130098163474 = 1 ∧ iter 126 1170883471265 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130098163474 ↔ P 1170883471265 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 257564702. -/
theorem cell16_meet : iter 28 130098163474 = iter 28 1170883471265 := by
  decide +kernel
/-- Cell 17 at j = 1723: u = 224419 + 1723*262144 = 451898531, B = 260293553938, arrivals 184/211. -/
theorem cell17_arrivals :
    iter 184 260293553938 = 1 ∧ iter 211 2342641985441 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260293553938 ↔ P 2342641985441 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 260293553938 ≠ iter k 2342641985441 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1723: u = 93347 + 1723*524288 = 903441571, B = 520382344978, arrivals 185/131. -/
theorem cell18_arrivals :
    iter 185 520382344978 = 1 ∧ iter 131 4683441104801 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 520382344978 ↔ P 4683441104801 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 184, value 2. -/
theorem cell18_meet : iter 184 520382344978 = iter 184 4683441104801 := by
  decide +kernel
/-- Cell 28 at j = 1723: u = 409824419 + 1723*452984832 = 780902689955, B = 449799949414162, arrivals 155/155. -/
theorem cell28_arrivals :
    iter 155 449799949414162 = 1 ∧ iter 155 4048199544727457 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 449799949414162 ↔ P 4048199544727457 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 138, value 1478. -/
theorem cell28_meet : iter 138 449799949414162 = iter 138 4048199544727457 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1723: [1, 3, 6, 7, 8, 9, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3970450 ≠ iter k 35734049 ∧
    iter k 15885586 ≠ iter k 142970273 ∧
    iter k 127090450 ≠ iter k 1143814049 ∧
    iter k 254086930 ≠ iter k 2286782369 ∧
    iter k 508374802 ≠ iter k 4575373217 ∧
    iter k 1016655634 ≠ iter k 9149900705 ∧
    iter k 16262131474 ≠ iter k 146359183265 ∧
    iter k 260293553938 ≠ iter k 2342641985441 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1723
