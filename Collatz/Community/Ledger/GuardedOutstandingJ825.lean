set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 825.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 825, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 825 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 825.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ825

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










/-- Cell 0 at j = 825: u = 0 + 825*2 = 1650, B = 950482, arrivals 55/112. -/
theorem cell0_arrivals :
    iter 55 950482 = 1 ∧ iter 112 8554337 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 950482 ↔ P 8554337 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 950482 ≠ iter k 8554337 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 825: u = 1 + 825*4 = 3301, B = 1901458, arrivals 102/205. -/
theorem cell1_arrivals :
    iter 102 1901458 = 1 ∧ iter 205 17113121 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1901458 ↔ P 17113121 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1901458 ≠ iter k 17113121 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 825: u = 7 + 825*8 = 6607, B = 3805714, arrivals 87/160. -/
theorem cell2_arrivals :
    iter 87 3805714 = 1 ∧ iter 160 34251425 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3805714 ↔ P 34251425 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3805714 ≠ iter k 34251425 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 825: u = 11 + 825*16 = 13211, B = 7609618, arrivals 104/58. -/
theorem cell3_arrivals :
    iter 104 7609618 = 1 ∧ iter 58 68486561 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7609618 ↔ P 68486561 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 103, value 2. -/
theorem cell3_meet : iter 103 7609618 = iter 103 68486561 := by
  decide +kernel
/-- Cell 4 at j = 825: u = 19 + 825*32 = 26419, B = 15217426, arrivals 200/170. -/
theorem cell4_arrivals :
    iter 200 15217426 = 1 ∧ iter 170 136956833 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15217426 ↔ P 136956833 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 199, value 2. -/
theorem cell4_meet : iter 199 15217426 = iter 199 136956833 := by
  decide +kernel
/-- Cell 5 at j = 825: u = 3 + 825*64 = 52803, B = 30414610, arrivals 106/106. -/
theorem cell5_arrivals :
    iter 106 30414610 = 1 ∧ iter 106 273731489 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30414610 ↔ P 273731489 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 33, value 4115252. -/
theorem cell5_meet : iter 33 30414610 = iter 33 273731489 := by
  decide +kernel
/-- Cell 6 at j = 825: u = 99 + 825*128 = 105699, B = 60882706, arrivals 164/164. -/
theorem cell6_arrivals :
    iter 164 60882706 = 1 ∧ iter 164 547944353 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60882706 ↔ P 547944353 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 6857039. -/
theorem cell6_meet : iter 19 60882706 = iter 19 547944353 := by
  decide +kernel
/-- Cell 7 at j = 825: u = 35 + 825*256 = 211235, B = 121671442, arrivals 127/127. -/
theorem cell7_arrivals :
    iter 127 121671442 = 1 ∧ iter 127 1095042977 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121671442 ↔ P 1095042977 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 18271325. -/
theorem cell7_meet : iter 17 121671442 = iter 17 1095042977 := by
  decide +kernel
/-- Cell 8 at j = 825: u = 419 + 825*512 = 422819, B = 243543826, arrivals 166/166. -/
theorem cell8_arrivals :
    iter 166 243543826 = 1 ∧ iter 166 2191894433 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243543826 ↔ P 2191894433 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 88, value 776. -/
theorem cell8_meet : iter 88 243543826 = iter 88 2191894433 := by
  decide +kernel
/-- Cell 9 at j = 825: u = 675 + 825*1024 = 845475, B = 486993682, arrivals 83/83. -/
theorem cell9_arrivals :
    iter 83 486993682 = 1 ∧ iter 83 4382943137 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 486993682 ↔ P 4382943137 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 50, value 13574. -/
theorem cell9_meet : iter 50 486993682 = iter 50 4382943137 := by
  decide +kernel
/-- Cell 10 at j = 825: u = 163 + 825*2048 = 1689763, B = 973303570, arrivals 168/111. -/
theorem cell10_arrivals :
    iter 168 973303570 = 1 ∧ iter 111 8759732129 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 973303570 ↔ P 8759732129 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 973303570 ≠ iter k 8759732129 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 825: u = 1187 + 825*4096 = 3380387, B = 1947102994, arrivals 131/215. -/
theorem cell11_arrivals :
    iter 131 1947102994 = 1 ∧ iter 215 17523926945 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1947102994 ↔ P 17523926945 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 214, value 2. -/
theorem cell11_meet : iter 214 1947102994 = iter 214 17523926945 := by
  decide +kernel
/-- Cell 12 at j = 825: u = 7331 + 825*8192 = 6765731, B = 3897061138, arrivals 151/189. -/
theorem cell12_arrivals :
    iter 151 3897061138 = 1 ∧ iter 189 35073550241 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3897061138 ↔ P 35073550241 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 188, value 2. -/
theorem cell12_meet : iter 188 3897061138 = iter 188 35073550241 := by
  decide +kernel
/-- Cell 13 at j = 825: u = 3235 + 825*16384 = 13520035, B = 7787540242, arrivals 133/152. -/
theorem cell13_arrivals :
    iter 133 7787540242 = 1 ∧ iter 152 70087862177 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7787540242 ↔ P 70087862177 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7787540242 ≠ iter k 70087862177 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 825: u = 11427 + 825*32768 = 27045027, B = 15577935634, arrivals 134/137. -/
theorem cell14_arrivals :
    iter 134 15577935634 = 1 ∧ iter 137 140201420705 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15577935634 ↔ P 140201420705 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 15577935634 ≠ iter k 140201420705 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 825: u = 27811 + 825*131072 = 108162211, B = 62301433618, arrivals 139/136. -/
theorem cell16_arrivals :
    iter 139 62301433618 = 1 ∧ iter 136 560712902561 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62301433618 ↔ P 560712902561 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 62301433618 ≠ iter k 560712902561 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 825: u = 224419 + 825*262144 = 216493219, B = 124700094226, arrivals 213/213. -/
theorem cell17_arrivals :
    iter 213 124700094226 = 1 ∧ iter 213 1122300848033 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124700094226 ↔ P 1122300848033 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 80, value 1254062. -/
theorem cell17_meet : iter 80 124700094226 = iter 80 1122300848033 := by
  decide +kernel
/-- Cell 18 at j = 825: u = 93347 + 825*524288 = 432630947, B = 249195425554, arrivals 157/157. -/
theorem cell18_arrivals :
    iter 157 249195425554 = 1 ∧ iter 157 2242758829985 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249195425554 ↔ P 2242758829985 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 147, value 11. -/
theorem cell18_meet : iter 147 249195425554 = iter 147 2242758829985 := by
  decide +kernel
/-- Cell 28 at j = 825: u = 409824419 + 825*452984832 = 374122310819, B = 215494451031826, arrivals 189/330. -/
theorem cell28_arrivals :
    iter 189 215494451031826 = 1 ∧ iter 330 1939450059286433 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215494451031826 ↔ P 1939450059286433 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 215494451031826 ≠ iter k 1939450059286433 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 825: [0, 1, 2, 10, 13, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 950482 ≠ iter k 8554337 ∧
    iter k 1901458 ≠ iter k 17113121 ∧
    iter k 3805714 ≠ iter k 34251425 ∧
    iter k 973303570 ≠ iter k 8759732129 ∧
    iter k 7787540242 ≠ iter k 70087862177 ∧
    iter k 15577935634 ≠ iter k 140201420705 ∧
    iter k 62301433618 ≠ iter k 560712902561 ∧
    iter k 215494451031826 ≠ iter k 1939450059286433 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ825
