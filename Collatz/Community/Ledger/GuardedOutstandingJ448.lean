set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 448.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 448, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 448 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 448.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ448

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










/-- Cell 0 at j = 448: u = 0 + 448*2 = 896, B = 516178, arrivals 127/165. -/
theorem cell0_arrivals :
    iter 127 516178 = 1 ∧ iter 165 4645601 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 516178 ↔ P 4645601 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 164, value 2. -/
theorem cell0_meet : iter 164 516178 = iter 164 4645601 := by
  decide +kernel
/-- Cell 1 at j = 448: u = 1 + 448*4 = 1793, B = 1032850, arrivals 109/74. -/
theorem cell1_arrivals :
    iter 109 1032850 = 1 ∧ iter 74 9295649 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1032850 ↔ P 9295649 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1032850 ≠ iter k 9295649 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 448: u = 7 + 448*8 = 3591, B = 2068498, arrivals 129/129. -/
theorem cell2_arrivals :
    iter 129 2068498 = 1 ∧ iter 129 18616481 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2068498 ↔ P 18616481 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 72, value 5327. -/
theorem cell2_meet : iter 72 2068498 = iter 72 18616481 := by
  decide +kernel
/-- Cell 3 at j = 448: u = 11 + 448*16 = 7179, B = 4135186, arrivals 149/111. -/
theorem cell3_arrivals :
    iter 149 4135186 = 1 ∧ iter 111 37216673 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4135186 ↔ P 37216673 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 148, value 2. -/
theorem cell3_meet : iter 148 4135186 = iter 148 37216673 := by
  decide +kernel
/-- Cell 4 at j = 448: u = 19 + 448*32 = 14355, B = 8268562, arrivals 77/142. -/
theorem cell4_arrivals :
    iter 77 8268562 = 1 ∧ iter 142 74417057 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8268562 ↔ P 74417057 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 8268562 ≠ iter k 74417057 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 448: u = 3 + 448*64 = 28675, B = 16516882, arrivals 94/94. -/
theorem cell5_arrivals :
    iter 94 16516882 = 1 ∧ iter 94 148651937 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16516882 ↔ P 148651937 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 19, value 1860248. -/
theorem cell5_meet : iter 19 16516882 = iter 19 148651937 := by
  decide +kernel
/-- Cell 6 at j = 448: u = 99 + 448*128 = 57443, B = 33087250, arrivals 114/133. -/
theorem cell6_arrivals :
    iter 114 33087250 = 1 ∧ iter 133 297785249 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33087250 ↔ P 297785249 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 33087250 ≠ iter k 297785249 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 448: u = 35 + 448*256 = 114723, B = 66080530, arrivals 126/126. -/
theorem cell7_arrivals :
    iter 126 66080530 = 1 ∧ iter 126 594724769 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66080530 ↔ P 594724769 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 6615515. -/
theorem cell7_meet : iter 16 66080530 = iter 16 594724769 := by
  decide +kernel
/-- Cell 8 at j = 448: u = 419 + 448*512 = 229795, B = 132362002, arrivals 200/200. -/
theorem cell8_arrivals :
    iter 200 132362002 = 1 ∧ iter 200 1191258017 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132362002 ↔ P 1191258017 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 9938360. -/
theorem cell8_meet : iter 18 132362002 = iter 18 1191258017 := by
  decide +kernel
/-- Cell 9 at j = 448: u = 675 + 448*1024 = 459427, B = 264630034, arrivals 182/79. -/
theorem cell9_arrivals :
    iter 182 264630034 = 1 ∧ iter 79 2381670305 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264630034 ↔ P 2381670305 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 264630034 ≠ iter k 2381670305 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 448: u = 163 + 448*2048 = 917667, B = 528576274, arrivals 80/194. -/
theorem cell10_arrivals :
    iter 80 528576274 = 1 ∧ iter 194 4757186465 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 528576274 ↔ P 4757186465 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 193, value 2. -/
theorem cell10_meet : iter 193 528576274 = iter 193 4757186465 := by
  decide +kernel
/-- Cell 11 at j = 448: u = 1187 + 448*4096 = 1836195, B = 1057648402, arrivals 184/195. -/
theorem cell11_arrivals :
    iter 184 1057648402 = 1 ∧ iter 195 9518835617 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1057648402 ↔ P 9518835617 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1057648402 ≠ iter k 9518835617 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 448: u = 7331 + 448*8192 = 3677347, B = 2118151954, arrivals 85/147. -/
theorem cell12_arrivals :
    iter 85 2118151954 = 1 ∧ iter 147 19063367585 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2118151954 ↔ P 19063367585 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 146, value 2. -/
theorem cell12_meet : iter 146 2118151954 = iter 146 19063367585 := by
  decide +kernel
/-- Cell 13 at j = 448: u = 3235 + 448*16384 = 7343267, B = 4229721874, arrivals 159/121. -/
theorem cell13_arrivals :
    iter 159 4229721874 = 1 ∧ iter 121 38067496865 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4229721874 ↔ P 38067496865 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 158, value 2. -/
theorem cell13_meet : iter 158 4229721874 = iter 158 38067496865 := by
  decide +kernel
/-- Cell 14 at j = 448: u = 11427 + 448*32768 = 14691491, B = 8462298898, arrivals 122/122. -/
theorem cell14_arrivals :
    iter 122 8462298898 = 1 ∧ iter 122 76160690081 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8462298898 ↔ P 76160690081 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 107, value 38. -/
theorem cell14_meet : iter 107 8462298898 = iter 107 76160690081 := by
  decide +kernel
/-- Cell 16 at j = 448: u = 27811 + 448*131072 = 58748067, B = 33838886674, arrivals 124/105. -/
theorem cell16_arrivals :
    iter 124 33838886674 = 1 ∧ iter 105 304549980065 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33838886674 ↔ P 304549980065 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 33838886674 ≠ iter k 304549980065 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 448: u = 224419 + 448*262144 = 117664931, B = 67775000338, arrivals 90/125. -/
theorem cell17_arrivals :
    iter 90 67775000338 = 1 ∧ iter 125 609975003041 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67775000338 ↔ P 609975003041 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 67775000338 ≠ iter k 609975003041 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 448: u = 93347 + 448*524288 = 234974371, B = 135345237778, arrivals 202/202. -/
theorem cell18_arrivals :
    iter 202 135345237778 = 1 ∧ iter 202 1218107140001 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135345237778 ↔ P 1218107140001 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 48, value 5029787. -/
theorem cell18_meet : iter 48 135345237778 = iter 48 1218107140001 := by
  decide +kernel
/-- Cell 28 at j = 448: u = 409824419 + 448*452984832 = 203347029155, B = 117127888793362, arrivals 158/158. -/
theorem cell28_arrivals :
    iter 158 117127888793362 = 1 ∧ iter 158 1054150999140257 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117127888793362 ↔ P 1054150999140257 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 135, value 344. -/
theorem cell28_meet : iter 135 117127888793362 = iter 135 1054150999140257 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 448: [1, 4, 6, 9, 11, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1032850 ≠ iter k 9295649 ∧
    iter k 8268562 ≠ iter k 74417057 ∧
    iter k 33087250 ≠ iter k 297785249 ∧
    iter k 264630034 ≠ iter k 2381670305 ∧
    iter k 1057648402 ≠ iter k 9518835617 ∧
    iter k 33838886674 ≠ iter k 304549980065 ∧
    iter k 67775000338 ≠ iter k 609975003041 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ448
