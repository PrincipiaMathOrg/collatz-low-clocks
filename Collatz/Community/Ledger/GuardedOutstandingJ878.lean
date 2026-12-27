set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 878.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 878, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 878 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 878.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ878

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










/-- Cell 0 at j = 878: u = 0 + 878*2 = 1756, B = 1011538, arrivals 101/90. -/
theorem cell0_arrivals :
    iter 101 1011538 = 1 ∧ iter 90 9103841 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1011538 ↔ P 9103841 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1011538 ≠ iter k 9103841 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 878: u = 1 + 878*4 = 3513, B = 2023570, arrivals 91/91. -/
theorem cell1_arrivals :
    iter 91 2023570 = 1 ∧ iter 91 18212129 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2023570 ↔ P 18212129 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 23, value 42734. -/
theorem cell1_meet : iter 23 2023570 = iter 23 18212129 := by
  decide +kernel
/-- Cell 2 at j = 878: u = 7 + 878*8 = 7031, B = 4049938, arrivals 122/84. -/
theorem cell2_arrivals :
    iter 122 4049938 = 1 ∧ iter 84 36449441 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4049938 ↔ P 36449441 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 121, value 2. -/
theorem cell2_meet : iter 121 4049938 = iter 121 36449441 := by
  decide +kernel
/-- Cell 3 at j = 878: u = 11 + 878*16 = 14059, B = 8098066, arrivals 77/77. -/
theorem cell3_arrivals :
    iter 77 8098066 = 1 ∧ iter 77 72882593 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8098066 ↔ P 72882593 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 50, value 54848. -/
theorem cell3_meet : iter 50 8098066 = iter 50 72882593 := by
  decide +kernel
/-- Cell 4 at j = 878: u = 19 + 878*32 = 28115, B = 16194322, arrivals 97/94. -/
theorem cell4_arrivals :
    iter 97 16194322 = 1 ∧ iter 94 145748897 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16194322 ↔ P 145748897 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 16194322 ≠ iter k 145748897 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 878: u = 3 + 878*64 = 56195, B = 32368402, arrivals 152/171. -/
theorem cell5_arrivals :
    iter 152 32368402 = 1 ∧ iter 171 291315617 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32368402 ↔ P 291315617 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 32368402 ≠ iter k 291315617 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 878: u = 99 + 878*128 = 112483, B = 64790290, arrivals 99/115. -/
theorem cell6_arrivals :
    iter 99 64790290 = 1 ∧ iter 115 583112609 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64790290 ↔ P 583112609 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 114, value 2. -/
theorem cell6_meet : iter 114 64790290 = iter 114 583112609 := by
  decide +kernel
/-- Cell 7 at j = 878: u = 35 + 878*256 = 224803, B = 129486610, arrivals 97/81. -/
theorem cell7_arrivals :
    iter 97 129486610 = 1 ∧ iter 81 1165379489 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129486610 ↔ P 1165379489 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 96, value 2. -/
theorem cell7_meet : iter 96 129486610 = iter 96 1165379489 := by
  decide +kernel
/-- Cell 8 at j = 878: u = 419 + 878*512 = 449955, B = 259174162, arrivals 147/147. -/
theorem cell8_arrivals :
    iter 147 259174162 = 1 ∧ iter 147 2332567457 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259174162 ↔ P 2332567457 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 29190017. -/
theorem cell8_meet : iter 19 259174162 = iter 19 2332567457 := by
  decide +kernel
/-- Cell 9 at j = 878: u = 675 + 878*1024 = 899747, B = 518254354, arrivals 99/167. -/
theorem cell9_arrivals :
    iter 99 518254354 = 1 ∧ iter 167 4664289185 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 518254354 ↔ P 4664289185 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 166, value 2. -/
theorem cell9_meet : iter 166 518254354 = iter 166 4664289185 := by
  decide +kernel
/-- Cell 10 at j = 878: u = 163 + 878*2048 = 1798307, B = 1035824914, arrivals 130/176. -/
theorem cell10_arrivals :
    iter 130 1035824914 = 1 ∧ iter 176 9322424225 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1035824914 ↔ P 9322424225 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 175, value 2. -/
theorem cell10_meet : iter 175 1035824914 = iter 175 9322424225 := by
  decide +kernel
/-- Cell 11 at j = 878: u = 1187 + 878*4096 = 3597475, B = 2072145682, arrivals 93/139. -/
theorem cell11_arrivals :
    iter 93 2072145682 = 1 ∧ iter 139 18649311137 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2072145682 ↔ P 18649311137 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 138, value 2. -/
theorem cell11_meet : iter 138 2072145682 = iter 138 18649311137 := by
  decide +kernel
/-- Cell 12 at j = 878: u = 7331 + 878*8192 = 7199907, B = 4147146514, arrivals 94/151. -/
theorem cell12_arrivals :
    iter 94 4147146514 = 1 ∧ iter 151 37324318625 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4147146514 ↔ P 37324318625 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4147146514 ≠ iter k 37324318625 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 878: u = 3235 + 878*16384 = 14388387, B = 8287710994, arrivals 141/160. -/
theorem cell13_arrivals :
    iter 141 8287710994 = 1 ∧ iter 160 74589398945 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8287710994 ↔ P 74589398945 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 8287710994 ≠ iter k 74589398945 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 878: u = 11427 + 878*32768 = 28781731, B = 16578277138, arrivals 115/115. -/
theorem cell14_arrivals :
    iter 115 16578277138 = 1 ∧ iter 115 149204494241 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16578277138 ↔ P 149204494241 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 79, value 333443. -/
theorem cell14_meet : iter 79 16578277138 = iter 79 149204494241 := by
  decide +kernel
/-- Cell 16 at j = 878: u = 27811 + 878*131072 = 115109027, B = 66302799634, arrivals 247/144. -/
theorem cell16_arrivals :
    iter 247 66302799634 = 1 ∧ iter 144 596725196705 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66302799634 ↔ P 596725196705 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 66302799634 ≠ iter k 596725196705 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 878: u = 224419 + 878*262144 = 230386851, B = 132702826258, arrivals 137/145. -/
theorem cell17_arrivals :
    iter 137 132702826258 = 1 ∧ iter 145 1194325436321 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132702826258 ↔ P 1194325436321 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 144, value 2. -/
theorem cell17_meet : iter 144 132702826258 = iter 144 1194325436321 := by
  decide +kernel
/-- Cell 18 at j = 878: u = 93347 + 878*524288 = 460418211, B = 265200889618, arrivals 92/165. -/
theorem cell18_arrivals :
    iter 92 265200889618 = 1 ∧ iter 165 2386808006561 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265200889618 ↔ P 2386808006561 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 265200889618 ≠ iter k 2386808006561 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 878: u = 409824419 + 878*452984832 = 398130506915, B = 229323171983122, arrivals 197/197. -/
theorem cell28_arrivals :
    iter 197 229323171983122 = 1 ∧ iter 197 2063908547848097 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229323171983122 ↔ P 2063908547848097 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 63, value 15357379268. -/
theorem cell28_meet : iter 63 229323171983122 = iter 63 2063908547848097 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 878: [0, 4, 5, 12, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1011538 ≠ iter k 9103841 ∧
    iter k 16194322 ≠ iter k 145748897 ∧
    iter k 32368402 ≠ iter k 291315617 ∧
    iter k 4147146514 ≠ iter k 37324318625 ∧
    iter k 8287710994 ≠ iter k 74589398945 ∧
    iter k 66302799634 ≠ iter k 596725196705 ∧
    iter k 265200889618 ≠ iter k 2386808006561 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ878
