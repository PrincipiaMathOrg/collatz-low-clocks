set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 963.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 963, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 963 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 963.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ963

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










/-- Cell 0 at j = 963: u = 0 + 963*2 = 1926, B = 1109458, arrivals 93/136. -/
theorem cell0_arrivals :
    iter 93 1109458 = 1 ∧ iter 136 9985121 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1109458 ↔ P 9985121 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1109458 ≠ iter k 9985121 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 963: u = 1 + 963*4 = 3853, B = 2219410, arrivals 183/183. -/
theorem cell1_arrivals :
    iter 183 2219410 = 1 ∧ iter 183 19974689 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2219410 ↔ P 19974689 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 76, value 3215. -/
theorem cell1_meet : iter 76 2219410 = iter 76 19974689 := by
  decide +kernel
/-- Cell 2 at j = 963: u = 7 + 963*8 = 7711, B = 4441618, arrivals 81/111. -/
theorem cell2_arrivals :
    iter 81 4441618 = 1 ∧ iter 111 39974561 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4441618 ↔ P 39974561 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 110, value 2. -/
theorem cell2_meet : iter 110 4441618 = iter 110 39974561 := by
  decide +kernel
/-- Cell 3 at j = 963: u = 11 + 963*16 = 15419, B = 8881426, arrivals 112/96. -/
theorem cell3_arrivals :
    iter 112 8881426 = 1 ∧ iter 96 79932833 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8881426 ↔ P 79932833 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 111, value 2. -/
theorem cell3_meet : iter 111 8881426 = iter 111 79932833 := by
  decide +kernel
/-- Cell 4 at j = 963: u = 19 + 963*32 = 30835, B = 17761042, arrivals 83/102. -/
theorem cell4_arrivals :
    iter 83 17761042 = 1 ∧ iter 102 159849377 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17761042 ↔ P 159849377 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 17761042 ≠ iter k 159849377 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 963: u = 3 + 963*64 = 61635, B = 35501842, arrivals 187/141. -/
theorem cell5_arrivals :
    iter 187 35501842 = 1 ∧ iter 141 319516577 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35501842 ↔ P 319516577 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 186, value 2. -/
theorem cell5_meet : iter 186 35501842 = iter 186 319516577 := by
  decide +kernel
/-- Cell 6 at j = 963: u = 99 + 963*128 = 123363, B = 71057170, arrivals 226/115. -/
theorem cell6_arrivals :
    iter 226 71057170 = 1 ∧ iter 115 639514529 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71057170 ↔ P 639514529 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 71057170 ≠ iter k 639514529 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 963: u = 35 + 963*256 = 246563, B = 142020370, arrivals 189/124. -/
theorem cell7_arrivals :
    iter 189 142020370 = 1 ∧ iter 124 1278183329 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142020370 ↔ P 1278183329 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 142020370 ≠ iter k 1278183329 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 963: u = 419 + 963*512 = 493475, B = 284241682, arrivals 125/155. -/
theorem cell8_arrivals :
    iter 125 284241682 = 1 ∧ iter 155 2558175137 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284241682 ↔ P 2558175137 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 154, value 2. -/
theorem cell8_meet : iter 154 284241682 = iter 154 2558175137 := by
  decide +kernel
/-- Cell 9 at j = 963: u = 675 + 963*1024 = 986787, B = 568389394, arrivals 118/137. -/
theorem cell9_arrivals :
    iter 118 568389394 = 1 ∧ iter 137 5115504545 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 568389394 ↔ P 5115504545 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 568389394 ≠ iter k 5115504545 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 963: u = 163 + 963*2048 = 1972387, B = 1136094994, arrivals 146/192. -/
theorem cell10_arrivals :
    iter 146 1136094994 = 1 ∧ iter 192 10224854945 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1136094994 ↔ P 10224854945 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 191, value 2. -/
theorem cell10_meet : iter 191 1136094994 = iter 191 10224854945 := by
  decide +kernel
/-- Cell 11 at j = 963: u = 1187 + 963*4096 = 3945635, B = 2272685842, arrivals 139/193. -/
theorem cell11_arrivals :
    iter 139 2272685842 = 1 ∧ iter 193 20454172577 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2272685842 ↔ P 20454172577 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 192, value 2. -/
theorem cell11_meet : iter 192 2272685842 = iter 192 20454172577 := by
  decide +kernel
/-- Cell 12 at j = 963: u = 7331 + 963*8192 = 7896227, B = 4548226834, arrivals 121/232. -/
theorem cell12_arrivals :
    iter 121 4548226834 = 1 ∧ iter 232 40934041505 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4548226834 ↔ P 40934041505 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4548226834 ≠ iter k 40934041505 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 963: u = 3235 + 963*16384 = 15781027, B = 9089871634, arrivals 138/157. -/
theorem cell13_arrivals :
    iter 138 9089871634 = 1 ∧ iter 157 81808844705 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9089871634 ↔ P 81808844705 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 9089871634 ≠ iter k 81808844705 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 963: u = 11427 + 963*32768 = 31567011, B = 18182598418, arrivals 177/177. -/
theorem cell14_arrivals :
    iter 177 18182598418 = 1 ∧ iter 177 163643385761 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18182598418 ↔ P 163643385761 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 44, value 97302728. -/
theorem cell14_meet : iter 44 18182598418 = iter 44 163643385761 := by
  decide +kernel
/-- Cell 16 at j = 963: u = 27811 + 963*131072 = 126250147, B = 72720084754, arrivals 141/179. -/
theorem cell16_arrivals :
    iter 141 72720084754 = 1 ∧ iter 179 654480762785 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72720084754 ↔ P 654480762785 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 178, value 2. -/
theorem cell16_meet : iter 178 72720084754 = iter 178 654480762785 := by
  decide +kernel
/-- Cell 17 at j = 963: u = 224419 + 963*262144 = 252669091, B = 145537396498, arrivals 126/194. -/
theorem cell17_arrivals :
    iter 126 145537396498 = 1 ∧ iter 194 1309836568481 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145537396498 ↔ P 1309836568481 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 193, value 2. -/
theorem cell17_meet : iter 193 145537396498 = iter 193 1309836568481 := by
  decide +kernel
/-- Cell 18 at j = 963: u = 93347 + 963*524288 = 504982691, B = 290870030098, arrivals 173/195. -/
theorem cell18_arrivals :
    iter 173 290870030098 = 1 ∧ iter 195 2617830270881 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290870030098 ↔ P 2617830270881 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 194, value 2. -/
theorem cell18_meet : iter 194 290870030098 = iter 194 2617830270881 := by
  decide +kernel
/-- Cell 28 at j = 963: u = 409824419 + 963*452984832 = 436634217635, B = 251501309357842, arrivals 216/300. -/
theorem cell28_arrivals :
    iter 216 251501309357842 = 1 ∧ iter 300 2263511784220577 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251501309357842 ↔ P 2263511784220577 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 299, value 2. -/
theorem cell28_meet : iter 299 251501309357842 = iter 299 2263511784220577 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 963: [0, 4, 6, 7, 9, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1109458 ≠ iter k 9985121 ∧
    iter k 17761042 ≠ iter k 159849377 ∧
    iter k 71057170 ≠ iter k 639514529 ∧
    iter k 142020370 ≠ iter k 1278183329 ∧
    iter k 568389394 ≠ iter k 5115504545 ∧
    iter k 4548226834 ≠ iter k 40934041505 ∧
    iter k 9089871634 ≠ iter k 81808844705 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ963
