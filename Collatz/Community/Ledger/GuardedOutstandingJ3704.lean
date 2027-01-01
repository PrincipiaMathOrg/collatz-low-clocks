set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3704.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3704, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3704 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3704.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3704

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










/-- Cell 0 at j = 3704: u = 0 + 3704*2 = 7408, B = 4267090, arrivals 203/157. -/
theorem cell0_arrivals :
    iter 203 4267090 = 1 ∧ iter 157 38403809 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4267090 ↔ P 38403809 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 202, value 2. -/
theorem cell0_meet : iter 202 4267090 = iter 202 38403809 := by
  decide +kernel
/-- Cell 1 at j = 3704: u = 1 + 3704*4 = 14817, B = 8534674, arrivals 177/69. -/
theorem cell1_arrivals :
    iter 177 8534674 = 1 ∧ iter 69 76812065 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8534674 ↔ P 76812065 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 176, value 2. -/
theorem cell1_meet : iter 176 8534674 = iter 176 76812065 := by
  decide +kernel
/-- Cell 2 at j = 3704: u = 7 + 3704*8 = 29639, B = 17072146, arrivals 113/86. -/
theorem cell2_arrivals :
    iter 113 17072146 = 1 ∧ iter 86 153649313 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17072146 ↔ P 153649313 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17072146 ≠ iter k 153649313 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3704: u = 11 + 3704*16 = 59275, B = 34142482, arrivals 133/87. -/
theorem cell3_arrivals :
    iter 133 34142482 = 1 ∧ iter 87 307282337 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34142482 ↔ P 307282337 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 132, value 2. -/
theorem cell3_meet : iter 132 34142482 = iter 132 307282337 := by
  decide +kernel
/-- Cell 4 at j = 3704: u = 19 + 3704*32 = 118547, B = 68283154, arrivals 104/142. -/
theorem cell4_arrivals :
    iter 104 68283154 = 1 ∧ iter 142 614548385 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68283154 ↔ P 614548385 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 141, value 2. -/
theorem cell4_meet : iter 141 68283154 = iter 141 614548385 := by
  decide +kernel
/-- Cell 5 at j = 3704: u = 3 + 3704*64 = 237059, B = 136546066, arrivals 135/89. -/
theorem cell5_arrivals :
    iter 135 136546066 = 1 ∧ iter 89 1228914593 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136546066 ↔ P 1228914593 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 134, value 2. -/
theorem cell5_meet : iter 134 136546066 = iter 134 1228914593 := by
  decide +kernel
/-- Cell 6 at j = 3704: u = 99 + 3704*128 = 474211, B = 273145618, arrivals 147/285. -/
theorem cell6_arrivals :
    iter 147 273145618 = 1 ∧ iter 285 2458310561 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273145618 ↔ P 2458310561 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 284, value 2. -/
theorem cell6_meet : iter 284 273145618 = iter 284 2458310561 := by
  decide +kernel
/-- Cell 7 at j = 3704: u = 35 + 3704*256 = 948259, B = 546197266, arrivals 110/110. -/
theorem cell7_arrivals :
    iter 110 546197266 = 1 ∧ iter 110 4915775393 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 546197266 ↔ P 4915775393 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 54681401. -/
theorem cell7_meet : iter 16 546197266 = iter 16 4915775393 := by
  decide +kernel
/-- Cell 8 at j = 3704: u = 419 + 3704*512 = 1896867, B = 1092595474, arrivals 111/111. -/
theorem cell8_arrivals :
    iter 111 1092595474 = 1 ∧ iter 111 9833359265 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1092595474 ↔ P 9833359265 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 82037189. -/
theorem cell8_meet : iter 18 1092595474 = iter 18 9833359265 := by
  decide +kernel
/-- Cell 9 at j = 3704: u = 675 + 3704*1024 = 3793571, B = 2185096978, arrivals 288/147. -/
theorem cell9_arrivals :
    iter 288 2185096978 = 1 ∧ iter 147 19665872801 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2185096978 ↔ P 19665872801 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2185096978 ≠ iter k 19665872801 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3704: u = 163 + 3704*2048 = 7585955, B = 4369510162, arrivals 167/251. -/
theorem cell10_arrivals :
    iter 167 4369510162 = 1 ∧ iter 251 39325591457 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4369510162 ↔ P 39325591457 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 250, value 2. -/
theorem cell10_meet : iter 250 4369510162 = iter 250 39325591457 := by
  decide +kernel
/-- Cell 11 at j = 3704: u = 1187 + 3704*4096 = 15172771, B = 8739516178, arrivals 179/179. -/
theorem cell11_arrivals :
    iter 179 8739516178 = 1 ∧ iter 179 78655645601 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8739516178 ↔ P 78655645601 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 61, value 21069740. -/
theorem cell11_meet : iter 61 8739516178 = iter 61 78655645601 := by
  decide +kernel
/-- Cell 12 at j = 3704: u = 7331 + 3704*8192 = 30350499, B = 17481887506, arrivals 150/115. -/
theorem cell12_arrivals :
    iter 150 17481887506 = 1 ∧ iter 115 157336987553 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17481887506 ↔ P 157336987553 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17481887506 ≠ iter k 157336987553 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3704: u = 3235 + 3704*16384 = 60689571, B = 34957192978, arrivals 143/151. -/
theorem cell13_arrivals :
    iter 143 34957192978 = 1 ∧ iter 151 314614736801 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34957192978 ↔ P 314614736801 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 150, value 2. -/
theorem cell13_meet : iter 150 34957192978 = iter 150 314614736801 := by
  decide +kernel
/-- Cell 14 at j = 3704: u = 11427 + 3704*32768 = 121384099, B = 69917241106, arrivals 133/190. -/
theorem cell14_arrivals :
    iter 133 69917241106 = 1 ∧ iter 190 629255169953 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69917241106 ↔ P 629255169953 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 69917241106 ≠ iter k 629255169953 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3704: u = 27811 + 3704*131072 = 485518499, B = 279658655506, arrivals 184/219. -/
theorem cell16_arrivals :
    iter 184 279658655506 = 1 ∧ iter 219 2516927899553 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279658655506 ↔ P 2516927899553 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 279658655506 ≠ iter k 2516927899553 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3704: u = 224419 + 3704*262144 = 971205795, B = 559414538002, arrivals 155/277. -/
theorem cell17_arrivals :
    iter 155 559414538002 = 1 ∧ iter 277 5034730842017 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 559414538002 ↔ P 5034730842017 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 276, value 2. -/
theorem cell17_meet : iter 276 559414538002 = iter 276 5034730842017 := by
  decide +kernel
/-- Cell 18 at j = 3704: u = 93347 + 3704*524288 = 1942056099, B = 1118624313106, arrivals 194/221. -/
theorem cell18_arrivals :
    iter 194 1118624313106 = 1 ∧ iter 221 10067618817953 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1118624313106 ↔ P 10067618817953 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1118624313106 ≠ iter k 10067618817953 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3704: u = 409824419 + 3704*452984832 = 1678265642147, B = 966681009876754, arrivals 126/126. -/
theorem cell28_arrivals :
    iter 126 966681009876754 = 1 ∧ iter 126 8700129088890785 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 966681009876754 ↔ P 8700129088890785 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 65, value 599416373. -/
theorem cell28_meet : iter 65 966681009876754 = iter 65 8700129088890785 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3704: [2, 9, 12, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17072146 ≠ iter k 153649313 ∧
    iter k 2185096978 ≠ iter k 19665872801 ∧
    iter k 17481887506 ≠ iter k 157336987553 ∧
    iter k 69917241106 ≠ iter k 629255169953 ∧
    iter k 279658655506 ≠ iter k 2516927899553 ∧
    iter k 1118624313106 ≠ iter k 10067618817953 :=
  ⟨cell2_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3704
