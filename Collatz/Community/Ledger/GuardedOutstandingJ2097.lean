set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2097.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2097, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2097 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2097.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2097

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










/-- Cell 0 at j = 2097: u = 0 + 2097*2 = 4194, B = 2415826, arrivals 153/80. -/
theorem cell0_arrivals :
    iter 153 2415826 = 1 ∧ iter 80 21742433 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2415826 ↔ P 21742433 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2415826 ≠ iter k 21742433 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2097: u = 1 + 2097*4 = 8389, B = 4832146, arrivals 100/100. -/
theorem cell1_arrivals :
    iter 100 4832146 = 1 ∧ iter 100 43489313 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4832146 ↔ P 43489313 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 88, value 416. -/
theorem cell1_meet : iter 88 4832146 = iter 88 43489313 := by
  decide +kernel
/-- Cell 2 at j = 2097: u = 7 + 2097*8 = 16783, B = 9667090, arrivals 136/155. -/
theorem cell2_arrivals :
    iter 136 9667090 = 1 ∧ iter 155 87003809 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9667090 ↔ P 87003809 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9667090 ≠ iter k 87003809 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2097: u = 11 + 2097*16 = 33563, B = 19332370, arrivals 83/240. -/
theorem cell3_arrivals :
    iter 83 19332370 = 1 ∧ iter 240 173991329 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19332370 ↔ P 173991329 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 19332370 ≠ iter k 173991329 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2097: u = 19 + 2097*32 = 67123, B = 38662930, arrivals 138/100. -/
theorem cell4_arrivals :
    iter 138 38662930 = 1 ∧ iter 100 347966369 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38662930 ↔ P 347966369 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 137, value 2. -/
theorem cell4_meet : iter 137 38662930 = iter 137 347966369 := by
  decide +kernel
/-- Cell 5 at j = 2097: u = 3 + 2097*64 = 134211, B = 77305618, arrivals 74/280. -/
theorem cell5_arrivals :
    iter 74 77305618 = 1 ∧ iter 280 695750561 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77305618 ↔ P 695750561 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 279, value 2. -/
theorem cell5_meet : iter 279 77305618 = iter 279 695750561 := by
  decide +kernel
/-- Cell 6 at j = 2097: u = 99 + 2097*128 = 268515, B = 154664722, arrivals 140/140. -/
theorem cell6_arrivals :
    iter 140 154664722 = 1 ∧ iter 140 1391982497 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154664722 ↔ P 1391982497 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 51, value 523766. -/
theorem cell6_meet : iter 51 154664722 = iter 51 1391982497 := by
  decide +kernel
/-- Cell 7 at j = 2097: u = 35 + 2097*256 = 536867, B = 309235474, arrivals 106/106. -/
theorem cell7_arrivals :
    iter 106 309235474 = 1 ∧ iter 106 2783119265 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309235474 ↔ P 2783119265 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 46437698. -/
theorem cell7_meet : iter 17 309235474 = iter 17 2783119265 := by
  decide +kernel
/-- Cell 8 at j = 2097: u = 419 + 2097*512 = 1074083, B = 618671890, arrivals 169/169. -/
theorem cell8_arrivals :
    iter 169 618671890 = 1 ∧ iter 169 5568047009 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 618671890 ↔ P 5568047009 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 52259384. -/
theorem cell8_meet : iter 21 618671890 = iter 21 5568047009 := by
  decide +kernel
/-- Cell 9 at j = 2097: u = 675 + 2097*1024 = 2148003, B = 1237249810, arrivals 181/181. -/
theorem cell9_arrivals :
    iter 181 1237249810 = 1 ∧ iter 181 11135248289 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1237249810 ↔ P 11135248289 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 52255415. -/
theorem cell9_meet : iter 22 1237249810 = iter 22 11135248289 := by
  decide +kernel
/-- Cell 10 at j = 2097: u = 163 + 2097*2048 = 4294819, B = 2473815826, arrivals 109/171. -/
theorem cell10_arrivals :
    iter 109 2473815826 = 1 ∧ iter 171 22264342433 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2473815826 ↔ P 22264342433 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 170, value 2. -/
theorem cell10_meet : iter 170 2473815826 = iter 170 22264342433 := by
  decide +kernel
/-- Cell 11 at j = 2097: u = 1187 + 2097*4096 = 8590499, B = 4948127506, arrivals 145/110. -/
theorem cell11_arrivals :
    iter 145 4948127506 = 1 ∧ iter 110 44533147553 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4948127506 ↔ P 44533147553 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4948127506 ≠ iter k 44533147553 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2097: u = 7331 + 2097*8192 = 17185955, B = 9899110162, arrivals 92/165. -/
theorem cell12_arrivals :
    iter 92 9899110162 = 1 ∧ iter 165 89091991457 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9899110162 ↔ P 89091991457 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9899110162 ≠ iter k 89091991457 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2097: u = 3235 + 2097*16384 = 34360483, B = 19791638290, arrivals 147/147. -/
theorem cell13_arrivals :
    iter 147 19791638290 = 1 ∧ iter 147 178124744609 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19791638290 ↔ P 178124744609 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 80, value 199037. -/
theorem cell13_meet : iter 80 19791638290 = iter 80 178124744609 := by
  decide +kernel
/-- Cell 14 at j = 2097: u = 11427 + 2097*32768 = 68725923, B = 39586131730, arrivals 167/175. -/
theorem cell14_arrivals :
    iter 167 39586131730 = 1 ∧ iter 175 356275185569 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39586131730 ↔ P 356275185569 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 174, value 2. -/
theorem cell14_meet : iter 174 39586131730 = iter 174 356275185569 := by
  decide +kernel
/-- Cell 16 at j = 2097: u = 27811 + 2097*131072 = 274885795, B = 158334218002, arrivals 215/150. -/
theorem cell16_arrivals :
    iter 215 158334218002 = 1 ∧ iter 150 1425007962017 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158334218002 ↔ P 1425007962017 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 158334218002 ≠ iter k 1425007962017 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2097: u = 224419 + 2097*262144 = 549940387, B = 316765662994, arrivals 227/189. -/
theorem cell17_arrivals :
    iter 227 316765662994 = 1 ∧ iter 189 2850890966945 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316765662994 ↔ P 2850890966945 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 226, value 2. -/
theorem cell17_meet : iter 226 316765662994 = iter 226 2850890966945 := by
  decide +kernel
/-- Cell 18 at j = 2097: u = 93347 + 2097*524288 = 1099525283, B = 633326563090, arrivals 171/152. -/
theorem cell18_arrivals :
    iter 171 633326563090 = 1 ∧ iter 152 5699939067809 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 633326563090 ↔ P 5699939067809 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 633326563090 ≠ iter k 5699939067809 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2097: u = 409824419 + 2097*452984832 = 950319017123, B = 547383753862930, arrivals 306/306. -/
theorem cell28_arrivals :
    iter 306 547383753862930 = 1 ∧ iter 306 4926453784766369 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 547383753862930 ↔ P 4926453784766369 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 128582955218. -/
theorem cell28_meet : iter 39 547383753862930 = iter 39 4926453784766369 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2097: [0, 2, 3, 11, 12, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2415826 ≠ iter k 21742433 ∧
    iter k 9667090 ≠ iter k 87003809 ∧
    iter k 19332370 ≠ iter k 173991329 ∧
    iter k 4948127506 ≠ iter k 44533147553 ∧
    iter k 9899110162 ≠ iter k 89091991457 ∧
    iter k 158334218002 ≠ iter k 1425007962017 ∧
    iter k 633326563090 ≠ iter k 5699939067809 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2097
