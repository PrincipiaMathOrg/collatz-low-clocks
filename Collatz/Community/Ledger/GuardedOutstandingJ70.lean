set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 70.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 70, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 70 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 70.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ70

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










/-- Cell 0 at j = 70: u = 0 + 70*2 = 140, B = 80722, arrivals 72/110. -/
theorem cell0_arrivals :
    iter 72 80722 = 1 ∧ iter 110 726497 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80722 ↔ P 726497 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 109, value 2. -/
theorem cell0_meet : iter 109 80722 = iter 109 726497 := by
  decide +kernel
/-- Cell 1 at j = 70: u = 1 + 70*4 = 281, B = 161938, arrivals 138/65. -/
theorem cell1_arrivals :
    iter 138 161938 = 1 ∧ iter 65 1457441 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161938 ↔ P 1457441 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 161938 ≠ iter k 1457441 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 70: u = 7 + 70*8 = 567, B = 326674, arrivals 120/112. -/
theorem cell2_arrivals :
    iter 120 326674 = 1 ∧ iter 112 2940065 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 326674 ↔ P 2940065 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 119, value 2. -/
theorem cell2_meet : iter 119 326674 = iter 119 2940065 := by
  decide +kernel
/-- Cell 3 at j = 70: u = 11 + 70*16 = 1131, B = 651538, arrivals 140/140. -/
theorem cell3_arrivals :
    iter 140 651538 = 1 ∧ iter 140 5863841 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 651538 ↔ P 5863841 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 28, value 104483. -/
theorem cell3_meet : iter 28 651538 = iter 28 5863841 := by
  decide +kernel
/-- Cell 4 at j = 70: u = 19 + 70*32 = 2259, B = 1301266, arrivals 122/103. -/
theorem cell4_arrivals :
    iter 122 1301266 = 1 ∧ iter 103 11711393 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1301266 ↔ P 11711393 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 1301266 ≠ iter k 11711393 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 70: u = 3 + 70*64 = 4483, B = 2582290, arrivals 69/69. -/
theorem cell5_arrivals :
    iter 69 2582290 = 1 ∧ iter 69 23240609 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2582290 ↔ P 23240609 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 109064. -/
theorem cell5_meet : iter 22 2582290 = iter 22 23240609 := by
  decide +kernel
/-- Cell 6 at j = 70: u = 99 + 70*128 = 9059, B = 5218066, arrivals 105/162. -/
theorem cell6_arrivals :
    iter 105 5218066 = 1 ∧ iter 162 46962593 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5218066 ↔ P 46962593 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 5218066 ≠ iter k 46962593 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 70: u = 35 + 70*256 = 17955, B = 10342162, arrivals 71/44. -/
theorem cell7_arrivals :
    iter 71 10342162 = 1 ∧ iter 44 93079457 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10342162 ↔ P 93079457 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 10342162 ≠ iter k 93079457 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 70: u = 419 + 70*512 = 36259, B = 20885266, arrivals 118/118. -/
theorem cell8_arrivals :
    iter 118 20885266 = 1 ∧ iter 118 187967393 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20885266 ↔ P 187967393 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 33, value 104663. -/
theorem cell8_meet : iter 33 20885266 = iter 33 187967393 := by
  decide +kernel
/-- Cell 9 at j = 70: u = 675 + 70*1024 = 72355, B = 41676562, arrivals 165/165. -/
theorem cell9_arrivals :
    iter 165 41676562 = 1 ∧ iter 165 375089057 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41676562 ↔ P 375089057 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 77, value 30179. -/
theorem cell9_meet : iter 77 41676562 = iter 77 375089057 := by
  decide +kernel
/-- Cell 10 at j = 70: u = 163 + 70*2048 = 143523, B = 82669330, arrivals 109/109. -/
theorem cell10_arrivals :
    iter 109 82669330 = 1 ∧ iter 109 744023969 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82669330 ↔ P 744023969 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 62, value 3692. -/
theorem cell10_meet : iter 62 82669330 = iter 62 744023969 := by
  decide +kernel
/-- Cell 11 at j = 70: u = 1187 + 70*4096 = 287907, B = 165834514, arrivals 75/110. -/
theorem cell11_arrivals :
    iter 75 165834514 = 1 ∧ iter 110 1492510625 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165834514 ↔ P 1492510625 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 165834514 ≠ iter k 1492510625 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 70: u = 7331 + 70*8192 = 580771, B = 334524178, arrivals 122/111. -/
theorem cell12_arrivals :
    iter 122 334524178 = 1 ∧ iter 111 3010717601 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 334524178 ↔ P 3010717601 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 334524178 ≠ iter k 3010717601 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 70: u = 3235 + 70*16384 = 1150115, B = 662466322, arrivals 112/150. -/
theorem cell13_arrivals :
    iter 112 662466322 = 1 ∧ iter 150 5962196897 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 662466322 ↔ P 5962196897 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 149, value 2. -/
theorem cell13_meet : iter 149 662466322 = iter 149 5962196897 := by
  decide +kernel
/-- Cell 14 at j = 70: u = 11427 + 70*32768 = 2305187, B = 1327787794, arrivals 170/127. -/
theorem cell14_arrivals :
    iter 170 1327787794 = 1 ∧ iter 127 11950090145 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1327787794 ↔ P 11950090145 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 1327787794 ≠ iter k 11950090145 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 70: u = 27811 + 70*131072 = 9202851, B = 5300842258, arrivals 107/107. -/
theorem cell16_arrivals :
    iter 107 5300842258 = 1 ∧ iter 107 47707580321 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5300842258 ↔ P 47707580321 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 65, value 29585. -/
theorem cell16_meet : iter 65 5300842258 = iter 65 47707580321 := by
  decide +kernel
/-- Cell 17 at j = 70: u = 224419 + 70*262144 = 18574499, B = 10698911506, arrivals 162/146. -/
theorem cell17_arrivals :
    iter 162 10698911506 = 1 ∧ iter 146 96290203553 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10698911506 ↔ P 96290203553 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 161, value 2. -/
theorem cell17_meet : iter 161 10698911506 = iter 161 96290203553 := by
  decide +kernel
/-- Cell 18 at j = 70: u = 93347 + 70*524288 = 36793507, B = 21193060114, arrivals 109/147. -/
theorem cell18_arrivals :
    iter 109 21193060114 = 1 ∧ iter 147 190737541025 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21193060114 ↔ P 190737541025 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 146, value 2. -/
theorem cell18_meet : iter 146 21193060114 = iter 146 190737541025 := by
  decide +kernel
/-- Cell 28 at j = 70: u = 409824419 + 70*452984832 = 32118762659, B = 18500407291666, arrivals 122/198. -/
theorem cell28_arrivals :
    iter 122 18500407291666 = 1 ∧ iter 198 166503665624993 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18500407291666 ↔ P 166503665624993 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 197, value 2. -/
theorem cell28_meet : iter 197 18500407291666 = iter 197 166503665624993 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 70: [1, 4, 6, 7, 11, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 161938 ≠ iter k 1457441 ∧
    iter k 1301266 ≠ iter k 11711393 ∧
    iter k 5218066 ≠ iter k 46962593 ∧
    iter k 10342162 ≠ iter k 93079457 ∧
    iter k 165834514 ≠ iter k 1492510625 ∧
    iter k 334524178 ≠ iter k 3010717601 ∧
    iter k 1327787794 ≠ iter k 11950090145 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ70
