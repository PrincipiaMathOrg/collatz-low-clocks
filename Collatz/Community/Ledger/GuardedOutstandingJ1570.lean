set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1570.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1570, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1570 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1570.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1570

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










/-- Cell 0 at j = 1570: u = 0 + 1570*2 = 3140, B = 1808722, arrivals 94/94. -/
theorem cell0_arrivals :
    iter 94 1808722 = 1 ∧ iter 94 16278497 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1808722 ↔ P 16278497 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 35, value 183548. -/
theorem cell0_meet : iter 35 1808722 = iter 35 16278497 := by
  decide +kernel
/-- Cell 1 at j = 1570: u = 1 + 1570*4 = 6281, B = 3617938, arrivals 87/87. -/
theorem cell1_arrivals :
    iter 87 3617938 = 1 ∧ iter 87 32561441 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3617938 ↔ P 32561441 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 23, value 76403. -/
theorem cell1_meet : iter 23 3617938 = iter 23 32561441 := by
  decide +kernel
/-- Cell 2 at j = 1570: u = 7 + 1570*8 = 12567, B = 7238674, arrivals 96/96. -/
theorem cell2_arrivals :
    iter 96 7238674 = 1 ∧ iter 96 65148065 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7238674 ↔ P 65148065 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 72, value 692. -/
theorem cell2_meet : iter 72 7238674 = iter 72 65148065 := by
  decide +kernel
/-- Cell 3 at j = 1570: u = 11 + 1570*16 = 25131, B = 14475538, arrivals 97/97. -/
theorem cell3_arrivals :
    iter 97 14475538 = 1 ∧ iter 97 130279841 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14475538 ↔ P 130279841 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 20, value 2445506. -/
theorem cell3_meet : iter 20 14475538 = iter 20 130279841 := by
  decide +kernel
/-- Cell 4 at j = 1570: u = 19 + 1570*32 = 50259, B = 28949266, arrivals 98/117. -/
theorem cell4_arrivals :
    iter 98 28949266 = 1 ∧ iter 117 260543393 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28949266 ↔ P 260543393 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 28949266 ≠ iter k 260543393 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1570: u = 3 + 1570*64 = 100483, B = 57878290, arrivals 175/156. -/
theorem cell5_arrivals :
    iter 175 57878290 = 1 ∧ iter 156 520904609 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57878290 ↔ P 520904609 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 57878290 ≠ iter k 520904609 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1570: u = 99 + 1570*128 = 201059, B = 115810066, arrivals 138/138. -/
theorem cell6_arrivals :
    iter 138 115810066 = 1 ∧ iter 138 1042290593 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115810066 ↔ P 1042290593 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 116, value 533. -/
theorem cell6_meet : iter 116 115810066 = iter 116 1042290593 := by
  decide +kernel
/-- Cell 7 at j = 1570: u = 35 + 1570*256 = 401955, B = 231526162, arrivals 150/69. -/
theorem cell7_arrivals :
    iter 150 231526162 = 1 ∧ iter 69 2083735457 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231526162 ↔ P 2083735457 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 231526162 ≠ iter k 2083735457 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1570: u = 419 + 1570*512 = 804259, B = 463253266, arrivals 159/140. -/
theorem cell8_arrivals :
    iter 159 463253266 = 1 ∧ iter 140 4169279393 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 463253266 ↔ P 4169279393 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 463253266 ≠ iter k 4169279393 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1570: u = 675 + 1570*1024 = 1608355, B = 926412562, arrivals 141/76. -/
theorem cell9_arrivals :
    iter 141 926412562 = 1 ∧ iter 76 8337713057 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 926412562 ↔ P 8337713057 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 926412562 ≠ iter k 8337713057 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1570: u = 163 + 1570*2048 = 3215523, B = 1852141330, arrivals 104/226. -/
theorem cell10_arrivals :
    iter 104 1852141330 = 1 ∧ iter 226 16669271969 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1852141330 ↔ P 16669271969 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 225, value 2. -/
theorem cell10_meet : iter 225 1852141330 = iter 225 16669271969 := by
  decide +kernel
/-- Cell 11 at j = 1570: u = 1187 + 1570*4096 = 6431907, B = 3704778514, arrivals 97/246. -/
theorem cell11_arrivals :
    iter 97 3704778514 = 1 ∧ iter 246 33343006625 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3704778514 ↔ P 33343006625 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3704778514 ≠ iter k 33343006625 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1570: u = 7331 + 1570*8192 = 12868771, B = 7412412178, arrivals 163/144. -/
theorem cell12_arrivals :
    iter 163 7412412178 = 1 ∧ iter 144 66711709601 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7412412178 ↔ P 66711709601 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7412412178 ≠ iter k 66711709601 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1570: u = 3235 + 1570*16384 = 25726115, B = 14818242322, arrivals 156/183. -/
theorem cell13_arrivals :
    iter 156 14818242322 = 1 ∧ iter 183 133364180897 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14818242322 ↔ P 133364180897 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 14818242322 ≠ iter k 133364180897 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1570: u = 11427 + 1570*32768 = 51457187, B = 29639339794, arrivals 230/108. -/
theorem cell14_arrivals :
    iter 230 29639339794 = 1 ∧ iter 108 266754058145 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29639339794 ↔ P 266754058145 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 229, value 2. -/
theorem cell14_meet : iter 229 29639339794 = iter 229 266754058145 := by
  decide +kernel
/-- Cell 16 at j = 1570: u = 27811 + 1570*131072 = 205810851, B = 118547050258, arrivals 194/194. -/
theorem cell16_arrivals :
    iter 194 118547050258 = 1 ∧ iter 194 1066923452321 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118547050258 ↔ P 1066923452321 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 40, value 125312609. -/
theorem cell16_meet : iter 40 118547050258 = iter 40 1066923452321 := by
  decide +kernel
/-- Cell 17 at j = 1570: u = 224419 + 1570*262144 = 411790499, B = 237191327506, arrivals 168/149. -/
theorem cell17_arrivals :
    iter 168 237191327506 = 1 ∧ iter 149 2134721947553 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237191327506 ↔ P 2134721947553 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 237191327506 ≠ iter k 2134721947553 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1570: u = 93347 + 1570*524288 = 823225507, B = 474177892114, arrivals 150/199. -/
theorem cell18_arrivals :
    iter 150 474177892114 = 1 ∧ iter 199 4267601029025 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 474177892114 ↔ P 4267601029025 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 474177892114 ≠ iter k 4267601029025 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1570: u = 409824419 + 1570*452984832 = 711596010659, B = 409879302139666, arrivals 155/323. -/
theorem cell28_arrivals :
    iter 155 409879302139666 = 1 ∧ iter 323 3688913719256993 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 409879302139666 ↔ P 3688913719256993 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 322, value 2. -/
theorem cell28_meet : iter 322 409879302139666 = iter 322 3688913719256993 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 1570: [4, 5, 7, 8, 9, 11, 12, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 28949266 ≠ iter k 260543393 ∧
    iter k 57878290 ≠ iter k 520904609 ∧
    iter k 231526162 ≠ iter k 2083735457 ∧
    iter k 463253266 ≠ iter k 4169279393 ∧
    iter k 926412562 ≠ iter k 8337713057 ∧
    iter k 3704778514 ≠ iter k 33343006625 ∧
    iter k 7412412178 ≠ iter k 66711709601 ∧
    iter k 14818242322 ≠ iter k 133364180897 ∧
    iter k 237191327506 ≠ iter k 2134721947553 ∧
    iter k 474177892114 ≠ iter k 4267601029025 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1570
