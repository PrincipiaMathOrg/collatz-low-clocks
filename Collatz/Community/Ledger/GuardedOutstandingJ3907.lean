set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3907.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3907, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3907 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3907.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3907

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










/-- Cell 0 at j = 3907: u = 0 + 3907*2 = 7814, B = 4500946, arrivals 92/165. -/
theorem cell0_arrivals :
    iter 92 4500946 = 1 ∧ iter 165 40508513 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4500946 ↔ P 40508513 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4500946 ≠ iter k 40508513 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3907: u = 1 + 3907*4 = 15629, B = 9002386, arrivals 93/77. -/
theorem cell1_arrivals :
    iter 93 9002386 = 1 ∧ iter 77 81021473 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9002386 ↔ P 81021473 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 92, value 2. -/
theorem cell1_meet : iter 92 9002386 = iter 92 81021473 := by
  decide +kernel
/-- Cell 2 at j = 3907: u = 7 + 3907*8 = 31263, B = 18007570, arrivals 94/94. -/
theorem cell2_arrivals :
    iter 94 18007570 = 1 ∧ iter 94 162068129 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18007570 ↔ P 162068129 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 30, value 240644. -/
theorem cell2_meet : iter 30 18007570 = iter 30 162068129 := by
  decide +kernel
/-- Cell 3 at j = 3907: u = 11 + 3907*16 = 62523, B = 36013330, arrivals 206/130. -/
theorem cell3_arrivals :
    iter 206 36013330 = 1 ∧ iter 130 324119969 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36013330 ↔ P 324119969 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 205, value 2. -/
theorem cell3_meet : iter 205 36013330 = iter 205 324119969 := by
  decide +kernel
/-- Cell 4 at j = 3907: u = 19 + 3907*32 = 125043, B = 72024850, arrivals 142/142. -/
theorem cell4_arrivals :
    iter 142 72024850 = 1 ∧ iter 142 648223649 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72024850 ↔ P 648223649 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 67, value 24419. -/
theorem cell4_meet : iter 67 72024850 = iter 67 648223649 := by
  decide +kernel
/-- Cell 5 at j = 3907: u = 3 + 3907*64 = 250051, B = 144029458, arrivals 86/170. -/
theorem cell5_arrivals :
    iter 86 144029458 = 1 ∧ iter 170 1296265121 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144029458 ↔ P 1296265121 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 169, value 2. -/
theorem cell5_meet : iter 169 144029458 = iter 169 1296265121 := by
  decide +kernel
/-- Cell 6 at j = 3907: u = 99 + 3907*128 = 500195, B = 288112402, arrivals 171/209. -/
theorem cell6_arrivals :
    iter 171 288112402 = 1 ∧ iter 209 2593011617 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288112402 ↔ P 2593011617 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 208, value 2. -/
theorem cell6_meet : iter 208 288112402 = iter 208 2593011617 := by
  decide +kernel
/-- Cell 7 at j = 3907: u = 35 + 3907*256 = 1000227, B = 576130834, arrivals 134/134. -/
theorem cell7_arrivals :
    iter 134 576130834 = 1 ∧ iter 134 5185177505 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 576130834 ↔ P 5185177505 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 54, value 731639. -/
theorem cell7_meet : iter 54 576130834 = iter 54 5185177505 := by
  decide +kernel
/-- Cell 8 at j = 3907: u = 419 + 3907*512 = 2000803, B = 1152462610, arrivals 146/173. -/
theorem cell8_arrivals :
    iter 146 1152462610 = 1 ∧ iter 173 10372163489 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1152462610 ↔ P 10372163489 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1152462610 ≠ iter k 10372163489 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3907: u = 675 + 3907*1024 = 4001443, B = 2304831250, arrivals 85/147. -/
theorem cell9_arrivals :
    iter 85 2304831250 = 1 ∧ iter 147 20743481249 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2304831250 ↔ P 20743481249 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 146, value 2. -/
theorem cell9_meet : iter 146 2304831250 = iter 146 20743481249 := by
  decide +kernel
/-- Cell 10 at j = 3907: u = 163 + 3907*2048 = 8001699, B = 4608978706, arrivals 175/267. -/
theorem cell10_arrivals :
    iter 175 4608978706 = 1 ∧ iter 267 41480808353 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4608978706 ↔ P 41480808353 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 266, value 2. -/
theorem cell10_meet : iter 266 4608978706 = iter 266 41480808353 := by
  decide +kernel
/-- Cell 11 at j = 3907: u = 1187 + 3907*4096 = 16004259, B = 9218453266, arrivals 138/171. -/
theorem cell11_arrivals :
    iter 138 9218453266 = 1 ∧ iter 171 82966079393 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9218453266 ↔ P 82966079393 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9218453266 ≠ iter k 82966079393 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3907: u = 7331 + 3907*8192 = 32013475, B = 18439761682, arrivals 150/215. -/
theorem cell12_arrivals :
    iter 150 18439761682 = 1 ∧ iter 215 165957855137 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18439761682 ↔ P 165957855137 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18439761682 ≠ iter k 165957855137 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3907: u = 3235 + 3907*16384 = 64015523, B = 36872941330, arrivals 94/173. -/
theorem cell13_arrivals :
    iter 94 36872941330 = 1 ∧ iter 173 331856471969 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36872941330 ↔ P 331856471969 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 36872941330 ≠ iter k 331856471969 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3907: u = 11427 + 3907*32768 = 128036003, B = 73748737810, arrivals 141/141. -/
theorem cell14_arrivals :
    iter 141 73748737810 = 1 ∧ iter 141 663738640289 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73748737810 ↔ P 663738640289 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 59, value 26340410. -/
theorem cell14_meet : iter 59 73748737810 = iter 59 663738640289 := by
  decide +kernel
/-- Cell 16 at j = 3907: u = 27811 + 3907*131072 = 512126115, B = 294984642322, arrivals 162/127. -/
theorem cell16_arrivals :
    iter 162 294984642322 = 1 ∧ iter 127 2654861780897 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294984642322 ↔ P 2654861780897 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 294984642322 ≠ iter k 2654861780897 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3907: u = 224419 + 3907*262144 = 1024421027, B = 590066511634, arrivals 182/182. -/
theorem cell17_arrivals :
    iter 182 590066511634 = 1 ∧ iter 182 5310598604705 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 590066511634 ↔ P 5310598604705 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 116, value 47. -/
theorem cell17_meet : iter 116 590066511634 = iter 116 5310598604705 := by
  decide +kernel
/-- Cell 18 at j = 3907: u = 93347 + 3907*524288 = 2048486563, B = 1179928260370, arrivals 183/267. -/
theorem cell18_arrivals :
    iter 183 1179928260370 = 1 ∧ iter 267 10619354343329 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1179928260370 ↔ P 10619354343329 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 266, value 2. -/
theorem cell18_meet : iter 266 1179928260370 = iter 266 10619354343329 := by
  decide +kernel
/-- Cell 28 at j = 3907: u = 409824419 + 3907*452984832 = 1770221563043, B = 1019647620312850, arrivals 291/245. -/
theorem cell28_arrivals :
    iter 291 1019647620312850 = 1 ∧ iter 245 9176828582815649 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1019647620312850 ↔ P 9176828582815649 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 290, value 2. -/
theorem cell28_meet : iter 290 1019647620312850 = iter 290 9176828582815649 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3907: [0, 8, 11, 12, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4500946 ≠ iter k 40508513 ∧
    iter k 1152462610 ≠ iter k 10372163489 ∧
    iter k 9218453266 ≠ iter k 82966079393 ∧
    iter k 18439761682 ≠ iter k 165957855137 ∧
    iter k 36872941330 ≠ iter k 331856471969 ∧
    iter k 294984642322 ≠ iter k 2654861780897 :=
  ⟨cell0_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3907
