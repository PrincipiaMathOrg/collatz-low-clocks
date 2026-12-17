set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 219.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 219, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 219 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 219.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ219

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










/-- Cell 0 at j = 219: u = 0 + 219*2 = 438, B = 252370, arrivals 99/145. -/
theorem cell0_arrivals :
    iter 99 252370 = 1 ∧ iter 145 2271329 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252370 ↔ P 2271329 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 144, value 2. -/
theorem cell0_meet : iter 144 252370 = iter 144 2271329 := by
  decide +kernel
/-- Cell 1 at j = 219: u = 1 + 219*4 = 877, B = 505234, arrivals 119/141. -/
theorem cell1_arrivals :
    iter 119 505234 = 1 ∧ iter 141 4547105 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 505234 ↔ P 4547105 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 140, value 2. -/
theorem cell1_meet : iter 140 505234 = iter 140 4547105 := by
  decide +kernel
/-- Cell 2 at j = 219: u = 7 + 219*8 = 1759, B = 1013266, arrivals 58/58. -/
theorem cell2_arrivals :
    iter 58 1013266 = 1 ∧ iter 58 9119393 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1013266 ↔ P 9119393 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 51, value 128. -/
theorem cell2_meet : iter 51 1013266 = iter 51 9119393 := by
  decide +kernel
/-- Cell 3 at j = 219: u = 11 + 219*16 = 3515, B = 2024722, arrivals 121/132. -/
theorem cell3_arrivals :
    iter 121 2024722 = 1 ∧ iter 132 18222497 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2024722 ↔ P 18222497 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2024722 ≠ iter k 18222497 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 219: u = 19 + 219*32 = 7027, B = 4047634, arrivals 92/92. -/
theorem cell4_arrivals :
    iter 92 4047634 = 1 ∧ iter 92 36428705 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4047634 ↔ P 36428705 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 69, value 344. -/
theorem cell4_meet : iter 69 4047634 = iter 69 36428705 := by
  decide +kernel
/-- Cell 5 at j = 219: u = 3 + 219*64 = 14019, B = 8075026, arrivals 96/96. -/
theorem cell5_arrivals :
    iter 96 8075026 = 1 ∧ iter 96 72675233 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8075026 ↔ P 72675233 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 31, value 485597. -/
theorem cell5_meet : iter 31 8075026 = iter 31 72675233 := by
  decide +kernel
/-- Cell 6 at j = 219: u = 99 + 219*128 = 28131, B = 16203538, arrivals 113/132. -/
theorem cell6_arrivals :
    iter 113 16203538 = 1 ∧ iter 132 145831841 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16203538 ↔ P 145831841 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 16203538 ≠ iter k 145831841 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 219: u = 35 + 219*256 = 56099, B = 32313106, arrivals 87/87. -/
theorem cell7_arrivals :
    iter 87 32313106 = 1 ∧ iter 87 290817953 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32313106 ↔ P 290817953 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 22, value 36848216. -/
theorem cell7_meet : iter 22 32313106 = iter 22 290817953 := by
  decide +kernel
/-- Cell 8 at j = 219: u = 419 + 219*512 = 112547, B = 64827154, arrivals 126/218. -/
theorem cell8_arrivals :
    iter 126 64827154 = 1 ∧ iter 218 583444385 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64827154 ↔ P 583444385 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 217, value 2. -/
theorem cell8_meet : iter 217 64827154 = iter 217 583444385 := by
  decide +kernel
/-- Cell 9 at j = 219: u = 675 + 219*1024 = 224931, B = 129560338, arrivals 135/135. -/
theorem cell9_arrivals :
    iter 135 129560338 = 1 ∧ iter 135 1166043041 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129560338 ↔ P 1166043041 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 125, value 11. -/
theorem cell9_meet : iter 125 129560338 = iter 125 1166043041 := by
  decide +kernel
/-- Cell 10 at j = 219: u = 163 + 219*2048 = 448675, B = 258436882, arrivals 128/128. -/
theorem cell10_arrivals :
    iter 128 258436882 = 1 ∧ iter 128 2325931937 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258436882 ↔ P 2325931937 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 35, value 323777. -/
theorem cell10_meet : iter 35 258436882 = iter 35 2325931937 := by
  decide +kernel
/-- Cell 11 at j = 219: u = 1187 + 219*4096 = 898211, B = 517369618, arrivals 156/102. -/
theorem cell11_arrivals :
    iter 156 517369618 = 1 ∧ iter 102 4656326561 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 517369618 ↔ P 4656326561 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 155, value 2. -/
theorem cell11_meet : iter 155 517369618 = iter 155 4656326561 := by
  decide +kernel
/-- Cell 12 at j = 219: u = 7331 + 219*8192 = 1801379, B = 1037594386, arrivals 176/176. -/
theorem cell12_arrivals :
    iter 176 1037594386 = 1 ∧ iter 176 9338349473 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1037594386 ↔ P 9338349473 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 110, value 47. -/
theorem cell12_meet : iter 110 1037594386 = iter 110 9338349473 := by
  decide +kernel
/-- Cell 13 at j = 219: u = 3235 + 219*16384 = 3591331, B = 2068606738, arrivals 158/177. -/
theorem cell13_arrivals :
    iter 158 2068606738 = 1 ∧ iter 177 18617460641 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2068606738 ↔ P 18617460641 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2068606738 ≠ iter k 18617460641 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 219: u = 11427 + 219*32768 = 7187619, B = 4140068626, arrivals 151/151. -/
theorem cell14_arrivals :
    iter 151 4140068626 = 1 ∧ iter 151 37260617633 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4140068626 ↔ P 37260617633 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 84, value 2603. -/
theorem cell14_meet : iter 84 4140068626 = iter 84 37260617633 := by
  decide +kernel
/-- Cell 16 at j = 219: u = 27811 + 219*131072 = 28732579, B = 16549965586, arrivals 218/218. -/
theorem cell16_arrivals :
    iter 218 16549965586 = 1 ∧ iter 218 148949690273 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16549965586 ↔ P 148949690273 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 32765159. -/
theorem cell16_meet : iter 28 16549965586 = iter 28 148949690273 := by
  decide +kernel
/-- Cell 17 at j = 219: u = 224419 + 219*262144 = 57633955, B = 33197158162, arrivals 135/143. -/
theorem cell17_arrivals :
    iter 135 33197158162 = 1 ∧ iter 143 298774423457 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33197158162 ↔ P 298774423457 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 142, value 2. -/
theorem cell17_meet : iter 142 33197158162 = iter 142 298774423457 := by
  decide +kernel
/-- Cell 18 at j = 219: u = 93347 + 219*524288 = 114912419, B = 66189553426, arrivals 106/106. -/
theorem cell18_arrivals :
    iter 106 66189553426 = 1 ∧ iter 106 595705980833 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66189553426 ↔ P 595705980833 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 52, value 1383626. -/
theorem cell18_meet : iter 52 66189553426 = iter 52 595705980833 := by
  decide +kernel
/-- Cell 28 at j = 219: u = 409824419 + 219*452984832 = 99613502627, B = 57377377513234, arrivals 271/271. -/
theorem cell28_arrivals :
    iter 271 57377377513234 = 1 ∧ iter 271 516396397619105 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57377377513234 ↔ P 516396397619105 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 105, value 9138953. -/
theorem cell28_meet : iter 105 57377377513234 = iter 105 516396397619105 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 219: [3, 6, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2024722 ≠ iter k 18222497 ∧
    iter k 16203538 ≠ iter k 145831841 ∧
    iter k 2068606738 ≠ iter k 18617460641 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ219
