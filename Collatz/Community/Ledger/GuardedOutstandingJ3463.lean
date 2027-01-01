set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3463.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3463, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3463 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3463.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3463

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










/-- Cell 0 at j = 3463: u = 0 + 3463*2 = 6926, B = 3989458, arrivals 84/84. -/
theorem cell0_arrivals :
    iter 84 3989458 = 1 ∧ iter 84 35905121 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3989458 ↔ P 35905121 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 22, value 505487. -/
theorem cell0_meet : iter 22 3989458 = iter 22 35905121 := by
  decide +kernel
/-- Cell 1 at j = 3463: u = 1 + 3463*4 = 13853, B = 7979410, arrivals 58/85. -/
theorem cell1_arrivals :
    iter 58 7979410 = 1 ∧ iter 85 71814689 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7979410 ↔ P 71814689 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7979410 ≠ iter k 71814689 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3463: u = 7 + 3463*8 = 27711, B = 15961618, arrivals 81/81. -/
theorem cell2_arrivals :
    iter 81 15961618 = 1 ∧ iter 81 143654561 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15961618 ↔ P 143654561 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 69, value 452. -/
theorem cell2_meet : iter 69 15961618 = iter 69 143654561 := by
  decide +kernel
/-- Cell 3 at j = 3463: u = 11 + 3463*16 = 55419, B = 31921426, arrivals 82/114. -/
theorem cell3_arrivals :
    iter 82 31921426 = 1 ∧ iter 114 287292833 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31921426 ↔ P 287292833 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 113, value 2. -/
theorem cell3_meet : iter 113 31921426 = iter 113 287292833 := by
  decide +kernel
/-- Cell 4 at j = 3463: u = 19 + 3463*32 = 110835, B = 63841042, arrivals 83/115. -/
theorem cell4_arrivals :
    iter 83 63841042 = 1 ∧ iter 115 574569377 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63841042 ↔ P 574569377 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 114, value 2. -/
theorem cell4_meet : iter 114 63841042 = iter 114 574569377 := by
  decide +kernel
/-- Cell 5 at j = 3463: u = 3 + 3463*64 = 221635, B = 127661842, arrivals 119/192. -/
theorem cell5_arrivals :
    iter 119 127661842 = 1 ∧ iter 192 1148956577 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127661842 ↔ P 1148956577 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 127661842 ≠ iter k 1148956577 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3463: u = 99 + 3463*128 = 443363, B = 255377170, arrivals 193/85. -/
theorem cell6_arrivals :
    iter 193 255377170 = 1 ∧ iter 85 2298394529 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255377170 ↔ P 2298394529 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 192, value 2. -/
theorem cell6_meet : iter 192 255377170 = iter 192 2298394529 := by
  decide +kernel
/-- Cell 7 at j = 3463: u = 35 + 3463*256 = 886563, B = 510660370, arrivals 194/194. -/
theorem cell7_arrivals :
    iter 194 510660370 = 1 ∧ iter 194 4595943329 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 510660370 ↔ P 4595943329 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 26, value 12131894. -/
theorem cell7_meet : iter 26 510660370 = iter 26 4595943329 := by
  decide +kernel
/-- Cell 8 at j = 3463: u = 419 + 3463*512 = 1773475, B = 1021521682, arrivals 119/176. -/
theorem cell8_arrivals :
    iter 119 1021521682 = 1 ∧ iter 176 9193695137 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1021521682 ↔ P 9193695137 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1021521682 ≠ iter k 9193695137 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3463: u = 675 + 3463*1024 = 3546787, B = 2042949394, arrivals 177/177. -/
theorem cell9_arrivals :
    iter 177 2042949394 = 1 ∧ iter 177 18386544545 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2042949394 ↔ P 18386544545 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 45, value 1822115. -/
theorem cell9_meet : iter 45 2042949394 = iter 45 18386544545 := by
  decide +kernel
/-- Cell 10 at j = 3463: u = 163 + 3463*2048 = 7092387, B = 4085214994, arrivals 89/178. -/
theorem cell10_arrivals :
    iter 89 4085214994 = 1 ∧ iter 178 36766934945 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4085214994 ↔ P 36766934945 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4085214994 ≠ iter k 36766934945 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3463: u = 1187 + 3463*4096 = 14185635, B = 8170925842, arrivals 198/198. -/
theorem cell11_arrivals :
    iter 198 8170925842 = 1 ∧ iter 198 73538332577 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8170925842 ↔ P 73538332577 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 117, value 6257. -/
theorem cell11_meet : iter 117 8170925842 = iter 117 73538332577 := by
  decide +kernel
/-- Cell 12 at j = 3463: u = 7331 + 3463*8192 = 28376227, B = 16344706834, arrivals 199/245. -/
theorem cell12_arrivals :
    iter 199 16344706834 = 1 ∧ iter 245 147102361505 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16344706834 ↔ P 147102361505 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 244, value 2. -/
theorem cell12_meet : iter 244 16344706834 = iter 244 147102361505 := by
  decide +kernel
/-- Cell 13 at j = 3463: u = 3235 + 3463*16384 = 56741027, B = 32682831634, arrivals 219/192. -/
theorem cell13_arrivals :
    iter 219 32682831634 = 1 ∧ iter 192 294145484705 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32682831634 ↔ P 294145484705 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32682831634 ≠ iter k 294145484705 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3463: u = 11427 + 3463*32768 = 113487011, B = 65368518418, arrivals 109/174. -/
theorem cell14_arrivals :
    iter 109 65368518418 = 1 ∧ iter 174 588316665761 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65368518418 ↔ P 588316665761 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 65368518418 ≠ iter k 588316665761 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3463: u = 27811 + 3463*131072 = 453930147, B = 261463764754, arrivals 95/95. -/
theorem cell16_arrivals :
    iter 95 261463764754 = 1 ∧ iter 95 2353173882785 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261463764754 ↔ P 2353173882785 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 582343472. -/
theorem cell16_meet : iter 31 261463764754 = iter 31 2353173882785 := by
  decide +kernel
/-- Cell 17 at j = 3463: u = 224419 + 3463*262144 = 908029091, B = 523024756498, arrivals 223/128. -/
theorem cell17_arrivals :
    iter 223 523024756498 = 1 ∧ iter 128 4707222808481 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 523024756498 ↔ P 4707222808481 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 523024756498 ≠ iter k 4707222808481 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3463: u = 93347 + 3463*524288 = 1815702691, B = 1045844750098, arrivals 113/224. -/
theorem cell18_arrivals :
    iter 113 1045844750098 = 1 ∧ iter 224 9412602750881 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1045844750098 ↔ P 9412602750881 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1045844750098 ≠ iter k 9412602750881 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3463: u = 409824419 + 3463*452984832 = 1569096297635, B = 903799467437842, arrivals 210/275. -/
theorem cell28_arrivals :
    iter 210 903799467437842 = 1 ∧ iter 275 8134195206940577 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 903799467437842 ↔ P 8134195206940577 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 903799467437842 ≠ iter k 8134195206940577 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3463: [1, 5, 8, 10, 13, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7979410 ≠ iter k 71814689 ∧
    iter k 127661842 ≠ iter k 1148956577 ∧
    iter k 1021521682 ≠ iter k 9193695137 ∧
    iter k 4085214994 ≠ iter k 36766934945 ∧
    iter k 32682831634 ≠ iter k 294145484705 ∧
    iter k 65368518418 ≠ iter k 588316665761 ∧
    iter k 523024756498 ≠ iter k 4707222808481 ∧
    iter k 1045844750098 ≠ iter k 9412602750881 ∧
    iter k 903799467437842 ≠ iter k 8134195206940577 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3463
