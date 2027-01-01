set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2281.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2281, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2281 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2281.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2281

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










/-- Cell 0 at j = 2281: u = 0 + 2281*2 = 4562, B = 2627794, arrivals 77/77. -/
theorem cell0_arrivals :
    iter 77 2627794 = 1 ∧ iter 77 23650145 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2627794 ↔ P 23650145 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 25, value 124859. -/
theorem cell0_meet : iter 25 2627794 = iter 25 23650145 := by
  decide +kernel
/-- Cell 1 at j = 2281: u = 1 + 2281*4 = 9125, B = 5256082, arrivals 162/235. -/
theorem cell1_arrivals :
    iter 162 5256082 = 1 ∧ iter 235 47304737 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5256082 ↔ P 47304737 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5256082 ≠ iter k 47304737 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2281: u = 7 + 2281*8 = 18255, B = 10514962, arrivals 144/171. -/
theorem cell2_arrivals :
    iter 144 10514962 = 1 ∧ iter 171 94634657 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10514962 ↔ P 94634657 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10514962 ≠ iter k 94634657 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2281: u = 11 + 2281*16 = 36507, B = 21028114, arrivals 102/126. -/
theorem cell3_arrivals :
    iter 102 21028114 = 1 ∧ iter 126 189253025 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21028114 ↔ P 189253025 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 125, value 2. -/
theorem cell3_meet : iter 125 21028114 = iter 125 189253025 := by
  decide +kernel
/-- Cell 4 at j = 2281: u = 19 + 2281*32 = 73011, B = 42054418, arrivals 119/103. -/
theorem cell4_arrivals :
    iter 119 42054418 = 1 ∧ iter 103 378489761 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42054418 ↔ P 378489761 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 118, value 2. -/
theorem cell4_meet : iter 118 42054418 = iter 118 378489761 := by
  decide +kernel
/-- Cell 5 at j = 2281: u = 3 + 2281*64 = 145987, B = 84088594, arrivals 193/82. -/
theorem cell5_arrivals :
    iter 193 84088594 = 1 ∧ iter 82 756797345 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84088594 ↔ P 756797345 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 84088594 ≠ iter k 756797345 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2281: u = 99 + 2281*128 = 292067, B = 168230674, arrivals 148/129. -/
theorem cell6_arrivals :
    iter 148 168230674 = 1 ∧ iter 129 1514076065 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168230674 ↔ P 1514076065 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 168230674 ≠ iter k 1514076065 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2281: u = 35 + 2281*256 = 583971, B = 336367378, arrivals 168/168. -/
theorem cell7_arrivals :
    iter 168 336367378 = 1 ∧ iter 168 3027306401 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 336367378 ↔ P 3027306401 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 50512079. -/
theorem cell7_meet : iter 17 336367378 = iter 17 3027306401 := by
  decide +kernel
/-- Cell 8 at j = 2281: u = 419 + 2281*512 = 1168291, B = 672935698, arrivals 150/150. -/
theorem cell8_arrivals :
    iter 150 672935698 = 1 ∧ iter 150 6056421281 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 672935698 ↔ P 6056421281 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 37895375. -/
theorem cell8_meet : iter 20 672935698 = iter 20 6056421281 := by
  decide +kernel
/-- Cell 9 at j = 2281: u = 675 + 2281*1024 = 2336419, B = 1345777426, arrivals 151/151. -/
theorem cell9_arrivals :
    iter 151 1345777426 = 1 ∧ iter 151 12111996833 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1345777426 ↔ P 12111996833 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 37892729. -/
theorem cell9_meet : iter 21 1345777426 = iter 21 12111996833 := by
  decide +kernel
/-- Cell 10 at j = 2281: u = 163 + 2281*2048 = 4671651, B = 2690871058, arrivals 109/198. -/
theorem cell10_arrivals :
    iter 109 2690871058 = 1 ∧ iter 198 24217839521 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2690871058 ↔ P 24217839521 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2690871058 ≠ iter k 24217839521 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2281: u = 1187 + 2281*4096 = 9344163, B = 5382237970, arrivals 88/245. -/
theorem cell11_arrivals :
    iter 88 5382237970 = 1 ∧ iter 245 48440141729 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5382237970 ↔ P 48440141729 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5382237970 ≠ iter k 48440141729 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2281: u = 7331 + 2281*8192 = 18693283, B = 10767331090, arrivals 146/211. -/
theorem cell12_arrivals :
    iter 146 10767331090 = 1 ∧ iter 211 96905979809 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10767331090 ↔ P 96905979809 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10767331090 ≠ iter k 96905979809 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2281: u = 3235 + 2281*16384 = 37375139, B = 21528080146, arrivals 212/182. -/
theorem cell13_arrivals :
    iter 212 21528080146 = 1 ∧ iter 182 193752721313 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21528080146 ↔ P 193752721313 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 211, value 2. -/
theorem cell13_meet : iter 211 21528080146 = iter 211 193752721313 := by
  decide +kernel
/-- Cell 14 at j = 2281: u = 11427 + 2281*32768 = 74755235, B = 43059015442, arrivals 113/113. -/
theorem cell14_arrivals :
    iter 113 43059015442 = 1 ∧ iter 113 387531138977 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43059015442 ↔ P 387531138977 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 74, value 342146. -/
theorem cell14_meet : iter 74 43059015442 = iter 74 387531138977 := by
  decide +kernel
/-- Cell 16 at j = 2281: u = 27811 + 2281*131072 = 299003043, B = 172225752850, arrivals 177/131. -/
theorem cell16_arrivals :
    iter 177 172225752850 = 1 ∧ iter 131 1550031775649 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172225752850 ↔ P 1550031775649 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 176, value 2. -/
theorem cell16_meet : iter 176 172225752850 = iter 176 1550031775649 := by
  decide +kernel
/-- Cell 17 at j = 2281: u = 224419 + 2281*262144 = 598174883, B = 344548732690, arrivals 132/200. -/
theorem cell17_arrivals :
    iter 132 344548732690 = 1 ∧ iter 200 3100938594209 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 344548732690 ↔ P 3100938594209 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 199, value 2. -/
theorem cell17_meet : iter 199 344548732690 = iter 199 3100938594209 := by
  decide +kernel
/-- Cell 18 at j = 2281: u = 93347 + 2281*524288 = 1195994275, B = 688892702482, arrivals 290/290. -/
theorem cell18_arrivals :
    iter 290 688892702482 = 1 ∧ iter 290 6200034322337 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 688892702482 ↔ P 6200034322337 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 67, value 77851064. -/
theorem cell18_meet : iter 67 688892702482 = iter 67 6200034322337 := by
  decide +kernel
/-- Cell 28 at j = 2281: u = 409824419 + 2281*452984832 = 1033668226211, B = 595392898297618, arrivals 230/241. -/
theorem cell28_arrivals :
    iter 230 595392898297618 = 1 ∧ iter 241 5358536084678561 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 595392898297618 ↔ P 5358536084678561 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 595392898297618 ≠ iter k 5358536084678561 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2281: [1, 2, 5, 6, 10, 11, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5256082 ≠ iter k 47304737 ∧
    iter k 10514962 ≠ iter k 94634657 ∧
    iter k 84088594 ≠ iter k 756797345 ∧
    iter k 168230674 ≠ iter k 1514076065 ∧
    iter k 2690871058 ≠ iter k 24217839521 ∧
    iter k 5382237970 ≠ iter k 48440141729 ∧
    iter k 10767331090 ≠ iter k 96905979809 ∧
    iter k 595392898297618 ≠ iter k 5358536084678561 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2281
