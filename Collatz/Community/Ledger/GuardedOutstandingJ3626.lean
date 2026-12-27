set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3626.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3626, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3626 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3626.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3626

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










/-- Cell 0 at j = 3626: u = 0 + 3626*2 = 7252, B = 4177234, arrivals 149/138. -/
theorem cell0_arrivals :
    iter 149 4177234 = 1 ∧ iter 138 37595105 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4177234 ↔ P 37595105 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4177234 ≠ iter k 37595105 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3626: u = 1 + 3626*4 = 14505, B = 8354962, arrivals 120/58. -/
theorem cell1_arrivals :
    iter 120 8354962 = 1 ∧ iter 58 75194657 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8354962 ↔ P 75194657 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 119, value 2. -/
theorem cell1_meet : iter 119 8354962 = iter 119 75194657 := by
  decide +kernel
/-- Cell 2 at j = 3626: u = 7 + 3626*8 = 29015, B = 16712722, arrivals 124/78. -/
theorem cell2_arrivals :
    iter 124 16712722 = 1 ∧ iter 78 150414497 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16712722 ↔ P 150414497 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 123, value 2. -/
theorem cell2_meet : iter 123 16712722 = iter 123 150414497 := by
  decide +kernel
/-- Cell 3 at j = 3626: u = 11 + 3626*16 = 58027, B = 33423634, arrivals 79/152. -/
theorem cell3_arrivals :
    iter 79 33423634 = 1 ∧ iter 152 300812705 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33423634 ↔ P 300812705 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33423634 ≠ iter k 300812705 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3626: u = 19 + 3626*32 = 116051, B = 66845458, arrivals 96/80. -/
theorem cell4_arrivals :
    iter 96 66845458 = 1 ∧ iter 80 601609121 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66845458 ↔ P 601609121 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 95, value 2. -/
theorem cell4_meet : iter 95 66845458 = iter 95 601609121 := by
  decide +kernel
/-- Cell 5 at j = 3626: u = 3 + 3626*64 = 232067, B = 133670674, arrivals 124/192. -/
theorem cell5_arrivals :
    iter 124 133670674 = 1 ∧ iter 192 1203036065 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133670674 ↔ P 1203036065 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 191, value 2. -/
theorem cell5_meet : iter 191 133670674 = iter 191 1203036065 := by
  decide +kernel
/-- Cell 6 at j = 3626: u = 99 + 3626*128 = 464227, B = 267394834, arrivals 98/98. -/
theorem cell6_arrivals :
    iter 98 267394834 = 1 ∧ iter 98 2406553505 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267394834 ↔ P 2406553505 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 22586915. -/
theorem cell6_meet : iter 21 267394834 = iter 21 2406553505 := by
  decide +kernel
/-- Cell 7 at j = 3626: u = 35 + 3626*256 = 928291, B = 534695698, arrivals 129/129. -/
theorem cell7_arrivals :
    iter 129 534695698 = 1 ∧ iter 129 4812261281 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 534695698 ↔ P 4812261281 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 34, value 12057842. -/
theorem cell7_meet : iter 34 534695698 = iter 34 4812261281 := by
  decide +kernel
/-- Cell 8 at j = 3626: u = 419 + 3626*512 = 1856931, B = 1069592338, arrivals 195/195. -/
theorem cell8_arrivals :
    iter 195 1069592338 = 1 ∧ iter 195 9626331041 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1069592338 ↔ P 9626331041 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 271046270. -/
theorem cell8_meet : iter 21 1069592338 = iter 21 9626331041 := by
  decide +kernel
/-- Cell 9 at j = 3626: u = 675 + 3626*1024 = 3713699, B = 2139090706, arrivals 185/158. -/
theorem cell9_arrivals :
    iter 185 2139090706 = 1 ∧ iter 158 19251816353 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2139090706 ↔ P 19251816353 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2139090706 ≠ iter k 19251816353 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3626: u = 163 + 3626*2048 = 7426211, B = 4277497618, arrivals 159/132. -/
theorem cell10_arrivals :
    iter 159 4277497618 = 1 ∧ iter 132 38497478561 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4277497618 ↔ P 38497478561 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4277497618 ≠ iter k 38497478561 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3626: u = 1187 + 3626*4096 = 14853283, B = 8555491090, arrivals 206/168. -/
theorem cell11_arrivals :
    iter 206 8555491090 = 1 ∧ iter 168 76999419809 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8555491090 ↔ P 76999419809 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 205, value 2. -/
theorem cell11_meet : iter 205 8555491090 = iter 205 76999419809 := by
  decide +kernel
/-- Cell 12 at j = 3626: u = 7331 + 3626*8192 = 29711523, B = 17113837330, arrivals 134/264. -/
theorem cell12_arrivals :
    iter 134 17113837330 = 1 ∧ iter 264 154024535969 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17113837330 ↔ P 154024535969 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 263, value 2. -/
theorem cell12_meet : iter 263 17113837330 = iter 263 154024535969 := by
  decide +kernel
/-- Cell 13 at j = 3626: u = 3235 + 3626*16384 = 59411619, B = 34221092626, arrivals 208/132. -/
theorem cell13_arrivals :
    iter 208 34221092626 = 1 ∧ iter 132 307989833633 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34221092626 ↔ P 307989833633 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 207, value 2. -/
theorem cell13_meet : iter 207 34221092626 = iter 207 307989833633 := by
  decide +kernel
/-- Cell 14 at j = 3626: u = 11427 + 3626*32768 = 118828195, B = 68445040402, arrivals 190/247. -/
theorem cell14_arrivals :
    iter 190 68445040402 = 1 ∧ iter 247 616005363617 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68445040402 ↔ P 616005363617 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 68445040402 ≠ iter k 616005363617 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3626: u = 27811 + 3626*131072 = 475294883, B = 273769852690, arrivals 165/165. -/
theorem cell16_arrivals :
    iter 165 273769852690 = 1 ∧ iter 165 2463928674209 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273769852690 ↔ P 2463928674209 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 89, value 1793. -/
theorem cell16_meet : iter 89 273769852690 = iter 89 2463928674209 := by
  decide +kernel
/-- Cell 17 at j = 3626: u = 224419 + 3626*262144 = 950758563, B = 547636932370, arrivals 109/258. -/
theorem cell17_arrivals :
    iter 109 547636932370 = 1 ∧ iter 258 4928732391329 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 547636932370 ↔ P 4928732391329 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 547636932370 ≠ iter k 4928732391329 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3626: u = 93347 + 3626*524288 = 1901161635, B = 1095069101842, arrivals 213/156. -/
theorem cell18_arrivals :
    iter 213 1095069101842 = 1 ∧ iter 156 9855621916577 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1095069101842 ↔ P 9855621916577 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1095069101842 ≠ iter k 9855621916577 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3626: u = 409824419 + 3626*452984832 = 1642932825251, B = 946329307344658, arrivals 237/310. -/
theorem cell28_arrivals :
    iter 237 946329307344658 = 1 ∧ iter 310 8516963766101921 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 946329307344658 ↔ P 8516963766101921 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 946329307344658 ≠ iter k 8516963766101921 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3626: [0, 3, 9, 10, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4177234 ≠ iter k 37595105 ∧
    iter k 33423634 ≠ iter k 300812705 ∧
    iter k 2139090706 ≠ iter k 19251816353 ∧
    iter k 4277497618 ≠ iter k 38497478561 ∧
    iter k 68445040402 ≠ iter k 616005363617 ∧
    iter k 547636932370 ≠ iter k 4928732391329 ∧
    iter k 1095069101842 ≠ iter k 9855621916577 ∧
    iter k 946329307344658 ≠ iter k 8516963766101921 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3626
