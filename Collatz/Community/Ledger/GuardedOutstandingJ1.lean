set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1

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


/-- Cell 0 at j = 1: u = 0 + 2 = 2, B = 1234, arrivals 85/123. -/
theorem cell0_arrivals :
    iter 85 1234 = 1 ∧ iter 123 11105 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1234 ↔ P 11105 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2

/-- Cell 0 first equal-clock meeting at clock 122, value 2. -/
theorem cell0_meet : iter 122 1234 = iter 122 11105 := by
  decide +kernel

/-- Cell 1 at j = 1: u = 1 + 4 = 5, B = 2962, arrivals 26/48. -/
theorem cell1_arrivals :
    iter 26 2962 = 1 ∧ iter 48 26657 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2962 ↔ P 26657 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2

/-- Cell 1 first equal-clock meeting at clock 47, value 2. -/
theorem cell1_meet : iter 47 2962 = iter 47 26657 := by
  decide +kernel

/-- Cell 2 at j = 1: u = 7 + 8 = 15, B = 8722, arrivals 91/83. -/
theorem cell2_arrivals :
    iter 91 8722 = 1 ∧ iter 83 78497 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8722 ↔ P 78497 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2

/-- Cell 2 first equal-clock meeting at clock 90, value 2. -/
theorem cell2_meet : iter 90 8722 = iter 90 78497 := by
  decide +kernel

/-- Cell 3 at j = 1: u = 11 + 16 = 27, B = 15634, arrivals 87/57. -/
theorem cell3_arrivals :
    iter 87 15634 = 1 ∧ iter 57 140705 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15634 ↔ P 140705 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2

/-- Cell 3 first equal-clock meeting at clock 86, value 2. -/
theorem cell3_meet : iter 86 15634 = iter 86 140705 := by
  decide +kernel

/-- Cell 4 at j = 1: u = 19 + 32 = 51, B = 29458, arrivals 50/69. -/
theorem cell4_arrivals :
    iter 50 29458 = 1 ∧ iter 69 265121 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29458 ↔ P 265121 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2

theorem cell4_never_meet (k : Nat) :
    iter k 29458 ≠ iter k 265121 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k

/-- Cell 5 at j = 1: u = 3 + 64 = 67, B = 38674, arrivals 109/55. -/
theorem cell5_arrivals :
    iter 109 38674 = 1 ∧ iter 55 348065 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38674 ↔ P 348065 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2

/-- Cell 5 first equal-clock meeting at clock 108, value 2. -/
theorem cell5_meet : iter 108 38674 = iter 108 348065 := by
  decide +kernel

/-- Cell 6 at j = 1: u = 99 + 128 = 227, B = 130834, arrivals 49/87. -/
theorem cell6_arrivals :
    iter 49 130834 = 1 ∧ iter 87 1177505 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130834 ↔ P 1177505 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2

/-- Cell 6 first equal-clock meeting at clock 86, value 2. -/
theorem cell6_meet : iter 86 130834 = iter 86 1177505 := by
  decide +kernel

/-- Cell 7 at j = 1: u = 35 + 256 = 291, B = 167698, arrivals 62/62. -/
theorem cell7_arrivals :
    iter 62 167698 = 1 ∧ iter 62 1509281 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167698 ↔ P 1509281 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2

/-- Cell 7 first equal-clock meeting at clock 17, value 25184. -/
theorem cell7_meet : iter 17 167698 = iter 17 1509281 := by
  decide +kernel

/-- Cell 8 at j = 1: u = 419 + 512 = 931, B = 536338, arrivals 154/154. -/
theorem cell8_arrivals :
    iter 154 536338 = 1 ∧ iter 154 4827041 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 536338 ↔ P 4827041 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2

/-- Cell 8 first equal-clock meeting at clock 42, value 310007. -/
theorem cell8_meet : iter 42 536338 = iter 42 4827041 := by
  decide +kernel

/-- Cell 9 at j = 1: u = 675 + 1024 = 1699, B = 978706, arrivals 63/63. -/
theorem cell9_arrivals :
    iter 63 978706 = 1 ∧ iter 63 8808353 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 978706 ↔ P 8808353 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2

/-- Cell 9 first equal-clock meeting at clock 24, value 93008. -/
theorem cell9_meet : iter 24 978706 = iter 24 8808353 := by
  decide +kernel

/-- Cell 10 at j = 1: u = 163 + 2048 = 2211, B = 1273618, arrivals 57/133. -/
theorem cell10_arrivals :
    iter 57 1273618 = 1 ∧ iter 133 11462561 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1273618 ↔ P 11462561 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2

/-- Cell 10 first equal-clock meeting at clock 132, value 2. -/
theorem cell10_meet : iter 132 1273618 = iter 132 11462561 := by
  decide +kernel

/-- Cell 11 at j = 1: u = 1187 + 4096 = 5283, B = 3043090, arrivals 147/147. -/
theorem cell11_arrivals :
    iter 147 3043090 = 1 ∧ iter 147 27387809 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3043090 ↔ P 27387809 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2

/-- Cell 11 first equal-clock meeting at clock 51, value 10307. -/
theorem cell11_meet : iter 51 3043090 = iter 51 27387809 := by
  decide +kernel

/-- Cell 12 at j = 1: u = 7331 + 8192 = 15523, B = 8941330, arrivals 93/139. -/
theorem cell12_arrivals :
    iter 93 8941330 = 1 ∧ iter 139 80471969 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8941330 ↔ P 80471969 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2

/-- Cell 12 first equal-clock meeting at clock 138, value 2. -/
theorem cell12_meet : iter 138 8941330 = iter 138 80471969 := by
  decide +kernel

/-- Cell 13 at j = 1: u = 3235 + 16384 = 19619, B = 11300626, arrivals 103/179. -/
theorem cell13_arrivals :
    iter 103 11300626 = 1 ∧ iter 179 101705633 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11300626 ↔ P 101705633 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2

/-- Cell 13 first equal-clock meeting at clock 178, value 2. -/
theorem cell13_meet : iter 178 11300626 = iter 178 101705633 := by
  decide +kernel

/-- Cell 14 at j = 1: u = 11427 + 32768 = 44195, B = 25456402, arrivals 77/77. -/
theorem cell14_arrivals :
    iter 77 25456402 = 1 ∧ iter 77 229107617 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25456402 ↔ P 229107617 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2

/-- Cell 14 first equal-clock meeting at clock 52, value 4790. -/
theorem cell14_meet : iter 52 25456402 = iter 52 229107617 := by
  decide +kernel

/-- Cell 16 at j = 1: u = 27811 + 131072 = 158883, B = 91516690, arrivals 74/163. -/
theorem cell16_arrivals :
    iter 74 91516690 = 1 ∧ iter 163 823650209 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91516690 ↔ P 823650209 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2

theorem cell16_never_meet (k : Nat) :
    iter k 91516690 ≠ iter k 823650209 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k

/-- Cell 17 at j = 1: u = 224419 + 262144 = 486563, B = 280260370, arrivals 117/117. -/
theorem cell17_arrivals :
    iter 117 280260370 = 1 ∧ iter 117 2522343329 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280260370 ↔ P 2522343329 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2

/-- Cell 17 first equal-clock meeting at clock 47, value 2315. -/
theorem cell17_meet : iter 47 280260370 = iter 47 2522343329 := by
  decide +kernel

/-- Cell 18 at j = 1: u = 93347 + 524288 = 617635, B = 355757842, arrivals 84/100. -/
theorem cell18_arrivals :
    iter 84 355757842 = 1 ∧ iter 100 3201820577 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 355757842 ↔ P 3201820577 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2

/-- Cell 18 first equal-clock meeting at clock 99, value 2. -/
theorem cell18_meet : iter 99 355757842 = iter 99 3201820577 := by
  decide +kernel

/-- Cell 28 at j = 1: u = 409824419 + 452984832 = 862809251, B = 496978128658, arrivals 120/169. -/
theorem cell28_arrivals :
    iter 120 496978128658 = 1 ∧ iter 169 4472803157921 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 496978128658 ↔ P 4472803157921 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2

theorem cell28_never_meet (k : Nat) :
    iter k 496978128658 ≠ iter k 4472803157921 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k

/-- The three opposite-parity cells at j = 1: [4, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 29458 ≠ iter k 265121 ∧
    iter k 91516690 ≠ iter k 823650209 ∧
    iter k 496978128658 ≠ iter k 4472803157921 :=
  ⟨cell4_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1
