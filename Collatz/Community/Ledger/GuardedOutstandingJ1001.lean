set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1001.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1001, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1001 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1001.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1001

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










/-- Cell 0 at j = 1001: u = 0 + 1001*2 = 2002, B = 1153234, arrivals 163/117. -/
theorem cell0_arrivals :
    iter 163 1153234 = 1 ∧ iter 117 10379105 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1153234 ↔ P 10379105 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 162, value 2. -/
theorem cell0_meet : iter 162 1153234 = iter 162 10379105 := by
  decide +kernel
/-- Cell 1 at j = 1001: u = 1 + 1001*4 = 4005, B = 2306962, arrivals 121/121. -/
theorem cell1_arrivals :
    iter 121 2306962 = 1 ∧ iter 121 20762657 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2306962 ↔ P 20762657 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 35, value 234110. -/
theorem cell1_meet : iter 35 2306962 = iter 35 20762657 := by
  decide +kernel
/-- Cell 2 at j = 1001: u = 7 + 1001*8 = 8015, B = 4616722, arrivals 73/138. -/
theorem cell2_arrivals :
    iter 73 4616722 = 1 ∧ iter 138 41550497 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4616722 ↔ P 41550497 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4616722 ≠ iter k 41550497 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1001: u = 11 + 1001*16 = 16027, B = 9231634, arrivals 71/147. -/
theorem cell3_arrivals :
    iter 71 9231634 = 1 ∧ iter 147 83084705 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9231634 ↔ P 83084705 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 146, value 2. -/
theorem cell3_meet : iter 146 9231634 = iter 146 83084705 := by
  decide +kernel
/-- Cell 4 at j = 1001: u = 19 + 1001*32 = 32051, B = 18461458, arrivals 140/140. -/
theorem cell4_arrivals :
    iter 140 18461458 = 1 ∧ iter 140 166153121 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18461458 ↔ P 166153121 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 44, value 889157. -/
theorem cell4_meet : iter 44 18461458 = iter 44 166153121 := by
  decide +kernel
/-- Cell 5 at j = 1001: u = 3 + 1001*64 = 64067, B = 36902674, arrivals 149/122. -/
theorem cell5_arrivals :
    iter 149 36902674 = 1 ∧ iter 122 332124065 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36902674 ↔ P 332124065 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 36902674 ≠ iter k 332124065 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1001: u = 99 + 1001*128 = 128227, B = 73858834, arrivals 142/142. -/
theorem cell6_arrivals :
    iter 142 73858834 = 1 ∧ iter 142 664729505 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73858834 ↔ P 664729505 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 28074944. -/
theorem cell6_meet : iter 22 73858834 = iter 22 664729505 := by
  decide +kernel
/-- Cell 7 at j = 1001: u = 35 + 1001*256 = 256291, B = 147623698, arrivals 216/216. -/
theorem cell7_arrivals :
    iter 216 147623698 = 1 ∧ iter 216 1328613281 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147623698 ↔ P 1328613281 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 22168559. -/
theorem cell7_meet : iter 17 147623698 = iter 17 1328613281 := by
  decide +kernel
/-- Cell 8 at j = 1001: u = 419 + 1001*512 = 512931, B = 295448338, arrivals 144/144. -/
theorem cell8_arrivals :
    iter 144 295448338 = 1 ∧ iter 144 2659035041 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295448338 ↔ P 2659035041 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 16637735. -/
theorem cell8_meet : iter 20 295448338 = iter 20 2659035041 := by
  decide +kernel
/-- Cell 9 at j = 1001: u = 675 + 1001*1024 = 1025699, B = 590802706, arrivals 145/145. -/
theorem cell9_arrivals :
    iter 145 590802706 = 1 ∧ iter 145 5317224353 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 590802706 ↔ P 5317224353 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 16635089. -/
theorem cell9_meet : iter 21 590802706 = iter 21 5317224353 := by
  decide +kernel
/-- Cell 10 at j = 1001: u = 163 + 1001*2048 = 2050211, B = 1180921618, arrivals 154/154. -/
theorem cell10_arrivals :
    iter 154 1180921618 = 1 ∧ iter 154 10628294561 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1180921618 ↔ P 10628294561 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 72, value 12512. -/
theorem cell10_meet : iter 72 1180921618 = iter 72 10628294561 := by
  decide +kernel
/-- Cell 11 at j = 1001: u = 1187 + 1001*4096 = 4101283, B = 2362339090, arrivals 163/131. -/
theorem cell11_arrivals :
    iter 163 2362339090 = 1 ∧ iter 131 21261051809 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2362339090 ↔ P 21261051809 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 162, value 2. -/
theorem cell11_meet : iter 162 2362339090 = iter 162 21261051809 := by
  decide +kernel
/-- Cell 12 at j = 1001: u = 7331 + 1001*8192 = 8207523, B = 4727533330, arrivals 148/121. -/
theorem cell12_arrivals :
    iter 148 4727533330 = 1 ∧ iter 121 42547799969 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4727533330 ↔ P 42547799969 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4727533330 ≠ iter k 42547799969 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1001: u = 3235 + 1001*16384 = 16403619, B = 9448484626, arrivals 133/222. -/
theorem cell13_arrivals :
    iter 133 9448484626 = 1 ∧ iter 222 85036361633 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9448484626 ↔ P 85036361633 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 9448484626 ≠ iter k 85036361633 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1001: u = 11427 + 1001*32768 = 32812195, B = 18899824402, arrivals 134/134. -/
theorem cell14_arrivals :
    iter 134 18899824402 = 1 ∧ iter 134 170098419617 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18899824402 ↔ P 170098419617 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 44, value 11237879. -/
theorem cell14_meet : iter 44 18899824402 = iter 44 170098419617 := by
  decide +kernel
/-- Cell 16 at j = 1001: u = 27811 + 1001*131072 = 131230883, B = 75588988690, arrivals 133/136. -/
theorem cell16_arrivals :
    iter 133 75588988690 = 1 ∧ iter 136 680300898209 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75588988690 ↔ P 680300898209 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 75588988690 ≠ iter k 680300898209 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1001: u = 224419 + 1001*262144 = 262630563, B = 151275204370, arrivals 153/153. -/
theorem cell17_arrivals :
    iter 153 151275204370 = 1 ∧ iter 153 1361476839329 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151275204370 ↔ P 1361476839329 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 124, value 911. -/
theorem cell17_meet : iter 124 151275204370 = iter 124 1361476839329 := by
  decide +kernel
/-- Cell 18 at j = 1001: u = 93347 + 1001*524288 = 524905635, B = 302345645842, arrivals 154/227. -/
theorem cell18_arrivals :
    iter 154 302345645842 = 1 ∧ iter 227 2721110812577 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302345645842 ↔ P 2721110812577 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 302345645842 ≠ iter k 2721110812577 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1001: u = 409824419 + 1001*452984832 = 453847641251, B = 261416241360658, arrivals 259/132. -/
theorem cell28_arrivals :
    iter 259 261416241360658 = 1 ∧ iter 132 2352746172245921 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261416241360658 ↔ P 2352746172245921 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 261416241360658 ≠ iter k 2352746172245921 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1001: [2, 5, 12, 13, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4616722 ≠ iter k 41550497 ∧
    iter k 36902674 ≠ iter k 332124065 ∧
    iter k 4727533330 ≠ iter k 42547799969 ∧
    iter k 9448484626 ≠ iter k 85036361633 ∧
    iter k 75588988690 ≠ iter k 680300898209 ∧
    iter k 302345645842 ≠ iter k 2721110812577 ∧
    iter k 261416241360658 ≠ iter k 2352746172245921 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1001
