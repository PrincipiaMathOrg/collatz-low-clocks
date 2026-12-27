set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1876.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1876, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1876 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1876.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1876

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










/-- Cell 0 at j = 1876: u = 0 + 1876*2 = 3752, B = 2161234, arrivals 129/80. -/
theorem cell0_arrivals :
    iter 129 2161234 = 1 ∧ iter 80 19451105 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2161234 ↔ P 19451105 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2161234 ≠ iter k 19451105 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1876: u = 1 + 1876*4 = 7505, B = 4322962, arrivals 100/81. -/
theorem cell1_arrivals :
    iter 100 4322962 = 1 ∧ iter 81 38906657 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4322962 ↔ P 38906657 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4322962 ≠ iter k 38906657 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1876: u = 7 + 1876*8 = 15015, B = 8648722, arrivals 139/123. -/
theorem cell2_arrivals :
    iter 139 8648722 = 1 ∧ iter 123 77838497 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8648722 ↔ P 77838497 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 138, value 2. -/
theorem cell2_meet : iter 138 8648722 = iter 138 77838497 := by
  decide +kernel
/-- Cell 3 at j = 1876: u = 11 + 1876*16 = 30027, B = 17295634, arrivals 132/151. -/
theorem cell3_arrivals :
    iter 132 17295634 = 1 ∧ iter 151 155660705 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17295634 ↔ P 155660705 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 17295634 ≠ iter k 155660705 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1876: u = 19 + 1876*32 = 60051, B = 34589458, arrivals 52/225. -/
theorem cell4_arrivals :
    iter 52 34589458 = 1 ∧ iter 225 311305121 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34589458 ↔ P 311305121 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 34589458 ≠ iter k 311305121 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1876: u = 3 + 1876*64 = 120067, B = 69158674, arrivals 337/85. -/
theorem cell5_arrivals :
    iter 337 69158674 = 1 ∧ iter 85 622428065 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69158674 ↔ P 622428065 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 336, value 2. -/
theorem cell5_meet : iter 336 69158674 = iter 336 622428065 := by
  decide +kernel
/-- Cell 6 at j = 1876: u = 99 + 1876*128 = 240227, B = 138370834, arrivals 154/127. -/
theorem cell6_arrivals :
    iter 154 138370834 = 1 ∧ iter 127 1245337505 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138370834 ↔ P 1245337505 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 138370834 ≠ iter k 1245337505 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1876: u = 35 + 1876*256 = 480291, B = 276647698, arrivals 71/71. -/
theorem cell7_arrivals :
    iter 71 276647698 = 1 ∧ iter 71 2489829281 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276647698 ↔ P 2489829281 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 27696008. -/
theorem cell7_meet : iter 16 276647698 = iter 16 2489829281 := by
  decide +kernel
/-- Cell 8 at j = 1876: u = 419 + 1876*512 = 960931, B = 553496338, arrivals 129/145. -/
theorem cell8_arrivals :
    iter 129 553496338 = 1 ∧ iter 145 4981467041 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 553496338 ↔ P 4981467041 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 144, value 2. -/
theorem cell8_meet : iter 144 553496338 = iter 144 4981467041 := by
  decide +kernel
/-- Cell 9 at j = 1876: u = 675 + 1876*1024 = 1921699, B = 1106898706, arrivals 127/89. -/
theorem cell9_arrivals :
    iter 127 1106898706 = 1 ∧ iter 89 9962088353 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1106898706 ↔ P 9962088353 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 126, value 2. -/
theorem cell9_meet : iter 126 1106898706 = iter 126 9962088353 := by
  decide +kernel
/-- Cell 10 at j = 1876: u = 163 + 1876*2048 = 3842211, B = 2213113618, arrivals 142/166. -/
theorem cell10_arrivals :
    iter 142 2213113618 = 1 ∧ iter 166 19918022561 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2213113618 ↔ P 19918022561 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 165, value 2. -/
theorem cell10_meet : iter 165 2213113618 = iter 165 19918022561 := by
  decide +kernel
/-- Cell 11 at j = 1876: u = 1187 + 1876*4096 = 7685283, B = 4426723090, arrivals 102/159. -/
theorem cell11_arrivals :
    iter 102 4426723090 = 1 ∧ iter 159 39840507809 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4426723090 ↔ P 39840507809 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4426723090 ≠ iter k 39840507809 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1876: u = 7331 + 1876*8192 = 15375523, B = 8856301330, arrivals 92/149. -/
theorem cell12_arrivals :
    iter 92 8856301330 = 1 ∧ iter 149 79706711969 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8856301330 ↔ P 79706711969 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8856301330 ≠ iter k 79706711969 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1876: u = 3235 + 1876*16384 = 30739619, B = 17706020626, arrivals 234/207. -/
theorem cell13_arrivals :
    iter 234 17706020626 = 1 ∧ iter 207 159354185633 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17706020626 ↔ P 159354185633 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17706020626 ≠ iter k 159354185633 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1876: u = 11427 + 1876*32768 = 61484195, B = 35414896402, arrivals 94/200. -/
theorem cell14_arrivals :
    iter 94 35414896402 = 1 ∧ iter 200 318734067617 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35414896402 ↔ P 318734067617 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 199, value 2. -/
theorem cell14_meet : iter 199 35414896402 = iter 199 318734067617 := by
  decide +kernel
/-- Cell 16 at j = 1876: u = 27811 + 1876*131072 = 245918883, B = 141649276690, arrivals 148/164. -/
theorem cell16_arrivals :
    iter 148 141649276690 = 1 ∧ iter 164 1274843490209 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141649276690 ↔ P 1274843490209 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 163, value 2. -/
theorem cell16_meet : iter 163 141649276690 = iter 163 1274843490209 := by
  decide +kernel
/-- Cell 17 at j = 1876: u = 224419 + 1876*262144 = 492006563, B = 283395780370, arrivals 203/138. -/
theorem cell17_arrivals :
    iter 203 283395780370 = 1 ∧ iter 138 2550562023329 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283395780370 ↔ P 2550562023329 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 283395780370 ≠ iter k 2550562023329 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1876: u = 93347 + 1876*524288 = 983657635, B = 566586797842, arrivals 136/136. -/
theorem cell18_arrivals :
    iter 136 566586797842 = 1 ∧ iter 136 5099281180577 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 566586797842 ↔ P 5099281180577 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 76, value 375173. -/
theorem cell18_meet : iter 76 566586797842 = iter 76 5099281180577 := by
  decide +kernel
/-- Cell 28 at j = 1876: u = 409824419 + 1876*452984832 = 850209369251, B = 489720596688658, arrivals 271/271. -/
theorem cell28_arrivals :
    iter 271 489720596688658 = 1 ∧ iter 271 4407485370197921 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 489720596688658 ↔ P 4407485370197921 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 45, value 1310350333754. -/
theorem cell28_meet : iter 45 489720596688658 = iter 45 4407485370197921 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1876: [0, 1, 3, 4, 6, 11, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2161234 ≠ iter k 19451105 ∧
    iter k 4322962 ≠ iter k 38906657 ∧
    iter k 17295634 ≠ iter k 155660705 ∧
    iter k 34589458 ≠ iter k 311305121 ∧
    iter k 138370834 ≠ iter k 1245337505 ∧
    iter k 4426723090 ≠ iter k 39840507809 ∧
    iter k 8856301330 ≠ iter k 79706711969 ∧
    iter k 17706020626 ≠ iter k 159354185633 ∧
    iter k 283395780370 ≠ iter k 2550562023329 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1876
