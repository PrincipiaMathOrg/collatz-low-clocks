set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2626.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2626, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2626 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2626.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2626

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










/-- Cell 0 at j = 2626: u = 0 + 2626*2 = 5252, B = 3025234, arrivals 90/128. -/
theorem cell0_arrivals :
    iter 90 3025234 = 1 ∧ iter 128 27227105 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3025234 ↔ P 27227105 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 127, value 2. -/
theorem cell0_meet : iter 127 3025234 = iter 127 27227105 := by
  decide +kernel
/-- Cell 1 at j = 2626: u = 1 + 2626*4 = 10505, B = 6050962, arrivals 121/64. -/
theorem cell1_arrivals :
    iter 121 6050962 = 1 ∧ iter 64 54458657 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6050962 ↔ P 54458657 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6050962 ≠ iter k 54458657 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2626: u = 7 + 2626*8 = 21015, B = 12104722, arrivals 92/92. -/
theorem cell2_arrivals :
    iter 92 12104722 = 1 ∧ iter 92 108942497 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12104722 ↔ P 108942497 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 46, value 48584. -/
theorem cell2_meet : iter 46 12104722 = iter 46 108942497 := by
  decide +kernel
/-- Cell 3 at j = 2626: u = 11 + 2626*16 = 42027, B = 24207634, arrivals 131/161. -/
theorem cell3_arrivals :
    iter 131 24207634 = 1 ∧ iter 161 217868705 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24207634 ↔ P 217868705 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 160, value 2. -/
theorem cell3_meet : iter 160 24207634 = iter 160 217868705 := by
  decide +kernel
/-- Cell 4 at j = 2626: u = 19 + 2626*32 = 84051, B = 48413458, arrivals 132/94. -/
theorem cell4_arrivals :
    iter 132 48413458 = 1 ∧ iter 94 435721121 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48413458 ↔ P 435721121 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 131, value 2. -/
theorem cell4_meet : iter 131 48413458 = iter 131 435721121 := by
  decide +kernel
/-- Cell 5 at j = 2626: u = 3 + 2626*64 = 168067, B = 96806674, arrivals 152/152. -/
theorem cell5_arrivals :
    iter 152 96806674 = 1 ∧ iter 152 871260065 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96806674 ↔ P 871260065 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 44, value 172685. -/
theorem cell5_meet : iter 44 96806674 = iter 44 871260065 := by
  decide +kernel
/-- Cell 6 at j = 2626: u = 99 + 2626*128 = 336227, B = 193666834, arrivals 148/88. -/
theorem cell6_arrivals :
    iter 148 193666834 = 1 ∧ iter 88 1743001505 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193666834 ↔ P 1743001505 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 147, value 2. -/
theorem cell6_meet : iter 147 193666834 = iter 147 1743001505 := by
  decide +kernel
/-- Cell 7 at j = 2626: u = 35 + 2626*256 = 672291, B = 387239698, arrivals 173/154. -/
theorem cell7_arrivals :
    iter 173 387239698 = 1 ∧ iter 154 3485157281 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 387239698 ↔ P 3485157281 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 387239698 ≠ iter k 3485157281 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2626: u = 419 + 2626*512 = 1344931, B = 774680338, arrivals 98/98. -/
theorem cell8_arrivals :
    iter 98 774680338 = 1 ∧ iter 98 6972123041 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 774680338 ↔ P 6972123041 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 50, value 21593. -/
theorem cell8_meet : iter 50 774680338 = iter 50 6972123041 := by
  decide +kernel
/-- Cell 9 at j = 2626: u = 675 + 2626*1024 = 2689699, B = 1549266706, arrivals 156/129. -/
theorem cell9_arrivals :
    iter 156 1549266706 = 1 ∧ iter 129 13943400353 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1549266706 ↔ P 13943400353 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1549266706 ≠ iter k 13943400353 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2626: u = 163 + 2626*2048 = 5378211, B = 3097849618, arrivals 138/222. -/
theorem cell10_arrivals :
    iter 138 3097849618 = 1 ∧ iter 222 27880646561 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3097849618 ↔ P 27880646561 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 221, value 2. -/
theorem cell10_meet : iter 221 3097849618 = iter 221 27880646561 := by
  decide +kernel
/-- Cell 11 at j = 2626: u = 1187 + 2626*4096 = 10757283, B = 6196195090, arrivals 177/169. -/
theorem cell11_arrivals :
    iter 177 6196195090 = 1 ∧ iter 169 55765755809 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6196195090 ↔ P 55765755809 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 176, value 2. -/
theorem cell11_meet : iter 176 6196195090 = iter 176 55765755809 := by
  decide +kernel
/-- Cell 12 at j = 2626: u = 7331 + 2626*8192 = 21519523, B = 12395245330, arrivals 178/121. -/
theorem cell12_arrivals :
    iter 178 12395245330 = 1 ∧ iter 121 111557207969 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12395245330 ↔ P 111557207969 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12395245330 ≠ iter k 111557207969 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2626: u = 3235 + 2626*16384 = 43027619, B = 24783908626, arrivals 141/122. -/
theorem cell13_arrivals :
    iter 141 24783908626 = 1 ∧ iter 122 223055177633 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24783908626 ↔ P 223055177633 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24783908626 ≠ iter k 223055177633 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2626: u = 11427 + 2626*32768 = 86060195, B = 49570672402, arrivals 180/180. -/
theorem cell14_arrivals :
    iter 180 49570672402 = 1 ∧ iter 180 446136051617 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49570672402 ↔ P 446136051617 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 33, value 27601490. -/
theorem cell14_meet : iter 33 49570672402 = iter 33 446136051617 := by
  decide +kernel
/-- Cell 16 at j = 2626: u = 27811 + 2626*131072 = 344222883, B = 198272380690, arrivals 144/136. -/
theorem cell16_arrivals :
    iter 144 198272380690 = 1 ∧ iter 136 1784451426209 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198272380690 ↔ P 1784451426209 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 143, value 2. -/
theorem cell16_meet : iter 143 198272380690 = iter 143 1784451426209 := by
  decide +kernel
/-- Cell 17 at j = 2626: u = 224419 + 2626*262144 = 688614563, B = 396641988370, arrivals 159/159. -/
theorem cell17_arrivals :
    iter 159 396641988370 = 1 ∧ iter 159 3569777895329 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 396641988370 ↔ P 3569777895329 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 56, value 13991735. -/
theorem cell17_meet : iter 56 396641988370 = iter 56 3569777895329 := by
  decide +kernel
/-- Cell 18 at j = 2626: u = 93347 + 2626*524288 = 1376873635, B = 793079213842, arrivals 176/176. -/
theorem cell18_arrivals :
    iter 176 793079213842 = 1 ∧ iter 176 7137712924577 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 793079213842 ↔ P 7137712924577 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 109, value 71057. -/
theorem cell18_meet : iter 109 793079213842 = iter 109 7137712924577 := by
  decide +kernel
/-- Cell 28 at j = 2626: u = 409824419 + 2626*452984832 = 1189947993251, B = 685410044112658, arrivals 254/319. -/
theorem cell28_arrivals :
    iter 254 685410044112658 = 1 ∧ iter 319 6168690397013921 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 685410044112658 ↔ P 6168690397013921 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 685410044112658 ≠ iter k 6168690397013921 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2626: [1, 7, 9, 12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6050962 ≠ iter k 54458657 ∧
    iter k 387239698 ≠ iter k 3485157281 ∧
    iter k 1549266706 ≠ iter k 13943400353 ∧
    iter k 12395245330 ≠ iter k 111557207969 ∧
    iter k 24783908626 ≠ iter k 223055177633 ∧
    iter k 685410044112658 ≠ iter k 6168690397013921 :=
  ⟨cell1_never_meet k, cell7_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2626
