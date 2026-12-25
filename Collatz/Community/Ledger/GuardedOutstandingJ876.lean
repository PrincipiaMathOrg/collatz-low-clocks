set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 876.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 876, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 876 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 876.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ876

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










/-- Cell 0 at j = 876: u = 0 + 876*2 = 1752, B = 1009234, arrivals 63/120. -/
theorem cell0_arrivals :
    iter 63 1009234 = 1 ∧ iter 120 9083105 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1009234 ↔ P 9083105 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1009234 ≠ iter k 9083105 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 876: u = 1 + 876*4 = 3505, B = 2018962, arrivals 148/148. -/
theorem cell1_arrivals :
    iter 148 2018962 = 1 ∧ iter 148 18170657 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2018962 ↔ P 18170657 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 41, value 9605. -/
theorem cell1_meet : iter 41 2018962 = iter 41 18170657 := by
  decide +kernel
/-- Cell 2 at j = 876: u = 7 + 876*8 = 7015, B = 4040722, arrivals 92/168. -/
theorem cell2_arrivals :
    iter 92 4040722 = 1 ∧ iter 168 36366497 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4040722 ↔ P 36366497 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 167, value 2. -/
theorem cell2_meet : iter 167 4040722 = iter 167 36366497 := by
  decide +kernel
/-- Cell 3 at j = 876: u = 11 + 876*16 = 14027, B = 8079634, arrivals 93/96. -/
theorem cell3_arrivals :
    iter 93 8079634 = 1 ∧ iter 96 72716705 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8079634 ↔ P 72716705 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8079634 ≠ iter k 72716705 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 876: u = 19 + 876*32 = 28051, B = 16157458, arrivals 151/132. -/
theorem cell4_arrivals :
    iter 151 16157458 = 1 ∧ iter 132 145417121 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16157458 ↔ P 145417121 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 16157458 ≠ iter k 145417121 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 876: u = 3 + 876*64 = 56067, B = 32294674, arrivals 125/87. -/
theorem cell5_arrivals :
    iter 125 32294674 = 1 ∧ iter 87 290652065 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32294674 ↔ P 290652065 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 124, value 2. -/
theorem cell5_meet : iter 124 32294674 = iter 124 290652065 := by
  decide +kernel
/-- Cell 6 at j = 876: u = 99 + 876*128 = 112227, B = 64642834, arrivals 191/96. -/
theorem cell6_arrivals :
    iter 191 64642834 = 1 ∧ iter 96 581785505 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64642834 ↔ P 581785505 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 64642834 ≠ iter k 581785505 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 876: u = 35 + 876*256 = 224291, B = 129191698, arrivals 149/149. -/
theorem cell7_arrivals :
    iter 149 129191698 = 1 ∧ iter 149 1162725281 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129191698 ↔ P 1162725281 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 12933758. -/
theorem cell7_meet : iter 16 129191698 = iter 16 1162725281 := by
  decide +kernel
/-- Cell 8 at j = 876: u = 419 + 876*512 = 448931, B = 258584338, arrivals 174/174. -/
theorem cell8_arrivals :
    iter 174 258584338 = 1 ∧ iter 174 2327259041 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258584338 ↔ P 2327259041 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 108, value 47. -/
theorem cell8_meet : iter 108 258584338 = iter 108 2327259041 := by
  decide +kernel
/-- Cell 9 at j = 876: u = 675 + 876*1024 = 897699, B = 517074706, arrivals 156/175. -/
theorem cell9_arrivals :
    iter 156 517074706 = 1 ∧ iter 175 4653672353 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 517074706 ↔ P 4653672353 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 517074706 ≠ iter k 4653672353 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 876: u = 163 + 876*2048 = 1794211, B = 1033465618, arrivals 157/152. -/
theorem cell10_arrivals :
    iter 157 1033465618 = 1 ∧ iter 152 9301190561 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1033465618 ↔ P 9301190561 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1033465618 ≠ iter k 9301190561 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 876: u = 1187 + 876*4096 = 3589283, B = 2067427090, arrivals 93/177. -/
theorem cell11_arrivals :
    iter 93 2067427090 = 1 ∧ iter 177 18606843809 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2067427090 ↔ P 18606843809 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 176, value 2. -/
theorem cell11_meet : iter 176 2067427090 = iter 176 18606843809 := by
  decide +kernel
/-- Cell 12 at j = 876: u = 7331 + 876*8192 = 7183523, B = 4137709330, arrivals 159/197. -/
theorem cell12_arrivals :
    iter 159 4137709330 = 1 ∧ iter 197 37239383969 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4137709330 ↔ P 37239383969 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 196, value 2. -/
theorem cell12_meet : iter 196 4137709330 = iter 196 37239383969 := by
  decide +kernel
/-- Cell 13 at j = 876: u = 3235 + 876*16384 = 14355619, B = 8268836626, arrivals 225/225. -/
theorem cell13_arrivals :
    iter 225 8268836626 = 1 ∧ iter 225 74419529633 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8268836626 ↔ P 74419529633 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 113, value 11252. -/
theorem cell13_meet : iter 113 8268836626 = iter 113 74419529633 := by
  decide +kernel
/-- Cell 14 at j = 876: u = 11427 + 876*32768 = 28716195, B = 16540528402, arrivals 142/180. -/
theorem cell14_arrivals :
    iter 142 16540528402 = 1 ∧ iter 180 148864755617 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16540528402 ↔ P 148864755617 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 179, value 2. -/
theorem cell14_meet : iter 179 16540528402 = iter 179 148864755617 := by
  decide +kernel
/-- Cell 16 at j = 876: u = 27811 + 876*131072 = 114846883, B = 66151804690, arrivals 109/109. -/
theorem cell16_arrivals :
    iter 109 66151804690 = 1 ∧ iter 109 595366242209 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66151804690 ↔ P 595366242209 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 165753200. -/
theorem cell16_meet : iter 34 66151804690 = iter 34 595366242209 := by
  decide +kernel
/-- Cell 17 at j = 876: u = 224419 + 876*262144 = 229862563, B = 132400836370, arrivals 183/191. -/
theorem cell17_arrivals :
    iter 183 132400836370 = 1 ∧ iter 191 1191607527329 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132400836370 ↔ P 1191607527329 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 190, value 2. -/
theorem cell17_meet : iter 190 132400836370 = iter 190 1191607527329 := by
  decide +kernel
/-- Cell 18 at j = 876: u = 93347 + 876*524288 = 459369635, B = 264596909842, arrivals 146/203. -/
theorem cell18_arrivals :
    iter 146 264596909842 = 1 ∧ iter 203 2381372188577 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264596909842 ↔ P 2381372188577 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 264596909842 ≠ iter k 2381372188577 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 876: u = 409824419 + 876*452984832 = 397224537251, B = 228801333456658, arrivals 338/265. -/
theorem cell28_arrivals :
    iter 338 228801333456658 = 1 ∧ iter 265 2059212001109921 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228801333456658 ↔ P 2059212001109921 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 228801333456658 ≠ iter k 2059212001109921 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 876: [0, 3, 4, 6, 9, 10, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1009234 ≠ iter k 9083105 ∧
    iter k 8079634 ≠ iter k 72716705 ∧
    iter k 16157458 ≠ iter k 145417121 ∧
    iter k 64642834 ≠ iter k 581785505 ∧
    iter k 517074706 ≠ iter k 4653672353 ∧
    iter k 1033465618 ≠ iter k 9301190561 ∧
    iter k 264596909842 ≠ iter k 2381372188577 ∧
    iter k 228801333456658 ≠ iter k 2059212001109921 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ876
