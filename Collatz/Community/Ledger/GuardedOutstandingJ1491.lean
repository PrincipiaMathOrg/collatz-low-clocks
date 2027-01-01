set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1491.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1491, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1491 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1491.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1491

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










/-- Cell 0 at j = 1491: u = 0 + 1491*2 = 2982, B = 1717714, arrivals 86/124. -/
theorem cell0_arrivals :
    iter 86 1717714 = 1 ∧ iter 124 15459425 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1717714 ↔ P 15459425 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 123, value 2. -/
theorem cell0_meet : iter 123 1717714 = iter 123 15459425 := by
  decide +kernel
/-- Cell 1 at j = 1491: u = 1 + 1491*4 = 5965, B = 3435922, arrivals 79/144. -/
theorem cell1_arrivals :
    iter 79 3435922 = 1 ∧ iter 144 30923297 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3435922 ↔ P 30923297 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3435922 ≠ iter k 30923297 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1491: u = 7 + 1491*8 = 11935, B = 6874642, arrivals 72/107. -/
theorem cell2_arrivals :
    iter 72 6874642 = 1 ∧ iter 107 61871777 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6874642 ↔ P 61871777 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6874642 ≠ iter k 61871777 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1491: u = 11 + 1491*16 = 23867, B = 13747474, arrivals 146/146. -/
theorem cell3_arrivals :
    iter 146 13747474 = 1 ∧ iter 146 123727265 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13747474 ↔ P 123727265 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 43, value 1324235. -/
theorem cell3_meet : iter 43 13747474 = iter 43 123727265 := by
  decide +kernel
/-- Cell 4 at j = 1491: u = 19 + 1491*32 = 47731, B = 27493138, arrivals 90/185. -/
theorem cell4_arrivals :
    iter 90 27493138 = 1 ∧ iter 185 247438241 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27493138 ↔ P 247438241 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 27493138 ≠ iter k 247438241 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1491: u = 3 + 1491*64 = 95427, B = 54966034, arrivals 91/129. -/
theorem cell5_arrivals :
    iter 91 54966034 = 1 ∧ iter 129 494694305 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54966034 ↔ P 494694305 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 128, value 2. -/
theorem cell5_meet : iter 128 54966034 = iter 128 494694305 := by
  decide +kernel
/-- Cell 6 at j = 1491: u = 99 + 1491*128 = 190947, B = 109985554, arrivals 122/122. -/
theorem cell6_arrivals :
    iter 122 109985554 = 1 ∧ iter 122 989869985 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109985554 ↔ P 989869985 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 33, value 551171. -/
theorem cell6_meet : iter 33 109985554 = iter 33 989869985 := by
  decide +kernel
/-- Cell 7 at j = 1491: u = 35 + 1491*256 = 381731, B = 219877138, arrivals 131/131. -/
theorem cell7_arrivals :
    iter 131 219877138 = 1 ∧ iter 131 1978894241 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219877138 ↔ P 1978894241 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 74292329. -/
theorem cell7_meet : iter 19 219877138 = iter 19 1978894241 := by
  decide +kernel
/-- Cell 8 at j = 1491: u = 419 + 1491*512 = 763811, B = 439955218, arrivals 113/135. -/
theorem cell8_arrivals :
    iter 113 439955218 = 1 ∧ iter 135 3959596961 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 439955218 ↔ P 3959596961 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 134, value 2. -/
theorem cell8_meet : iter 134 439955218 = iter 134 3959596961 := by
  decide +kernel
/-- Cell 9 at j = 1491: u = 675 + 1491*1024 = 1527459, B = 879816466, arrivals 152/152. -/
theorem cell9_arrivals :
    iter 152 879816466 = 1 ∧ iter 152 7918348193 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 879816466 ↔ P 7918348193 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 71, value 2072. -/
theorem cell9_meet : iter 71 879816466 = iter 71 7918348193 := by
  decide +kernel
/-- Cell 10 at j = 1491: u = 163 + 1491*2048 = 3053731, B = 1758949138, arrivals 153/134. -/
theorem cell10_arrivals :
    iter 153 1758949138 = 1 ∧ iter 134 15830542241 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1758949138 ↔ P 15830542241 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1758949138 ≠ iter k 15830542241 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1491: u = 1187 + 1491*4096 = 6108323, B = 3518394130, arrivals 181/135. -/
theorem cell11_arrivals :
    iter 181 3518394130 = 1 ∧ iter 135 31665547169 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3518394130 ↔ P 31665547169 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 180, value 2. -/
theorem cell11_meet : iter 180 3518394130 = iter 180 31665547169 := by
  decide +kernel
/-- Cell 12 at j = 1491: u = 7331 + 1491*8192 = 12221603, B = 7039643410, arrivals 117/117. -/
theorem cell12_arrivals :
    iter 117 7039643410 = 1 ∧ iter 117 63356790689 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7039643410 ↔ P 63356790689 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 42, value 16743152. -/
theorem cell12_meet : iter 42 7039643410 = iter 42 63356790689 := by
  decide +kernel
/-- Cell 13 at j = 1491: u = 3235 + 1491*16384 = 24431779, B = 14072704786, arrivals 156/167. -/
theorem cell13_arrivals :
    iter 156 14072704786 = 1 ∧ iter 167 126654343073 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14072704786 ↔ P 126654343073 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 14072704786 ≠ iter k 126654343073 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1491: u = 11427 + 1491*32768 = 48868515, B = 28148264722, arrivals 157/249. -/
theorem cell14_arrivals :
    iter 157 28148264722 = 1 ∧ iter 249 253334382497 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28148264722 ↔ P 253334382497 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 248, value 2. -/
theorem cell14_meet : iter 248 28148264722 = iter 248 253334382497 := by
  decide +kernel
/-- Cell 16 at j = 1491: u = 27811 + 1491*131072 = 195456163, B = 112582749970, arrivals 140/140. -/
theorem cell16_arrivals :
    iter 140 112582749970 = 1 ∧ iter 140 1013244749729 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112582749970 ↔ P 1013244749729 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 501498398. -/
theorem cell16_meet : iter 30 112582749970 = iter 30 1013244749729 := by
  decide +kernel
/-- Cell 17 at j = 1491: u = 224419 + 1491*262144 = 391081123, B = 225262726930, arrivals 144/144. -/
theorem cell17_arrivals :
    iter 144 225262726930 = 1 ∧ iter 144 2027364542369 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225262726930 ↔ P 2027364542369 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 119, value 4790. -/
theorem cell17_meet : iter 119 225262726930 = iter 119 2027364542369 := by
  decide +kernel
/-- Cell 18 at j = 1491: u = 93347 + 1491*524288 = 781806755, B = 450320690962, arrivals 161/253. -/
theorem cell18_arrivals :
    iter 161 450320690962 = 1 ∧ iter 253 4052886218657 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 450320690962 ↔ P 4052886218657 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 252, value 2. -/
theorem cell18_meet : iter 252 450320690962 = iter 252 4052886218657 := by
  decide +kernel
/-- Cell 28 at j = 1491: u = 409824419 + 1491*452984832 = 675810208931, B = 389266680344338, arrivals 223/326. -/
theorem cell28_arrivals :
    iter 223 389266680344338 = 1 ∧ iter 326 3503400123099041 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 389266680344338 ↔ P 3503400123099041 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 389266680344338 ≠ iter k 3503400123099041 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1491: [1, 2, 4, 10, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3435922 ≠ iter k 30923297 ∧
    iter k 6874642 ≠ iter k 61871777 ∧
    iter k 27493138 ≠ iter k 247438241 ∧
    iter k 1758949138 ≠ iter k 15830542241 ∧
    iter k 14072704786 ≠ iter k 126654343073 ∧
    iter k 389266680344338 ≠ iter k 3503400123099041 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell10_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1491
