set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2013.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2013, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2013 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2013.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2013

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










/-- Cell 0 at j = 2013: u = 0 + 2013*2 = 4026, B = 2319058, arrivals 107/164. -/
theorem cell0_arrivals :
    iter 107 2319058 = 1 ∧ iter 164 20871521 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2319058 ↔ P 20871521 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2319058 ≠ iter k 20871521 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2013: u = 1 + 2013*4 = 8053, B = 4638610, arrivals 108/108. -/
theorem cell1_arrivals :
    iter 108 4638610 = 1 ∧ iter 108 41747489 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4638610 ↔ P 41747489 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 69, value 1181. -/
theorem cell1_meet : iter 69 4638610 = iter 69 41747489 := by
  decide +kernel
/-- Cell 2 at j = 2013: u = 7 + 2013*8 = 16111, B = 9280018, arrivals 136/109. -/
theorem cell2_arrivals :
    iter 136 9280018 = 1 ∧ iter 109 83520161 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9280018 ↔ P 83520161 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9280018 ≠ iter k 83520161 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2013: u = 11 + 2013*16 = 32219, B = 18558226, arrivals 110/110. -/
theorem cell3_arrivals :
    iter 110 18558226 = 1 ∧ iter 110 167024033 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18558226 ↔ P 167024033 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 71, value 1181. -/
theorem cell3_meet : iter 71 18558226 = iter 71 167024033 := by
  decide +kernel
/-- Cell 4 at j = 2013: u = 19 + 2013*32 = 64435, B = 37114642, arrivals 130/233. -/
theorem cell4_arrivals :
    iter 130 37114642 = 1 ∧ iter 233 334031777 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37114642 ↔ P 334031777 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 37114642 ≠ iter k 334031777 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2013: u = 3 + 2013*64 = 128835, B = 74209042, arrivals 142/142. -/
theorem cell5_arrivals :
    iter 142 74209042 = 1 ∧ iter 142 667881377 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74209042 ↔ P 667881377 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 52, value 10177850. -/
theorem cell5_meet : iter 52 74209042 = iter 52 667881377 := by
  decide +kernel
/-- Cell 6 at j = 2013: u = 99 + 2013*128 = 257763, B = 148471570, arrivals 143/113. -/
theorem cell6_arrivals :
    iter 143 148471570 = 1 ∧ iter 113 1336244129 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148471570 ↔ P 1336244129 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 142, value 2. -/
theorem cell6_meet : iter 142 148471570 = iter 142 1336244129 := by
  decide +kernel
/-- Cell 7 at j = 2013: u = 35 + 2013*256 = 515363, B = 296849170, arrivals 217/171. -/
theorem cell7_arrivals :
    iter 217 296849170 = 1 ∧ iter 171 2671642529 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296849170 ↔ P 2671642529 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 216, value 2. -/
theorem cell7_meet : iter 216 296849170 = iter 216 2671642529 := by
  decide +kernel
/-- Cell 8 at j = 2013: u = 419 + 2013*512 = 1031075, B = 593899282, arrivals 115/115. -/
theorem cell8_arrivals :
    iter 115 593899282 = 1 ∧ iter 115 5345093537 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 593899282 ↔ P 5345093537 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 100, value 38. -/
theorem cell8_meet : iter 100 593899282 = iter 100 5345093537 := by
  decide +kernel
/-- Cell 9 at j = 2013: u = 675 + 2013*1024 = 2061987, B = 1187704594, arrivals 154/154. -/
theorem cell9_arrivals :
    iter 154 1187704594 = 1 ∧ iter 154 10689341345 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1187704594 ↔ P 10689341345 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 10581230. -/
theorem cell9_meet : iter 29 1187704594 = iter 29 10689341345 := by
  decide +kernel
/-- Cell 10 at j = 2013: u = 163 + 2013*2048 = 4122787, B = 2374725394, arrivals 128/174. -/
theorem cell10_arrivals :
    iter 128 2374725394 = 1 ∧ iter 174 21372528545 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2374725394 ↔ P 21372528545 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 173, value 2. -/
theorem cell10_meet : iter 173 2374725394 = iter 173 21372528545 := by
  decide +kernel
/-- Cell 11 at j = 2013: u = 1187 + 2013*4096 = 8246435, B = 4749946642, arrivals 259/118. -/
theorem cell11_arrivals :
    iter 259 4749946642 = 1 ∧ iter 118 42749519777 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4749946642 ↔ P 42749519777 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4749946642 ≠ iter k 42749519777 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2013: u = 7331 + 2013*8192 = 16497827, B = 9502748434, arrivals 146/222. -/
theorem cell12_arrivals :
    iter 146 9502748434 = 1 ∧ iter 222 85524735905 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9502748434 ↔ P 85524735905 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 221, value 2. -/
theorem cell12_meet : iter 221 9502748434 = iter 221 85524735905 := by
  decide +kernel
/-- Cell 13 at j = 2013: u = 3235 + 2013*16384 = 32984227, B = 18998914834, arrivals 204/177. -/
theorem cell13_arrivals :
    iter 204 18998914834 = 1 ∧ iter 177 170990233505 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18998914834 ↔ P 170990233505 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18998914834 ≠ iter k 170990233505 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2013: u = 11427 + 2013*32768 = 65973411, B = 38000684818, arrivals 232/224. -/
theorem cell14_arrivals :
    iter 232 38000684818 = 1 ∧ iter 224 342006163361 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38000684818 ↔ P 342006163361 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 231, value 2. -/
theorem cell14_meet : iter 231 38000684818 = iter 231 342006163361 := by
  decide +kernel
/-- Cell 16 at j = 2013: u = 27811 + 2013*131072 = 263875747, B = 151992430354, arrivals 123/180. -/
theorem cell16_arrivals :
    iter 123 151992430354 = 1 ∧ iter 180 1367931873185 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151992430354 ↔ P 1367931873185 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 151992430354 ≠ iter k 1367931873185 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2013: u = 224419 + 2013*262144 = 527920291, B = 304082087698, arrivals 235/181. -/
theorem cell17_arrivals :
    iter 235 304082087698 = 1 ∧ iter 181 2736738789281 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304082087698 ↔ P 2736738789281 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 234, value 2. -/
theorem cell17_meet : iter 234 304082087698 = iter 234 2736738789281 := by
  decide +kernel
/-- Cell 18 at j = 2013: u = 93347 + 2013*524288 = 1055485091, B = 607959412498, arrivals 144/228. -/
theorem cell18_arrivals :
    iter 144 607959412498 = 1 ∧ iter 228 5471634712481 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 607959412498 ↔ P 5471634712481 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 227, value 2. -/
theorem cell18_meet : iter 227 607959412498 = iter 227 5471634712481 := by
  decide +kernel
/-- Cell 28 at j = 2013: u = 409824419 + 2013*452984832 = 912268291235, B = 525466535751442, arrivals 130/233. -/
theorem cell28_arrivals :
    iter 130 525466535751442 = 1 ∧ iter 233 4729198821762977 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 525466535751442 ↔ P 4729198821762977 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 525466535751442 ≠ iter k 4729198821762977 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2013: [0, 2, 4, 11, 13, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2319058 ≠ iter k 20871521 ∧
    iter k 9280018 ≠ iter k 83520161 ∧
    iter k 37114642 ≠ iter k 334031777 ∧
    iter k 4749946642 ≠ iter k 42749519777 ∧
    iter k 18998914834 ≠ iter k 170990233505 ∧
    iter k 151992430354 ≠ iter k 1367931873185 ∧
    iter k 525466535751442 ≠ iter k 4729198821762977 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2013
