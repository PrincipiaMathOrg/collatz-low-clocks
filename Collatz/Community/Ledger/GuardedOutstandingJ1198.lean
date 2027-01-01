set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1198.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1198, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1198 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1198.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1198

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










/-- Cell 0 at j = 1198: u = 0 + 1198*2 = 2396, B = 1380178, arrivals 149/76. -/
theorem cell0_arrivals :
    iter 149 1380178 = 1 ∧ iter 76 12421601 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1380178 ↔ P 12421601 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1380178 ≠ iter k 12421601 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1198: u = 1 + 1198*4 = 4793, B = 2760850, arrivals 123/123. -/
theorem cell1_arrivals :
    iter 123 2760850 = 1 ∧ iter 123 24847649 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2760850 ↔ P 24847649 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 22, value 116606. -/
theorem cell1_meet : iter 22 2760850 = iter 22 24847649 := by
  decide +kernel
/-- Cell 2 at j = 1198: u = 7 + 1198*8 = 9591, B = 5524498, arrivals 132/170. -/
theorem cell2_arrivals :
    iter 132 5524498 = 1 ∧ iter 170 49720481 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5524498 ↔ P 49720481 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 169, value 2. -/
theorem cell2_meet : iter 169 5524498 = iter 169 49720481 := by
  decide +kernel
/-- Cell 3 at j = 1198: u = 11 + 1198*16 = 19179, B = 11047186, arrivals 179/141. -/
theorem cell3_arrivals :
    iter 179 11047186 = 1 ∧ iter 141 99424673 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11047186 ↔ P 99424673 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 178, value 2. -/
theorem cell3_meet : iter 178 11047186 = iter 178 99424673 := by
  decide +kernel
/-- Cell 4 at j = 1198: u = 19 + 1198*32 = 38355, B = 22092562, arrivals 96/199. -/
theorem cell4_arrivals :
    iter 96 22092562 = 1 ∧ iter 199 198833057 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22092562 ↔ P 198833057 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 22092562 ≠ iter k 198833057 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1198: u = 3 + 1198*64 = 76675, B = 44164882, arrivals 154/219. -/
theorem cell5_arrivals :
    iter 154 44164882 = 1 ∧ iter 219 397483937 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44164882 ↔ P 397483937 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 44164882 ≠ iter k 397483937 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1198: u = 99 + 1198*128 = 153443, B = 88383250, arrivals 109/182. -/
theorem cell6_arrivals :
    iter 109 88383250 = 1 ∧ iter 182 795449249 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88383250 ↔ P 795449249 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 88383250 ≠ iter k 795449249 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1198: u = 35 + 1198*256 = 306723, B = 176672530, arrivals 148/83. -/
theorem cell7_arrivals :
    iter 148 176672530 = 1 ∧ iter 83 1590052769 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176672530 ↔ P 1590052769 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 176672530 ≠ iter k 1590052769 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1198: u = 419 + 1198*512 = 613795, B = 353546002, arrivals 157/157. -/
theorem cell8_arrivals :
    iter 157 353546002 = 1 ∧ iter 157 3181914017 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 353546002 ↔ P 3181914017 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 39818837. -/
theorem cell8_meet : iter 19 353546002 = iter 19 3181914017 := by
  decide +kernel
/-- Cell 9 at j = 1198: u = 675 + 1198*1024 = 1227427, B = 706998034, arrivals 150/177. -/
theorem cell9_arrivals :
    iter 150 706998034 = 1 ∧ iter 177 6362982305 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 706998034 ↔ P 6362982305 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 706998034 ≠ iter k 6362982305 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1198: u = 163 + 1198*2048 = 2453667, B = 1413312274, arrivals 102/121. -/
theorem cell10_arrivals :
    iter 102 1413312274 = 1 ∧ iter 121 12719810465 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1413312274 ↔ P 12719810465 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1413312274 ≠ iter k 12719810465 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1198: u = 1187 + 1198*4096 = 4908195, B = 2827120402, arrivals 133/122. -/
theorem cell11_arrivals :
    iter 133 2827120402 = 1 ∧ iter 122 25444083617 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2827120402 ↔ P 25444083617 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2827120402 ≠ iter k 25444083617 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1198: u = 7331 + 1198*8192 = 9821347, B = 5657095954, arrivals 180/188. -/
theorem cell12_arrivals :
    iter 180 5657095954 = 1 ∧ iter 188 50913863585 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5657095954 ↔ P 50913863585 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 187, value 2. -/
theorem cell12_meet : iter 187 5657095954 = iter 187 50913863585 := by
  decide +kernel
/-- Cell 13 at j = 1198: u = 3235 + 1198*16384 = 19631267, B = 11307609874, arrivals 265/265. -/
theorem cell13_arrivals :
    iter 265 11307609874 = 1 ∧ iter 265 101768488865 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11307609874 ↔ P 101768488865 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 33, value 56665802. -/
theorem cell13_meet : iter 33 11307609874 = iter 33 101768488865 := by
  decide +kernel
/-- Cell 14 at j = 1198: u = 11427 + 1198*32768 = 39267491, B = 22618074898, arrivals 106/266. -/
theorem cell14_arrivals :
    iter 106 22618074898 = 1 ∧ iter 266 203562674081 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22618074898 ↔ P 203562674081 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 265, value 2. -/
theorem cell14_meet : iter 265 22618074898 = iter 265 203562674081 := by
  decide +kernel
/-- Cell 16 at j = 1198: u = 27811 + 1198*131072 = 157052067, B = 90461990674, arrivals 268/268. -/
theorem cell16_arrivals :
    iter 268 90461990674 = 1 ∧ iter 268 814157916065 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90461990674 ↔ P 814157916065 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 226665992. -/
theorem cell16_meet : iter 34 90461990674 = iter 34 814157916065 := by
  decide +kernel
/-- Cell 17 at j = 1198: u = 224419 + 1198*262144 = 314272931, B = 181021208338, arrivals 109/231. -/
theorem cell17_arrivals :
    iter 109 181021208338 = 1 ∧ iter 231 1629190875041 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181021208338 ↔ P 1629190875041 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 230, value 2. -/
theorem cell17_meet : iter 230 181021208338 = iter 230 1629190875041 := by
  decide +kernel
/-- Cell 18 at j = 1198: u = 93347 + 1198*524288 = 628190371, B = 361837653778, arrivals 110/159. -/
theorem cell18_arrivals :
    iter 110 361837653778 = 1 ∧ iter 159 3256538884001 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 361837653778 ↔ P 3256538884001 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 361837653778 ≠ iter k 3256538884001 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1198: u = 409824419 + 1198*452984832 = 543085653155, B = 312817336217362, arrivals 256/237. -/
theorem cell28_arrivals :
    iter 256 312817336217362 = 1 ∧ iter 237 2815356025956257 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312817336217362 ↔ P 2815356025956257 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 312817336217362 ≠ iter k 2815356025956257 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 1198: [0, 4, 5, 6, 7, 9, 10, 11, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1380178 ≠ iter k 12421601 ∧
    iter k 22092562 ≠ iter k 198833057 ∧
    iter k 44164882 ≠ iter k 397483937 ∧
    iter k 88383250 ≠ iter k 795449249 ∧
    iter k 176672530 ≠ iter k 1590052769 ∧
    iter k 706998034 ≠ iter k 6362982305 ∧
    iter k 1413312274 ≠ iter k 12719810465 ∧
    iter k 2827120402 ≠ iter k 25444083617 ∧
    iter k 361837653778 ≠ iter k 3256538884001 ∧
    iter k 312817336217362 ≠ iter k 2815356025956257 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1198
