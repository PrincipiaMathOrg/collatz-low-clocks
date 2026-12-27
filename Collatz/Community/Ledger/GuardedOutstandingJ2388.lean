set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2388.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2388, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2388 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2388.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2388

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










/-- Cell 0 at j = 2388: u = 0 + 2388*2 = 4776, B = 2751058, arrivals 93/142. -/
theorem cell0_arrivals :
    iter 93 2751058 = 1 ∧ iter 142 24759521 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2751058 ↔ P 24759521 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2751058 ≠ iter k 24759521 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2388: u = 1 + 2388*4 = 9553, B = 5502610, arrivals 132/113. -/
theorem cell1_arrivals :
    iter 132 5502610 = 1 ∧ iter 113 49523489 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5502610 ↔ P 49523489 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5502610 ≠ iter k 49523489 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2388: u = 7 + 2388*8 = 19111, B = 11008018, arrivals 133/114. -/
theorem cell2_arrivals :
    iter 133 11008018 = 1 ∧ iter 114 99072161 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11008018 ↔ P 99072161 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11008018 ≠ iter k 99072161 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2388: u = 11 + 2388*16 = 38219, B = 22014226, arrivals 115/115. -/
theorem cell3_arrivals :
    iter 115 22014226 = 1 ∧ iter 115 198128033 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22014226 ↔ P 198128033 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 87, value 1262. -/
theorem cell3_meet : iter 87 22014226 = iter 87 198128033 := by
  decide +kernel
/-- Cell 4 at j = 2388: u = 19 + 2388*32 = 76435, B = 44026642, arrivals 135/135. -/
theorem cell4_arrivals :
    iter 135 44026642 = 1 ∧ iter 135 396239777 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44026642 ↔ P 396239777 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 69, value 47. -/
theorem cell4_meet : iter 69 44026642 = iter 69 396239777 := by
  decide +kernel
/-- Cell 5 at j = 2388: u = 3 + 2388*64 = 152835, B = 88033042, arrivals 136/220. -/
theorem cell5_arrivals :
    iter 136 88033042 = 1 ∧ iter 220 792297377 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88033042 ↔ P 792297377 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 219, value 2. -/
theorem cell5_meet : iter 219 88033042 = iter 219 792297377 := by
  decide +kernel
/-- Cell 6 at j = 2388: u = 99 + 2388*128 = 305763, B = 176119570, arrivals 137/118. -/
theorem cell6_arrivals :
    iter 137 176119570 = 1 ∧ iter 118 1585076129 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176119570 ↔ P 1585076129 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 176119570 ≠ iter k 1585076129 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2388: u = 35 + 2388*256 = 611363, B = 352145170, arrivals 119/119. -/
theorem cell7_arrivals :
    iter 119 352145170 = 1 ∧ iter 119 3169306529 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 352145170 ↔ P 3169306529 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 35254280. -/
theorem cell7_meet : iter 16 352145170 = iter 16 3169306529 := by
  decide +kernel
/-- Cell 8 at j = 2388: u = 419 + 2388*512 = 1223075, B = 704491282, arrivals 196/120. -/
theorem cell8_arrivals :
    iter 196 704491282 = 1 ∧ iter 120 6340421537 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 704491282 ↔ P 6340421537 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 195, value 2. -/
theorem cell8_meet : iter 195 704491282 = iter 195 6340421537 := by
  decide +kernel
/-- Cell 9 at j = 2388: u = 675 + 2388*1024 = 2445987, B = 1408888594, arrivals 121/140. -/
theorem cell9_arrivals :
    iter 121 1408888594 = 1 ∧ iter 140 12679997345 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1408888594 ↔ P 12679997345 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1408888594 ≠ iter k 12679997345 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2388: u = 163 + 2388*2048 = 4890787, B = 2817093394, arrivals 179/179. -/
theorem cell10_arrivals :
    iter 179 2817093394 = 1 ∧ iter 179 25353840545 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2817093394 ↔ P 25353840545 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 100, value 43076. -/
theorem cell10_meet : iter 100 2817093394 = iter 100 25353840545 := by
  decide +kernel
/-- Cell 11 at j = 2388: u = 1187 + 2388*4096 = 9782435, B = 5634682642, arrivals 85/85. -/
theorem cell11_arrivals :
    iter 85 5634682642 = 1 ∧ iter 85 50712143777 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5634682642 ↔ P 50712143777 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 35, value 7059269. -/
theorem cell11_meet : iter 35 5634682642 = iter 35 50712143777 := by
  decide +kernel
/-- Cell 12 at j = 2388: u = 7331 + 2388*8192 = 19569827, B = 11272220434, arrivals 143/154. -/
theorem cell12_arrivals :
    iter 143 11272220434 = 1 ∧ iter 154 101449983905 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11272220434 ↔ P 101449983905 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11272220434 ≠ iter k 101449983905 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2388: u = 3235 + 2388*16384 = 39128227, B = 22537858834, arrivals 228/228. -/
theorem cell13_arrivals :
    iter 228 22537858834 = 1 ∧ iter 228 202840729505 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22537858834 ↔ P 202840729505 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 104, value 581546. -/
theorem cell13_meet : iter 104 22537858834 = iter 104 202840729505 := by
  decide +kernel
/-- Cell 14 at j = 2388: u = 11427 + 2388*32768 = 78261411, B = 45078572818, arrivals 126/126. -/
theorem cell14_arrivals :
    iter 126 45078572818 = 1 ∧ iter 126 405707155361 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45078572818 ↔ P 405707155361 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 46, value 60308597. -/
theorem cell14_meet : iter 46 45078572818 = iter 46 405707155361 := by
  decide +kernel
/-- Cell 16 at j = 2388: u = 27811 + 2388*131072 = 313027747, B = 180303982354, arrivals 147/158. -/
theorem cell16_arrivals :
    iter 147 180303982354 = 1 ∧ iter 158 1622735841185 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180303982354 ↔ P 1622735841185 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 180303982354 ≠ iter k 1622735841185 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2388: u = 224419 + 2388*262144 = 626224291, B = 360705191698, arrivals 270/240. -/
theorem cell17_arrivals :
    iter 270 360705191698 = 1 ∧ iter 240 3246346725281 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 360705191698 ↔ P 3246346725281 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 269, value 2. -/
theorem cell17_meet : iter 269 360705191698 = iter 269 3246346725281 := by
  decide +kernel
/-- Cell 18 at j = 2388: u = 93347 + 2388*524288 = 1252093091, B = 721205620498, arrivals 271/233. -/
theorem cell18_arrivals :
    iter 271 721205620498 = 1 ∧ iter 233 6490850584481 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 721205620498 ↔ P 6490850584481 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 270, value 2. -/
theorem cell18_meet : iter 270 721205620498 = iter 270 6490850584481 := by
  decide +kernel
/-- Cell 28 at j = 2388: u = 409824419 + 2388*452984832 = 1082137603235, B = 623311259463442, arrivals 303/303. -/
theorem cell28_arrivals :
    iter 303 623311259463442 = 1 ∧ iter 303 5609801335170977 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 623311259463442 ↔ P 5609801335170977 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 329442017948. -/
theorem cell28_meet : iter 41 623311259463442 = iter 41 5609801335170977 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2388: [0, 1, 2, 6, 9, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2751058 ≠ iter k 24759521 ∧
    iter k 5502610 ≠ iter k 49523489 ∧
    iter k 11008018 ≠ iter k 99072161 ∧
    iter k 176119570 ≠ iter k 1585076129 ∧
    iter k 1408888594 ≠ iter k 12679997345 ∧
    iter k 11272220434 ≠ iter k 101449983905 ∧
    iter k 180303982354 ≠ iter k 1622735841185 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2388
