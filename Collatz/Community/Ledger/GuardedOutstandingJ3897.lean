set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3897.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3897, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3897 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3897.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3897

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










/-- Cell 0 at j = 3897: u = 0 + 3897*2 = 7794, B = 4489426, arrivals 54/76. -/
theorem cell0_arrivals :
    iter 54 4489426 = 1 ∧ iter 76 40404833 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4489426 ↔ P 40404833 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 75, value 2. -/
theorem cell0_meet : iter 75 4489426 = iter 75 40404833 := by
  decide +kernel
/-- Cell 1 at j = 3897: u = 1 + 3897*4 = 15589, B = 8979346, arrivals 55/109. -/
theorem cell1_arrivals :
    iter 55 8979346 = 1 ∧ iter 109 80814113 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8979346 ↔ P 80814113 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 108, value 2. -/
theorem cell1_meet : iter 108 8979346 = iter 108 80814113 := by
  decide +kernel
/-- Cell 2 at j = 3897: u = 7 + 3897*8 = 31183, B = 17961490, arrivals 110/278. -/
theorem cell2_arrivals :
    iter 110 17961490 = 1 ∧ iter 278 161653409 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17961490 ↔ P 161653409 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 277, value 2. -/
theorem cell2_meet : iter 277 17961490 = iter 277 161653409 := by
  decide +kernel
/-- Cell 3 at j = 3897: u = 11 + 3897*16 = 62363, B = 35921170, arrivals 79/95. -/
theorem cell3_arrivals :
    iter 79 35921170 = 1 ∧ iter 95 323290529 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35921170 ↔ P 323290529 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 94, value 2. -/
theorem cell3_meet : iter 94 35921170 = iter 94 323290529 := by
  decide +kernel
/-- Cell 4 at j = 3897: u = 19 + 3897*32 = 124723, B = 71840530, arrivals 80/112. -/
theorem cell4_arrivals :
    iter 80 71840530 = 1 ∧ iter 112 646564769 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71840530 ↔ P 646564769 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 111, value 2. -/
theorem cell4_meet : iter 111 71840530 = iter 111 646564769 := by
  decide +kernel
/-- Cell 5 at j = 3897: u = 3 + 3897*64 = 249411, B = 143660818, arrivals 162/113. -/
theorem cell5_arrivals :
    iter 162 143660818 = 1 ∧ iter 113 1292947361 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143660818 ↔ P 1292947361 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 143660818 ≠ iter k 1292947361 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3897: u = 99 + 3897*128 = 498915, B = 287375122, arrivals 114/114. -/
theorem cell6_arrivals :
    iter 114 287375122 = 1 ∧ iter 114 2586376097 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287375122 ↔ P 2586376097 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 32366207. -/
theorem cell6_meet : iter 19 287375122 = iter 19 2586376097 := by
  decide +kernel
/-- Cell 7 at j = 3897: u = 35 + 3897*256 = 997667, B = 574656274, arrivals 83/83. -/
theorem cell7_arrivals :
    iter 83 574656274 = 1 ∧ iter 83 5171906465 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 574656274 ↔ P 5171906465 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 86295773. -/
theorem cell7_meet : iter 17 574656274 = iter 17 5171906465 := by
  decide +kernel
/-- Cell 8 at j = 3897: u = 419 + 3897*512 = 1995683, B = 1149513490, arrivals 100/84. -/
theorem cell8_arrivals :
    iter 100 1149513490 = 1 ∧ iter 84 10345621409 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1149513490 ↔ P 10345621409 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 99, value 2. -/
theorem cell8_meet : iter 99 1149513490 = iter 99 10345621409 := by
  decide +kernel
/-- Cell 9 at j = 3897: u = 675 + 3897*1024 = 3991203, B = 2298933010, arrivals 258/147. -/
theorem cell9_arrivals :
    iter 258 2298933010 = 1 ∧ iter 147 20690397089 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2298933010 ↔ P 20690397089 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2298933010 ≠ iter k 20690397089 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3897: u = 163 + 3897*2048 = 7981219, B = 4597182226, arrivals 118/259. -/
theorem cell10_arrivals :
    iter 118 4597182226 = 1 ∧ iter 259 41374640033 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4597182226 ↔ P 41374640033 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4597182226 ≠ iter k 41374640033 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3897: u = 1187 + 3897*4096 = 15963299, B = 9194860306, arrivals 103/87. -/
theorem cell11_arrivals :
    iter 103 9194860306 = 1 ∧ iter 87 82753742753 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9194860306 ↔ P 82753742753 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 102, value 2. -/
theorem cell11_meet : iter 102 9194860306 = iter 102 82753742753 := by
  decide +kernel
/-- Cell 12 at j = 3897: u = 7331 + 3897*8192 = 31931555, B = 18392575762, arrivals 131/261. -/
theorem cell12_arrivals :
    iter 131 18392575762 = 1 ∧ iter 261 165533181857 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18392575762 ↔ P 165533181857 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 260, value 2. -/
theorem cell12_meet : iter 260 18392575762 = iter 260 165533181857 := by
  decide +kernel
/-- Cell 13 at j = 3897: u = 3235 + 3897*16384 = 63851683, B = 36778569490, arrivals 216/262. -/
theorem cell13_arrivals :
    iter 216 36778569490 = 1 ∧ iter 262 331007125409 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36778569490 ↔ P 331007125409 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 261, value 2. -/
theorem cell13_meet : iter 261 36778569490 = iter 261 331007125409 := by
  decide +kernel
/-- Cell 14 at j = 3897: u = 11427 + 3897*32768 = 127708323, B = 73559994130, arrivals 198/174. -/
theorem cell14_arrivals :
    iter 198 73559994130 = 1 ∧ iter 174 662039947169 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73559994130 ↔ P 662039947169 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 197, value 2. -/
theorem cell14_meet : iter 197 73559994130 = iter 197 662039947169 := by
  decide +kernel
/-- Cell 16 at j = 3897: u = 27811 + 3897*131072 = 510815395, B = 294229667602, arrivals 265/108. -/
theorem cell16_arrivals :
    iter 265 294229667602 = 1 ∧ iter 108 2648067008417 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294229667602 ↔ P 2648067008417 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 294229667602 ≠ iter k 2648067008417 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3897: u = 224419 + 3897*262144 = 1021799587, B = 588556562194, arrivals 109/109. -/
theorem cell17_arrivals :
    iter 109 588556562194 = 1 ∧ iter 109 5297009059745 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 588556562194 ↔ P 5297009059745 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 45, value 58326176. -/
theorem cell17_meet : iter 45 588556562194 = iter 45 5297009059745 := by
  decide +kernel
/-- Cell 18 at j = 3897: u = 93347 + 3897*524288 = 2043243683, B = 1176908361490, arrivals 202/262. -/
theorem cell18_arrivals :
    iter 202 1176908361490 = 1 ∧ iter 262 10592175253409 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1176908361490 ↔ P 10592175253409 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 261, value 2. -/
theorem cell18_meet : iter 261 1176908361490 = iter 261 10592175253409 := by
  decide +kernel
/-- Cell 28 at j = 3897: u = 409824419 + 3897*452984832 = 1765691714723, B = 1017038427680530, arrivals 272/142. -/
theorem cell28_arrivals :
    iter 272 1017038427680530 = 1 ∧ iter 142 9153345849124769 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1017038427680530 ↔ P 9153345849124769 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 271, value 2. -/
theorem cell28_meet : iter 271 1017038427680530 = iter 271 9153345849124769 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3897: [5, 9, 10, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 143660818 ≠ iter k 1292947361 ∧
    iter k 2298933010 ≠ iter k 20690397089 ∧
    iter k 4597182226 ≠ iter k 41374640033 ∧
    iter k 294229667602 ≠ iter k 2648067008417 :=
  ⟨cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3897
