set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3143.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3143, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3143 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3143.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3143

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










/-- Cell 0 at j = 3143: u = 0 + 3143*2 = 6286, B = 3620818, arrivals 125/152. -/
theorem cell0_arrivals :
    iter 125 3620818 = 1 ∧ iter 152 32587361 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3620818 ↔ P 32587361 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3620818 ≠ iter k 32587361 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3143: u = 1 + 3143*4 = 12573, B = 7242130, arrivals 107/80. -/
theorem cell1_arrivals :
    iter 107 7242130 = 1 ∧ iter 80 65179169 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7242130 ↔ P 65179169 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7242130 ≠ iter k 65179169 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3143: u = 7 + 3143*8 = 25151, B = 14487058, arrivals 89/89. -/
theorem cell2_arrivals :
    iter 89 14487058 = 1 ∧ iter 89 130383521 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14487058 ↔ P 130383521 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 27, value 516260. -/
theorem cell2_meet : iter 27 14487058 = iter 27 130383521 := by
  decide +kernel
/-- Cell 3 at j = 3143: u = 11 + 3143*16 = 50299, B = 28972306, arrivals 82/117. -/
theorem cell3_arrivals :
    iter 82 28972306 = 1 ∧ iter 117 260750753 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28972306 ↔ P 260750753 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28972306 ≠ iter k 260750753 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3143: u = 19 + 3143*32 = 100595, B = 57942802, arrivals 99/137. -/
theorem cell4_arrivals :
    iter 99 57942802 = 1 ∧ iter 137 521485217 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57942802 ↔ P 521485217 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 136, value 2. -/
theorem cell4_meet : iter 136 57942802 = iter 136 521485217 := by
  decide +kernel
/-- Cell 5 at j = 3143: u = 3 + 3143*64 = 201155, B = 115865362, arrivals 138/138. -/
theorem cell5_arrivals :
    iter 138 115865362 = 1 ∧ iter 138 1042788257 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115865362 ↔ P 1042788257 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 31, value 6967631. -/
theorem cell5_meet : iter 31 115865362 = iter 31 1042788257 := by
  decide +kernel
/-- Cell 6 at j = 3143: u = 99 + 3143*128 = 402403, B = 231784210, arrivals 196/112. -/
theorem cell6_arrivals :
    iter 196 231784210 = 1 ∧ iter 112 2086057889 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231784210 ↔ P 2086057889 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 195, value 2. -/
theorem cell6_meet : iter 195 231784210 = iter 195 2086057889 := by
  decide +kernel
/-- Cell 7 at j = 3143: u = 35 + 3143*256 = 804643, B = 463474450, arrivals 121/216. -/
theorem cell7_arrivals :
    iter 121 463474450 = 1 ∧ iter 216 4171270049 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 463474450 ↔ P 4171270049 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 463474450 ≠ iter k 4171270049 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3143: u = 419 + 3143*512 = 1609635, B = 927149842, arrivals 152/152. -/
theorem cell8_arrivals :
    iter 152 927149842 = 1 ∧ iter 152 8344348577 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 927149842 ↔ P 8344348577 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 29, value 24779864. -/
theorem cell8_meet : iter 29 927149842 = iter 29 8344348577 := by
  decide +kernel
/-- Cell 9 at j = 3143: u = 675 + 3143*1024 = 3219107, B = 1854205714, arrivals 161/161. -/
theorem cell9_arrivals :
    iter 161 1854205714 = 1 ∧ iter 161 16687851425 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1854205714 ↔ P 16687851425 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 52, value 116282. -/
theorem cell9_meet : iter 52 1854205714 = iter 52 16687851425 := by
  decide +kernel
/-- Cell 10 at j = 3143: u = 163 + 3143*2048 = 6437027, B = 3707727634, arrivals 135/154. -/
theorem cell10_arrivals :
    iter 135 3707727634 = 1 ∧ iter 154 33369548705 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3707727634 ↔ P 33369548705 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3707727634 ≠ iter k 33369548705 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3143: u = 1187 + 3143*4096 = 12874915, B = 7415951122, arrivals 163/163. -/
theorem cell11_arrivals :
    iter 163 7415951122 = 1 ∧ iter 163 66743560097 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7415951122 ↔ P 66743560097 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 34, value 18581771. -/
theorem cell11_meet : iter 34 7415951122 = iter 34 66743560097 := by
  decide +kernel
/-- Cell 12 at j = 3143: u = 7331 + 3143*8192 = 25754787, B = 14834757394, arrivals 110/156. -/
theorem cell12_arrivals :
    iter 110 14834757394 = 1 ∧ iter 156 133512816545 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14834757394 ↔ P 133512816545 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 155, value 2. -/
theorem cell12_meet : iter 155 14834757394 = iter 155 133512816545 := by
  decide +kernel
/-- Cell 13 at j = 3143: u = 3235 + 3143*16384 = 51498147, B = 29662932754, arrivals 149/149. -/
theorem cell13_arrivals :
    iter 149 29662932754 = 1 ∧ iter 149 266966394785 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29662932754 ↔ P 266966394785 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 124, value 4790. -/
theorem cell13_meet : iter 124 29662932754 = iter 124 266966394785 := by
  decide +kernel
/-- Cell 14 at j = 3143: u = 11427 + 3143*32768 = 103001251, B = 59328720658, arrivals 204/150. -/
theorem cell14_arrivals :
    iter 204 59328720658 = 1 ∧ iter 150 533958485921 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59328720658 ↔ P 533958485921 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 203, value 2. -/
theorem cell14_meet : iter 203 59328720658 = iter 203 533958485921 := by
  decide +kernel
/-- Cell 16 at j = 3143: u = 27811 + 3143*131072 = 411987107, B = 237304573714, arrivals 271/152. -/
theorem cell16_arrivals :
    iter 271 237304573714 = 1 ∧ iter 152 2135741163425 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237304573714 ↔ P 2135741163425 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 237304573714 ≠ iter k 2135741163425 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3143: u = 224419 + 3143*262144 = 824143011, B = 474706374418, arrivals 112/131. -/
theorem cell17_arrivals :
    iter 112 474706374418 = 1 ∧ iter 131 4272357369761 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 474706374418 ↔ P 4272357369761 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 474706374418 ≠ iter k 4272357369761 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3143: u = 93347 + 3143*524288 = 1647930531, B = 949207985938, arrivals 162/162. -/
theorem cell18_arrivals :
    iter 162 949207985938 = 1 ∧ iter 162 8542871873441 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 949207985938 ↔ P 8542871873441 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 97, value 53093. -/
theorem cell18_meet : iter 97 949207985938 = iter 97 8542871873441 := by
  decide +kernel
/-- Cell 28 at j = 3143: u = 409824419 + 3143*452984832 = 1424141151395, B = 820305303203602, arrivals 194/186. -/
theorem cell28_arrivals :
    iter 194 820305303203602 = 1 ∧ iter 186 7382747728832417 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 820305303203602 ↔ P 7382747728832417 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 193, value 2. -/
theorem cell28_meet : iter 193 820305303203602 = iter 193 7382747728832417 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3143: [0, 1, 3, 7, 10, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3620818 ≠ iter k 32587361 ∧
    iter k 7242130 ≠ iter k 65179169 ∧
    iter k 28972306 ≠ iter k 260750753 ∧
    iter k 463474450 ≠ iter k 4171270049 ∧
    iter k 3707727634 ≠ iter k 33369548705 ∧
    iter k 237304573714 ≠ iter k 2135741163425 ∧
    iter k 474706374418 ≠ iter k 4272357369761 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell7_never_meet k, cell10_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3143
