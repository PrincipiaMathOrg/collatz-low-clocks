set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3379.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3379, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3379 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3379.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3379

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










/-- Cell 0 at j = 3379: u = 0 + 3379*2 = 6758, B = 3892690, arrivals 160/160. -/
theorem cell0_arrivals :
    iter 160 3892690 = 1 ∧ iter 160 35034209 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3892690 ↔ P 35034209 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 34, value 2370161. -/
theorem cell0_meet : iter 34 3892690 = iter 34 35034209 := by
  decide +kernel
/-- Cell 1 at j = 3379: u = 1 + 3379*4 = 13517, B = 7785874, arrivals 142/77. -/
theorem cell1_arrivals :
    iter 142 7785874 = 1 ∧ iter 77 70072865 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7785874 ↔ P 70072865 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7785874 ≠ iter k 70072865 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3379: u = 7 + 3379*8 = 27039, B = 15574546, arrivals 105/78. -/
theorem cell2_arrivals :
    iter 105 15574546 = 1 ∧ iter 78 140170913 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15574546 ↔ P 140170913 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15574546 ≠ iter k 140170913 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3379: u = 11 + 3379*16 = 54075, B = 31147282, arrivals 79/209. -/
theorem cell3_arrivals :
    iter 79 31147282 = 1 ∧ iter 209 280325537 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31147282 ↔ P 280325537 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 208, value 2. -/
theorem cell3_meet : iter 208 31147282 = iter 208 280325537 := by
  decide +kernel
/-- Cell 4 at j = 3379: u = 19 + 3379*32 = 108147, B = 62292754, arrivals 145/137. -/
theorem cell4_arrivals :
    iter 145 62292754 = 1 ∧ iter 137 560634785 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62292754 ↔ P 560634785 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 144, value 2. -/
theorem cell4_meet : iter 144 62292754 = iter 144 560634785 := by
  decide +kernel
/-- Cell 5 at j = 3379: u = 3 + 3379*64 = 216259, B = 124565266, arrivals 154/157. -/
theorem cell5_arrivals :
    iter 154 124565266 = 1 ∧ iter 157 1121087393 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124565266 ↔ P 1121087393 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 124565266 ≠ iter k 1121087393 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3379: u = 99 + 3379*128 = 432611, B = 249184018, arrivals 139/71. -/
theorem cell6_arrivals :
    iter 139 249184018 = 1 ∧ iter 71 2242656161 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249184018 ↔ P 2242656161 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 138, value 2. -/
theorem cell6_meet : iter 138 249184018 = iter 138 2242656161 := by
  decide +kernel
/-- Cell 7 at j = 3379: u = 35 + 3379*256 = 865059, B = 498274066, arrivals 124/124. -/
theorem cell7_arrivals :
    iter 124 498274066 = 1 ∧ iter 124 4484466593 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 498274066 ↔ P 4484466593 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 168357386. -/
theorem cell7_meet : iter 19 498274066 = iter 19 4484466593 := by
  decide +kernel
/-- Cell 8 at j = 3379: u = 419 + 3379*512 = 1730467, B = 996749074, arrivals 195/125. -/
theorem cell8_arrivals :
    iter 195 996749074 = 1 ∧ iter 125 8970741665 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 996749074 ↔ P 8970741665 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 194, value 2. -/
theorem cell8_meet : iter 194 996749074 = iter 194 8970741665 := by
  decide +kernel
/-- Cell 9 at j = 3379: u = 675 + 3379*1024 = 3460771, B = 1993404178, arrivals 74/126. -/
theorem cell9_arrivals :
    iter 74 1993404178 = 1 ∧ iter 126 17940637601 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1993404178 ↔ P 17940637601 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 125, value 2. -/
theorem cell9_meet : iter 125 1993404178 = iter 125 17940637601 := by
  decide +kernel
/-- Cell 10 at j = 3379: u = 163 + 3379*2048 = 6920355, B = 3986124562, arrivals 211/170. -/
theorem cell10_arrivals :
    iter 211 3986124562 = 1 ∧ iter 170 35875121057 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3986124562 ↔ P 35875121057 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3986124562 ≠ iter k 35875121057 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3379: u = 1187 + 3379*4096 = 13841571, B = 7972744978, arrivals 128/228. -/
theorem cell11_arrivals :
    iter 128 7972744978 = 1 ∧ iter 228 71754704801 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7972744978 ↔ P 71754704801 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 227, value 2. -/
theorem cell11_meet : iter 227 7972744978 = iter 227 71754704801 := by
  decide +kernel
/-- Cell 12 at j = 3379: u = 7331 + 3379*8192 = 27688099, B = 15948345106, arrivals 134/134. -/
theorem cell12_arrivals :
    iter 134 15948345106 = 1 ∧ iter 134 143535105953 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15948345106 ↔ P 143535105953 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 102, value 20324. -/
theorem cell12_meet : iter 102 15948345106 = iter 102 143535105953 := by
  decide +kernel
/-- Cell 13 at j = 3379: u = 3235 + 3379*16384 = 55364771, B = 31890108178, arrivals 130/200. -/
theorem cell13_arrivals :
    iter 130 31890108178 = 1 ∧ iter 200 287010973601 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31890108178 ↔ P 287010973601 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 199, value 2. -/
theorem cell13_meet : iter 199 31890108178 = iter 199 287010973601 := by
  decide +kernel
/-- Cell 14 at j = 3379: u = 11427 + 3379*32768 = 110734499, B = 63783071506, arrivals 131/131. -/
theorem cell14_arrivals :
    iter 131 63783071506 = 1 ∧ iter 131 574047643553 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63783071506 ↔ P 574047643553 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 46, value 28444169. -/
theorem cell14_meet : iter 46 63783071506 = iter 46 574047643553 := by
  decide +kernel
/-- Cell 16 at j = 3379: u = 27811 + 3379*131072 = 442920099, B = 255121977106, arrivals 249/249. -/
theorem cell16_arrivals :
    iter 249 255121977106 = 1 ∧ iter 249 2296097793953 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255121977106 ↔ P 2296097793953 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 2556984449. -/
theorem cell16_meet : iter 32 255121977106 = iter 32 2296097793953 := by
  decide +kernel
/-- Cell 17 at j = 3379: u = 224419 + 3379*262144 = 886008995, B = 510341181202, arrivals 139/223. -/
theorem cell17_arrivals :
    iter 139 510341181202 = 1 ∧ iter 223 4593070630817 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 510341181202 ↔ P 4593070630817 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 222, value 2. -/
theorem cell17_meet : iter 222 510341181202 = iter 222 4593070630817 := by
  decide +kernel
/-- Cell 18 at j = 3379: u = 93347 + 3379*524288 = 1771662499, B = 1020477599506, arrivals 327/178. -/
theorem cell18_arrivals :
    iter 327 1020477599506 = 1 ∧ iter 178 9184298395553 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1020477599506 ↔ P 9184298395553 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1020477599506 ≠ iter k 9184298395553 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3379: u = 409824419 + 3379*452984832 = 1531045571747, B = 881882249326354, arrivals 156/156. -/
theorem cell28_arrivals :
    iter 156 881882249326354 = 1 ∧ iter 156 7936940243937185 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 881882249326354 ↔ P 7936940243937185 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 49, value 147478826135. -/
theorem cell28_meet : iter 49 881882249326354 = iter 49 7936940243937185 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3379: [1, 2, 5, 10, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7785874 ≠ iter k 70072865 ∧
    iter k 15574546 ≠ iter k 140170913 ∧
    iter k 124565266 ≠ iter k 1121087393 ∧
    iter k 3986124562 ≠ iter k 35875121057 ∧
    iter k 1020477599506 ≠ iter k 9184298395553 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell10_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3379
