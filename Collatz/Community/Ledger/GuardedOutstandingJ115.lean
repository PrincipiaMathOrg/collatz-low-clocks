set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 115.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 115, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 115 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 115.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ115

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










/-- Cell 0 at j = 115: u = 0 + 115*2 = 230, B = 132562, arrivals 125/71. -/
theorem cell0_arrivals :
    iter 125 132562 = 1 ∧ iter 71 1193057 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132562 ↔ P 1193057 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 124, value 2. -/
theorem cell0_meet : iter 124 132562 = iter 124 1193057 := by
  decide +kernel
/-- Cell 1 at j = 115: u = 1 + 115*4 = 461, B = 265618, arrivals 107/172. -/
theorem cell1_arrivals :
    iter 107 265618 = 1 ∧ iter 172 2390561 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265618 ↔ P 2390561 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 265618 ≠ iter k 2390561 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 115: u = 7 + 115*8 = 927, B = 534034, arrivals 70/70. -/
theorem cell2_arrivals :
    iter 70 534034 = 1 ∧ iter 70 4806305 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 534034 ↔ P 4806305 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 46, value 2144. -/
theorem cell2_meet : iter 46 534034 = iter 46 4806305 := by
  decide +kernel
/-- Cell 3 at j = 115: u = 11 + 115*16 = 1851, B = 1066258, arrivals 66/117. -/
theorem cell3_arrivals :
    iter 66 1066258 = 1 ∧ iter 117 9596321 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1066258 ↔ P 9596321 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1066258 ≠ iter k 9596321 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 115: u = 19 + 115*32 = 3699, B = 2130706, arrivals 99/148. -/
theorem cell4_arrivals :
    iter 99 2130706 = 1 ∧ iter 148 19176353 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2130706 ↔ P 19176353 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 2130706 ≠ iter k 19176353 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 115: u = 3 + 115*64 = 7363, B = 4241170, arrivals 100/176. -/
theorem cell5_arrivals :
    iter 100 4241170 = 1 ∧ iter 176 38170529 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4241170 ↔ P 38170529 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 175, value 2. -/
theorem cell5_meet : iter 175 4241170 = iter 175 38170529 := by
  decide +kernel
/-- Cell 6 at j = 115: u = 99 + 115*128 = 14819, B = 8535826, arrivals 69/177. -/
theorem cell6_arrivals :
    iter 69 8535826 = 1 ∧ iter 177 76822433 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8535826 ↔ P 76822433 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 176, value 2. -/
theorem cell6_meet : iter 176 8535826 = iter 176 76822433 := by
  decide +kernel
/-- Cell 7 at j = 115: u = 35 + 115*256 = 29475, B = 16977682, arrivals 113/113. -/
theorem cell7_arrivals :
    iter 113 16977682 = 1 ∧ iter 113 152799137 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16977682 ↔ P 152799137 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 5736440. -/
theorem cell7_meet : iter 19 16977682 = iter 19 152799137 := by
  decide +kernel
/-- Cell 8 at j = 115: u = 419 + 115*512 = 59299, B = 34156306, arrivals 71/141. -/
theorem cell8_arrivals :
    iter 71 34156306 = 1 ∧ iter 141 307406753 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34156306 ↔ P 307406753 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 140, value 2. -/
theorem cell8_meet : iter 140 34156306 = iter 140 307406753 := by
  decide +kernel
/-- Cell 9 at j = 115: u = 675 + 115*1024 = 118435, B = 68218642, arrivals 134/142. -/
theorem cell9_arrivals :
    iter 134 68218642 = 1 ∧ iter 142 613967777 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68218642 ↔ P 613967777 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 141, value 2. -/
theorem cell9_meet : iter 141 68218642 = iter 141 613967777 := by
  decide +kernel
/-- Cell 10 at j = 115: u = 163 + 115*2048 = 235683, B = 135753490, arrivals 78/92. -/
theorem cell10_arrivals :
    iter 78 135753490 = 1 ∧ iter 92 1221781409 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135753490 ↔ P 1221781409 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 91, value 2. -/
theorem cell10_meet : iter 91 135753490 = iter 91 1221781409 := by
  decide +kernel
/-- Cell 11 at j = 115: u = 1187 + 115*4096 = 472227, B = 272002834, arrivals 182/136. -/
theorem cell11_arrivals :
    iter 182 272002834 = 1 ∧ iter 136 2448025505 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272002834 ↔ P 2448025505 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 181, value 2. -/
theorem cell11_meet : iter 181 272002834 = iter 181 2448025505 := by
  decide +kernel
/-- Cell 12 at j = 115: u = 7331 + 115*8192 = 949411, B = 546860818, arrivals 80/191. -/
theorem cell12_arrivals :
    iter 80 546860818 = 1 ∧ iter 191 4921747361 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 546860818 ↔ P 4921747361 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 546860818 ≠ iter k 4921747361 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 115: u = 3235 + 115*16384 = 1887395, B = 1087139602, arrivals 108/268. -/
theorem cell13_arrivals :
    iter 108 1087139602 = 1 ∧ iter 268 9784256417 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1087139602 ↔ P 9784256417 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 267, value 2. -/
theorem cell13_meet : iter 267 1087139602 = iter 267 9784256417 := by
  decide +kernel
/-- Cell 14 at j = 115: u = 11427 + 115*32768 = 3779747, B = 2177134354, arrivals 109/139. -/
theorem cell14_arrivals :
    iter 109 2177134354 = 1 ∧ iter 139 19594209185 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2177134354 ↔ P 19594209185 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 138, value 2. -/
theorem cell14_meet : iter 138 2177134354 = iter 138 19594209185 := by
  decide +kernel
/-- Cell 16 at j = 115: u = 27811 + 115*131072 = 15101091, B = 8698228498, arrivals 141/141. -/
theorem cell16_arrivals :
    iter 141 8698228498 = 1 ∧ iter 141 78284056481 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8698228498 ↔ P 78284056481 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 58119221. -/
theorem cell16_meet : iter 31 8698228498 = iter 31 78284056481 := by
  decide +kernel
/-- Cell 17 at j = 115: u = 224419 + 115*262144 = 30370979, B = 17493683986, arrivals 115/131. -/
theorem cell17_arrivals :
    iter 115 17493683986 = 1 ∧ iter 131 157443155873 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17493683986 ↔ P 157443155873 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 130, value 2. -/
theorem cell17_meet : iter 130 17493683986 = iter 130 157443155873 := by
  decide +kernel
/-- Cell 18 at j = 115: u = 93347 + 115*524288 = 60386467, B = 34782605074, arrivals 124/124. -/
theorem cell18_arrivals :
    iter 124 34782605074 = 1 ∧ iter 124 313043445665 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34782605074 ↔ P 313043445665 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 63, value 2329337. -/
theorem cell18_meet : iter 63 34782605074 = iter 63 313043445665 := by
  decide +kernel
/-- Cell 28 at j = 115: u = 409824419 + 115*452984832 = 52503080099, B = 30241774137106, arrivals 186/202. -/
theorem cell28_arrivals :
    iter 186 30241774137106 = 1 ∧ iter 202 272175967233953 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30241774137106 ↔ P 272175967233953 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 201, value 2. -/
theorem cell28_meet : iter 201 30241774137106 = iter 201 272175967233953 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 115: [1, 3, 4, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 265618 ≠ iter k 2390561 ∧
    iter k 1066258 ≠ iter k 9596321 ∧
    iter k 2130706 ≠ iter k 19176353 ∧
    iter k 546860818 ≠ iter k 4921747361 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ115
