set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4064.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4064, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4064 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4064.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4064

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










/-- Cell 0 at j = 4064: u = 0 + 4064*2 = 8128, B = 4681810, arrivals 54/89. -/
theorem cell0_arrivals :
    iter 54 4681810 = 1 ∧ iter 89 42136289 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4681810 ↔ P 42136289 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4681810 ≠ iter k 42136289 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4064: u = 1 + 4064*4 = 16257, B = 9364114, arrivals 71/155. -/
theorem cell1_arrivals :
    iter 71 9364114 = 1 ∧ iter 155 84277025 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9364114 ↔ P 84277025 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 154, value 2. -/
theorem cell1_meet : iter 154 9364114 = iter 154 84277025 := by
  decide +kernel
/-- Cell 2 at j = 4064: u = 7 + 4064*8 = 32519, B = 18731026, arrivals 94/194. -/
theorem cell2_arrivals :
    iter 94 18731026 = 1 ∧ iter 194 168579233 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18731026 ↔ P 168579233 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 193, value 2. -/
theorem cell2_meet : iter 193 18731026 = iter 193 168579233 := by
  decide +kernel
/-- Cell 3 at j = 4064: u = 11 + 4064*16 = 65035, B = 37460242, arrivals 195/130. -/
theorem cell3_arrivals :
    iter 195 37460242 = 1 ∧ iter 130 337142177 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37460242 ↔ P 337142177 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37460242 ≠ iter k 337142177 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4064: u = 19 + 4064*32 = 130067, B = 74918674, arrivals 131/123. -/
theorem cell4_arrivals :
    iter 131 74918674 = 1 ∧ iter 123 674268065 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74918674 ↔ P 674268065 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 130, value 2. -/
theorem cell4_meet : iter 130 74918674 = iter 130 674268065 := by
  decide +kernel
/-- Cell 5 at j = 4064: u = 3 + 4064*64 = 260099, B = 149817106, arrivals 197/197. -/
theorem cell5_arrivals :
    iter 197 149817106 = 1 ∧ iter 197 1348353953 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149817106 ↔ P 1348353953 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 131, value 47. -/
theorem cell5_meet : iter 131 149817106 = iter 131 1348353953 := by
  decide +kernel
/-- Cell 6 at j = 4064: u = 99 + 4064*128 = 520291, B = 299687698, arrivals 236/198. -/
theorem cell6_arrivals :
    iter 236 299687698 = 1 ∧ iter 198 2697189281 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299687698 ↔ P 2697189281 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 235, value 2. -/
theorem cell6_meet : iter 235 299687698 = iter 235 2697189281 := by
  decide +kernel
/-- Cell 7 at j = 4064: u = 35 + 4064*256 = 1040419, B = 599281426, arrivals 210/210. -/
theorem cell7_arrivals :
    iter 210 599281426 = 1 ∧ iter 210 5393532833 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 599281426 ↔ P 5393532833 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 59995811. -/
theorem cell7_meet : iter 16 599281426 = iter 16 5393532833 := by
  decide +kernel
/-- Cell 8 at j = 4064: u = 419 + 4064*512 = 2081187, B = 1198763794, arrivals 135/135. -/
theorem cell8_arrivals :
    iter 135 1198763794 = 1 ∧ iter 135 10788874145 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1198763794 ↔ P 10788874145 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 90008804. -/
theorem cell8_meet : iter 18 1198763794 = iter 18 10788874145 := by
  decide +kernel
/-- Cell 9 at j = 4064: u = 675 + 4064*1024 = 4162211, B = 2397433618, arrivals 201/163. -/
theorem cell9_arrivals :
    iter 201 2397433618 = 1 ∧ iter 163 21576902561 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2397433618 ↔ P 21576902561 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 200, value 2. -/
theorem cell9_meet : iter 200 2397433618 = iter 200 21576902561 := by
  decide +kernel
/-- Cell 10 at j = 4064: u = 163 + 4064*2048 = 8323235, B = 4794183442, arrivals 145/267. -/
theorem cell10_arrivals :
    iter 145 4794183442 = 1 ∧ iter 267 43147650977 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4794183442 ↔ P 43147650977 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 266, value 2. -/
theorem cell10_meet : iter 266 4794183442 = iter 266 43147650977 := by
  decide +kernel
/-- Cell 11 at j = 4064: u = 1187 + 4064*4096 = 16647331, B = 9588862738, arrivals 100/100. -/
theorem cell11_arrivals :
    iter 100 9588862738 = 1 ∧ iter 100 86299764641 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9588862738 ↔ P 86299764641 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 14237822. -/
theorem cell11_meet : iter 30 9588862738 = iter 30 86299764641 := by
  decide +kernel
/-- Cell 12 at j = 4064: u = 7331 + 4064*8192 = 33299619, B = 19180580626, arrivals 204/166. -/
theorem cell12_arrivals :
    iter 204 19180580626 = 1 ∧ iter 166 172625225633 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19180580626 ↔ P 172625225633 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 203, value 2. -/
theorem cell12_meet : iter 203 19180580626 = iter 203 172625225633 := by
  decide +kernel
/-- Cell 13 at j = 4064: u = 3235 + 4064*16384 = 66587811, B = 38354579218, arrivals 132/216. -/
theorem cell13_arrivals :
    iter 132 38354579218 = 1 ∧ iter 216 345191212961 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38354579218 ↔ P 345191212961 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 215, value 2. -/
theorem cell13_meet : iter 215 38354579218 = iter 215 345191212961 := by
  decide +kernel
/-- Cell 14 at j = 4064: u = 11427 + 4064*32768 = 133180579, B = 76712013586, arrivals 217/198. -/
theorem cell14_arrivals :
    iter 217 76712013586 = 1 ∧ iter 198 690408122273 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76712013586 ↔ P 690408122273 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 76712013586 ≠ iter k 690408122273 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4064: u = 27811 + 4064*131072 = 532704419, B = 306837745426, arrivals 208/151. -/
theorem cell16_arrivals :
    iter 208 306837745426 = 1 ∧ iter 151 2761539708833 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306837745426 ↔ P 2761539708833 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 306837745426 ≠ iter k 2761539708833 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4064: u = 224419 + 4064*262144 = 1065577635, B = 613772717842, arrivals 209/209. -/
theorem cell17_arrivals :
    iter 209 613772717842 = 1 ∧ iter 209 5523954460577 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 613772717842 ↔ P 5523954460577 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 131, value 776. -/
theorem cell17_meet : iter 131 613772717842 = iter 131 5523954460577 := by
  decide +kernel
/-- Cell 18 at j = 4064: u = 93347 + 4064*524288 = 2130799779, B = 1227340672786, arrivals 153/210. -/
theorem cell18_arrivals :
    iter 153 1227340672786 = 1 ∧ iter 210 11046066055073 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1227340672786 ↔ P 11046066055073 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1227340672786 ≠ iter k 11046066055073 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4064: u = 409824419 + 4064*452984832 = 1841340181667, B = 1060611944640274, arrivals 242/242. -/
theorem cell28_arrivals :
    iter 242 1060611944640274 = 1 ∧ iter 242 9545507501762465 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1060611944640274 ↔ P 9545507501762465 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 79, value 63996806069. -/
theorem cell28_meet : iter 79 1060611944640274 = iter 79 9545507501762465 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 4064: [0, 3, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4681810 ≠ iter k 42136289 ∧
    iter k 37460242 ≠ iter k 337142177 ∧
    iter k 76712013586 ≠ iter k 690408122273 ∧
    iter k 306837745426 ≠ iter k 2761539708833 ∧
    iter k 1227340672786 ≠ iter k 11046066055073 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4064
