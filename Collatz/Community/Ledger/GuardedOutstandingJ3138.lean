set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3138.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3138, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3138 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3138.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3138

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










/-- Cell 0 at j = 3138: u = 0 + 3138*2 = 6276, B = 3615058, arrivals 87/87. -/
theorem cell0_arrivals :
    iter 87 3615058 = 1 ∧ iter 87 32535521 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3615058 ↔ P 32535521 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 46, value 14510. -/
theorem cell0_meet : iter 46 3615058 = iter 46 32535521 := by
  decide +kernel
/-- Cell 1 at j = 3138: u = 1 + 3138*4 = 12553, B = 7230610, arrivals 134/134. -/
theorem cell1_arrivals :
    iter 134 7230610 = 1 ∧ iter 134 65075489 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7230610 ↔ P 65075489 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 18, value 542909. -/
theorem cell1_meet : iter 18 7230610 = iter 18 65075489 := by
  decide +kernel
/-- Cell 2 at j = 3138: u = 7 + 3138*8 = 25111, B = 14464018, arrivals 65/135. -/
theorem cell2_arrivals :
    iter 65 14464018 = 1 ∧ iter 135 130176161 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14464018 ↔ P 130176161 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 134, value 2. -/
theorem cell2_meet : iter 134 14464018 = iter 134 130176161 := by
  decide +kernel
/-- Cell 3 at j = 3138: u = 11 + 3138*16 = 50219, B = 28926226, arrivals 239/136. -/
theorem cell3_arrivals :
    iter 239 28926226 = 1 ∧ iter 136 260336033 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28926226 ↔ P 260336033 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28926226 ≠ iter k 260336033 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3138: u = 19 + 3138*32 = 100435, B = 57850642, arrivals 99/99. -/
theorem cell4_arrivals :
    iter 99 57850642 = 1 ∧ iter 99 520655777 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57850642 ↔ P 520655777 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 31, value 386543. -/
theorem cell4_meet : iter 31 57850642 = iter 31 520655777 := by
  decide +kernel
/-- Cell 5 at j = 3138: u = 3 + 3138*64 = 200835, B = 115681042, arrivals 92/92. -/
theorem cell5_arrivals :
    iter 92 115681042 = 1 ∧ iter 92 1041129377 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115681042 ↔ P 1041129377 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 10993061. -/
theorem cell5_meet : iter 24 115681042 = iter 24 1041129377 := by
  decide +kernel
/-- Cell 6 at j = 3138: u = 99 + 3138*128 = 401763, B = 231415570, arrivals 177/177. -/
theorem cell6_arrivals :
    iter 177 231415570 = 1 ∧ iter 177 2082740129 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231415570 ↔ P 2082740129 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 111330470. -/
theorem cell6_meet : iter 28 231415570 = iter 28 2082740129 := by
  decide +kernel
/-- Cell 7 at j = 3138: u = 35 + 3138*256 = 803363, B = 462737170, arrivals 140/94. -/
theorem cell7_arrivals :
    iter 140 462737170 = 1 ∧ iter 94 4164634529 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 462737170 ↔ P 4164634529 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 139, value 2. -/
theorem cell7_meet : iter 139 462737170 = iter 139 4164634529 := by
  decide +kernel
/-- Cell 8 at j = 3138: u = 419 + 3138*512 = 1607075, B = 925675282, arrivals 179/198. -/
theorem cell8_arrivals :
    iter 179 925675282 = 1 ∧ iter 198 8331077537 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 925675282 ↔ P 8331077537 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 925675282 ≠ iter k 8331077537 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3138: u = 675 + 3138*1024 = 3213987, B = 1851256594, arrivals 172/172. -/
theorem cell9_arrivals :
    iter 172 1851256594 = 1 ∧ iter 172 16661309345 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1851256594 ↔ P 16661309345 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 131, value 1703. -/
theorem cell9_meet : iter 131 1851256594 = iter 131 16661309345 := by
  decide +kernel
/-- Cell 10 at j = 3138: u = 163 + 3138*2048 = 6426787, B = 3701829394, arrivals 97/143. -/
theorem cell10_arrivals :
    iter 97 3701829394 = 1 ∧ iter 143 33316464545 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3701829394 ↔ P 33316464545 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 142, value 2. -/
theorem cell10_meet : iter 142 3701829394 = iter 142 33316464545 := by
  decide +kernel
/-- Cell 11 at j = 3138: u = 1187 + 3138*4096 = 12854435, B = 7404154642, arrivals 174/144. -/
theorem cell11_arrivals :
    iter 174 7404154642 = 1 ∧ iter 144 66637391777 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7404154642 ↔ P 66637391777 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 173, value 2. -/
theorem cell11_meet : iter 173 7404154642 = iter 173 66637391777 := by
  decide +kernel
/-- Cell 12 at j = 3138: u = 7331 + 3138*8192 = 25713827, B = 14811164434, arrivals 145/145. -/
theorem cell12_arrivals :
    iter 145 14811164434 = 1 ∧ iter 145 133300479905 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14811164434 ↔ P 133300479905 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 106, value 1181. -/
theorem cell12_meet : iter 106 14811164434 = iter 106 133300479905 := by
  decide +kernel
/-- Cell 13 at j = 3138: u = 3235 + 3138*16384 = 51416227, B = 29615746834, arrivals 146/192. -/
theorem cell13_arrivals :
    iter 146 29615746834 = 1 ∧ iter 192 266541721505 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29615746834 ↔ P 266541721505 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 191, value 2. -/
theorem cell13_meet : iter 191 29615746834 = iter 191 266541721505 := by
  decide +kernel
/-- Cell 14 at j = 3138: u = 11427 + 3138*32768 = 102837411, B = 59234348818, arrivals 204/250. -/
theorem cell14_arrivals :
    iter 204 59234348818 = 1 ∧ iter 250 533109139361 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59234348818 ↔ P 533109139361 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 249, value 2. -/
theorem cell14_meet : iter 249 59234348818 = iter 249 533109139361 := by
  decide +kernel
/-- Cell 16 at j = 3138: u = 27811 + 3138*131072 = 411331747, B = 236927086354, arrivals 252/252. -/
theorem cell16_arrivals :
    iter 252 236927086354 = 1 ∧ iter 252 2132343777185 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236927086354 ↔ P 2132343777185 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 46, value 11739782. -/
theorem cell16_meet : iter 46 236927086354 = iter 46 2132343777185 := by
  decide +kernel
/-- Cell 17 at j = 3138: u = 224419 + 3138*262144 = 822832291, B = 473951399698, arrivals 207/180. -/
theorem cell17_arrivals :
    iter 207 473951399698 = 1 ∧ iter 180 4265562597281 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 473951399698 ↔ P 4265562597281 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 473951399698 ≠ iter k 4265562597281 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3138: u = 93347 + 3138*524288 = 1645309091, B = 947698036498, arrivals 254/235. -/
theorem cell18_arrivals :
    iter 254 947698036498 = 1 ∧ iter 235 8529282328481 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 947698036498 ↔ P 8529282328481 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 947698036498 ≠ iter k 8529282328481 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3138: u = 409824419 + 3138*452984832 = 1421876227235, B = 819000706887442, arrivals 175/205. -/
theorem cell28_arrivals :
    iter 175 819000706887442 = 1 ∧ iter 205 7371006361986977 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 819000706887442 ↔ P 7371006361986977 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 204, value 2. -/
theorem cell28_meet : iter 204 819000706887442 = iter 204 7371006361986977 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3138: [3, 8, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 28926226 ≠ iter k 260336033 ∧
    iter k 925675282 ≠ iter k 8331077537 ∧
    iter k 473951399698 ≠ iter k 4265562597281 ∧
    iter k 947698036498 ≠ iter k 8529282328481 :=
  ⟨cell3_never_meet k, cell8_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3138
