set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1406.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1406, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1406 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1406.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1406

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










/-- Cell 0 at j = 1406: u = 0 + 1406*2 = 2812, B = 1619794, arrivals 78/78. -/
theorem cell0_arrivals :
    iter 78 1619794 = 1 ∧ iter 78 14578145 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1619794 ↔ P 14578145 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 30, value 21647. -/
theorem cell0_meet : iter 30 1619794 = iter 30 14578145 := by
  decide +kernel
/-- Cell 1 at j = 1406: u = 1 + 1406*4 = 5625, B = 3240082, arrivals 128/79. -/
theorem cell1_arrivals :
    iter 128 3240082 = 1 ∧ iter 79 29160737 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3240082 ↔ P 29160737 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3240082 ≠ iter k 29160737 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1406: u = 7 + 1406*8 = 11255, B = 6482962, arrivals 72/137. -/
theorem cell2_arrivals :
    iter 72 6482962 = 1 ∧ iter 137 58346657 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6482962 ↔ P 58346657 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6482962 ≠ iter k 58346657 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1406: u = 11 + 1406*16 = 22507, B = 12964114, arrivals 65/149. -/
theorem cell3_arrivals :
    iter 65 12964114 = 1 ∧ iter 149 116677025 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12964114 ↔ P 116677025 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 148, value 2. -/
theorem cell3_meet : iter 148 12964114 = iter 148 116677025 := by
  decide +kernel
/-- Cell 4 at j = 1406: u = 19 + 1406*32 = 45011, B = 25926418, arrivals 66/66. -/
theorem cell4_arrivals :
    iter 66 25926418 = 1 ∧ iter 66 233337761 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25926418 ↔ P 233337761 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 39, value 18272. -/
theorem cell4_meet : iter 39 25926418 = iter 39 233337761 := by
  decide +kernel
/-- Cell 5 at j = 1406: u = 3 + 1406*64 = 89987, B = 51832594, arrivals 83/159. -/
theorem cell5_arrivals :
    iter 83 51832594 = 1 ∧ iter 159 466493345 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51832594 ↔ P 466493345 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 158, value 2. -/
theorem cell5_meet : iter 158 51832594 = iter 158 466493345 := by
  decide +kernel
/-- Cell 6 at j = 1406: u = 99 + 1406*128 = 180067, B = 103718674, arrivals 68/84. -/
theorem cell6_arrivals :
    iter 68 103718674 = 1 ∧ iter 84 933468065 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103718674 ↔ P 933468065 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 83, value 2. -/
theorem cell6_meet : iter 83 103718674 = iter 83 933468065 := by
  decide +kernel
/-- Cell 7 at j = 1406: u = 35 + 1406*256 = 359971, B = 207343378, arrivals 85/85. -/
theorem cell7_arrivals :
    iter 85 207343378 = 1 ∧ iter 85 1866090401 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207343378 ↔ P 1866090401 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 36, value 389648. -/
theorem cell7_meet : iter 36 207343378 = iter 36 1866090401 := by
  decide +kernel
/-- Cell 8 at j = 1406: u = 419 + 1406*512 = 720291, B = 414887698, arrivals 70/70. -/
theorem cell8_arrivals :
    iter 70 414887698 = 1 ∧ iter 70 3733989281 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 414887698 ↔ P 3733989281 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 46727570. -/
theorem cell8_meet : iter 19 414887698 = iter 19 3733989281 := by
  decide +kernel
/-- Cell 9 at j = 1406: u = 675 + 1406*1024 = 1440419, B = 829681426, arrivals 155/155. -/
theorem cell9_arrivals :
    iter 155 829681426 = 1 ∧ iter 155 7467132833 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 829681426 ↔ P 7467132833 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 76, value 14834. -/
theorem cell9_meet : iter 76 829681426 = iter 76 7467132833 := by
  decide +kernel
/-- Cell 10 at j = 1406: u = 163 + 1406*2048 = 2879651, B = 1658679058, arrivals 137/229. -/
theorem cell10_arrivals :
    iter 137 1658679058 = 1 ∧ iter 229 14928111521 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1658679058 ↔ P 14928111521 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 228, value 2. -/
theorem cell10_meet : iter 228 1658679058 = iter 228 14928111521 := by
  decide +kernel
/-- Cell 11 at j = 1406: u = 1187 + 1406*4096 = 5760163, B = 3317853970, arrivals 138/176. -/
theorem cell11_arrivals :
    iter 138 3317853970 = 1 ∧ iter 176 29860685729 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3317853970 ↔ P 29860685729 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 175, value 2. -/
theorem cell11_meet : iter 175 3317853970 = iter 175 29860685729 := by
  decide +kernel
/-- Cell 12 at j = 1406: u = 7331 + 1406*8192 = 11525283, B = 6638563090, arrivals 139/158. -/
theorem cell12_arrivals :
    iter 139 6638563090 = 1 ∧ iter 158 59747067809 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6638563090 ↔ P 59747067809 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6638563090 ≠ iter k 59747067809 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1406: u = 3235 + 1406*16384 = 23039139, B = 13270544146, arrivals 167/167. -/
theorem cell13_arrivals :
    iter 167 13270544146 = 1 ∧ iter 167 119434897313 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13270544146 ↔ P 119434897313 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 55, value 2808749. -/
theorem cell13_meet : iter 55 13270544146 = iter 55 119434897313 := by
  decide +kernel
/-- Cell 14 at j = 1406: u = 11427 + 1406*32768 = 46083235, B = 26543943442, arrivals 103/233. -/
theorem cell14_arrivals :
    iter 103 26543943442 = 1 ∧ iter 233 238895490977 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26543943442 ↔ P 238895490977 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 232, value 2. -/
theorem cell14_meet : iter 232 26543943442 = iter 232 238895490977 := by
  decide +kernel
/-- Cell 16 at j = 1406: u = 27811 + 1406*131072 = 184315043, B = 106165464850, arrivals 146/162. -/
theorem cell16_arrivals :
    iter 146 106165464850 = 1 ∧ iter 162 955489183649 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106165464850 ↔ P 955489183649 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 161, value 2. -/
theorem cell16_meet : iter 161 106165464850 = iter 161 955489183649 := by
  decide +kernel
/-- Cell 17 at j = 1406: u = 224419 + 1406*262144 = 368798883, B = 212428156690, arrivals 163/182. -/
theorem cell17_arrivals :
    iter 163 212428156690 = 1 ∧ iter 182 1911853410209 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212428156690 ↔ P 1911853410209 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 212428156690 ≠ iter k 1911853410209 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1406: u = 93347 + 1406*524288 = 737242275, B = 424651550482, arrivals 96/172. -/
theorem cell18_arrivals :
    iter 96 424651550482 = 1 ∧ iter 172 3821863954337 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 424651550482 ↔ P 3821863954337 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 171, value 2. -/
theorem cell18_meet : iter 171 424651550482 = iter 171 3821863954337 := by
  decide +kernel
/-- Cell 28 at j = 1406: u = 409824419 + 1406*452984832 = 637306498211, B = 367088542969618, arrivals 237/326. -/
theorem cell28_arrivals :
    iter 237 367088542969618 = 1 ∧ iter 326 3303796886726561 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 367088542969618 ↔ P 3303796886726561 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 367088542969618 ≠ iter k 3303796886726561 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 1406: [1, 2, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3240082 ≠ iter k 29160737 ∧
    iter k 6482962 ≠ iter k 58346657 ∧
    iter k 6638563090 ≠ iter k 59747067809 ∧
    iter k 212428156690 ≠ iter k 1911853410209 ∧
    iter k 367088542969618 ≠ iter k 3303796886726561 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1406
