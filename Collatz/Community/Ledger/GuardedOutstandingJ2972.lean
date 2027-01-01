set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2972.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2972, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2972 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2972.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2972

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










/-- Cell 0 at j = 2972: u = 0 + 2972*2 = 5944, B = 3423826, arrivals 55/171. -/
theorem cell0_arrivals :
    iter 55 3423826 = 1 ∧ iter 171 30814433 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3423826 ↔ P 30814433 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 170, value 2. -/
theorem cell0_meet : iter 170 3423826 = iter 170 30814433 := by
  decide +kernel
/-- Cell 1 at j = 2972: u = 1 + 2972*4 = 11889, B = 6848146, arrivals 56/172. -/
theorem cell1_arrivals :
    iter 56 6848146 = 1 ∧ iter 172 61633313 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6848146 ↔ P 61633313 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 171, value 2. -/
theorem cell1_meet : iter 171 6848146 = iter 171 61633313 := by
  decide +kernel
/-- Cell 2 at j = 2972: u = 7 + 2972*8 = 23783, B = 13699090, arrivals 146/138. -/
theorem cell2_arrivals :
    iter 146 13699090 = 1 ∧ iter 138 123291809 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13699090 ↔ P 123291809 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 145, value 2. -/
theorem cell2_meet : iter 145 13699090 = iter 145 123291809 := by
  decide +kernel
/-- Cell 3 at j = 2972: u = 11 + 2972*16 = 47563, B = 27396370, arrivals 128/242. -/
theorem cell3_arrivals :
    iter 128 27396370 = 1 ∧ iter 242 246567329 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27396370 ↔ P 246567329 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 241, value 2. -/
theorem cell3_meet : iter 241 27396370 = iter 241 246567329 := by
  decide +kernel
/-- Cell 4 at j = 2972: u = 19 + 2972*32 = 95123, B = 54790930, arrivals 148/186. -/
theorem cell4_arrivals :
    iter 148 54790930 = 1 ∧ iter 186 493118369 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54790930 ↔ P 493118369 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 185, value 2. -/
theorem cell4_meet : iter 185 54790930 = iter 185 493118369 := by
  decide +kernel
/-- Cell 5 at j = 2972: u = 3 + 2972*64 = 190211, B = 109561618, arrivals 114/149. -/
theorem cell5_arrivals :
    iter 114 109561618 = 1 ∧ iter 149 986054561 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109561618 ↔ P 986054561 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 109561618 ≠ iter k 986054561 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2972: u = 99 + 2972*128 = 380515, B = 219176722, arrivals 150/131. -/
theorem cell6_arrivals :
    iter 150 219176722 = 1 ∧ iter 131 1972590497 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219176722 ↔ P 1972590497 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 219176722 ≠ iter k 1972590497 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2972: u = 35 + 2972*256 = 760867, B = 438259474, arrivals 62/62. -/
theorem cell7_arrivals :
    iter 62 438259474 = 1 ∧ iter 62 3944335265 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 438259474 ↔ P 3944335265 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 43875434. -/
theorem cell7_meet : iter 16 438259474 = iter 16 3944335265 := by
  decide +kernel
/-- Cell 8 at j = 2972: u = 419 + 2972*512 = 1522083, B = 876719890, arrivals 152/95. -/
theorem cell8_arrivals :
    iter 152 876719890 = 1 ∧ iter 95 7890479009 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 876719890 ↔ P 7890479009 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 876719890 ≠ iter k 7890479009 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2972: u = 675 + 2972*1024 = 3044003, B = 1753345810, arrivals 153/180. -/
theorem cell9_arrivals :
    iter 153 1753345810 = 1 ∧ iter 180 15780112289 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1753345810 ↔ P 15780112289 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1753345810 ≠ iter k 15780112289 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2972: u = 163 + 2972*2048 = 6086819, B = 3506007826, arrivals 119/154. -/
theorem cell10_arrivals :
    iter 119 3506007826 = 1 ∧ iter 154 31554070433 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3506007826 ↔ P 31554070433 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3506007826 ≠ iter k 31554070433 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2972: u = 1187 + 2972*4096 = 12174499, B = 7012511506, arrivals 155/98. -/
theorem cell11_arrivals :
    iter 155 7012511506 = 1 ∧ iter 98 63112603553 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7012511506 ↔ P 63112603553 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7012511506 ≠ iter k 63112603553 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2972: u = 7331 + 2972*8192 = 24353955, B = 14027878162, arrivals 156/221. -/
theorem cell12_arrivals :
    iter 156 14027878162 = 1 ∧ iter 221 126250903457 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14027878162 ↔ P 126250903457 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14027878162 ≠ iter k 126250903457 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2972: u = 3235 + 2972*16384 = 48696483, B = 28049174290, arrivals 233/260. -/
theorem cell13_arrivals :
    iter 233 28049174290 = 1 ∧ iter 260 252442568609 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28049174290 ↔ P 252442568609 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 28049174290 ≠ iter k 252442568609 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2972: u = 11427 + 2972*32768 = 97397923, B = 56101203730, arrivals 185/169. -/
theorem cell14_arrivals :
    iter 185 56101203730 = 1 ∧ iter 169 504910833569 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56101203730 ↔ P 504910833569 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 184, value 2. -/
theorem cell14_meet : iter 184 56101203730 = iter 184 504910833569 := by
  decide +kernel
/-- Cell 16 at j = 2972: u = 27811 + 2972*131072 = 389573795, B = 224394506002, arrivals 244/155. -/
theorem cell16_arrivals :
    iter 244 224394506002 = 1 ∧ iter 155 2019550554017 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224394506002 ↔ P 2019550554017 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 224394506002 ≠ iter k 2019550554017 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2972: u = 224419 + 2972*262144 = 779316387, B = 448886238994, arrivals 126/153. -/
theorem cell17_arrivals :
    iter 126 448886238994 = 1 ∧ iter 153 4039976150945 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 448886238994 ↔ P 4039976150945 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 448886238994 ≠ iter k 4039976150945 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2972: u = 93347 + 2972*524288 = 1558277283, B = 897567715090, arrivals 265/173. -/
theorem cell18_arrivals :
    iter 265 897567715090 = 1 ∧ iter 173 8078109435809 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 897567715090 ↔ P 8078109435809 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 264, value 2. -/
theorem cell18_meet : iter 264 897567715090 = iter 264 8078109435809 := by
  decide +kernel
/-- Cell 28 at j = 2972: u = 409824419 + 2972*452984832 = 1346680745123, B = 775688109190930, arrivals 262/289. -/
theorem cell28_arrivals :
    iter 262 775688109190930 = 1 ∧ iter 289 6981192982718369 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 775688109190930 ↔ P 6981192982718369 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 775688109190930 ≠ iter k 6981192982718369 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 2972: [5, 6, 8, 9, 10, 11, 12, 13, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 109561618 ≠ iter k 986054561 ∧
    iter k 219176722 ≠ iter k 1972590497 ∧
    iter k 876719890 ≠ iter k 7890479009 ∧
    iter k 1753345810 ≠ iter k 15780112289 ∧
    iter k 3506007826 ≠ iter k 31554070433 ∧
    iter k 7012511506 ≠ iter k 63112603553 ∧
    iter k 14027878162 ≠ iter k 126250903457 ∧
    iter k 28049174290 ≠ iter k 252442568609 ∧
    iter k 224394506002 ≠ iter k 2019550554017 ∧
    iter k 448886238994 ≠ iter k 4039976150945 ∧
    iter k 775688109190930 ≠ iter k 6981192982718369 :=
  ⟨cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2972
