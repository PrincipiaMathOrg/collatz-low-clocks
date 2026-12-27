set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1439.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1439, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1439 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1439.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1439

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










/-- Cell 0 at j = 1439: u = 0 + 1439*2 = 2878, B = 1657810, arrivals 116/135. -/
theorem cell0_arrivals :
    iter 116 1657810 = 1 ∧ iter 135 14920289 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1657810 ↔ P 14920289 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1657810 ≠ iter k 14920289 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1439: u = 1 + 1439*4 = 5757, B = 3316114, arrivals 136/155. -/
theorem cell1_arrivals :
    iter 136 3316114 = 1 ∧ iter 155 29845025 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3316114 ↔ P 29845025 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3316114 ≠ iter k 29845025 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1439: u = 7 + 1439*8 = 11519, B = 6635026, arrivals 53/183. -/
theorem cell2_arrivals :
    iter 53 6635026 = 1 ∧ iter 183 59715233 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6635026 ↔ P 59715233 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 182, value 2. -/
theorem cell2_meet : iter 182 6635026 = iter 182 59715233 := by
  decide +kernel
/-- Cell 3 at j = 1439: u = 11 + 1439*16 = 23035, B = 13268242, arrivals 184/138. -/
theorem cell3_arrivals :
    iter 184 13268242 = 1 ∧ iter 138 119414177 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13268242 ↔ P 119414177 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 183, value 2. -/
theorem cell3_meet : iter 183 13268242 = iter 183 119414177 := by
  decide +kernel
/-- Cell 4 at j = 1439: u = 19 + 1439*32 = 46067, B = 26534674, arrivals 82/250. -/
theorem cell4_arrivals :
    iter 82 26534674 = 1 ∧ iter 250 238812065 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26534674 ↔ P 238812065 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 249, value 2. -/
theorem cell4_meet : iter 249 26534674 = iter 249 238812065 := by
  decide +kernel
/-- Cell 5 at j = 1439: u = 3 + 1439*64 = 92099, B = 53049106, arrivals 167/167. -/
theorem cell5_arrivals :
    iter 167 53049106 = 1 ∧ iter 167 477441953 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53049106 ↔ P 477441953 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 29, value 4253519. -/
theorem cell5_meet : iter 29 53049106 = iter 29 477441953 := by
  decide +kernel
/-- Cell 6 at j = 1439: u = 99 + 1439*128 = 184291, B = 106151698, arrivals 206/84. -/
theorem cell6_arrivals :
    iter 206 106151698 = 1 ∧ iter 84 955365281 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106151698 ↔ P 955365281 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 205, value 2. -/
theorem cell6_meet : iter 205 106151698 = iter 205 955365281 := by
  decide +kernel
/-- Cell 7 at j = 1439: u = 35 + 1439*256 = 368419, B = 212209426, arrivals 188/188. -/
theorem cell7_arrivals :
    iter 188 212209426 = 1 ∧ iter 188 1909884833 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212209426 ↔ P 1909884833 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 47801036. -/
theorem cell7_meet : iter 18 212209426 = iter 18 1909884833 := by
  decide +kernel
/-- Cell 8 at j = 1439: u = 419 + 1439*512 = 737187, B = 424619794, arrivals 116/189. -/
theorem cell8_arrivals :
    iter 116 424619794 = 1 ∧ iter 189 3821578145 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 424619794 ↔ P 3821578145 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 424619794 ≠ iter k 3821578145 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1439: u = 675 + 1439*1024 = 1474211, B = 849145618, arrivals 144/144. -/
theorem cell9_arrivals :
    iter 144 849145618 = 1 ∧ iter 144 7642310561 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 849145618 ↔ P 7642310561 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 40, value 897608. -/
theorem cell9_meet : iter 40 849145618 = iter 40 7642310561 := by
  decide +kernel
/-- Cell 10 at j = 1439: u = 163 + 1439*2048 = 2947235, B = 1697607442, arrivals 107/107. -/
theorem cell10_arrivals :
    iter 107 1697607442 = 1 ∧ iter 107 15278466977 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1697607442 ↔ P 15278466977 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 78, value 2531. -/
theorem cell10_meet : iter 78 1697607442 = iter 78 15278466977 := by
  decide +kernel
/-- Cell 11 at j = 1439: u = 1187 + 1439*4096 = 5895331, B = 3395710738, arrivals 108/211. -/
theorem cell11_arrivals :
    iter 108 3395710738 = 1 ∧ iter 211 30561396641 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3395710738 ↔ P 30561396641 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3395710738 ≠ iter k 30561396641 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1439: u = 7331 + 1439*8192 = 11795619, B = 6794276626, arrivals 120/212. -/
theorem cell12_arrivals :
    iter 120 6794276626 = 1 ∧ iter 212 61148489633 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6794276626 ↔ P 61148489633 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 211, value 2. -/
theorem cell12_meet : iter 211 6794276626 = iter 211 61148489633 := by
  decide +kernel
/-- Cell 13 at j = 1439: u = 3235 + 1439*16384 = 23579811, B = 13581971218, arrivals 148/205. -/
theorem cell13_arrivals :
    iter 148 13581971218 = 1 ∧ iter 205 122237740961 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13581971218 ↔ P 122237740961 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 13581971218 ≠ iter k 122237740961 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1439: u = 11427 + 1439*32768 = 47164579, B = 27166797586, arrivals 111/260. -/
theorem cell14_arrivals :
    iter 111 27166797586 = 1 ∧ iter 260 244501178273 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27166797586 ↔ P 244501178273 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 27166797586 ≠ iter k 244501178273 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1439: u = 27811 + 1439*131072 = 188640419, B = 108656881426, arrivals 113/208. -/
theorem cell16_arrivals :
    iter 113 108656881426 = 1 ∧ iter 208 977911932833 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108656881426 ↔ P 977911932833 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 108656881426 ≠ iter k 977911932833 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1439: u = 224419 + 1439*262144 = 377449635, B = 217410989842, arrivals 114/198. -/
theorem cell17_arrivals :
    iter 114 217410989842 = 1 ∧ iter 198 1956698908577 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217410989842 ↔ P 1956698908577 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 197, value 2. -/
theorem cell17_meet : iter 197 217410989842 = iter 197 1956698908577 := by
  decide +kernel
/-- Cell 18 at j = 1439: u = 93347 + 1439*524288 = 754543779, B = 434617216786, arrivals 199/218. -/
theorem cell18_arrivals :
    iter 199 434617216786 = 1 ∧ iter 218 3911554951073 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 434617216786 ↔ P 3911554951073 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 434617216786 ≠ iter k 3911554951073 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1439: u = 409824419 + 1439*452984832 = 652254997667, B = 375698878656274, arrivals 223/261. -/
theorem cell28_arrivals :
    iter 223 375698878656274 = 1 ∧ iter 261 3381289907906465 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 375698878656274 ↔ P 3381289907906465 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 260, value 2. -/
theorem cell28_meet : iter 260 375698878656274 = iter 260 3381289907906465 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1439: [0, 1, 8, 11, 13, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1657810 ≠ iter k 14920289 ∧
    iter k 3316114 ≠ iter k 29845025 ∧
    iter k 424619794 ≠ iter k 3821578145 ∧
    iter k 3395710738 ≠ iter k 30561396641 ∧
    iter k 13581971218 ≠ iter k 122237740961 ∧
    iter k 27166797586 ≠ iter k 244501178273 ∧
    iter k 108656881426 ≠ iter k 977911932833 ∧
    iter k 434617216786 ≠ iter k 3911554951073 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell8_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1439
