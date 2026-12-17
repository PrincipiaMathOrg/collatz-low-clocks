set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 79.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 79, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 79 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 79.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ79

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










/-- Cell 0 at j = 79: u = 0 + 79*2 = 158, B = 91090, arrivals 134/61. -/
theorem cell0_arrivals :
    iter 134 91090 = 1 ∧ iter 61 819809 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91090 ↔ P 819809 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 91090 ≠ iter k 819809 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 79: u = 1 + 79*4 = 317, B = 182674, arrivals 43/59. -/
theorem cell1_arrivals :
    iter 43 182674 = 1 ∧ iter 59 1644065 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182674 ↔ P 1644065 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 58, value 2. -/
theorem cell1_meet : iter 58 182674 = iter 58 1644065 := by
  decide +kernel
/-- Cell 2 at j = 79: u = 7 + 79*8 = 639, B = 368146, arrivals 60/125. -/
theorem cell2_arrivals :
    iter 60 368146 = 1 ∧ iter 125 3313313 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 368146 ↔ P 3313313 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 368146 ≠ iter k 3313313 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 79: u = 11 + 79*16 = 1275, B = 734482, arrivals 61/61. -/
theorem cell3_arrivals :
    iter 61 734482 = 1 ∧ iter 61 6610337 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 734482 ↔ P 6610337 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 28, value 13088. -/
theorem cell3_meet : iter 28 734482 = iter 28 6610337 := by
  decide +kernel
/-- Cell 4 at j = 79: u = 19 + 79*32 = 2547, B = 1467154, arrivals 119/84. -/
theorem cell4_arrivals :
    iter 119 1467154 = 1 ∧ iter 84 13204385 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1467154 ↔ P 13204385 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 1467154 ≠ iter k 13204385 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 79: u = 3 + 79*64 = 5059, B = 2914066, arrivals 66/139. -/
theorem cell5_arrivals :
    iter 66 2914066 = 1 ∧ iter 139 26226593 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2914066 ↔ P 26226593 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 2914066 ≠ iter k 26226593 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 79: u = 99 + 79*128 = 10211, B = 5881618, arrivals 113/121. -/
theorem cell6_arrivals :
    iter 113 5881618 = 1 ∧ iter 121 52934561 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5881618 ↔ P 52934561 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 120, value 2. -/
theorem cell6_meet : iter 120 5881618 = iter 120 52934561 := by
  decide +kernel
/-- Cell 7 at j = 79: u = 35 + 79*256 = 20259, B = 11669266, arrivals 160/160. -/
theorem cell7_arrivals :
    iter 160 11669266 = 1 ∧ iter 160 105023393 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11669266 ↔ P 105023393 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 2628551. -/
theorem cell7_meet : iter 18 11669266 = iter 18 105023393 := by
  decide +kernel
/-- Cell 8 at j = 79: u = 419 + 79*512 = 40867, B = 23539474, arrivals 207/169. -/
theorem cell8_arrivals :
    iter 207 23539474 = 1 ∧ iter 169 211855265 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23539474 ↔ P 211855265 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 206, value 2. -/
theorem cell8_meet : iter 206 23539474 = iter 206 211855265 := by
  decide +kernel
/-- Cell 9 at j = 79: u = 675 + 79*1024 = 81571, B = 46984978, arrivals 116/143. -/
theorem cell9_arrivals :
    iter 116 46984978 = 1 ∧ iter 143 422864801 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46984978 ↔ P 422864801 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 46984978 ≠ iter k 422864801 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 79: u = 163 + 79*2048 = 161955, B = 93286162, arrivals 125/106. -/
theorem cell10_arrivals :
    iter 125 93286162 = 1 ∧ iter 106 839575457 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93286162 ↔ P 839575457 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 93286162 ≠ iter k 839575457 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 79: u = 1187 + 79*4096 = 324771, B = 187068178, arrivals 137/172. -/
theorem cell11_arrivals :
    iter 137 187068178 = 1 ∧ iter 172 1683613601 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187068178 ↔ P 1683613601 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 187068178 ≠ iter k 1683613601 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 79: u = 7331 + 79*8192 = 654499, B = 376991506, arrivals 146/249. -/
theorem cell12_arrivals :
    iter 146 376991506 = 1 ∧ iter 249 3392923553 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 376991506 ↔ P 3392923553 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 376991506 ≠ iter k 3392923553 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 79: u = 3235 + 79*16384 = 1297571, B = 747400978, arrivals 120/166. -/
theorem cell13_arrivals :
    iter 120 747400978 = 1 ∧ iter 166 6726608801 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 747400978 ↔ P 6726608801 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 165, value 2. -/
theorem cell13_meet : iter 165 747400978 = iter 165 6726608801 := by
  decide +kernel
/-- Cell 14 at j = 79: u = 11427 + 79*32768 = 2600099, B = 1497657106, arrivals 140/156. -/
theorem cell14_arrivals :
    iter 140 1497657106 = 1 ∧ iter 156 13478913953 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1497657106 ↔ P 13478913953 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 155, value 2. -/
theorem cell14_meet : iter 155 1497657106 = iter 155 13478913953 := by
  decide +kernel
/-- Cell 16 at j = 79: u = 27811 + 79*131072 = 10382499, B = 5980319506, arrivals 215/85. -/
theorem cell16_arrivals :
    iter 215 5980319506 = 1 ∧ iter 85 53822875553 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5980319506 ↔ P 53822875553 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 214, value 2. -/
theorem cell16_meet : iter 214 5980319506 = iter 214 53822875553 := by
  decide +kernel
/-- Cell 17 at j = 79: u = 224419 + 79*262144 = 20933795, B = 12057866002, arrivals 113/113. -/
theorem cell17_arrivals :
    iter 113 12057866002 = 1 ∧ iter 113 108520794017 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12057866002 ↔ P 108520794017 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 76, value 7985. -/
theorem cell17_meet : iter 76 12057866002 = iter 76 108520794017 := by
  decide +kernel
/-- Cell 18 at j = 79: u = 93347 + 79*524288 = 41512099, B = 23910969106, arrivals 128/144. -/
theorem cell18_arrivals :
    iter 128 23910969106 = 1 ∧ iter 144 215198721953 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23910969106 ↔ P 215198721953 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 143, value 2. -/
theorem cell18_meet : iter 143 23910969106 = iter 143 215198721953 := by
  decide +kernel
/-- Cell 28 at j = 79: u = 409824419 + 79*452984832 = 36195626147, B = 20848680660754, arrivals 298/146. -/
theorem cell28_arrivals :
    iter 298 20848680660754 = 1 ∧ iter 146 187638125946785 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20848680660754 ↔ P 187638125946785 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 297, value 2. -/
theorem cell28_meet : iter 297 20848680660754 = iter 297 187638125946785 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 79: [0, 2, 4, 5, 9, 10, 11, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 91090 ≠ iter k 819809 ∧
    iter k 368146 ≠ iter k 3313313 ∧
    iter k 1467154 ≠ iter k 13204385 ∧
    iter k 2914066 ≠ iter k 26226593 ∧
    iter k 46984978 ≠ iter k 422864801 ∧
    iter k 93286162 ≠ iter k 839575457 ∧
    iter k 187068178 ≠ iter k 1683613601 ∧
    iter k 376991506 ≠ iter k 3392923553 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ79
