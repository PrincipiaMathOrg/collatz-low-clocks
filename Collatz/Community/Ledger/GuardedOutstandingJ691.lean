set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 691.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 691, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 691 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 691.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ691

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










/-- Cell 0 at j = 691: u = 0 + 691*2 = 1382, B = 796114, arrivals 96/80. -/
theorem cell0_arrivals :
    iter 96 796114 = 1 ∧ iter 80 7165025 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 796114 ↔ P 7165025 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 95, value 2. -/
theorem cell0_meet : iter 95 796114 = iter 95 7165025 := by
  decide +kernel
/-- Cell 1 at j = 691: u = 1 + 691*4 = 2765, B = 1592722, arrivals 108/97. -/
theorem cell1_arrivals :
    iter 108 1592722 = 1 ∧ iter 97 14334497 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1592722 ↔ P 14334497 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1592722 ≠ iter k 14334497 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 691: u = 7 + 691*8 = 5535, B = 3188242, arrivals 98/98. -/
theorem cell2_arrivals :
    iter 98 3188242 = 1 ∧ iter 98 28694177 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3188242 ↔ P 28694177 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 61, value 7688. -/
theorem cell2_meet : iter 61 3188242 = iter 61 28694177 := by
  decide +kernel
/-- Cell 3 at j = 691: u = 11 + 691*16 = 11067, B = 6374674, arrivals 129/118. -/
theorem cell3_arrivals :
    iter 129 6374674 = 1 ∧ iter 118 57372065 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6374674 ↔ P 57372065 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6374674 ≠ iter k 57372065 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 691: u = 19 + 691*32 = 22131, B = 12747538, arrivals 176/176. -/
theorem cell4_arrivals :
    iter 176 12747538 = 1 ∧ iter 176 114727841 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12747538 ↔ P 114727841 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 49, value 172676. -/
theorem cell4_meet : iter 49 12747538 = iter 49 114727841 := by
  decide +kernel
/-- Cell 5 at j = 691: u = 3 + 691*64 = 44227, B = 25474834, arrivals 112/177. -/
theorem cell5_arrivals :
    iter 112 25474834 = 1 ∧ iter 177 229273505 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25474834 ↔ P 229273505 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 25474834 ≠ iter k 229273505 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 691: u = 99 + 691*128 = 88547, B = 51003154, arrivals 121/94. -/
theorem cell6_arrivals :
    iter 121 51003154 = 1 ∧ iter 94 459028385 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51003154 ↔ P 459028385 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 51003154 ≠ iter k 459028385 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 691: u = 35 + 691*256 = 176931, B = 101912338, arrivals 152/152. -/
theorem cell7_arrivals :
    iter 152 101912338 = 1 ∧ iter 152 917211041 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101912338 ↔ P 917211041 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 34434254. -/
theorem cell7_meet : iter 19 101912338 = iter 19 917211041 := by
  decide +kernel
/-- Cell 8 at j = 691: u = 419 + 691*512 = 354211, B = 204025618, arrivals 77/172. -/
theorem cell8_arrivals :
    iter 77 204025618 = 1 ∧ iter 172 1836230561 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204025618 ↔ P 1836230561 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 204025618 ≠ iter k 1836230561 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 691: u = 675 + 691*1024 = 708259, B = 407957266, arrivals 105/162. -/
theorem cell9_arrivals :
    iter 105 407957266 = 1 ∧ iter 162 3671615393 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 407957266 ↔ P 3671615393 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 407957266 ≠ iter k 3671615393 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 691: u = 163 + 691*2048 = 1415331, B = 815230738, arrivals 79/155. -/
theorem cell10_arrivals :
    iter 79 815230738 = 1 ∧ iter 155 7337076641 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 815230738 ↔ P 7337076641 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 154, value 2. -/
theorem cell10_meet : iter 154 815230738 = iter 154 7337076641 := by
  decide +kernel
/-- Cell 11 at j = 691: u = 1187 + 691*4096 = 2831523, B = 1630957330, arrivals 248/145. -/
theorem cell11_arrivals :
    iter 248 1630957330 = 1 ∧ iter 145 14678615969 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1630957330 ↔ P 14678615969 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1630957330 ≠ iter k 14678615969 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 691: u = 7331 + 691*8192 = 5668003, B = 3264769810, arrivals 108/138. -/
theorem cell12_arrivals :
    iter 108 3264769810 = 1 ∧ iter 138 29382928289 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3264769810 ↔ P 29382928289 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 137, value 2. -/
theorem cell12_meet : iter 137 3264769810 = iter 137 29382928289 := by
  decide +kernel
/-- Cell 13 at j = 691: u = 3235 + 691*16384 = 11324579, B = 6522957586, arrivals 250/250. -/
theorem cell13_arrivals :
    iter 250 6522957586 = 1 ∧ iter 250 58706618273 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6522957586 ↔ P 58706618273 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 117, value 134804. -/
theorem cell13_meet : iter 117 6522957586 = iter 117 58706618273 := by
  decide +kernel
/-- Cell 14 at j = 691: u = 11427 + 691*32768 = 22654115, B = 13048770322, arrivals 113/159. -/
theorem cell14_arrivals :
    iter 113 13048770322 = 1 ∧ iter 159 117438932897 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13048770322 ↔ P 117438932897 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 158, value 2. -/
theorem cell14_meet : iter 158 13048770322 = iter 158 117438932897 := by
  decide +kernel
/-- Cell 16 at j = 691: u = 27811 + 691*131072 = 90598563, B = 52184772370, arrivals 199/150. -/
theorem cell16_arrivals :
    iter 199 52184772370 = 1 ∧ iter 150 469662951329 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52184772370 ↔ P 469662951329 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 52184772370 ≠ iter k 469662951329 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 691: u = 224419 + 691*262144 = 181365923, B = 104466771730, arrivals 113/292. -/
theorem cell17_arrivals :
    iter 113 104466771730 = 1 ∧ iter 292 940200945569 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104466771730 ↔ P 940200945569 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 104466771730 ≠ iter k 940200945569 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 691: u = 93347 + 691*524288 = 362376355, B = 208728780562, arrivals 274/163. -/
theorem cell18_arrivals :
    iter 274 208728780562 = 1 ∧ iter 163 1878559025057 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208728780562 ↔ P 1878559025057 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 208728780562 ≠ iter k 1878559025057 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 691: u = 409824419 + 691*452984832 = 313422343331, B = 180531269758738, arrivals 271/168. -/
theorem cell28_arrivals :
    iter 271 180531269758738 = 1 ∧ iter 168 1624781427828641 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180531269758738 ↔ P 1624781427828641 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 180531269758738 ≠ iter k 1624781427828641 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 691: [1, 3, 5, 6, 8, 9, 11, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1592722 ≠ iter k 14334497 ∧
    iter k 6374674 ≠ iter k 57372065 ∧
    iter k 25474834 ≠ iter k 229273505 ∧
    iter k 51003154 ≠ iter k 459028385 ∧
    iter k 204025618 ≠ iter k 1836230561 ∧
    iter k 407957266 ≠ iter k 3671615393 ∧
    iter k 1630957330 ≠ iter k 14678615969 ∧
    iter k 52184772370 ≠ iter k 469662951329 ∧
    iter k 104466771730 ≠ iter k 940200945569 ∧
    iter k 208728780562 ≠ iter k 1878559025057 ∧
    iter k 180531269758738 ≠ iter k 1624781427828641 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ691
