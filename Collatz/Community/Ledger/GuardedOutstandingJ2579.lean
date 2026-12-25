set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2579.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2579, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2579 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2579.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2579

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










/-- Cell 0 at j = 2579: u = 0 + 2579*2 = 5158, B = 2971090, arrivals 66/82. -/
theorem cell0_arrivals :
    iter 66 2971090 = 1 ∧ iter 82 26739809 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2971090 ↔ P 26739809 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 81, value 2. -/
theorem cell0_meet : iter 81 2971090 = iter 81 26739809 := by
  decide +kernel
/-- Cell 1 at j = 2579: u = 1 + 2579*4 = 10317, B = 5942674, arrivals 129/129. -/
theorem cell1_arrivals :
    iter 129 5942674 = 1 ∧ iter 129 53484065 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5942674 ↔ P 53484065 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 28, value 952985. -/
theorem cell1_meet : iter 28 5942674 = iter 28 53484065 := by
  decide +kernel
/-- Cell 2 at j = 2579: u = 7 + 2579*8 = 20639, B = 11888146, arrivals 114/114. -/
theorem cell2_arrivals :
    iter 114 11888146 = 1 ∧ iter 114 106993313 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11888146 ↔ P 106993313 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 40, value 339299. -/
theorem cell2_meet : iter 40 11888146 = iter 40 106993313 := by
  decide +kernel
/-- Cell 3 at j = 2579: u = 11 + 2579*16 = 41275, B = 23774482, arrivals 131/69. -/
theorem cell3_arrivals :
    iter 131 23774482 = 1 ∧ iter 69 213970337 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23774482 ↔ P 213970337 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 130, value 2. -/
theorem cell3_meet : iter 130 23774482 = iter 130 213970337 := by
  decide +kernel
/-- Cell 4 at j = 2579: u = 19 + 2579*32 = 82547, B = 47547154, arrivals 132/124. -/
theorem cell4_arrivals :
    iter 132 47547154 = 1 ∧ iter 124 427924385 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47547154 ↔ P 427924385 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 131, value 2. -/
theorem cell4_meet : iter 131 47547154 = iter 131 427924385 := by
  decide +kernel
/-- Cell 5 at j = 2579: u = 3 + 2579*64 = 165059, B = 95074066, arrivals 133/133. -/
theorem cell5_arrivals :
    iter 133 95074066 = 1 ∧ iter 133 855666593 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95074066 ↔ P 855666593 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 55, value 543314. -/
theorem cell5_meet : iter 55 95074066 = iter 55 855666593 := by
  decide +kernel
/-- Cell 6 at j = 2579: u = 99 + 2579*128 = 330211, B = 190201618, arrivals 118/126. -/
theorem cell6_arrivals :
    iter 118 190201618 = 1 ∧ iter 126 1711814561 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190201618 ↔ P 1711814561 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 125, value 2. -/
theorem cell6_meet : iter 125 190201618 = iter 125 1711814561 := by
  decide +kernel
/-- Cell 7 at j = 2579: u = 35 + 2579*256 = 660259, B = 380309266, arrivals 135/135. -/
theorem cell7_arrivals :
    iter 135 380309266 = 1 ∧ iter 135 3422783393 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 380309266 ↔ P 3422783393 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 128499311. -/
theorem cell7_meet : iter 19 380309266 = iter 19 3422783393 := by
  decide +kernel
/-- Cell 8 at j = 2579: u = 419 + 2579*512 = 1320867, B = 760819474, arrivals 136/136. -/
theorem cell8_arrivals :
    iter 136 760819474 = 1 ∧ iter 136 6847375265 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 760819474 ↔ P 6847375265 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 93, value 2045. -/
theorem cell8_meet : iter 93 760819474 = iter 93 6847375265 := by
  decide +kernel
/-- Cell 9 at j = 2579: u = 675 + 2579*1024 = 2641571, B = 1521544978, arrivals 137/213. -/
theorem cell9_arrivals :
    iter 137 1521544978 = 1 ∧ iter 213 13693904801 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1521544978 ↔ P 13693904801 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 212, value 2. -/
theorem cell9_meet : iter 212 1521544978 = iter 212 13693904801 := by
  decide +kernel
/-- Cell 10 at j = 2579: u = 163 + 2579*2048 = 5281955, B = 3042406162, arrivals 206/111. -/
theorem cell10_arrivals :
    iter 206 3042406162 = 1 ∧ iter 111 27381655457 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3042406162 ↔ P 27381655457 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3042406162 ≠ iter k 27381655457 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2579: u = 1187 + 2579*4096 = 10564771, B = 6085308178, arrivals 131/131. -/
theorem cell11_arrivals :
    iter 131 6085308178 = 1 ∧ iter 131 54767773601 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6085308178 ↔ P 54767773601 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 46, value 2713754. -/
theorem cell11_meet : iter 46 6085308178 = iter 46 54767773601 := by
  decide +kernel
/-- Cell 12 at j = 2579: u = 7331 + 2579*8192 = 21134499, B = 12173471506, arrivals 140/227. -/
theorem cell12_arrivals :
    iter 140 12173471506 = 1 ∧ iter 227 109561243553 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12173471506 ↔ P 109561243553 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12173471506 ≠ iter k 109561243553 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2579: u = 3235 + 2579*16384 = 42257571, B = 24340360978, arrivals 209/217. -/
theorem cell13_arrivals :
    iter 209 24340360978 = 1 ∧ iter 217 219063248801 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24340360978 ↔ P 219063248801 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 216, value 2. -/
theorem cell13_meet : iter 216 24340360978 = iter 216 219063248801 := by
  decide +kernel
/-- Cell 14 at j = 2579: u = 11427 + 2579*32768 = 84520099, B = 48683577106, arrivals 115/126. -/
theorem cell14_arrivals :
    iter 115 48683577106 = 1 ∧ iter 126 438152193953 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48683577106 ↔ P 438152193953 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 48683577106 ≠ iter k 438152193953 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2579: u = 27811 + 2579*131072 = 338062499, B = 194723999506, arrivals 220/144. -/
theorem cell16_arrivals :
    iter 220 194723999506 = 1 ∧ iter 144 1752515995553 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194723999506 ↔ P 1752515995553 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 219, value 2. -/
theorem cell16_meet : iter 219 194723999506 = iter 219 1752515995553 := by
  decide +kernel
/-- Cell 17 at j = 2579: u = 224419 + 2579*262144 = 676293795, B = 389545226002, arrivals 259/183. -/
theorem cell17_arrivals :
    iter 259 389545226002 = 1 ∧ iter 183 3505907034017 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 389545226002 ↔ P 3505907034017 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 258, value 2. -/
theorem cell17_meet : iter 258 389545226002 = iter 258 3505907034017 := by
  decide +kernel
/-- Cell 18 at j = 2579: u = 93347 + 2579*524288 = 1352232099, B = 778885689106, arrivals 127/146. -/
theorem cell18_arrivals :
    iter 127 778885689106 = 1 ∧ iter 146 7009971201953 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 778885689106 ↔ P 7009971201953 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 778885689106 ≠ iter k 7009971201953 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2579: u = 409824419 + 2579*452984832 = 1168657706147, B = 673146838740754, arrivals 208/189. -/
theorem cell28_arrivals :
    iter 208 673146838740754 = 1 ∧ iter 189 6058321548666785 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 673146838740754 ↔ P 6058321548666785 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 673146838740754 ≠ iter k 6058321548666785 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 2579: [10, 12, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3042406162 ≠ iter k 27381655457 ∧
    iter k 12173471506 ≠ iter k 109561243553 ∧
    iter k 48683577106 ≠ iter k 438152193953 ∧
    iter k 778885689106 ≠ iter k 7009971201953 ∧
    iter k 673146838740754 ≠ iter k 6058321548666785 :=
  ⟨cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2579
