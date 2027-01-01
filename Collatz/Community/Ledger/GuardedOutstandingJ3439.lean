set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3439.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3439, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3439 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3439.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3439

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










/-- Cell 0 at j = 3439: u = 0 + 3439*2 = 6878, B = 3961810, arrivals 84/84. -/
theorem cell0_arrivals :
    iter 84 3961810 = 1 ∧ iter 84 35656289 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3961810 ↔ P 35656289 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 29, value 8576867. -/
theorem cell0_meet : iter 29 3961810 = iter 29 35656289 := by
  decide +kernel
/-- Cell 1 at j = 3439: u = 1 + 3439*4 = 13757, B = 7924114, arrivals 123/131. -/
theorem cell1_arrivals :
    iter 123 7924114 = 1 ∧ iter 131 71317025 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7924114 ↔ P 71317025 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 130, value 2. -/
theorem cell1_meet : iter 130 7924114 = iter 130 71317025 := by
  decide +kernel
/-- Cell 2 at j = 3439: u = 7 + 3439*8 = 27519, B = 15851026, arrivals 189/132. -/
theorem cell2_arrivals :
    iter 189 15851026 = 1 ∧ iter 132 142659233 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15851026 ↔ P 142659233 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15851026 ≠ iter k 142659233 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3439: u = 11 + 3439*16 = 55035, B = 31700242, arrivals 87/190. -/
theorem cell3_arrivals :
    iter 87 31700242 = 1 ∧ iter 190 285302177 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31700242 ↔ P 285302177 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31700242 ≠ iter k 285302177 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3439: u = 19 + 3439*32 = 110067, B = 63398674, arrivals 172/107. -/
theorem cell4_arrivals :
    iter 172 63398674 = 1 ∧ iter 107 570588065 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63398674 ↔ P 570588065 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 63398674 ≠ iter k 570588065 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3439: u = 3 + 3439*64 = 220099, B = 126777106, arrivals 89/135. -/
theorem cell5_arrivals :
    iter 89 126777106 = 1 ∧ iter 135 1140993953 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126777106 ↔ P 1140993953 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 134, value 2. -/
theorem cell5_meet : iter 134 126777106 = iter 134 1140993953 := by
  decide +kernel
/-- Cell 6 at j = 3439: u = 99 + 3439*128 = 440291, B = 253607698, arrivals 90/120. -/
theorem cell6_arrivals :
    iter 90 253607698 = 1 ∧ iter 120 2282469281 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253607698 ↔ P 2282469281 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 119, value 2. -/
theorem cell6_meet : iter 119 253607698 = iter 119 2282469281 := by
  decide +kernel
/-- Cell 7 at j = 3439: u = 35 + 3439*256 = 880419, B = 507121426, arrivals 213/213. -/
theorem cell7_arrivals :
    iter 213 507121426 = 1 ∧ iter 213 4564092833 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 507121426 ↔ P 4564092833 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 114231161. -/
theorem cell7_meet : iter 18 507121426 = iter 18 4564092833 := by
  decide +kernel
/-- Cell 8 at j = 3439: u = 419 + 3439*512 = 1761187, B = 1014443794, arrivals 176/176. -/
theorem cell8_arrivals :
    iter 176 1014443794 = 1 ∧ iter 176 9129994145 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1014443794 ↔ P 9129994145 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 92, value 441227. -/
theorem cell8_meet : iter 92 1014443794 = iter 92 9129994145 := by
  decide +kernel
/-- Cell 9 at j = 3439: u = 675 + 3439*1024 = 3522211, B = 2028793618, arrivals 177/158. -/
theorem cell9_arrivals :
    iter 177 2028793618 = 1 ∧ iter 158 18259142561 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2028793618 ↔ P 18259142561 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2028793618 ≠ iter k 18259142561 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3439: u = 163 + 3439*2048 = 7043235, B = 4056903442, arrivals 113/224. -/
theorem cell10_arrivals :
    iter 113 4056903442 = 1 ∧ iter 224 36512130977 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4056903442 ↔ P 36512130977 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4056903442 ≠ iter k 36512130977 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3439: u = 1187 + 3439*4096 = 14087331, B = 8114302738, arrivals 95/160. -/
theorem cell11_arrivals :
    iter 95 8114302738 = 1 ∧ iter 160 73028724641 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8114302738 ↔ P 73028724641 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8114302738 ≠ iter k 73028724641 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3439: u = 7331 + 3439*8192 = 28179619, B = 16231460626, arrivals 134/142. -/
theorem cell12_arrivals :
    iter 134 16231460626 = 1 ∧ iter 142 146083145633 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16231460626 ↔ P 146083145633 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 141, value 2. -/
theorem cell12_meet : iter 141 16231460626 = iter 141 146083145633 := by
  decide +kernel
/-- Cell 13 at j = 3439: u = 3235 + 3439*16384 = 56347811, B = 32456339218, arrivals 143/143. -/
theorem cell13_arrivals :
    iter 143 32456339218 = 1 ∧ iter 143 292107052961 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32456339218 ↔ P 292107052961 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 119, value 692. -/
theorem cell13_meet : iter 119 32456339218 = iter 119 292107052961 := by
  decide +kernel
/-- Cell 14 at j = 3439: u = 11427 + 3439*32768 = 112700579, B = 64915533586, arrivals 144/285. -/
theorem cell14_arrivals :
    iter 144 64915533586 = 1 ∧ iter 285 584239802273 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64915533586 ↔ P 584239802273 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 64915533586 ≠ iter k 584239802273 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3439: u = 27811 + 3439*131072 = 450784419, B = 259651825426, arrivals 146/157. -/
theorem cell16_arrivals :
    iter 146 259651825426 = 1 ∧ iter 157 2336866428833 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259651825426 ↔ P 2336866428833 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 259651825426 ≠ iter k 2336866428833 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3439: u = 224419 + 3439*262144 = 901737635, B = 519400877842, arrivals 204/185. -/
theorem cell17_arrivals :
    iter 204 519400877842 = 1 ∧ iter 185 4674607900577 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 519400877842 ↔ P 4674607900577 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 519400877842 ≠ iter k 4674607900577 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3439: u = 93347 + 3439*524288 = 1803119779, B = 1038596992786, arrivals 102/148. -/
theorem cell18_arrivals :
    iter 102 1038596992786 = 1 ∧ iter 148 9347372935073 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1038596992786 ↔ P 9347372935073 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 147, value 2. -/
theorem cell18_meet : iter 147 1038596992786 = iter 147 9347372935073 := by
  decide +kernel
/-- Cell 28 at j = 3439: u = 409824419 + 3439*452984832 = 1558224661667, B = 897537405120274, arrivals 275/210. -/
theorem cell28_arrivals :
    iter 275 897537405120274 = 1 ∧ iter 210 8077836646082465 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 897537405120274 ↔ P 8077836646082465 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 897537405120274 ≠ iter k 8077836646082465 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 3439: [2, 3, 4, 9, 10, 11, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 15851026 ≠ iter k 142659233 ∧
    iter k 31700242 ≠ iter k 285302177 ∧
    iter k 63398674 ≠ iter k 570588065 ∧
    iter k 2028793618 ≠ iter k 18259142561 ∧
    iter k 4056903442 ≠ iter k 36512130977 ∧
    iter k 8114302738 ≠ iter k 73028724641 ∧
    iter k 64915533586 ≠ iter k 584239802273 ∧
    iter k 259651825426 ≠ iter k 2336866428833 ∧
    iter k 519400877842 ≠ iter k 4674607900577 ∧
    iter k 897537405120274 ≠ iter k 8077836646082465 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3439
