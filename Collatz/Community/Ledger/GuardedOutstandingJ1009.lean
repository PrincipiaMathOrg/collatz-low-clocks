set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1009.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1009, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1009 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1009.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1009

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










/-- Cell 0 at j = 1009: u = 0 + 1009*2 = 2018, B = 1162450, arrivals 106/68. -/
theorem cell0_arrivals :
    iter 106 1162450 = 1 ∧ iter 68 10462049 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1162450 ↔ P 10462049 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 105, value 2. -/
theorem cell0_meet : iter 105 1162450 = iter 105 10462049 := by
  decide +kernel
/-- Cell 1 at j = 1009: u = 1 + 1009*4 = 4037, B = 2325394, arrivals 107/69. -/
theorem cell1_arrivals :
    iter 107 2325394 = 1 ∧ iter 69 20928545 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2325394 ↔ P 20928545 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 106, value 2. -/
theorem cell1_meet : iter 106 2325394 = iter 106 20928545 := by
  decide +kernel
/-- Cell 2 at j = 1009: u = 7 + 1009*8 = 8079, B = 4653586, arrivals 73/108. -/
theorem cell2_arrivals :
    iter 73 4653586 = 1 ∧ iter 108 41882273 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4653586 ↔ P 41882273 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4653586 ≠ iter k 41882273 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1009: u = 11 + 1009*16 = 16155, B = 9305362, arrivals 147/136. -/
theorem cell3_arrivals :
    iter 147 9305362 = 1 ∧ iter 136 83748257 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9305362 ↔ P 83748257 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9305362 ≠ iter k 83748257 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1009: u = 19 + 1009*32 = 32307, B = 18608914, arrivals 167/75. -/
theorem cell4_arrivals :
    iter 167 18608914 = 1 ∧ iter 75 167480225 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18608914 ↔ P 167480225 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 166, value 2. -/
theorem cell4_meet : iter 166 18608914 = iter 166 167480225 := by
  decide +kernel
/-- Cell 5 at j = 1009: u = 3 + 1009*64 = 64579, B = 37197586, arrivals 149/76. -/
theorem cell5_arrivals :
    iter 149 37197586 = 1 ∧ iter 76 334778273 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37197586 ↔ P 334778273 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 37197586 ≠ iter k 334778273 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1009: u = 99 + 1009*128 = 129251, B = 74448658, arrivals 112/196. -/
theorem cell6_arrivals :
    iter 112 74448658 = 1 ∧ iter 196 670037921 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74448658 ↔ P 670037921 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 195, value 2. -/
theorem cell6_meet : iter 195 74448658 = iter 195 670037921 := by
  decide +kernel
/-- Cell 7 at j = 1009: u = 35 + 1009*256 = 258339, B = 148803346, arrivals 75/75. -/
theorem cell7_arrivals :
    iter 75 148803346 = 1 ∧ iter 75 1339230113 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148803346 ↔ P 1339230113 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 22345706. -/
theorem cell7_meet : iter 17 148803346 = iter 17 1339230113 := by
  decide +kernel
/-- Cell 8 at j = 1009: u = 419 + 1009*512 = 517027, B = 297807634, arrivals 152/152. -/
theorem cell8_arrivals :
    iter 152 297807634 = 1 ∧ iter 152 2680268705 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297807634 ↔ P 2680268705 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 25155893. -/
theorem cell8_meet : iter 21 297807634 = iter 21 2680268705 := by
  decide +kernel
/-- Cell 9 at j = 1009: u = 675 + 1009*1024 = 1033891, B = 595521298, arrivals 115/115. -/
theorem cell9_arrivals :
    iter 115 595521298 = 1 ∧ iter 115 5359691681 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 595521298 ↔ P 5359691681 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 25151924. -/
theorem cell9_meet : iter 22 595521298 = iter 22 5359691681 := by
  decide +kernel
/-- Cell 10 at j = 1009: u = 163 + 1009*2048 = 2066595, B = 1190358802, arrivals 154/181. -/
theorem cell10_arrivals :
    iter 154 1190358802 = 1 ∧ iter 181 10713229217 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1190358802 ↔ P 10713229217 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1190358802 ≠ iter k 10713229217 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1009: u = 1187 + 1009*4096 = 4134051, B = 2381213458, arrivals 220/144. -/
theorem cell11_arrivals :
    iter 220 2381213458 = 1 ∧ iter 144 21430921121 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2381213458 ↔ P 21430921121 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 219, value 2. -/
theorem cell11_meet : iter 219 2381213458 = iter 219 21430921121 := by
  decide +kernel
/-- Cell 12 at j = 1009: u = 7331 + 1009*8192 = 8273059, B = 4765282066, arrivals 145/202. -/
theorem cell12_arrivals :
    iter 145 4765282066 = 1 ∧ iter 202 42887538593 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4765282066 ↔ P 42887538593 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4765282066 ≠ iter k 42887538593 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1009: u = 3235 + 1009*16384 = 16534691, B = 9523982098, arrivals 146/260. -/
theorem cell13_arrivals :
    iter 146 9523982098 = 1 ∧ iter 260 85715838881 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9523982098 ↔ P 85715838881 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 259, value 2. -/
theorem cell13_meet : iter 259 9523982098 = iter 259 85715838881 := by
  decide +kernel
/-- Cell 14 at j = 1009: u = 11427 + 1009*32768 = 33074339, B = 19050819346, arrivals 204/261. -/
theorem cell14_arrivals :
    iter 204 19050819346 = 1 ∧ iter 261 171457374113 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19050819346 ↔ P 171457374113 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 19050819346 ≠ iter k 171457374113 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1009: u = 27811 + 1009*131072 = 132279459, B = 76192968466, arrivals 149/217. -/
theorem cell16_arrivals :
    iter 149 76192968466 = 1 ∧ iter 217 685736716193 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76192968466 ↔ P 685736716193 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 216, value 2. -/
theorem cell16_meet : iter 216 76192968466 = iter 216 685736716193 := by
  decide +kernel
/-- Cell 17 at j = 1009: u = 224419 + 1009*262144 = 264727715, B = 152483163922, arrivals 207/207. -/
theorem cell17_arrivals :
    iter 207 152483163922 = 1 ∧ iter 207 1372348475297 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152483163922 ↔ P 1372348475297 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 36, value 10613036. -/
theorem cell17_meet : iter 36 152483163922 = iter 36 1372348475297 := by
  decide +kernel
/-- Cell 18 at j = 1009: u = 93347 + 1009*524288 = 529099939, B = 304761564946, arrivals 151/208. -/
theorem cell18_arrivals :
    iter 151 304761564946 = 1 ∧ iter 208 2742854084513 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304761564946 ↔ P 2742854084513 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 304761564946 ≠ iter k 2742854084513 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1009: u = 409824419 + 1009*452984832 = 457471519907, B = 263503595466514, arrivals 148/148. -/
theorem cell28_arrivals :
    iter 148 263503595466514 = 1 ∧ iter 148 2371532359198625 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263503595466514 ↔ P 2371532359198625 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 71, value 620380673. -/
theorem cell28_meet : iter 71 263503595466514 = iter 71 2371532359198625 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1009: [2, 3, 5, 10, 12, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4653586 ≠ iter k 41882273 ∧
    iter k 9305362 ≠ iter k 83748257 ∧
    iter k 37197586 ≠ iter k 334778273 ∧
    iter k 1190358802 ≠ iter k 10713229217 ∧
    iter k 4765282066 ≠ iter k 42887538593 ∧
    iter k 19050819346 ≠ iter k 171457374113 ∧
    iter k 304761564946 ≠ iter k 2742854084513 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1009
