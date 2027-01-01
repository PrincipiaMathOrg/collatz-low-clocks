set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3075.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3075, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3075 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3075.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3075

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










/-- Cell 0 at j = 3075: u = 0 + 3075*2 = 6150, B = 3542482, arrivals 144/98. -/
theorem cell0_arrivals :
    iter 144 3542482 = 1 ∧ iter 98 31882337 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3542482 ↔ P 31882337 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 143, value 2. -/
theorem cell0_meet : iter 143 3542482 = iter 143 31882337 := by
  decide +kernel
/-- Cell 1 at j = 3075: u = 1 + 3075*4 = 12301, B = 7085458, arrivals 99/69. -/
theorem cell1_arrivals :
    iter 99 7085458 = 1 ∧ iter 69 63769121 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7085458 ↔ P 63769121 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 98, value 2. -/
theorem cell1_meet : iter 98 7085458 = iter 98 63769121 := by
  decide +kernel
/-- Cell 2 at j = 3075: u = 7 + 3075*8 = 24607, B = 14173714, arrivals 146/146. -/
theorem cell2_arrivals :
    iter 146 14173714 = 1 ∧ iter 146 127563425 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14173714 ↔ P 127563425 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 53, value 1334. -/
theorem cell2_meet : iter 53 14173714 = iter 53 127563425 := by
  decide +kernel
/-- Cell 3 at j = 3075: u = 11 + 3075*16 = 49211, B = 28345618, arrivals 147/147. -/
theorem cell3_arrivals :
    iter 147 28345618 = 1 ∧ iter 147 255110561 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28345618 ↔ P 255110561 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 44, value 50564. -/
theorem cell3_meet : iter 44 28345618 = iter 44 255110561 := by
  decide +kernel
/-- Cell 4 at j = 3075: u = 19 + 3075*32 = 98419, B = 56689426, arrivals 102/170. -/
theorem cell4_arrivals :
    iter 102 56689426 = 1 ∧ iter 170 510204833 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56689426 ↔ P 510204833 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 169, value 2. -/
theorem cell4_meet : iter 169 56689426 = iter 169 510204833 := by
  decide +kernel
/-- Cell 5 at j = 3075: u = 3 + 3075*64 = 196803, B = 113358610, arrivals 103/195. -/
theorem cell5_arrivals :
    iter 103 113358610 = 1 ∧ iter 195 1020227489 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113358610 ↔ P 1020227489 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 194, value 2. -/
theorem cell5_meet : iter 194 113358610 = iter 194 1020227489 := by
  decide +kernel
/-- Cell 6 at j = 3075: u = 99 + 3075*128 = 393699, B = 226770706, arrivals 177/177. -/
theorem cell6_arrivals :
    iter 177 226770706 = 1 ∧ iter 177 2040936353 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226770706 ↔ P 2040936353 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 74, value 16220. -/
theorem cell6_meet : iter 74 226770706 = iter 74 2040936353 := by
  decide +kernel
/-- Cell 7 at j = 3075: u = 35 + 3075*256 = 787235, B = 453447442, arrivals 197/197. -/
theorem cell7_arrivals :
    iter 197 453447442 = 1 ∧ iter 197 4081026977 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 453447442 ↔ P 4081026977 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 84, value 23087. -/
theorem cell7_meet : iter 84 453447442 = iter 84 4081026977 := by
  decide +kernel
/-- Cell 8 at j = 3075: u = 419 + 3075*512 = 1574819, B = 907095826, arrivals 179/217. -/
theorem cell8_arrivals :
    iter 179 907095826 = 1 ∧ iter 217 8163862433 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 907095826 ↔ P 8163862433 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 216, value 2. -/
theorem cell8_meet : iter 216 907095826 = iter 216 8163862433 := by
  decide +kernel
/-- Cell 9 at j = 3075: u = 675 + 3075*1024 = 3149475, B = 1814097682, arrivals 126/134. -/
theorem cell9_arrivals :
    iter 126 1814097682 = 1 ∧ iter 134 16326879137 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1814097682 ↔ P 16326879137 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 133, value 2. -/
theorem cell9_meet : iter 133 1814097682 = iter 133 16326879137 := by
  decide +kernel
/-- Cell 10 at j = 3075: u = 163 + 3075*2048 = 6297763, B = 3627511570, arrivals 78/181. -/
theorem cell10_arrivals :
    iter 78 3627511570 = 1 ∧ iter 181 32647604129 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3627511570 ↔ P 32647604129 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3627511570 ≠ iter k 32647604129 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3075: u = 1187 + 3075*4096 = 12596387, B = 7255518994, arrivals 182/201. -/
theorem cell11_arrivals :
    iter 182 7255518994 = 1 ∧ iter 201 65299670945 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7255518994 ↔ P 65299670945 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7255518994 ≠ iter k 65299670945 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3075: u = 7331 + 3075*8192 = 25197731, B = 14513893138, arrivals 126/126. -/
theorem cell12_arrivals :
    iter 126 14513893138 = 1 ∧ iter 126 130625038241 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14513893138 ↔ P 130625038241 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 35, value 54550082. -/
theorem cell12_meet : iter 35 14513893138 = iter 35 130625038241 := by
  decide +kernel
/-- Cell 13 at j = 3075: u = 3235 + 3075*16384 = 50384035, B = 29021204242, arrivals 211/203. -/
theorem cell13_arrivals :
    iter 211 29021204242 = 1 ∧ iter 203 261190838177 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29021204242 ↔ P 261190838177 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 210, value 2. -/
theorem cell13_meet : iter 210 29021204242 = iter 210 261190838177 := by
  decide +kernel
/-- Cell 14 at j = 3075: u = 11427 + 3075*32768 = 100773027, B = 58045263634, arrivals 120/185. -/
theorem cell14_arrivals :
    iter 120 58045263634 = 1 ∧ iter 185 522407372705 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58045263634 ↔ P 522407372705 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 58045263634 ≠ iter k 522407372705 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3075: u = 27811 + 3075*131072 = 403074211, B = 232170745618, arrivals 187/282. -/
theorem cell16_arrivals :
    iter 187 232170745618 = 1 ∧ iter 282 2089536710561 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232170745618 ↔ P 2089536710561 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 232170745618 ≠ iter k 2089536710561 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3075: u = 224419 + 3075*262144 = 806317219, B = 464438718226, arrivals 226/226. -/
theorem cell17_arrivals :
    iter 226 464438718226 = 1 ∧ iter 226 4179948464033 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 464438718226 ↔ P 4179948464033 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 137, value 2225. -/
theorem cell17_meet : iter 137 464438718226 = iter 137 4179948464033 := by
  decide +kernel
/-- Cell 18 at j = 3075: u = 93347 + 3075*524288 = 1612278947, B = 928672673554, arrivals 170/208. -/
theorem cell18_arrivals :
    iter 170 928672673554 = 1 ∧ iter 208 8358054061985 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 928672673554 ↔ P 8358054061985 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 207, value 2. -/
theorem cell18_meet : iter 207 928672673554 = iter 207 8358054061985 := by
  decide +kernel
/-- Cell 28 at j = 3075: u = 409824419 + 3075*452984832 = 1393338182819, B = 802562793303826, arrivals 221/221. -/
theorem cell28_arrivals :
    iter 221 802562793303826 = 1 ∧ iter 221 7223065139734433 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 802562793303826 ↔ P 7223065139734433 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 47, value 19883568062. -/
theorem cell28_meet : iter 47 802562793303826 = iter 47 7223065139734433 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3075: [10, 11, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3627511570 ≠ iter k 32647604129 ∧
    iter k 7255518994 ≠ iter k 65299670945 ∧
    iter k 58045263634 ≠ iter k 522407372705 ∧
    iter k 232170745618 ≠ iter k 2089536710561 :=
  ⟨cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3075
