set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3784.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3784, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3784 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3784.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3784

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










/-- Cell 0 at j = 3784: u = 0 + 3784*2 = 7568, B = 4359250, arrivals 100/81. -/
theorem cell0_arrivals :
    iter 100 4359250 = 1 ∧ iter 81 39233249 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4359250 ↔ P 39233249 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4359250 ≠ iter k 39233249 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3784: u = 1 + 3784*4 = 15137, B = 8718994, arrivals 101/101. -/
theorem cell1_arrivals :
    iter 101 8718994 = 1 ∧ iter 101 78470945 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8718994 ↔ P 78470945 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 19, value 327332. -/
theorem cell1_meet : iter 19 8718994 = iter 19 78470945 := by
  decide +kernel
/-- Cell 2 at j = 3784: u = 7 + 3784*8 = 30279, B = 17440786, arrivals 102/224. -/
theorem cell2_arrivals :
    iter 102 17440786 = 1 ∧ iter 224 156967073 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17440786 ↔ P 156967073 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 223, value 2. -/
theorem cell2_meet : iter 223 17440786 = iter 223 156967073 := by
  decide +kernel
/-- Cell 3 at j = 3784: u = 11 + 3784*16 = 60555, B = 34879762, arrivals 149/76. -/
theorem cell3_arrivals :
    iter 149 34879762 = 1 ∧ iter 76 313917857 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34879762 ↔ P 313917857 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34879762 ≠ iter k 313917857 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3784: u = 19 + 3784*32 = 121107, B = 69757714, arrivals 142/142. -/
theorem cell4_arrivals :
    iter 142 69757714 = 1 ∧ iter 142 627819425 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69757714 ↔ P 627819425 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 26, value 1657253. -/
theorem cell4_meet : iter 26 69757714 = iter 26 627819425 := by
  decide +kernel
/-- Cell 5 at j = 3784: u = 3 + 3784*64 = 242179, B = 139495186, arrivals 105/105. -/
theorem cell5_arrivals :
    iter 105 139495186 = 1 ∧ iter 105 1255456673 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139495186 ↔ P 1255456673 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 95, value 11. -/
theorem cell5_meet : iter 95 139495186 = iter 95 1255456673 := by
  decide +kernel
/-- Cell 6 at j = 3784: u = 99 + 3784*128 = 484451, B = 279043858, arrivals 106/152. -/
theorem cell6_arrivals :
    iter 106 279043858 = 1 ∧ iter 152 2511394721 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279043858 ↔ P 2511394721 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 151, value 2. -/
theorem cell6_meet : iter 151 279043858 = iter 151 2511394721 := by
  decide +kernel
/-- Cell 7 at j = 3784: u = 35 + 3784*256 = 968739, B = 557993746, arrivals 107/107. -/
theorem cell7_arrivals :
    iter 107 557993746 = 1 ∧ iter 107 5021943713 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 557993746 ↔ P 5021943713 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 55862381. -/
theorem cell7_meet : iter 16 557993746 = iter 16 5021943713 := by
  decide +kernel
/-- Cell 8 at j = 3784: u = 419 + 3784*512 = 1937827, B = 1116188434, arrivals 108/108. -/
theorem cell8_arrivals :
    iter 108 1116188434 = 1 ∧ iter 108 10045695905 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1116188434 ↔ P 10045695905 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 83808659. -/
theorem cell8_meet : iter 18 1116188434 = iter 18 10045695905 := by
  decide +kernel
/-- Cell 9 at j = 3784: u = 675 + 3784*1024 = 3875491, B = 2232282898, arrivals 147/147. -/
theorem cell9_arrivals :
    iter 147 2232282898 = 1 ∧ iter 147 20090546081 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2232282898 ↔ P 20090546081 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 141, value 20. -/
theorem cell9_meet : iter 141 2232282898 = iter 141 20090546081 := by
  decide +kernel
/-- Cell 10 at j = 3784: u = 163 + 3784*2048 = 7749795, B = 4463882002, arrivals 148/232. -/
theorem cell10_arrivals :
    iter 148 4463882002 = 1 ∧ iter 232 40174938017 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4463882002 ↔ P 40174938017 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 231, value 2. -/
theorem cell10_meet : iter 231 4463882002 = iter 231 40174938017 := by
  decide +kernel
/-- Cell 11 at j = 3784: u = 1187 + 3784*4096 = 15500451, B = 8928259858, arrivals 111/149. -/
theorem cell11_arrivals :
    iter 111 8928259858 = 1 ∧ iter 149 80354338721 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8928259858 ↔ P 80354338721 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 148, value 2. -/
theorem cell11_meet : iter 148 8928259858 = iter 148 80354338721 := by
  decide +kernel
/-- Cell 12 at j = 3784: u = 7331 + 3784*8192 = 31005859, B = 17859374866, arrivals 112/112. -/
theorem cell12_arrivals :
    iter 112 17859374866 = 1 ∧ iter 112 160734373793 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17859374866 ↔ P 160734373793 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 50, value 165926. -/
theorem cell12_meet : iter 50 17859374866 = iter 50 160734373793 := by
  decide +kernel
/-- Cell 13 at j = 3784: u = 3235 + 3784*16384 = 62000291, B = 35712167698, arrivals 151/273. -/
theorem cell13_arrivals :
    iter 151 35712167698 = 1 ∧ iter 273 321409509281 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35712167698 ↔ P 321409509281 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 272, value 2. -/
theorem cell13_meet : iter 272 35712167698 = iter 272 321409509281 := by
  decide +kernel
/-- Cell 14 at j = 3784: u = 11427 + 3784*32768 = 124005539, B = 71427190546, arrivals 133/114. -/
theorem cell14_arrivals :
    iter 133 71427190546 = 1 ∧ iter 114 642844714913 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71427190546 ↔ P 642844714913 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 71427190546 ≠ iter k 642844714913 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3784: u = 27811 + 3784*131072 = 496004259, B = 285698453266, arrivals 276/238. -/
theorem cell16_arrivals :
    iter 276 285698453266 = 1 ∧ iter 238 2571286079393 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285698453266 ↔ P 2571286079393 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 275, value 2. -/
theorem cell16_meet : iter 275 285698453266 = iter 275 2571286079393 := by
  decide +kernel
/-- Cell 17 at j = 3784: u = 224419 + 3784*262144 = 992177315, B = 571494133522, arrivals 193/239. -/
theorem cell17_arrivals :
    iter 193 571494133522 = 1 ∧ iter 239 5143447201697 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 571494133522 ↔ P 5143447201697 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 238, value 2. -/
theorem cell17_meet : iter 238 571494133522 = iter 238 5143447201697 := by
  decide +kernel
/-- Cell 18 at j = 3784: u = 93347 + 3784*524288 = 1983999139, B = 1142783504146, arrivals 213/213. -/
theorem cell18_arrivals :
    iter 213 1142783504146 = 1 ∧ iter 213 10285051537313 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1142783504146 ↔ P 10285051537313 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 68, value 2391572. -/
theorem cell18_meet : iter 68 1142783504146 = iter 68 10285051537313 := by
  decide +kernel
/-- Cell 28 at j = 3784: u = 409824419 + 3784*452984832 = 1714504428707, B = 987554550935314, arrivals 172/172. -/
theorem cell28_arrivals :
    iter 172 987554550935314 = 1 ∧ iter 172 8887990958417825 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 987554550935314 ↔ P 8887990958417825 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 309308126645. -/
theorem cell28_meet : iter 37 987554550935314 = iter 37 8887990958417825 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3784: [0, 3, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4359250 ≠ iter k 39233249 ∧
    iter k 34879762 ≠ iter k 313917857 ∧
    iter k 71427190546 ≠ iter k 642844714913 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3784
