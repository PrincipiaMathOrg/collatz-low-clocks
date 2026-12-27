set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1346.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1346, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1346 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1346.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1346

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










/-- Cell 0 at j = 1346: u = 0 + 1346*2 = 2692, B = 1550674, arrivals 187/127. -/
theorem cell0_arrivals :
    iter 187 1550674 = 1 ∧ iter 127 13956065 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1550674 ↔ P 13956065 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 186, value 2. -/
theorem cell0_meet : iter 186 1550674 = iter 186 13956065 := by
  decide +kernel
/-- Cell 1 at j = 1346: u = 1 + 1346*4 = 5385, B = 3101842, arrivals 74/74. -/
theorem cell1_arrivals :
    iter 74 3101842 = 1 ∧ iter 74 27916577 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3101842 ↔ P 27916577 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 21, value 786044. -/
theorem cell1_meet : iter 21 3101842 = iter 21 27916577 := by
  decide +kernel
/-- Cell 2 at j = 1346: u = 7 + 1346*8 = 10775, B = 6206482, arrivals 129/110. -/
theorem cell2_arrivals :
    iter 129 6206482 = 1 ∧ iter 110 55858337 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6206482 ↔ P 55858337 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6206482 ≠ iter k 55858337 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1346: u = 11 + 1346*16 = 21547, B = 12411154, arrivals 138/138. -/
theorem cell3_arrivals :
    iter 138 12411154 = 1 ∧ iter 138 111700385 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12411154 ↔ P 111700385 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 41, value 1594019. -/
theorem cell3_meet : iter 41 12411154 = iter 41 111700385 := by
  decide +kernel
/-- Cell 4 at j = 1346: u = 19 + 1346*32 = 43091, B = 24820498, arrivals 139/150. -/
theorem cell4_arrivals :
    iter 139 24820498 = 1 ∧ iter 150 223384481 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24820498 ↔ P 223384481 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 24820498 ≠ iter k 223384481 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1346: u = 3 + 1346*64 = 86147, B = 49620754, arrivals 170/170. -/
theorem cell5_arrivals :
    iter 170 49620754 = 1 ∧ iter 170 446586785 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49620754 ↔ P 446586785 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 46, value 66386. -/
theorem cell5_meet : iter 46 49620754 = iter 46 446586785 := by
  decide +kernel
/-- Cell 6 at j = 1346: u = 99 + 1346*128 = 172387, B = 99294994, arrivals 141/114. -/
theorem cell6_arrivals :
    iter 141 99294994 = 1 ∧ iter 114 893654945 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99294994 ↔ P 893654945 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 99294994 ≠ iter k 893654945 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1346: u = 35 + 1346*256 = 344611, B = 198496018, arrivals 218/153. -/
theorem cell7_arrivals :
    iter 218 198496018 = 1 ∧ iter 153 1786464161 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198496018 ↔ P 1786464161 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 198496018 ≠ iter k 1786464161 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1346: u = 419 + 1346*512 = 689571, B = 397192978, arrivals 154/135. -/
theorem cell8_arrivals :
    iter 154 397192978 = 1 ∧ iter 135 3574736801 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 397192978 ↔ P 3574736801 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 397192978 ≠ iter k 3574736801 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1346: u = 675 + 1346*1024 = 1378979, B = 794291986, arrivals 117/117. -/
theorem cell9_arrivals :
    iter 117 794291986 = 1 ∧ iter 117 7148627873 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 794291986 ↔ P 7148627873 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 41, value 11334908. -/
theorem cell9_meet : iter 41 794291986 = iter 41 7148627873 := by
  decide +kernel
/-- Cell 10 at j = 1346: u = 163 + 1346*2048 = 2756771, B = 1587900178, arrivals 156/148. -/
theorem cell10_arrivals :
    iter 156 1587900178 = 1 ∧ iter 148 14291101601 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1587900178 ↔ P 14291101601 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 155, value 2. -/
theorem cell10_meet : iter 155 1587900178 = iter 155 14291101601 := by
  decide +kernel
/-- Cell 11 at j = 1346: u = 1187 + 1346*4096 = 5514403, B = 3176296210, arrivals 138/268. -/
theorem cell11_arrivals :
    iter 138 3176296210 = 1 ∧ iter 268 28586665889 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3176296210 ↔ P 28586665889 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 267, value 2. -/
theorem cell11_meet : iter 267 3176296210 = iter 267 28586665889 := by
  decide +kernel
/-- Cell 12 at j = 1346: u = 7331 + 1346*8192 = 11033763, B = 6355447570, arrivals 120/120. -/
theorem cell12_arrivals :
    iter 120 6355447570 = 1 ∧ iter 120 57199028129 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6355447570 ↔ P 57199028129 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 43, value 22673783. -/
theorem cell12_meet : iter 43 6355447570 = iter 43 57199028129 := by
  decide +kernel
/-- Cell 13 at j = 1346: u = 3235 + 1346*16384 = 22056099, B = 12704313106, arrivals 205/148. -/
theorem cell13_arrivals :
    iter 205 12704313106 = 1 ∧ iter 148 114338817953 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12704313106 ↔ P 114338817953 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 12704313106 ≠ iter k 114338817953 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1346: u = 11427 + 1346*32768 = 44117155, B = 25411481362, arrivals 87/87. -/
theorem cell14_arrivals :
    iter 87 25411481362 = 1 ∧ iter 87 228703332257 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25411481362 ↔ P 228703332257 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 48, value 2833076. -/
theorem cell14_meet : iter 48 25411481362 = iter 48 228703332257 := by
  decide +kernel
/-- Cell 16 at j = 1346: u = 27811 + 1346*131072 = 176450723, B = 101635616530, arrivals 208/89. -/
theorem cell16_arrivals :
    iter 208 101635616530 = 1 ∧ iter 89 914720548769 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101635616530 ↔ P 914720548769 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 101635616530 ≠ iter k 914720548769 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1346: u = 224419 + 1346*262144 = 353070243, B = 203368460050, arrivals 125/182. -/
theorem cell17_arrivals :
    iter 125 203368460050 = 1 ∧ iter 182 1830316140449 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203368460050 ↔ P 1830316140449 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 203368460050 ≠ iter k 1830316140449 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1346: u = 93347 + 1346*524288 = 705784995, B = 406532157202, arrivals 183/183. -/
theorem cell18_arrivals :
    iter 183 406532157202 = 1 ∧ iter 183 3658789414817 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 406532157202 ↔ P 3658789414817 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 53, value 114724919. -/
theorem cell18_meet : iter 53 406532157202 = iter 53 3658789414817 := by
  decide +kernel
/-- Cell 28 at j = 1346: u = 409824419 + 1346*452984832 = 610127408291, B = 351433387175698, arrivals 215/234. -/
theorem cell28_arrivals :
    iter 215 351433387175698 = 1 ∧ iter 234 3162900484581281 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 351433387175698 ↔ P 3162900484581281 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 351433387175698 ≠ iter k 3162900484581281 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1346: [2, 4, 6, 7, 8, 13, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6206482 ≠ iter k 55858337 ∧
    iter k 24820498 ≠ iter k 223384481 ∧
    iter k 99294994 ≠ iter k 893654945 ∧
    iter k 198496018 ≠ iter k 1786464161 ∧
    iter k 397192978 ≠ iter k 3574736801 ∧
    iter k 12704313106 ≠ iter k 114338817953 ∧
    iter k 101635616530 ≠ iter k 914720548769 ∧
    iter k 203368460050 ≠ iter k 1830316140449 ∧
    iter k 351433387175698 ≠ iter k 3162900484581281 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1346
