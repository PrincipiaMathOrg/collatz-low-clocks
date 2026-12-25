set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2400.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2400, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2400 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2400.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2400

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










/-- Cell 0 at j = 2400: u = 0 + 2400*2 = 4800, B = 2764882, arrivals 93/85. -/
theorem cell0_arrivals :
    iter 93 2764882 = 1 ∧ iter 85 24883937 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2764882 ↔ P 24883937 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 92, value 2. -/
theorem cell0_meet : iter 92 2764882 = iter 92 24883937 := by
  decide +kernel
/-- Cell 1 at j = 2400: u = 1 + 2400*4 = 9601, B = 5530258, arrivals 59/132. -/
theorem cell1_arrivals :
    iter 59 5530258 = 1 ∧ iter 132 49772321 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5530258 ↔ P 49772321 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5530258 ≠ iter k 49772321 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2400: u = 7 + 2400*8 = 19207, B = 11063314, arrivals 125/114. -/
theorem cell2_arrivals :
    iter 125 11063314 = 1 ∧ iter 114 99569825 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11063314 ↔ P 99569825 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11063314 ≠ iter k 99569825 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2400: u = 11 + 2400*16 = 38411, B = 22124818, arrivals 115/153. -/
theorem cell3_arrivals :
    iter 115 22124818 = 1 ∧ iter 153 199123361 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22124818 ↔ P 199123361 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 152, value 2. -/
theorem cell3_meet : iter 152 22124818 = iter 152 199123361 := by
  decide +kernel
/-- Cell 4 at j = 2400: u = 19 + 2400*32 = 76819, B = 44247826, arrivals 192/97. -/
theorem cell4_arrivals :
    iter 192 44247826 = 1 ∧ iter 97 398230433 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44247826 ↔ P 398230433 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 44247826 ≠ iter k 398230433 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2400: u = 3 + 2400*64 = 153603, B = 88475410, arrivals 98/98. -/
theorem cell5_arrivals :
    iter 98 88475410 = 1 ∧ iter 98 796278689 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88475410 ↔ P 796278689 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 14947085. -/
theorem cell5_meet : iter 20 88475410 = iter 20 796278689 := by
  decide +kernel
/-- Cell 6 at j = 2400: u = 99 + 2400*128 = 307299, B = 177004306, arrivals 118/137. -/
theorem cell6_arrivals :
    iter 118 177004306 = 1 ∧ iter 137 1593038753 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177004306 ↔ P 1593038753 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 177004306 ≠ iter k 1593038753 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2400: u = 35 + 2400*256 = 614435, B = 353914642, arrivals 100/100. -/
theorem cell7_arrivals :
    iter 100 353914642 = 1 ∧ iter 100 3185231777 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 353914642 ↔ P 3185231777 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 35431427. -/
theorem cell7_meet : iter 16 353914642 = iter 16 3185231777 := by
  decide +kernel
/-- Cell 8 at j = 2400: u = 419 + 2400*512 = 1229219, B = 708030226, arrivals 66/66. -/
theorem cell8_arrivals :
    iter 66 708030226 = 1 ∧ iter 66 6372272033 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 708030226 ↔ P 6372272033 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 53162228. -/
theorem cell8_meet : iter 18 708030226 = iter 18 6372272033 := by
  decide +kernel
/-- Cell 9 at j = 2400: u = 675 + 2400*1024 = 2458275, B = 1415966482, arrivals 148/148. -/
theorem cell9_arrivals :
    iter 148 1415966482 = 1 ∧ iter 148 12743698337 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1415966482 ↔ P 12743698337 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 43, value 1683875. -/
theorem cell9_meet : iter 43 1415966482 = iter 43 12743698337 := by
  decide +kernel
/-- Cell 10 at j = 2400: u = 163 + 2400*2048 = 4915363, B = 2831249170, arrivals 68/198. -/
theorem cell10_arrivals :
    iter 68 2831249170 = 1 ∧ iter 198 25481242529 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2831249170 ↔ P 25481242529 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 197, value 2. -/
theorem cell10_meet : iter 197 2831249170 = iter 197 25481242529 := by
  decide +kernel
/-- Cell 11 at j = 2400: u = 1187 + 2400*4096 = 9831587, B = 5662994194, arrivals 134/118. -/
theorem cell11_arrivals :
    iter 134 5662994194 = 1 ∧ iter 118 50966947745 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5662994194 ↔ P 50966947745 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 133, value 2. -/
theorem cell11_meet : iter 133 5662994194 = iter 133 50966947745 := by
  decide +kernel
/-- Cell 12 at j = 2400: u = 7331 + 2400*8192 = 19668131, B = 11328843538, arrivals 105/162. -/
theorem cell12_arrivals :
    iter 105 11328843538 = 1 ∧ iter 162 101959591841 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11328843538 ↔ P 101959591841 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11328843538 ≠ iter k 101959591841 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2400: u = 3235 + 2400*16384 = 39324835, B = 22651105042, arrivals 120/144. -/
theorem cell13_arrivals :
    iter 120 22651105042 = 1 ∧ iter 144 203859945377 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22651105042 ↔ P 203859945377 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 143, value 2. -/
theorem cell13_meet : iter 143 22651105042 = iter 143 203859945377 := by
  decide +kernel
/-- Cell 14 at j = 2400: u = 11427 + 2400*32768 = 78654627, B = 45305065234, arrivals 121/121. -/
theorem cell14_arrivals :
    iter 121 45305065234 = 1 ∧ iter 121 407745587105 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45305065234 ↔ P 407745587105 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 67, value 1706627. -/
theorem cell14_meet : iter 67 45305065234 = iter 67 407745587105 := by
  decide +kernel
/-- Cell 16 at j = 2400: u = 27811 + 2400*131072 = 314600611, B = 181209952018, arrivals 123/123. -/
theorem cell16_arrivals :
    iter 123 181209952018 = 1 ∧ iter 123 1630889568161 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181209952018 ↔ P 1630889568161 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 69, value 5119589. -/
theorem cell16_meet : iter 69 181209952018 = iter 69 1630889568161 := by
  decide +kernel
/-- Cell 17 at j = 2400: u = 224419 + 2400*262144 = 629370019, B = 362517131026, arrivals 167/167. -/
theorem cell17_arrivals :
    iter 167 362517131026 = 1 ∧ iter 167 3262654179233 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 362517131026 ↔ P 3262654179233 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 123, value 13007. -/
theorem cell17_meet : iter 123 362517131026 = iter 123 3262654179233 := by
  decide +kernel
/-- Cell 18 at j = 2400: u = 93347 + 2400*524288 = 1258384547, B = 724829499154, arrivals 103/103. -/
theorem cell18_arrivals :
    iter 103 724829499154 = 1 ∧ iter 103 6523465492385 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 724829499154 ↔ P 6523465492385 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 61, value 7191200. -/
theorem cell18_meet : iter 61 724829499154 = iter 61 6523465492385 := by
  decide +kernel
/-- Cell 28 at j = 2400: u = 409824419 + 2400*452984832 = 1087573421219, B = 626442290622226, arrivals 238/238. -/
theorem cell28_arrivals :
    iter 238 626442290622226 = 1 ∧ iter 238 5637980615600033 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 626442290622226 ↔ P 5637980615600033 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 57, value 11049024557. -/
theorem cell28_meet : iter 57 626442290622226 = iter 57 5637980615600033 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2400: [1, 2, 4, 6, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5530258 ≠ iter k 49772321 ∧
    iter k 11063314 ≠ iter k 99569825 ∧
    iter k 44247826 ≠ iter k 398230433 ∧
    iter k 177004306 ≠ iter k 1593038753 ∧
    iter k 11328843538 ≠ iter k 101959591841 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ2400
