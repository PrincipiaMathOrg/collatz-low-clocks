set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1204.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1204, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1204 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1204.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1204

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










/-- Cell 0 at j = 1204: u = 0 + 1204*2 = 2408, B = 1387090, arrivals 57/122. -/
theorem cell0_arrivals :
    iter 57 1387090 = 1 ∧ iter 122 12483809 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1387090 ↔ P 12483809 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1387090 ≠ iter k 12483809 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1204: u = 1 + 1204*4 = 4817, B = 2774674, arrivals 74/131. -/
theorem cell1_arrivals :
    iter 74 2774674 = 1 ∧ iter 131 24972065 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2774674 ↔ P 24972065 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2774674 ≠ iter k 24972065 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1204: u = 7 + 1204*8 = 9639, B = 5552146, arrivals 56/140. -/
theorem cell2_arrivals :
    iter 56 5552146 = 1 ∧ iter 140 49969313 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5552146 ↔ P 49969313 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 139, value 2. -/
theorem cell2_meet : iter 139 5552146 = iter 139 49969313 := by
  decide +kernel
/-- Cell 3 at j = 1204: u = 11 + 1204*16 = 19275, B = 11102482, arrivals 244/125. -/
theorem cell3_arrivals :
    iter 244 11102482 = 1 ∧ iter 125 99922337 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11102482 ↔ P 99922337 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 11102482 ≠ iter k 99922337 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1204: u = 19 + 1204*32 = 38547, B = 22203154, arrivals 61/77. -/
theorem cell4_arrivals :
    iter 61 22203154 = 1 ∧ iter 77 199828385 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22203154 ↔ P 199828385 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 76, value 2. -/
theorem cell4_meet : iter 76 22203154 = iter 76 199828385 := by
  decide +kernel
/-- Cell 5 at j = 1204: u = 3 + 1204*64 = 77059, B = 44386066, arrivals 97/111. -/
theorem cell5_arrivals :
    iter 97 44386066 = 1 ∧ iter 111 399474593 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44386066 ↔ P 399474593 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 110, value 2. -/
theorem cell5_meet : iter 110 44386066 = iter 110 399474593 := by
  decide +kernel
/-- Cell 6 at j = 1204: u = 99 + 1204*128 = 154211, B = 88825618, arrivals 201/112. -/
theorem cell6_arrivals :
    iter 201 88825618 = 1 ∧ iter 112 799430561 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88825618 ↔ P 799430561 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 88825618 ≠ iter k 799430561 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1204: u = 35 + 1204*256 = 308259, B = 177557266, arrivals 113/113. -/
theorem cell7_arrivals :
    iter 113 177557266 = 1 ∧ iter 113 1598015393 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177557266 ↔ P 1598015393 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 17775776. -/
theorem cell7_meet : iter 16 177557266 = iter 16 1598015393 := by
  decide +kernel
/-- Cell 8 at j = 1204: u = 419 + 1204*512 = 616867, B = 355315474, arrivals 114/138. -/
theorem cell8_arrivals :
    iter 114 355315474 = 1 ∧ iter 138 3197839265 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 355315474 ↔ P 3197839265 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 137, value 2. -/
theorem cell8_meet : iter 137 355315474 = iter 137 3197839265 := by
  decide +kernel
/-- Cell 9 at j = 1204: u = 675 + 1204*1024 = 1233571, B = 710536978, arrivals 204/242. -/
theorem cell9_arrivals :
    iter 204 710536978 = 1 ∧ iter 242 6394832801 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 710536978 ↔ P 6394832801 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 241, value 2. -/
theorem cell9_meet : iter 241 710536978 = iter 241 6394832801 := by
  decide +kernel
/-- Cell 10 at j = 1204: u = 163 + 1204*2048 = 2465955, B = 1420390162, arrivals 148/132. -/
theorem cell10_arrivals :
    iter 148 1420390162 = 1 ∧ iter 132 12783511457 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1420390162 ↔ P 12783511457 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 147, value 2. -/
theorem cell10_meet : iter 147 1420390162 = iter 147 12783511457 := by
  decide +kernel
/-- Cell 11 at j = 1204: u = 1187 + 1204*4096 = 4932771, B = 2841276178, arrivals 141/141. -/
theorem cell11_arrivals :
    iter 141 2841276178 = 1 ∧ iter 141 25571485601 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2841276178 ↔ P 25571485601 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 30000422. -/
theorem cell11_meet : iter 24 2841276178 = iter 24 25571485601 := by
  decide +kernel
/-- Cell 12 at j = 1204: u = 7331 + 1204*8192 = 9870499, B = 5685407506, arrivals 85/188. -/
theorem cell12_arrivals :
    iter 85 5685407506 = 1 ∧ iter 188 51168667553 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5685407506 ↔ P 51168667553 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5685407506 ≠ iter k 51168667553 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1204: u = 3235 + 1204*16384 = 19729571, B = 11364232978, arrivals 119/235. -/
theorem cell13_arrivals :
    iter 119 11364232978 = 1 ∧ iter 235 102278096801 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11364232978 ↔ P 102278096801 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 234, value 2. -/
theorem cell13_meet : iter 234 11364232978 = iter 234 102278096801 := by
  decide +kernel
/-- Cell 14 at j = 1204: u = 11427 + 1204*32768 = 39464099, B = 22731321106, arrivals 120/136. -/
theorem cell14_arrivals :
    iter 120 22731321106 = 1 ∧ iter 136 204581889953 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22731321106 ↔ P 204581889953 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 135, value 2. -/
theorem cell14_meet : iter 135 22731321106 = iter 135 204581889953 := by
  decide +kernel
/-- Cell 16 at j = 1204: u = 27811 + 1204*131072 = 157838499, B = 90914975506, arrivals 425/425. -/
theorem cell16_arrivals :
    iter 425 90914975506 = 1 ∧ iter 425 818234779553 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90914975506 ↔ P 818234779553 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 50, value 68417471. -/
theorem cell16_meet : iter 50 90914975506 = iter 50 818234779553 := by
  decide +kernel
/-- Cell 17 at j = 1204: u = 224419 + 1204*262144 = 315845795, B = 181927178002, arrivals 109/193. -/
theorem cell17_arrivals :
    iter 109 181927178002 = 1 ∧ iter 193 1637344602017 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181927178002 ↔ P 1637344602017 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 192, value 2. -/
theorem cell17_meet : iter 192 181927178002 = iter 192 1637344602017 := by
  decide +kernel
/-- Cell 18 at j = 1204: u = 93347 + 1204*524288 = 631336099, B = 363649593106, arrivals 110/213. -/
theorem cell18_arrivals :
    iter 110 363649593106 = 1 ∧ iter 213 3272846337953 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 363649593106 ↔ P 3272846337953 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 363649593106 ≠ iter k 3272846337953 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1204: u = 409824419 + 1204*452984832 = 545803562147, B = 314382851796754, arrivals 183/183. -/
theorem cell28_arrivals :
    iter 183 314382851796754 = 1 ∧ iter 183 2829445666170785 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314382851796754 ↔ P 2829445666170785 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 107, value 37555697. -/
theorem cell28_meet : iter 107 314382851796754 = iter 107 2829445666170785 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1204: [0, 1, 3, 6, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1387090 ≠ iter k 12483809 ∧
    iter k 2774674 ≠ iter k 24972065 ∧
    iter k 11102482 ≠ iter k 99922337 ∧
    iter k 88825618 ≠ iter k 799430561 ∧
    iter k 5685407506 ≠ iter k 51168667553 ∧
    iter k 363649593106 ≠ iter k 3272846337953 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1204
