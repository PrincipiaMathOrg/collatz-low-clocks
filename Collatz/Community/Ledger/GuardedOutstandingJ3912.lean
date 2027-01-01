set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3912.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3912, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3912 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3912.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3912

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










/-- Cell 0 at j = 3912: u = 0 + 3912*2 = 7824, B = 4506706, arrivals 62/65. -/
theorem cell0_arrivals :
    iter 62 4506706 = 1 ∧ iter 65 40560353 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4506706 ↔ P 40560353 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4506706 ≠ iter k 40560353 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3912: u = 1 + 3912*4 = 15649, B = 9013906, arrivals 77/77. -/
theorem cell1_arrivals :
    iter 77 9013906 = 1 ∧ iter 77 81125153 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9013906 ↔ P 81125153 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 42, value 7148. -/
theorem cell1_meet : iter 42 9013906 = iter 42 81125153 := by
  decide +kernel
/-- Cell 2 at j = 3912: u = 7 + 3912*8 = 31303, B = 18030610, arrivals 121/167. -/
theorem cell2_arrivals :
    iter 121 18030610 = 1 ∧ iter 167 162275489 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18030610 ↔ P 162275489 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 166, value 2. -/
theorem cell2_meet : iter 166 18030610 = iter 166 162275489 := by
  decide +kernel
/-- Cell 3 at j = 3912: u = 11 + 3912*16 = 62603, B = 36059410, arrivals 95/95. -/
theorem cell3_arrivals :
    iter 95 36059410 = 1 ∧ iter 95 324534689 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36059410 ↔ P 324534689 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 34, value 7318532. -/
theorem cell3_meet : iter 34 36059410 = iter 34 324534689 := by
  decide +kernel
/-- Cell 4 at j = 3912: u = 19 + 3912*32 = 125203, B = 72117010, arrivals 131/215. -/
theorem cell4_arrivals :
    iter 131 72117010 = 1 ∧ iter 215 649053089 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72117010 ↔ P 649053089 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 214, value 2. -/
theorem cell4_meet : iter 214 72117010 = iter 214 649053089 := by
  decide +kernel
/-- Cell 5 at j = 3912: u = 3 + 3912*64 = 250371, B = 144213778, arrivals 189/70. -/
theorem cell5_arrivals :
    iter 189 144213778 = 1 ∧ iter 70 1297924001 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144213778 ↔ P 1297924001 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 144213778 ≠ iter k 1297924001 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3912: u = 99 + 3912*128 = 500835, B = 288481042, arrivals 114/114. -/
theorem cell6_arrivals :
    iter 114 288481042 = 1 ∧ iter 114 2596329377 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288481042 ↔ P 2596329377 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 41, value 457418. -/
theorem cell6_meet : iter 41 288481042 = iter 41 2596329377 := by
  decide +kernel
/-- Cell 7 at j = 3912: u = 35 + 3912*256 = 1001507, B = 576868114, arrivals 99/99. -/
theorem cell7_arrivals :
    iter 99 576868114 = 1 ∧ iter 99 5191813025 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 576868114 ↔ P 5191813025 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 57751949. -/
theorem cell7_meet : iter 16 576868114 = iter 16 5191813025 := by
  decide +kernel
/-- Cell 8 at j = 3912: u = 419 + 3912*512 = 2003363, B = 1153937170, arrivals 173/173. -/
theorem cell8_arrivals :
    iter 173 1153937170 = 1 ∧ iter 173 10385434529 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1153937170 ↔ P 10385434529 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 86643011. -/
theorem cell8_meet : iter 18 1153937170 = iter 18 10385434529 := by
  decide +kernel
/-- Cell 9 at j = 3912: u = 675 + 3912*1024 = 4006563, B = 2307780370, arrivals 101/155. -/
theorem cell9_arrivals :
    iter 101 2307780370 = 1 ∧ iter 155 20770023329 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2307780370 ↔ P 20770023329 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 154, value 2. -/
theorem cell9_meet : iter 154 2307780370 = iter 154 20770023329 := by
  decide +kernel
/-- Cell 10 at j = 3912: u = 163 + 3912*2048 = 8011939, B = 4614876946, arrivals 72/213. -/
theorem cell10_arrivals :
    iter 72 4614876946 = 1 ∧ iter 213 41533892513 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4614876946 ↔ P 41533892513 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4614876946 ≠ iter k 41533892513 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3912: u = 1187 + 3912*4096 = 16024739, B = 9230249746, arrivals 222/111. -/
theorem cell11_arrivals :
    iter 222 9230249746 = 1 ∧ iter 111 83072247713 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9230249746 ↔ P 83072247713 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9230249746 ≠ iter k 83072247713 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3912: u = 7331 + 3912*8192 = 32054435, B = 18463354642, arrivals 150/104. -/
theorem cell12_arrivals :
    iter 150 18463354642 = 1 ∧ iter 104 166170191777 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18463354642 ↔ P 166170191777 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 149, value 2. -/
theorem cell12_meet : iter 149 18463354642 = iter 149 166170191777 := by
  decide +kernel
/-- Cell 13 at j = 3912: u = 3235 + 3912*16384 = 64097443, B = 36920127250, arrivals 140/178. -/
theorem cell13_arrivals :
    iter 140 36920127250 = 1 ∧ iter 178 332281145249 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36920127250 ↔ P 332281145249 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 177, value 2. -/
theorem cell13_meet : iter 177 36920127250 = iter 177 332281145249 := by
  decide +kernel
/-- Cell 14 at j = 3912: u = 11427 + 3912*32768 = 128199843, B = 73843109650, arrivals 187/187. -/
theorem cell14_arrivals :
    iter 187 73843109650 = 1 ∧ iter 187 664587986849 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73843109650 ↔ P 664587986849 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 29, value 219288782. -/
theorem cell14_meet : iter 29 73843109650 = iter 29 664587986849 := by
  decide +kernel
/-- Cell 16 at j = 3912: u = 27811 + 3912*131072 = 512781475, B = 295362129682, arrivals 219/227. -/
theorem cell16_arrivals :
    iter 219 295362129682 = 1 ∧ iter 227 2658259167137 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295362129682 ↔ P 2658259167137 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 226, value 2. -/
theorem cell16_meet : iter 226 295362129682 = iter 226 2658259167137 := by
  decide +kernel
/-- Cell 17 at j = 3912: u = 224419 + 3912*262144 = 1025731747, B = 590821486354, arrivals 144/228. -/
theorem cell17_arrivals :
    iter 144 590821486354 = 1 ∧ iter 228 5317393377185 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 590821486354 ↔ P 5317393377185 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 227, value 2. -/
theorem cell17_meet : iter 227 590821486354 = iter 227 5317393377185 := by
  decide +kernel
/-- Cell 18 at j = 3912: u = 93347 + 3912*524288 = 2051108003, B = 1181438209810, arrivals 145/183. -/
theorem cell18_arrivals :
    iter 145 1181438209810 = 1 ∧ iter 183 10632943888289 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1181438209810 ↔ P 10632943888289 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 182, value 2. -/
theorem cell18_meet : iter 182 1181438209810 = iter 182 10632943888289 := by
  decide +kernel
/-- Cell 28 at j = 3912: u = 409824419 + 3912*452984832 = 1772486487203, B = 1020952216629010, arrivals 188/188. -/
theorem cell28_arrivals :
    iter 188 1020952216629010 = 1 ∧ iter 188 9188569949661089 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1020952216629010 ↔ P 9188569949661089 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 319768479848. -/
theorem cell28_meet : iter 37 1020952216629010 = iter 37 9188569949661089 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3912: [0, 5, 10, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4506706 ≠ iter k 40560353 ∧
    iter k 144213778 ≠ iter k 1297924001 ∧
    iter k 4614876946 ≠ iter k 41533892513 ∧
    iter k 9230249746 ≠ iter k 83072247713 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ3912
