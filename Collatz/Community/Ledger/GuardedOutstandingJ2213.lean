set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2213.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2213, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2213 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2213.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2213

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










/-- Cell 0 at j = 2213: u = 0 + 2213*2 = 4426, B = 2549458, arrivals 61/107. -/
theorem cell0_arrivals :
    iter 61 2549458 = 1 ∧ iter 107 22945121 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2549458 ↔ P 22945121 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 106, value 2. -/
theorem cell0_meet : iter 106 2549458 = iter 106 22945121 := by
  decide +kernel
/-- Cell 1 at j = 2213: u = 1 + 2213*4 = 8853, B = 5099410, arrivals 162/89. -/
theorem cell1_arrivals :
    iter 162 5099410 = 1 ∧ iter 89 45894689 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5099410 ↔ P 45894689 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5099410 ≠ iter k 45894689 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2213: u = 7 + 2213*8 = 17711, B = 10201618, arrivals 98/144. -/
theorem cell2_arrivals :
    iter 98 10201618 = 1 ∧ iter 144 91814561 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10201618 ↔ P 91814561 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 143, value 2. -/
theorem cell2_meet : iter 143 10201618 = iter 143 91814561 := by
  decide +kernel
/-- Cell 3 at j = 2213: u = 11 + 2213*16 = 35419, B = 20401426, arrivals 64/126. -/
theorem cell3_arrivals :
    iter 64 20401426 = 1 ∧ iter 126 183612833 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20401426 ↔ P 183612833 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 125, value 2. -/
theorem cell3_meet : iter 125 20401426 = iter 125 183612833 := by
  decide +kernel
/-- Cell 4 at j = 2213: u = 19 + 2213*32 = 70835, B = 40801042, arrivals 146/184. -/
theorem cell4_arrivals :
    iter 146 40801042 = 1 ∧ iter 184 367209377 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40801042 ↔ P 367209377 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 183, value 2. -/
theorem cell4_meet : iter 183 40801042 = iter 183 367209377 := by
  decide +kernel
/-- Cell 5 at j = 2213: u = 3 + 2213*64 = 141635, B = 81581842, arrivals 250/120. -/
theorem cell5_arrivals :
    iter 250 81581842 = 1 ∧ iter 120 734236577 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81581842 ↔ P 734236577 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 249, value 2. -/
theorem cell5_meet : iter 249 81581842 = iter 249 734236577 := by
  decide +kernel
/-- Cell 6 at j = 2213: u = 99 + 2213*128 = 283363, B = 163217170, arrivals 129/129. -/
theorem cell6_arrivals :
    iter 129 163217170 = 1 ∧ iter 129 1468954529 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163217170 ↔ P 1468954529 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 20680499. -/
theorem cell6_meet : iter 22 163217170 = iter 22 1468954529 := by
  decide +kernel
/-- Cell 7 at j = 2213: u = 35 + 2213*256 = 566563, B = 326340370, arrivals 103/130. -/
theorem cell7_arrivals :
    iter 103 326340370 = 1 ∧ iter 130 2937063329 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 326340370 ↔ P 2937063329 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 326340370 ≠ iter k 2937063329 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2213: u = 419 + 2213*512 = 1133475, B = 652881682, arrivals 115/131. -/
theorem cell8_arrivals :
    iter 115 652881682 = 1 ∧ iter 131 5875935137 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 652881682 ↔ P 5875935137 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 130, value 2. -/
theorem cell8_meet : iter 130 652881682 = iter 130 5875935137 := by
  decide +kernel
/-- Cell 9 at j = 2213: u = 675 + 2213*1024 = 2266787, B = 1305669394, arrivals 132/132. -/
theorem cell9_arrivals :
    iter 132 1305669394 = 1 ∧ iter 132 11751024545 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1305669394 ↔ P 11751024545 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 15509567. -/
theorem cell9_meet : iter 27 1305669394 = iter 27 11751024545 := by
  decide +kernel
/-- Cell 10 at j = 2213: u = 163 + 2213*2048 = 4532387, B = 2610654994, arrivals 209/98. -/
theorem cell10_arrivals :
    iter 209 2610654994 = 1 ∧ iter 98 23495894945 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2610654994 ↔ P 23495894945 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2610654994 ≠ iter k 23495894945 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2213: u = 1187 + 2213*4096 = 9065635, B = 5221805842, arrivals 99/99. -/
theorem cell11_arrivals :
    iter 99 5221805842 = 1 ∧ iter 99 46996252577 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5221805842 ↔ P 46996252577 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 54, value 245603. -/
theorem cell11_meet : iter 54 5221805842 = iter 54 46996252577 := by
  decide +kernel
/-- Cell 12 at j = 2213: u = 7331 + 2213*8192 = 18136227, B = 10446466834, arrivals 108/135. -/
theorem cell12_arrivals :
    iter 108 10446466834 = 1 ∧ iter 135 94018201505 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10446466834 ↔ P 94018201505 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10446466834 ≠ iter k 94018201505 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2213: u = 3235 + 2213*16384 = 36261027, B = 20886351634, arrivals 136/185. -/
theorem cell13_arrivals :
    iter 136 20886351634 = 1 ∧ iter 185 187977164705 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20886351634 ↔ P 187977164705 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 20886351634 ≠ iter k 187977164705 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2213: u = 11427 + 2213*32768 = 72527011, B = 41775558418, arrivals 137/148. -/
theorem cell14_arrivals :
    iter 137 41775558418 = 1 ∧ iter 148 375980025761 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41775558418 ↔ P 375980025761 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 41775558418 ≠ iter k 375980025761 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2213: u = 27811 + 2213*131072 = 290090147, B = 167091924754, arrivals 139/139. -/
theorem cell16_arrivals :
    iter 139 167091924754 = 1 ∧ iter 139 1503827322785 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167091924754 ↔ P 1503827322785 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 103, value 1316. -/
theorem cell16_meet : iter 103 167091924754 = iter 103 1503827322785 := by
  decide +kernel
/-- Cell 17 at j = 2213: u = 224419 + 2213*262144 = 580349091, B = 334281076498, arrivals 140/159. -/
theorem cell17_arrivals :
    iter 140 334281076498 = 1 ∧ iter 159 3008529688481 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 334281076498 ↔ P 3008529688481 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 334281076498 ≠ iter k 3008529688481 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2213: u = 93347 + 2213*524288 = 1160342691, B = 668357390098, arrivals 141/263. -/
theorem cell18_arrivals :
    iter 141 668357390098 = 1 ∧ iter 263 6015216510881 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 668357390098 ↔ P 6015216510881 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 262, value 2. -/
theorem cell18_meet : iter 262 668357390098 = iter 262 6015216510881 := by
  decide +kernel
/-- Cell 28 at j = 2213: u = 409824419 + 2213*452984832 = 1002865257635, B = 577650388397842, arrivals 146/314. -/
theorem cell28_arrivals :
    iter 146 577650388397842 = 1 ∧ iter 314 5198853495580577 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 577650388397842 ↔ P 5198853495580577 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 313, value 2. -/
theorem cell28_meet : iter 313 577650388397842 = iter 313 5198853495580577 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2213: [1, 7, 10, 12, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5099410 ≠ iter k 45894689 ∧
    iter k 326340370 ≠ iter k 2937063329 ∧
    iter k 2610654994 ≠ iter k 23495894945 ∧
    iter k 10446466834 ≠ iter k 94018201505 ∧
    iter k 20886351634 ≠ iter k 187977164705 ∧
    iter k 41775558418 ≠ iter k 375980025761 ∧
    iter k 334281076498 ≠ iter k 3008529688481 :=
  ⟨cell1_never_meet k, cell7_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2213
