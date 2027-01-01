set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 32.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 32, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 32 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 32.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ32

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










/-- Cell 0 at j = 32: u = 0 + 32*2 = 64, B = 36946, arrivals 63/147. -/
theorem cell0_arrivals :
    iter 63 36946 = 1 ∧ iter 147 332513 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36946 ↔ P 332513 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 146, value 2. -/
theorem cell0_meet : iter 146 36946 = iter 146 332513 := by
  decide +kernel
/-- Cell 1 at j = 32: u = 1 + 32*4 = 129, B = 74386, arrivals 45/102. -/
theorem cell1_arrivals :
    iter 45 74386 = 1 ∧ iter 102 669473 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74386 ↔ P 669473 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 74386 ≠ iter k 669473 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 32: u = 7 + 32*8 = 263, B = 151570, arrivals 149/130. -/
theorem cell2_arrivals :
    iter 149 151570 = 1 ∧ iter 130 1364129 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151570 ↔ P 1364129 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 151570 ≠ iter k 1364129 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 32: u = 11 + 32*16 = 523, B = 301330, arrivals 61/93. -/
theorem cell3_arrivals :
    iter 61 301330 = 1 ∧ iter 93 2711969 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301330 ↔ P 2711969 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 92, value 2. -/
theorem cell3_meet : iter 92 301330 = iter 92 2711969 := by
  decide +kernel
/-- Cell 4 at j = 32: u = 19 + 32*32 = 1043, B = 600850, arrivals 62/124. -/
theorem cell4_arrivals :
    iter 62 600850 = 1 ∧ iter 124 5407649 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 600850 ↔ P 5407649 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 123, value 2. -/
theorem cell4_meet : iter 123 600850 = iter 123 5407649 := by
  decide +kernel
/-- Cell 5 at j = 32: u = 3 + 32*64 = 2051, B = 1181458, arrivals 152/152. -/
theorem cell5_arrivals :
    iter 152 1181458 = 1 ∧ iter 152 10633121 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1181458 ↔ P 10633121 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 299396. -/
theorem cell5_meet : iter 21 1181458 = iter 21 10633121 := by
  decide +kernel
/-- Cell 6 at j = 32: u = 99 + 32*128 = 4195, B = 2416402, arrivals 96/134. -/
theorem cell6_arrivals :
    iter 96 2416402 = 1 ∧ iter 134 21747617 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2416402 ↔ P 21747617 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 133, value 2. -/
theorem cell6_meet : iter 133 2416402 = iter 133 21747617 := by
  decide +kernel
/-- Cell 7 at j = 32: u = 35 + 32*256 = 8227, B = 4738834, arrivals 84/84. -/
theorem cell7_arrivals :
    iter 84 4738834 = 1 ∧ iter 84 42649505 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4738834 ↔ P 42649505 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 474419. -/
theorem cell7_meet : iter 16 4738834 = iter 16 42649505 := by
  decide +kernel
/-- Cell 8 at j = 32: u = 419 + 32*512 = 16803, B = 9678610, arrivals 82/82. -/
theorem cell8_arrivals :
    iter 82 9678610 = 1 ∧ iter 82 87107489 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9678610 ↔ P 87107489 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 726716. -/
theorem cell8_meet : iter 18 9678610 = iter 18 87107489 := by
  decide +kernel
/-- Cell 9 at j = 32: u = 675 + 32*1024 = 33443, B = 19263250, arrivals 67/183. -/
theorem cell9_arrivals :
    iter 67 19263250 = 1 ∧ iter 183 173369249 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19263250 ↔ P 173369249 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 182, value 2. -/
theorem cell9_meet : iter 182 19263250 = iter 182 173369249 := by
  decide +kernel
/-- Cell 10 at j = 32: u = 163 + 32*2048 = 65699, B = 37842706, arrivals 111/122. -/
theorem cell10_arrivals :
    iter 111 37842706 = 1 ∧ iter 122 340584353 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37842706 ↔ P 340584353 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 37842706 ≠ iter k 340584353 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 32: u = 1187 + 32*4096 = 132259, B = 76181266, arrivals 120/139. -/
theorem cell11_arrivals :
    iter 120 76181266 = 1 ∧ iter 139 685631393 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76181266 ↔ P 685631393 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 76181266 ≠ iter k 685631393 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 32: u = 7331 + 32*8192 = 269475, B = 155217682, arrivals 75/121. -/
theorem cell12_arrivals :
    iter 75 155217682 = 1 ∧ iter 121 1396959137 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155217682 ↔ P 1396959137 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 120, value 2. -/
theorem cell12_meet : iter 120 155217682 = iter 120 1396959137 := by
  decide +kernel
/-- Cell 13 at j = 32: u = 3235 + 32*16384 = 527523, B = 303853330, arrivals 114/217. -/
theorem cell13_arrivals :
    iter 114 303853330 = 1 ∧ iter 217 2734679969 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303853330 ↔ P 2734679969 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 303853330 ≠ iter k 2734679969 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 32: u = 11427 + 32*32768 = 1060003, B = 610561810, arrivals 161/245. -/
theorem cell14_arrivals :
    iter 161 610561810 = 1 ∧ iter 245 5495056289 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 610561810 ↔ P 5495056289 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 244, value 2. -/
theorem cell14_meet : iter 244 610561810 = iter 244 5495056289 := by
  decide +kernel
/-- Cell 16 at j = 32: u = 27811 + 32*131072 = 4222115, B = 2431938322, arrivals 201/190. -/
theorem cell16_arrivals :
    iter 201 2431938322 = 1 ∧ iter 190 21887444897 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2431938322 ↔ P 21887444897 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 2431938322 ≠ iter k 21887444897 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 32: u = 224419 + 32*262144 = 8613027, B = 4961103634, arrivals 164/126. -/
theorem cell17_arrivals :
    iter 164 4961103634 = 1 ∧ iter 126 44649932705 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4961103634 ↔ P 44649932705 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 163, value 2. -/
theorem cell17_meet : iter 163 4961103634 = iter 163 44649932705 := by
  decide +kernel
/-- Cell 18 at j = 32: u = 93347 + 32*524288 = 16870563, B = 9717444370, arrivals 111/211. -/
theorem cell18_arrivals :
    iter 111 9717444370 = 1 ∧ iter 211 87456999329 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9717444370 ↔ P 87456999329 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 210, value 2. -/
theorem cell18_meet : iter 210 9717444370 = iter 210 87456999329 := by
  decide +kernel
/-- Cell 28 at j = 32: u = 409824419 + 32*452984832 = 14905339043, B = 8585475288850, arrivals 235/235. -/
theorem cell28_arrivals :
    iter 235 8585475288850 = 1 ∧ iter 235 77269277599649 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8585475288850 ↔ P 77269277599649 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 147, value 9758. -/
theorem cell28_meet : iter 147 8585475288850 = iter 147 77269277599649 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 32: [1, 2, 10, 11, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 74386 ≠ iter k 669473 ∧
    iter k 151570 ≠ iter k 1364129 ∧
    iter k 37842706 ≠ iter k 340584353 ∧
    iter k 76181266 ≠ iter k 685631393 ∧
    iter k 303853330 ≠ iter k 2734679969 ∧
    iter k 2431938322 ≠ iter k 21887444897 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ32
