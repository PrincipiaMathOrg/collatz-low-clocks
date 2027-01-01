set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1756.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1756, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1756 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1756.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1756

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










/-- Cell 0 at j = 1756: u = 0 + 1756*2 = 3512, B = 2022994, arrivals 91/102. -/
theorem cell0_arrivals :
    iter 91 2022994 = 1 ∧ iter 102 18206945 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2022994 ↔ P 18206945 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2022994 ≠ iter k 18206945 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1756: u = 1 + 1756*4 = 7025, B = 4046482, arrivals 76/76. -/
theorem cell1_arrivals :
    iter 76 4046482 = 1 ∧ iter 76 36418337 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4046482 ↔ P 36418337 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 55, value 857. -/
theorem cell1_meet : iter 55 4046482 = iter 55 36418337 := by
  decide +kernel
/-- Cell 2 at j = 1756: u = 7 + 1756*8 = 14055, B = 8095762, arrivals 161/93. -/
theorem cell2_arrivals :
    iter 161 8095762 = 1 ∧ iter 93 72861857 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8095762 ↔ P 72861857 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 160, value 2. -/
theorem cell2_meet : iter 160 8095762 = iter 160 72861857 := by
  decide +kernel
/-- Cell 3 at j = 1756: u = 11 + 1756*16 = 28107, B = 16189714, arrivals 132/162. -/
theorem cell3_arrivals :
    iter 132 16189714 = 1 ∧ iter 162 145707425 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16189714 ↔ P 145707425 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 161, value 2. -/
theorem cell3_meet : iter 161 16189714 = iter 161 145707425 := by
  decide +kernel
/-- Cell 4 at j = 1756: u = 19 + 1756*32 = 56211, B = 32377618, arrivals 95/152. -/
theorem cell4_arrivals :
    iter 95 32377618 = 1 ∧ iter 152 291398561 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32377618 ↔ P 291398561 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 32377618 ≠ iter k 291398561 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1756: u = 3 + 1756*64 = 112387, B = 64734994, arrivals 107/107. -/
theorem cell5_arrivals :
    iter 107 64734994 = 1 ∧ iter 107 582614945 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64734994 ↔ P 582614945 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 83, value 2198. -/
theorem cell5_meet : iter 83 64734994 = iter 83 582614945 := by
  decide +kernel
/-- Cell 6 at j = 1756: u = 99 + 1756*128 = 224867, B = 129523474, arrivals 97/135. -/
theorem cell6_arrivals :
    iter 97 129523474 = 1 ∧ iter 135 1165711265 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129523474 ↔ P 1165711265 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 134, value 2. -/
theorem cell6_meet : iter 134 129523474 = iter 134 1165711265 := by
  decide +kernel
/-- Cell 7 at j = 1756: u = 35 + 1756*256 = 449571, B = 258952978, arrivals 98/98. -/
theorem cell7_arrivals :
    iter 98 258952978 = 1 ∧ iter 98 2330576801 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258952978 ↔ P 2330576801 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 25924538. -/
theorem cell7_meet : iter 16 258952978 = iter 16 2330576801 := by
  decide +kernel
/-- Cell 8 at j = 1756: u = 419 + 1756*512 = 899491, B = 518106898, arrivals 99/99. -/
theorem cell8_arrivals :
    iter 99 518106898 = 1 ∧ iter 99 4662962081 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 518106898 ↔ P 4662962081 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 76, value 344. -/
theorem cell8_meet : iter 76 518106898 = iter 76 4662962081 := by
  decide +kernel
/-- Cell 9 at j = 1756: u = 675 + 1756*1024 = 1798819, B = 1036119826, arrivals 157/157. -/
theorem cell9_arrivals :
    iter 157 1036119826 = 1 ∧ iter 157 9325078433 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1036119826 ↔ P 9325078433 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 36923060. -/
theorem cell9_meet : iter 27 1036119826 = iter 27 9325078433 := by
  decide +kernel
/-- Cell 10 at j = 1756: u = 163 + 1756*2048 = 3596451, B = 2071555858, arrivals 101/112. -/
theorem cell10_arrivals :
    iter 101 2071555858 = 1 ∧ iter 112 18644002721 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2071555858 ↔ P 18644002721 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2071555858 ≠ iter k 18644002721 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1756: u = 1187 + 1756*4096 = 7193763, B = 4143607570, arrivals 86/102. -/
theorem cell11_arrivals :
    iter 86 4143607570 = 1 ∧ iter 102 37292468129 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4143607570 ↔ P 37292468129 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 101, value 2. -/
theorem cell11_meet : iter 101 4143607570 = iter 101 37292468129 := by
  decide +kernel
/-- Cell 12 at j = 1756: u = 7331 + 1756*8192 = 14392483, B = 8290070290, arrivals 171/190. -/
theorem cell12_arrivals :
    iter 171 8290070290 = 1 ∧ iter 190 74610632609 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8290070290 ↔ P 74610632609 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8290070290 ≠ iter k 74610632609 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1756: u = 3235 + 1756*16384 = 28773539, B = 16573558546, arrivals 115/240. -/
theorem cell13_arrivals :
    iter 115 16573558546 = 1 ∧ iter 240 149162026913 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16573558546 ↔ P 149162026913 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 16573558546 ≠ iter k 149162026913 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1756: u = 11427 + 1756*32768 = 57552035, B = 33149972242, arrivals 105/105. -/
theorem cell14_arrivals :
    iter 105 33149972242 = 1 ∧ iter 105 298349750177 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33149972242 ↔ P 298349750177 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 37, value 93444968. -/
theorem cell14_meet : iter 37 33149972242 = iter 37 298349750177 := by
  decide +kernel
/-- Cell 16 at j = 1756: u = 27811 + 1756*131072 = 230190243, B = 132589580050, arrivals 259/183. -/
theorem cell16_arrivals :
    iter 259 132589580050 = 1 ∧ iter 183 1193306220449 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132589580050 ↔ P 1193306220449 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 258, value 2. -/
theorem cell16_meet : iter 258 132589580050 = iter 258 1193306220449 := by
  decide +kernel
/-- Cell 17 at j = 1756: u = 224419 + 1756*262144 = 460549283, B = 265276387090, arrivals 108/146. -/
theorem cell17_arrivals :
    iter 108 265276387090 = 1 ∧ iter 146 2387487483809 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265276387090 ↔ P 2387487483809 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 145, value 2. -/
theorem cell17_meet : iter 145 265276387090 = iter 145 2387487483809 := by
  decide +kernel
/-- Cell 18 at j = 1756: u = 93347 + 1756*524288 = 920743075, B = 530348011282, arrivals 109/120. -/
theorem cell18_arrivals :
    iter 109 530348011282 = 1 ∧ iter 120 4773132101537 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 530348011282 ↔ P 4773132101537 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 530348011282 ≠ iter k 4773132101537 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1756: u = 409824419 + 1756*452984832 = 795851189411, B = 458410285100818, arrivals 166/166. -/
theorem cell28_arrivals :
    iter 166 458410285100818 = 1 ∧ iter 166 4125692565907361 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 458410285100818 ↔ P 4125692565907361 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 47, value 306643254410. -/
theorem cell28_meet : iter 47 458410285100818 = iter 47 4125692565907361 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1756: [0, 4, 10, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2022994 ≠ iter k 18206945 ∧
    iter k 32377618 ≠ iter k 291398561 ∧
    iter k 2071555858 ≠ iter k 18644002721 ∧
    iter k 8290070290 ≠ iter k 74610632609 ∧
    iter k 16573558546 ≠ iter k 149162026913 ∧
    iter k 530348011282 ≠ iter k 4773132101537 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1756
