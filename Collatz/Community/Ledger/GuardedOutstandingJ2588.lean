set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2588.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2588, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2588 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2588.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2588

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










/-- Cell 0 at j = 2588: u = 0 + 2588*2 = 5176, B = 2981458, arrivals 82/147. -/
theorem cell0_arrivals :
    iter 82 2981458 = 1 ∧ iter 147 26833121 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2981458 ↔ P 26833121 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2981458 ≠ iter k 26833121 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2588: u = 1 + 2588*4 = 10353, B = 5963410, arrivals 110/94. -/
theorem cell1_arrivals :
    iter 110 5963410 = 1 ∧ iter 94 53670689 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5963410 ↔ P 53670689 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 109, value 2. -/
theorem cell1_meet : iter 109 5963410 = iter 109 53670689 := by
  decide +kernel
/-- Cell 2 at j = 2588: u = 7 + 2588*8 = 20711, B = 11929618, arrivals 87/111. -/
theorem cell2_arrivals :
    iter 87 11929618 = 1 ∧ iter 111 107366561 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11929618 ↔ P 107366561 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 110, value 2. -/
theorem cell2_meet : iter 110 11929618 = iter 110 107366561 := by
  decide +kernel
/-- Cell 3 at j = 2588: u = 11 + 2588*16 = 41419, B = 23857426, arrivals 150/150. -/
theorem cell3_arrivals :
    iter 150 23857426 = 1 ∧ iter 150 214716833 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23857426 ↔ P 214716833 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 63, value 1164719. -/
theorem cell3_meet : iter 63 23857426 = iter 63 214716833 := by
  decide +kernel
/-- Cell 4 at j = 2588: u = 19 + 2588*32 = 82835, B = 47713042, arrivals 113/113. -/
theorem cell4_arrivals :
    iter 113 47713042 = 1 ∧ iter 113 429417377 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47713042 ↔ P 429417377 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 59, value 5681. -/
theorem cell4_meet : iter 59 47713042 = iter 59 429417377 := by
  decide +kernel
/-- Cell 5 at j = 2588: u = 3 + 2588*64 = 165635, B = 95405842, arrivals 152/87. -/
theorem cell5_arrivals :
    iter 152 95405842 = 1 ∧ iter 87 858652577 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95405842 ↔ P 858652577 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 95405842 ≠ iter k 858652577 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2588: u = 99 + 2588*128 = 331363, B = 190865170, arrivals 115/91. -/
theorem cell6_arrivals :
    iter 115 190865170 = 1 ∧ iter 91 1717786529 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190865170 ↔ P 1717786529 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 114, value 2. -/
theorem cell6_meet : iter 114 190865170 = iter 114 1717786529 := by
  decide +kernel
/-- Cell 7 at j = 2588: u = 35 + 2588*256 = 662563, B = 381636370, arrivals 154/154. -/
theorem cell7_arrivals :
    iter 154 381636370 = 1 ∧ iter 154 3434727329 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 381636370 ↔ P 3434727329 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 38206730. -/
theorem cell7_meet : iter 16 381636370 = iter 16 3434727329 := by
  decide +kernel
/-- Cell 8 at j = 2588: u = 419 + 2588*512 = 1325475, B = 763473682, arrivals 185/90. -/
theorem cell8_arrivals :
    iter 185 763473682 = 1 ∧ iter 90 6871263137 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 763473682 ↔ P 6871263137 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 763473682 ≠ iter k 6871263137 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2588: u = 675 + 2588*1024 = 2650787, B = 1526853394, arrivals 91/91. -/
theorem cell9_arrivals :
    iter 91 1526853394 = 1 ∧ iter 91 13741680545 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1526853394 ↔ P 13741680545 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 50, value 14186. -/
theorem cell9_meet : iter 50 1526853394 = iter 50 13741680545 := by
  decide +kernel
/-- Cell 10 at j = 2588: u = 163 + 2588*2048 = 5300387, B = 3053022994, arrivals 149/195. -/
theorem cell10_arrivals :
    iter 149 3053022994 = 1 ∧ iter 195 27477206945 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3053022994 ↔ P 27477206945 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 194, value 2. -/
theorem cell10_meet : iter 194 3053022994 = iter 194 27477206945 := by
  decide +kernel
/-- Cell 11 at j = 2588: u = 1187 + 2588*4096 = 10601635, B = 6106541842, arrivals 96/96. -/
theorem cell11_arrivals :
    iter 96 6106541842 = 1 ∧ iter 96 54958876577 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6106541842 ↔ P 54958876577 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 27201512. -/
theorem cell11_meet : iter 30 6106541842 = iter 30 54958876577 := by
  decide +kernel
/-- Cell 12 at j = 2588: u = 7331 + 2588*8192 = 21208227, B = 12215938834, arrivals 97/170. -/
theorem cell12_arrivals :
    iter 97 12215938834 = 1 ∧ iter 170 109943449505 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12215938834 ↔ P 109943449505 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12215938834 ≠ iter k 109943449505 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2588: u = 3235 + 2588*16384 = 42405027, B = 24425295634, arrivals 179/160. -/
theorem cell13_arrivals :
    iter 179 24425295634 = 1 ∧ iter 160 219827660705 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24425295634 ↔ P 219827660705 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24425295634 ≠ iter k 219827660705 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2588: u = 11427 + 2588*32768 = 84815011, B = 48853446418, arrivals 145/172. -/
theorem cell14_arrivals :
    iter 145 48853446418 = 1 ∧ iter 172 439681017761 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48853446418 ↔ P 439681017761 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 48853446418 ≠ iter k 439681017761 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2588: u = 27811 + 2588*131072 = 339242147, B = 195403476754, arrivals 220/182. -/
theorem cell16_arrivals :
    iter 220 195403476754 = 1 ∧ iter 182 1758631290785 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195403476754 ↔ P 1758631290785 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 219, value 2. -/
theorem cell16_meet : iter 219 195403476754 = iter 219 1758631290785 := by
  decide +kernel
/-- Cell 17 at j = 2588: u = 224419 + 2588*262144 = 678653091, B = 390904180498, arrivals 102/267. -/
theorem cell17_arrivals :
    iter 102 390904180498 = 1 ∧ iter 267 3518137624481 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 390904180498 ↔ P 3518137624481 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 390904180498 ≠ iter k 3518137624481 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2588: u = 93347 + 2588*524288 = 1356950691, B = 781603598098, arrivals 184/184. -/
theorem cell18_arrivals :
    iter 184 781603598098 = 1 ∧ iter 184 7034432382881 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 781603598098 ↔ P 7034432382881 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 50, value 196063559. -/
theorem cell18_meet : iter 50 781603598098 = iter 50 7034432382881 := by
  decide +kernel
/-- Cell 28 at j = 2588: u = 409824419 + 2588*452984832 = 1172734569635, B = 675495112109842, arrivals 227/227. -/
theorem cell28_arrivals :
    iter 227 675495112109842 = 1 ∧ iter 227 6079456008988577 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 675495112109842 ↔ P 6079456008988577 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 47, value 150619089674. -/
theorem cell28_meet : iter 47 675495112109842 = iter 47 6079456008988577 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2588: [0, 5, 8, 12, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2981458 ≠ iter k 26833121 ∧
    iter k 95405842 ≠ iter k 858652577 ∧
    iter k 763473682 ≠ iter k 6871263137 ∧
    iter k 12215938834 ≠ iter k 109943449505 ∧
    iter k 24425295634 ≠ iter k 219827660705 ∧
    iter k 48853446418 ≠ iter k 439681017761 ∧
    iter k 390904180498 ≠ iter k 3518137624481 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell8_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2588
