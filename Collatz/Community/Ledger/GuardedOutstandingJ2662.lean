set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2662.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2662, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2662 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2662.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2662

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










/-- Cell 0 at j = 2662: u = 0 + 2662*2 = 5324, B = 3066706, arrivals 63/128. -/
theorem cell0_arrivals :
    iter 63 3066706 = 1 ∧ iter 128 27600353 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3066706 ↔ P 27600353 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3066706 ≠ iter k 27600353 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2662: u = 1 + 2662*4 = 10649, B = 6133906, arrivals 91/129. -/
theorem cell1_arrivals :
    iter 91 6133906 = 1 ∧ iter 129 55205153 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6133906 ↔ P 55205153 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 128, value 2. -/
theorem cell1_meet : iter 128 6133906 = iter 128 55205153 := by
  decide +kernel
/-- Cell 2 at j = 2662: u = 7 + 2662*8 = 21303, B = 12270610, arrivals 73/103. -/
theorem cell2_arrivals :
    iter 73 12270610 = 1 ∧ iter 103 110435489 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12270610 ↔ P 110435489 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 102, value 2. -/
theorem cell2_meet : iter 102 12270610 = iter 102 110435489 := by
  decide +kernel
/-- Cell 3 at j = 2662: u = 11 + 2662*16 = 42603, B = 24539410, arrivals 104/150. -/
theorem cell3_arrivals :
    iter 104 24539410 = 1 ∧ iter 150 220854689 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24539410 ↔ P 220854689 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 149, value 2. -/
theorem cell3_meet : iter 149 24539410 = iter 149 220854689 := by
  decide +kernel
/-- Cell 4 at j = 2662: u = 19 + 2662*32 = 85203, B = 49077010, arrivals 197/197. -/
theorem cell4_arrivals :
    iter 197 49077010 = 1 ∧ iter 197 441693089 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49077010 ↔ P 441693089 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 171, value 314. -/
theorem cell4_meet : iter 171 49077010 = iter 171 441693089 := by
  decide +kernel
/-- Cell 5 at j = 2662: u = 3 + 2662*64 = 170371, B = 98133778, arrivals 152/106. -/
theorem cell5_arrivals :
    iter 152 98133778 = 1 ∧ iter 106 883204001 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98133778 ↔ P 883204001 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 151, value 2. -/
theorem cell5_meet : iter 151 98133778 = iter 151 883204001 := by
  decide +kernel
/-- Cell 6 at j = 2662: u = 99 + 2662*128 = 340835, B = 196321042, arrivals 107/210. -/
theorem cell6_arrivals :
    iter 107 196321042 = 1 ∧ iter 210 1766889377 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196321042 ↔ P 1766889377 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 196321042 ≠ iter k 1766889377 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2662: u = 35 + 2662*256 = 681507, B = 392548114, arrivals 135/154. -/
theorem cell7_arrivals :
    iter 135 392548114 = 1 ∧ iter 154 3532933025 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 392548114 ↔ P 3532933025 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 392548114 ≠ iter k 3532933025 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2662: u = 419 + 2662*512 = 1363363, B = 785297170, arrivals 98/136. -/
theorem cell8_arrivals :
    iter 98 785297170 = 1 ∧ iter 136 7067674529 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 785297170 ↔ P 7067674529 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 135, value 2. -/
theorem cell8_meet : iter 135 785297170 = iter 135 7067674529 := by
  decide +kernel
/-- Cell 9 at j = 2662: u = 675 + 2662*1024 = 2726563, B = 1570500370, arrivals 110/137. -/
theorem cell9_arrivals :
    iter 110 1570500370 = 1 ∧ iter 137 14134503329 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1570500370 ↔ P 14134503329 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1570500370 ≠ iter k 14134503329 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2662: u = 163 + 2662*2048 = 5451939, B = 3140316946, arrivals 73/203. -/
theorem cell10_arrivals :
    iter 73 3140316946 = 1 ∧ iter 203 28262852513 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3140316946 ↔ P 28262852513 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 202, value 2. -/
theorem cell10_meet : iter 202 3140316946 = iter 202 28262852513 := by
  decide +kernel
/-- Cell 11 at j = 2662: u = 1187 + 2662*4096 = 10904739, B = 6281129746, arrivals 223/139. -/
theorem cell11_arrivals :
    iter 223 6281129746 = 1 ∧ iter 139 56530167713 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6281129746 ↔ P 56530167713 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 222, value 2. -/
theorem cell11_meet : iter 222 6281129746 = iter 222 56530167713 := by
  decide +kernel
/-- Cell 12 at j = 2662: u = 7331 + 2662*8192 = 21814435, B = 12565114642, arrivals 140/113. -/
theorem cell12_arrivals :
    iter 140 12565114642 = 1 ∧ iter 113 113086031777 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12565114642 ↔ P 113086031777 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12565114642 ≠ iter k 113086031777 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2662: u = 3235 + 2662*16384 = 43617443, B = 25123647250, arrivals 225/171. -/
theorem cell13_arrivals :
    iter 225 25123647250 = 1 ∧ iter 171 226112825249 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25123647250 ↔ P 226112825249 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 224, value 2. -/
theorem cell13_meet : iter 224 25123647250 = iter 224 226112825249 := by
  decide +kernel
/-- Cell 14 at j = 2662: u = 11427 + 2662*32768 = 87239843, B = 50250149650, arrivals 115/245. -/
theorem cell14_arrivals :
    iter 115 50250149650 = 1 ∧ iter 245 452251346849 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50250149650 ↔ P 452251346849 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 244, value 2. -/
theorem cell14_meet : iter 244 50250149650 = iter 244 452251346849 := by
  decide +kernel
/-- Cell 16 at j = 2662: u = 27811 + 2662*131072 = 348941475, B = 200990289682, arrivals 139/201. -/
theorem cell16_arrivals :
    iter 139 200990289682 = 1 ∧ iter 201 1808912607137 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200990289682 ↔ P 1808912607137 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 200, value 2. -/
theorem cell16_meet : iter 200 200990289682 = iter 200 1808912607137 := by
  decide +kernel
/-- Cell 17 at j = 2662: u = 224419 + 2662*262144 = 698051747, B = 402077806354, arrivals 137/313. -/
theorem cell17_arrivals :
    iter 137 402077806354 = 1 ∧ iter 313 3618700257185 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 402077806354 ↔ P 3618700257185 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 312, value 2. -/
theorem cell17_meet : iter 312 402077806354 = iter 312 3618700257185 := by
  decide +kernel
/-- Cell 18 at j = 2662: u = 93347 + 2662*524288 = 1395748003, B = 803950849810, arrivals 165/165. -/
theorem cell18_arrivals :
    iter 165 803950849810 = 1 ∧ iter 165 7235557648289 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 803950849810 ↔ P 7235557648289 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 85, value 252659. -/
theorem cell18_meet : iter 85 803950849810 = iter 85 7235557648289 := by
  decide +kernel
/-- Cell 28 at j = 2662: u = 409824419 + 2662*452984832 = 1206255447203, B = 694803137589010, arrivals 254/292. -/
theorem cell28_arrivals :
    iter 254 694803137589010 = 1 ∧ iter 292 6253228238301089 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 694803137589010 ↔ P 6253228238301089 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 291, value 2. -/
theorem cell28_meet : iter 291 694803137589010 = iter 291 6253228238301089 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2662: [0, 6, 7, 9, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3066706 ≠ iter k 27600353 ∧
    iter k 196321042 ≠ iter k 1766889377 ∧
    iter k 392548114 ≠ iter k 3532933025 ∧
    iter k 1570500370 ≠ iter k 14134503329 ∧
    iter k 12565114642 ≠ iter k 113086031777 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ2662
