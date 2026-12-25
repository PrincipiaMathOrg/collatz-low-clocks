set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 86.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 86, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 86 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 86.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ86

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










/-- Cell 0 at j = 86: u = 0 + 86*2 = 172, B = 99154, arrivals 104/112. -/
theorem cell0_arrivals :
    iter 104 99154 = 1 ∧ iter 112 892385 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99154 ↔ P 892385 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 111, value 2. -/
theorem cell0_meet : iter 111 99154 = iter 111 892385 := by
  decide +kernel
/-- Cell 1 at j = 86: u = 1 + 86*4 = 345, B = 198802, arrivals 113/113. -/
theorem cell1_arrivals :
    iter 113 198802 = 1 ∧ iter 113 1789217 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198802 ↔ P 1789217 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 17, value 29855. -/
theorem cell1_meet : iter 17 198802 = iter 17 1789217 := by
  decide +kernel
/-- Cell 2 at j = 86: u = 7 + 86*8 = 695, B = 400402, arrivals 106/98. -/
theorem cell2_arrivals :
    iter 106 400402 = 1 ∧ iter 98 3603617 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 400402 ↔ P 3603617 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 105, value 2. -/
theorem cell2_meet : iter 105 400402 = iter 105 3603617 := by
  decide +kernel
/-- Cell 3 at j = 86: u = 11 + 86*16 = 1387, B = 798994, arrivals 64/96. -/
theorem cell3_arrivals :
    iter 64 798994 = 1 ∧ iter 96 7190945 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 798994 ↔ P 7190945 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 95, value 2. -/
theorem cell3_meet : iter 95 798994 = iter 95 7190945 := by
  decide +kernel
/-- Cell 4 at j = 86: u = 19 + 86*32 = 2771, B = 1596178, arrivals 154/192. -/
theorem cell4_arrivals :
    iter 154 1596178 = 1 ∧ iter 192 14365601 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1596178 ↔ P 14365601 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 191, value 2. -/
theorem cell4_meet : iter 191 1596178 = iter 191 14365601 := by
  decide +kernel
/-- Cell 5 at j = 86: u = 3 + 86*64 = 5507, B = 3172114, arrivals 98/71. -/
theorem cell5_arrivals :
    iter 98 3172114 = 1 ∧ iter 71 28549025 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3172114 ↔ P 28549025 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 3172114 ≠ iter k 28549025 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 86: u = 99 + 86*128 = 11107, B = 6397714, arrivals 99/102. -/
theorem cell6_arrivals :
    iter 99 6397714 = 1 ∧ iter 102 57579425 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6397714 ↔ P 57579425 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 6397714 ≠ iter k 57579425 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 86: u = 35 + 86*256 = 22051, B = 12701458, arrivals 176/57. -/
theorem cell7_arrivals :
    iter 176 12701458 = 1 ∧ iter 57 114313121 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12701458 ↔ P 114313121 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 12701458 ≠ iter k 114313121 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 86: u = 419 + 86*512 = 44451, B = 25603858, arrivals 139/112. -/
theorem cell8_arrivals :
    iter 139 25603858 = 1 ∧ iter 112 230434721 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25603858 ↔ P 230434721 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 25603858 ≠ iter k 230434721 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 86: u = 675 + 86*1024 = 88739, B = 51113746, arrivals 94/159. -/
theorem cell9_arrivals :
    iter 94 51113746 = 1 ∧ iter 159 460023713 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51113746 ↔ P 460023713 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 51113746 ≠ iter k 460023713 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 86: u = 163 + 86*2048 = 176291, B = 101543698, arrivals 76/95. -/
theorem cell10_arrivals :
    iter 76 101543698 = 1 ∧ iter 95 913893281 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101543698 ↔ P 913893281 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 101543698 ≠ iter k 913893281 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 86: u = 1187 + 86*4096 = 353443, B = 203583250, arrivals 188/153. -/
theorem cell11_arrivals :
    iter 188 203583250 = 1 ∧ iter 153 1832249249 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203583250 ↔ P 1832249249 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 203583250 ≠ iter k 1832249249 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 86: u = 7331 + 86*8192 = 711843, B = 410021650, arrivals 162/181. -/
theorem cell12_arrivals :
    iter 162 410021650 = 1 ∧ iter 181 3690194849 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 410021650 ↔ P 3690194849 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 410021650 ≠ iter k 3690194849 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 86: u = 3235 + 86*16384 = 1412259, B = 813461266, arrivals 136/136. -/
theorem cell13_arrivals :
    iter 136 813461266 = 1 ∧ iter 136 7321151393 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 813461266 ↔ P 7321151393 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 46, value 362765. -/
theorem cell13_meet : iter 46 813461266 = iter 46 7321151393 := by
  decide +kernel
/-- Cell 14 at j = 86: u = 11427 + 86*32768 = 2829475, B = 1629777682, arrivals 145/110. -/
theorem cell14_arrivals :
    iter 145 1629777682 = 1 ∧ iter 110 14667999137 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1629777682 ↔ P 14667999137 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 1629777682 ≠ iter k 14667999137 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 86: u = 27811 + 86*131072 = 11300003, B = 6508801810, arrivals 96/166. -/
theorem cell16_arrivals :
    iter 96 6508801810 = 1 ∧ iter 166 58579216289 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6508801810 ↔ P 58579216289 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 165, value 2. -/
theorem cell16_meet : iter 165 6508801810 = iter 165 58579216289 := by
  decide +kernel
/-- Cell 17 at j = 86: u = 224419 + 86*262144 = 22768803, B = 13114830610, arrivals 167/259. -/
theorem cell17_arrivals :
    iter 167 13114830610 = 1 ∧ iter 259 118033475489 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13114830610 ↔ P 118033475489 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 258, value 2. -/
theorem cell17_meet : iter 258 13114830610 = iter 258 118033475489 := by
  decide +kernel
/-- Cell 18 at j = 86: u = 93347 + 86*524288 = 45182115, B = 26024898322, arrivals 187/122. -/
theorem cell18_arrivals :
    iter 187 26024898322 = 1 ∧ iter 122 234224084897 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26024898322 ↔ P 234224084897 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 26024898322 ≠ iter k 234224084897 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 86: u = 409824419 + 86*452984832 = 39366519971, B = 22675115503378, arrivals 135/135. -/
theorem cell28_arrivals :
    iter 135 22675115503378 = 1 ∧ iter 135 204076039530401 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22675115503378 ↔ P 204076039530401 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 60, value 149976650. -/
theorem cell28_meet : iter 60 22675115503378 = iter 60 204076039530401 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 86: [5, 6, 7, 8, 9, 10, 11, 12, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3172114 ≠ iter k 28549025 ∧
    iter k 6397714 ≠ iter k 57579425 ∧
    iter k 12701458 ≠ iter k 114313121 ∧
    iter k 25603858 ≠ iter k 230434721 ∧
    iter k 51113746 ≠ iter k 460023713 ∧
    iter k 101543698 ≠ iter k 913893281 ∧
    iter k 203583250 ≠ iter k 1832249249 ∧
    iter k 410021650 ≠ iter k 3690194849 ∧
    iter k 1629777682 ≠ iter k 14667999137 ∧
    iter k 26024898322 ≠ iter k 234224084897 :=
  ⟨cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ86
