set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 139.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 139, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 139 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 139.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ139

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










/-- Cell 0 at j = 139: u = 0 + 139*2 = 278, B = 160210, arrivals 92/138. -/
theorem cell0_arrivals :
    iter 92 160210 = 1 ∧ iter 138 1441889 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160210 ↔ P 1441889 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 137, value 2. -/
theorem cell0_meet : iter 137 160210 = iter 137 1441889 := by
  decide +kernel
/-- Cell 1 at j = 139: u = 1 + 139*4 = 557, B = 320914, arrivals 82/166. -/
theorem cell1_arrivals :
    iter 82 320914 = 1 ∧ iter 166 2888225 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 320914 ↔ P 2888225 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 165, value 2. -/
theorem cell1_meet : iter 165 320914 = iter 165 2888225 := by
  decide +kernel
/-- Cell 2 at j = 139: u = 7 + 139*8 = 1119, B = 644626, arrivals 86/121. -/
theorem cell2_arrivals :
    iter 86 644626 = 1 ∧ iter 121 5801633 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 644626 ↔ P 5801633 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 644626 ≠ iter k 5801633 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 139: u = 11 + 139*16 = 2235, B = 1287442, arrivals 114/114. -/
theorem cell3_arrivals :
    iter 114 1287442 = 1 ∧ iter 114 11586977 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1287442 ↔ P 11586977 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 46, value 5168. -/
theorem cell3_meet : iter 46 1287442 = iter 46 11586977 := by
  decide +kernel
/-- Cell 4 at j = 139: u = 19 + 139*32 = 4467, B = 2573074, arrivals 85/123. -/
theorem cell4_arrivals :
    iter 85 2573074 = 1 ∧ iter 123 23157665 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2573074 ↔ P 23157665 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 122, value 2. -/
theorem cell4_meet : iter 122 2573074 = iter 122 23157665 := by
  decide +kernel
/-- Cell 5 at j = 139: u = 3 + 139*64 = 8899, B = 5125906, arrivals 116/227. -/
theorem cell5_arrivals :
    iter 116 5125906 = 1 ∧ iter 227 46133153 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5125906 ↔ P 46133153 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 5125906 ≠ iter k 46133153 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 139: u = 99 + 139*128 = 17891, B = 10305298, arrivals 163/87. -/
theorem cell6_arrivals :
    iter 163 10305298 = 1 ∧ iter 87 92747681 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10305298 ↔ P 92747681 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 162, value 2. -/
theorem cell6_meet : iter 162 10305298 = iter 162 92747681 := by
  decide +kernel
/-- Cell 7 at j = 139: u = 35 + 139*256 = 35619, B = 20516626, arrivals 164/164. -/
theorem cell7_arrivals :
    iter 164 20516626 = 1 ∧ iter 164 184649633 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20516626 ↔ P 184649633 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 29, value 1645040. -/
theorem cell7_meet : iter 29 20516626 = iter 29 184649633 := by
  decide +kernel
/-- Cell 8 at j = 139: u = 419 + 139*512 = 71587, B = 41234194, arrivals 146/146. -/
theorem cell8_arrivals :
    iter 146 41234194 = 1 ∧ iter 146 371107745 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41234194 ↔ P 371107745 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 80, value 47. -/
theorem cell8_meet : iter 80 41234194 = iter 80 371107745 := by
  decide +kernel
/-- Cell 9 at j = 139: u = 675 + 139*1024 = 143011, B = 82374418, arrivals 166/166. -/
theorem cell9_arrivals :
    iter 166 82374418 = 1 ∧ iter 166 741369761 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82374418 ↔ P 741369761 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 80, value 830. -/
theorem cell9_meet : iter 80 82374418 = iter 80 741369761 := by
  decide +kernel
/-- Cell 10 at j = 139: u = 163 + 139*2048 = 284835, B = 164065042, arrivals 121/75. -/
theorem cell10_arrivals :
    iter 121 164065042 = 1 ∧ iter 75 1476585377 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164065042 ↔ P 1476585377 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 120, value 2. -/
theorem cell10_meet : iter 120 164065042 = iter 120 1476585377 := by
  decide +kernel
/-- Cell 11 at j = 139: u = 1187 + 139*4096 = 570531, B = 328625938, arrivals 84/84. -/
theorem cell11_arrivals :
    iter 84 328625938 = 1 ∧ iter 84 2957633441 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 328625938 ↔ P 2957633441 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 33, value 548948. -/
theorem cell11_meet : iter 33 328625938 = iter 33 2957633441 := by
  decide +kernel
/-- Cell 12 at j = 139: u = 7331 + 139*8192 = 1146019, B = 660107026, arrivals 93/93. -/
theorem cell12_arrivals :
    iter 93 660107026 = 1 ∧ iter 93 5940963233 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 660107026 ↔ P 5940963233 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 43, value 261668. -/
theorem cell12_meet : iter 43 660107026 = iter 43 5940963233 := by
  decide +kernel
/-- Cell 13 at j = 139: u = 3235 + 139*16384 = 2280611, B = 1313632018, arrivals 94/162. -/
theorem cell13_arrivals :
    iter 94 1313632018 = 1 ∧ iter 162 11822688161 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1313632018 ↔ P 11822688161 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 161, value 2. -/
theorem cell13_meet : iter 161 1313632018 = iter 161 11822688161 := by
  decide +kernel
/-- Cell 14 at j = 139: u = 11427 + 139*32768 = 4566179, B = 2630119186, arrivals 133/163. -/
theorem cell14_arrivals :
    iter 133 2630119186 = 1 ∧ iter 163 23671072673 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2630119186 ↔ P 23671072673 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 162, value 2. -/
theorem cell14_meet : iter 162 2630119186 = iter 162 23671072673 := by
  decide +kernel
/-- Cell 16 at j = 139: u = 27811 + 139*131072 = 18246819, B = 10510167826, arrivals 154/154. -/
theorem cell16_arrivals :
    iter 154 10510167826 = 1 ∧ iter 154 94591510433 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10510167826 ↔ P 94591510433 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 47, value 86798. -/
theorem cell16_meet : iter 47 10510167826 = iter 47 94591510433 := by
  decide +kernel
/-- Cell 17 at j = 139: u = 224419 + 139*262144 = 36662435, B = 21117562642, arrivals 139/174. -/
theorem cell17_arrivals :
    iter 139 21117562642 = 1 ∧ iter 174 190058063777 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21117562642 ↔ P 190058063777 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 21117562642 ≠ iter k 190058063777 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 139: u = 93347 + 139*524288 = 72969379, B = 42030362386, arrivals 102/151. -/
theorem cell18_arrivals :
    iter 102 42030362386 = 1 ∧ iter 151 378273261473 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42030362386 ↔ P 378273261473 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 42030362386 ≠ iter k 378273261473 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 139: u = 409824419 + 139*452984832 = 63374716067, B = 36503836454674, arrivals 191/153. -/
theorem cell28_arrivals :
    iter 191 36503836454674 = 1 ∧ iter 153 328534528092065 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36503836454674 ↔ P 328534528092065 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 190, value 2. -/
theorem cell28_meet : iter 190 36503836454674 = iter 190 328534528092065 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 139: [2, 5, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 644626 ≠ iter k 5801633 ∧
    iter k 5125906 ≠ iter k 46133153 ∧
    iter k 21117562642 ≠ iter k 190058063777 ∧
    iter k 42030362386 ≠ iter k 378273261473 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ139
