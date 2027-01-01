set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 31.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 31, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 31 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 31.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ31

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










/-- Cell 0 at j = 31: u = 0 + 31*2 = 62, B = 35794, arrivals 139/139. -/
theorem cell0_arrivals :
    iter 139 35794 = 1 ∧ iter 139 322145 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35794 ↔ P 322145 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 62, value 389. -/
theorem cell0_meet : iter 62 35794 = iter 62 322145 := by
  decide +kernel
/-- Cell 1 at j = 31: u = 1 + 31*4 = 125, B = 72082, arrivals 32/64. -/
theorem cell1_arrivals :
    iter 32 72082 = 1 ∧ iter 64 648737 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72082 ↔ P 648737 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 63, value 2. -/
theorem cell1_meet : iter 63 72082 = iter 63 648737 := by
  decide +kernel
/-- Cell 2 at j = 31: u = 7 + 31*8 = 255, B = 146962, arrivals 84/103. -/
theorem cell2_arrivals :
    iter 84 146962 = 1 ∧ iter 103 1322657 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146962 ↔ P 1322657 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 146962 ≠ iter k 1322657 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 31: u = 11 + 31*16 = 507, B = 292114, arrivals 96/96. -/
theorem cell3_arrivals :
    iter 96 292114 = 1 ∧ iter 96 2629025 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292114 ↔ P 2629025 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 24, value 9254. -/
theorem cell3_meet : iter 24 292114 = iter 24 2629025 := by
  decide +kernel
/-- Cell 4 at j = 31: u = 19 + 31*32 = 1011, B = 582418, arrivals 97/189. -/
theorem cell4_arrivals :
    iter 97 582418 = 1 ∧ iter 189 5241761 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 582418 ↔ P 5241761 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 188, value 2. -/
theorem cell4_meet : iter 188 582418 = iter 188 5241761 := by
  decide +kernel
/-- Cell 5 at j = 31: u = 3 + 31*64 = 1987, B = 1144594, arrivals 71/71. -/
theorem cell5_arrivals :
    iter 71 1144594 = 1 ∧ iter 71 10301345 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1144594 ↔ P 10301345 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 26, value 81578. -/
theorem cell5_meet : iter 26 1144594 = iter 26 10301345 := by
  decide +kernel
/-- Cell 6 at j = 31: u = 99 + 31*128 = 4067, B = 2342674, arrivals 126/126. -/
theorem cell6_arrivals :
    iter 126 2342674 = 1 ∧ iter 126 21084065 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2342674 ↔ P 21084065 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 60, value 47. -/
theorem cell6_meet : iter 60 2342674 = iter 60 21084065 := by
  decide +kernel
/-- Cell 7 at j = 31: u = 35 + 31*256 = 7971, B = 4591378, arrivals 127/127. -/
theorem cell7_arrivals :
    iter 127 4591378 = 1 ∧ iter 127 41322401 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4591378 ↔ P 41322401 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 1034228. -/
theorem cell7_meet : iter 18 4591378 = iter 18 41322401 := by
  decide +kernel
/-- Cell 8 at j = 31: u = 419 + 31*512 = 16291, B = 9383698, arrivals 90/90. -/
theorem cell8_arrivals :
    iter 90 9383698 = 1 ∧ iter 90 84453281 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9383698 ↔ P 84453281 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 222932. -/
theorem cell8_meet : iter 26 9383698 = iter 26 84453281 := by
  decide +kernel
/-- Cell 9 at j = 31: u = 675 + 31*1024 = 32419, B = 18673426, arrivals 129/129. -/
theorem cell9_arrivals :
    iter 129 18673426 = 1 ∧ iter 129 168060833 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18673426 ↔ P 168060833 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 39, value 13160. -/
theorem cell9_meet : iter 39 18673426 = iter 39 168060833 := by
  decide +kernel
/-- Cell 10 at j = 31: u = 163 + 31*2048 = 63651, B = 36663058, arrivals 149/111. -/
theorem cell10_arrivals :
    iter 149 36663058 = 1 ∧ iter 111 329967521 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36663058 ↔ P 329967521 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 148, value 2. -/
theorem cell10_meet : iter 148 36663058 = iter 148 329967521 := by
  decide +kernel
/-- Cell 11 at j = 31: u = 1187 + 31*4096 = 128163, B = 73821970, arrivals 150/126. -/
theorem cell11_arrivals :
    iter 150 73821970 = 1 ∧ iter 126 664397729 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73821970 ↔ P 664397729 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 149, value 2. -/
theorem cell11_meet : iter 149 73821970 = iter 149 664397729 := by
  decide +kernel
/-- Cell 12 at j = 31: u = 7331 + 31*8192 = 261283, B = 150499090, arrivals 94/94. -/
theorem cell12_arrivals :
    iter 94 150499090 = 1 ∧ iter 94 1354491809 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150499090 ↔ P 1354491809 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 79, value 38. -/
theorem cell12_meet : iter 79 150499090 = iter 79 1354491809 := by
  decide +kernel
/-- Cell 13 at j = 31: u = 3235 + 31*16384 = 511139, B = 294416146, arrivals 152/217. -/
theorem cell13_arrivals :
    iter 152 294416146 = 1 ∧ iter 217 2649745313 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294416146 ↔ P 2649745313 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 294416146 ≠ iter k 2649745313 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 31: u = 11427 + 31*32768 = 1027235, B = 591687442, arrivals 115/115. -/
theorem cell14_arrivals :
    iter 115 591687442 = 1 ∧ iter 115 5325186977 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 591687442 ↔ P 5325186977 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 91, value 236. -/
theorem cell14_meet : iter 91 591687442 = iter 91 5325186977 := by
  decide +kernel
/-- Cell 16 at j = 31: u = 27811 + 31*131072 = 4091043, B = 2356440850, arrivals 79/147. -/
theorem cell16_arrivals :
    iter 79 2356440850 = 1 ∧ iter 147 21207967649 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2356440850 ↔ P 21207967649 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 146, value 2. -/
theorem cell16_meet : iter 146 2356440850 = iter 146 21207967649 := by
  decide +kernel
/-- Cell 17 at j = 31: u = 224419 + 31*262144 = 8350883, B = 4810108690, arrivals 156/145. -/
theorem cell17_arrivals :
    iter 156 4810108690 = 1 ∧ iter 145 43290978209 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4810108690 ↔ P 43290978209 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 4810108690 ≠ iter k 43290978209 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 31: u = 93347 + 31*524288 = 16346275, B = 9415454482, arrivals 149/222. -/
theorem cell18_arrivals :
    iter 149 9415454482 = 1 ∧ iter 222 84739090337 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9415454482 ↔ P 84739090337 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 9415454482 ≠ iter k 84739090337 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 31: u = 409824419 + 31*452984832 = 14452354211, B = 8324556025618, arrivals 154/132. -/
theorem cell28_arrivals :
    iter 154 8324556025618 = 1 ∧ iter 132 74921004230561 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8324556025618 ↔ P 74921004230561 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 153, value 2. -/
theorem cell28_meet : iter 153 8324556025618 = iter 153 74921004230561 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 31: [2, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 146962 ≠ iter k 1322657 ∧
    iter k 294416146 ≠ iter k 2649745313 ∧
    iter k 4810108690 ≠ iter k 43290978209 ∧
    iter k 9415454482 ≠ iter k 84739090337 :=
  ⟨cell2_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ31
