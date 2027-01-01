set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 126.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 126, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 126 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 126.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ126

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










/-- Cell 0 at j = 126: u = 0 + 126*2 = 252, B = 145234, arrivals 57/103. -/
theorem cell0_arrivals :
    iter 57 145234 = 1 ∧ iter 103 1307105 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145234 ↔ P 1307105 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 102, value 2. -/
theorem cell0_meet : iter 102 145234 = iter 102 1307105 := by
  decide +kernel
/-- Cell 1 at j = 126: u = 1 + 126*4 = 505, B = 290962, arrivals 85/58. -/
theorem cell1_arrivals :
    iter 85 290962 = 1 ∧ iter 58 2618657 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290962 ↔ P 2618657 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 290962 ≠ iter k 2618657 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 126: u = 7 + 126*8 = 1015, B = 584722, arrivals 97/86. -/
theorem cell2_arrivals :
    iter 97 584722 = 1 ∧ iter 86 5262497 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 584722 ↔ P 5262497 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 584722 ≠ iter k 5262497 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 126: u = 11 + 126*16 = 2027, B = 1167634, arrivals 133/144. -/
theorem cell3_arrivals :
    iter 133 1167634 = 1 ∧ iter 144 10508705 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1167634 ↔ P 10508705 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1167634 ≠ iter k 10508705 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 126: u = 19 + 126*32 = 4051, B = 2333458, arrivals 53/80. -/
theorem cell4_arrivals :
    iter 53 2333458 = 1 ∧ iter 80 21001121 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2333458 ↔ P 21001121 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 2333458 ≠ iter k 21001121 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 126: u = 3 + 126*64 = 8067, B = 4646674, arrivals 127/70. -/
theorem cell5_arrivals :
    iter 127 4646674 = 1 ∧ iter 70 41820065 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4646674 ↔ P 41820065 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 4646674 ≠ iter k 41820065 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 126: u = 99 + 126*128 = 16227, B = 9346834, arrivals 90/147. -/
theorem cell6_arrivals :
    iter 90 9346834 = 1 ∧ iter 147 84121505 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9346834 ↔ P 84121505 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 9346834 ≠ iter k 84121505 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 126: u = 35 + 126*256 = 32291, B = 18599698, arrivals 110/110. -/
theorem cell7_arrivals :
    iter 110 18599698 = 1 ∧ iter 110 167397281 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18599698 ↔ P 167397281 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 36, value 104861. -/
theorem cell7_meet : iter 36 18599698 = iter 36 167397281 := by
  decide +kernel
/-- Cell 8 at j = 126: u = 419 + 126*512 = 64931, B = 37400338, arrivals 106/106. -/
theorem cell8_arrivals :
    iter 106 37400338 = 1 ∧ iter 106 336603041 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37400338 ↔ P 336603041 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 4212290. -/
theorem cell8_meet : iter 19 37400338 = iter 19 336603041 := by
  decide +kernel
/-- Cell 9 at j = 126: u = 675 + 126*1024 = 129699, B = 74706706, arrivals 131/93. -/
theorem cell9_arrivals :
    iter 131 74706706 = 1 ∧ iter 93 672360353 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74706706 ↔ P 672360353 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 130, value 2. -/
theorem cell9_meet : iter 130 74706706 = iter 130 672360353 := by
  decide +kernel
/-- Cell 10 at j = 126: u = 163 + 126*2048 = 258211, B = 148729618, arrivals 67/113. -/
theorem cell10_arrivals :
    iter 67 148729618 = 1 ∧ iter 113 1338566561 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148729618 ↔ P 1338566561 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 112, value 2. -/
theorem cell10_meet : iter 112 148729618 = iter 112 1338566561 := by
  decide +kernel
/-- Cell 11 at j = 126: u = 1187 + 126*4096 = 517283, B = 297955090, arrivals 95/95. -/
theorem cell11_arrivals :
    iter 95 297955090 = 1 ∧ iter 95 2681595809 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297955090 ↔ P 2681595809 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 35, value 373286. -/
theorem cell11_meet : iter 35 297955090 = iter 35 2681595809 := by
  decide +kernel
/-- Cell 12 at j = 126: u = 7331 + 126*8192 = 1039523, B = 598765330, arrivals 126/126. -/
theorem cell12_arrivals :
    iter 126 598765330 = 1 ∧ iter 126 5388887969 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 598765330 ↔ P 5388887969 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 97, value 911. -/
theorem cell12_meet : iter 97 598765330 = iter 97 5388887969 := by
  decide +kernel
/-- Cell 13 at j = 126: u = 3235 + 126*16384 = 2067619, B = 1190948626, arrivals 200/173. -/
theorem cell13_arrivals :
    iter 200 1190948626 = 1 ∧ iter 173 10718537633 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1190948626 ↔ P 10718537633 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1190948626 ≠ iter k 10718537633 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 126: u = 11427 + 126*32768 = 4140195, B = 2384752402, arrivals 155/98. -/
theorem cell14_arrivals :
    iter 155 2384752402 = 1 ∧ iter 98 21462771617 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2384752402 ↔ P 21462771617 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 2384752402 ≠ iter k 21462771617 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 126: u = 27811 + 126*131072 = 16542883, B = 9528700690, arrivals 176/138. -/
theorem cell16_arrivals :
    iter 176 9528700690 = 1 ∧ iter 138 85758306209 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9528700690 ↔ P 85758306209 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 175, value 2. -/
theorem cell16_meet : iter 175 9528700690 = iter 175 85758306209 := by
  decide +kernel
/-- Cell 17 at j = 126: u = 224419 + 126*262144 = 33254563, B = 19154628370, arrivals 204/204. -/
theorem cell17_arrivals :
    iter 204 19154628370 = 1 ∧ iter 204 172391655329 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19154628370 ↔ P 172391655329 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 138, value 47. -/
theorem cell17_meet : iter 138 19154628370 = iter 138 172391655329 := by
  decide +kernel
/-- Cell 18 at j = 126: u = 93347 + 126*524288 = 66153635, B = 38104493842, arrivals 121/186. -/
theorem cell18_arrivals :
    iter 121 38104493842 = 1 ∧ iter 186 342940444577 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38104493842 ↔ P 342940444577 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 38104493842 ≠ iter k 342940444577 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 126: u = 409824419 + 126*452984832 = 57485913251, B = 33111886032658, arrivals 191/202. -/
theorem cell28_arrivals :
    iter 191 33111886032658 = 1 ∧ iter 202 298006974293921 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33111886032658 ↔ P 298006974293921 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 33111886032658 ≠ iter k 298006974293921 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 126: [1, 2, 3, 4, 5, 6, 13, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 290962 ≠ iter k 2618657 ∧
    iter k 584722 ≠ iter k 5262497 ∧
    iter k 1167634 ≠ iter k 10508705 ∧
    iter k 2333458 ≠ iter k 21001121 ∧
    iter k 4646674 ≠ iter k 41820065 ∧
    iter k 9346834 ≠ iter k 84121505 ∧
    iter k 1190948626 ≠ iter k 10718537633 ∧
    iter k 2384752402 ≠ iter k 21462771617 ∧
    iter k 38104493842 ≠ iter k 342940444577 ∧
    iter k 33111886032658 ≠ iter k 298006974293921 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ126
