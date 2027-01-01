set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1657.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1657, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1657 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1657.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1657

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










/-- Cell 0 at j = 1657: u = 0 + 1657*2 = 3314, B = 1908946, arrivals 178/94. -/
theorem cell0_arrivals :
    iter 178 1908946 = 1 ∧ iter 94 17180513 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1908946 ↔ P 17180513 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 177, value 2. -/
theorem cell0_meet : iter 177 1908946 = iter 177 17180513 := by
  decide +kernel
/-- Cell 1 at j = 1657: u = 1 + 1657*4 = 6629, B = 3818386, arrivals 57/141. -/
theorem cell1_arrivals :
    iter 57 3818386 = 1 ∧ iter 141 34365473 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3818386 ↔ P 34365473 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 140, value 2. -/
theorem cell1_meet : iter 140 3818386 = iter 140 34365473 := by
  decide +kernel
/-- Cell 2 at j = 1657: u = 7 + 1657*8 = 13263, B = 7639570, arrivals 85/88. -/
theorem cell2_arrivals :
    iter 85 7639570 = 1 ∧ iter 88 68756129 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7639570 ↔ P 68756129 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7639570 ≠ iter k 68756129 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1657: u = 11 + 1657*16 = 26523, B = 15277330, arrivals 108/116. -/
theorem cell3_arrivals :
    iter 108 15277330 = 1 ∧ iter 116 137495969 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15277330 ↔ P 137495969 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 115, value 2. -/
theorem cell3_meet : iter 115 15277330 = iter 115 137495969 := by
  decide +kernel
/-- Cell 4 at j = 1657: u = 19 + 1657*32 = 53043, B = 30552850, arrivals 182/144. -/
theorem cell4_arrivals :
    iter 182 30552850 = 1 ∧ iter 144 274975649 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30552850 ↔ P 274975649 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 181, value 2. -/
theorem cell4_meet : iter 181 30552850 = iter 181 274975649 := by
  decide +kernel
/-- Cell 5 at j = 1657: u = 3 + 1657*64 = 106051, B = 61085458, arrivals 145/145. -/
theorem cell5_arrivals :
    iter 145 61085458 = 1 ∧ iter 145 549769121 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61085458 ↔ P 549769121 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 58, value 14546. -/
theorem cell5_meet : iter 58 61085458 = iter 58 549769121 := by
  decide +kernel
/-- Cell 6 at j = 1657: u = 99 + 1657*128 = 212195, B = 122224402, arrivals 89/89. -/
theorem cell6_arrivals :
    iter 89 122224402 = 1 ∧ iter 89 1100019617 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122224402 ↔ P 1100019617 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 13765772. -/
theorem cell6_meet : iter 19 122224402 = iter 19 1100019617 := by
  decide +kernel
/-- Cell 7 at j = 1657: u = 35 + 1657*256 = 424227, B = 244354834, arrivals 101/101. -/
theorem cell7_arrivals :
    iter 101 244354834 = 1 ∧ iter 101 2199193505 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244354834 ↔ P 2199193505 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 36694613. -/
theorem cell7_meet : iter 17 244354834 = iter 17 2199193505 := by
  decide +kernel
/-- Cell 8 at j = 1657: u = 419 + 1657*512 = 848803, B = 488910610, arrivals 148/94. -/
theorem cell8_arrivals :
    iter 148 488910610 = 1 ∧ iter 94 4400195489 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 488910610 ↔ P 4400195489 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 147, value 2. -/
theorem cell8_meet : iter 147 488910610 = iter 147 4400195489 := by
  decide +kernel
/-- Cell 9 at j = 1657: u = 675 + 1657*1024 = 1697443, B = 977727250, arrivals 149/114. -/
theorem cell9_arrivals :
    iter 149 977727250 = 1 ∧ iter 114 8799545249 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 977727250 ↔ P 8799545249 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 977727250 ≠ iter k 8799545249 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1657: u = 163 + 1657*2048 = 3393699, B = 1954770706, arrivals 115/177. -/
theorem cell10_arrivals :
    iter 115 1954770706 = 1 ∧ iter 177 17592936353 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1954770706 ↔ P 17592936353 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 176, value 2. -/
theorem cell10_meet : iter 176 1954770706 = iter 176 17592936353 := by
  decide +kernel
/-- Cell 11 at j = 1657: u = 1187 + 1657*4096 = 6788259, B = 3910037266, arrivals 151/151. -/
theorem cell11_arrivals :
    iter 151 3910037266 = 1 ∧ iter 151 35190335393 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3910037266 ↔ P 35190335393 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 61927859. -/
theorem cell11_meet : iter 25 3910037266 = iter 25 35190335393 := by
  decide +kernel
/-- Cell 12 at j = 1657: u = 7331 + 1657*8192 = 13581475, B = 7822929682, arrivals 114/117. -/
theorem cell12_arrivals :
    iter 114 7822929682 = 1 ∧ iter 117 70406367137 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7822929682 ↔ P 70406367137 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7822929682 ≠ iter k 70406367137 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1657: u = 3235 + 1657*16384 = 27151523, B = 15639277330, arrivals 83/172. -/
theorem cell13_arrivals :
    iter 83 15639277330 = 1 ∧ iter 172 140753495969 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15639277330 ↔ P 140753495969 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15639277330 ≠ iter k 140753495969 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1657: u = 11427 + 1657*32768 = 54308003, B = 31281409810, arrivals 181/154. -/
theorem cell14_arrivals :
    iter 181 31281409810 = 1 ∧ iter 154 281532688289 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31281409810 ↔ P 281532688289 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 31281409810 ≠ iter k 281532688289 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1657: u = 27811 + 1657*131072 = 217214115, B = 125115330322, arrivals 156/156. -/
theorem cell16_arrivals :
    iter 156 125115330322 = 1 ∧ iter 156 1126037972897 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125115330322 ↔ P 1126037972897 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 92887436. -/
theorem cell16_meet : iter 31 125115330322 = iter 31 1126037972897 := by
  decide +kernel
/-- Cell 17 at j = 1657: u = 224419 + 1657*262144 = 434597027, B = 250327887634, arrivals 103/298. -/
theorem cell17_arrivals :
    iter 103 250327887634 = 1 ∧ iter 298 2252950988705 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250327887634 ↔ P 2252950988705 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 250327887634 ≠ iter k 2252950988705 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1657: u = 93347 + 1657*524288 = 868838563, B = 500451012370, arrivals 177/158. -/
theorem cell18_arrivals :
    iter 177 500451012370 = 1 ∧ iter 158 4504059111329 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 500451012370 ↔ P 4504059111329 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 500451012370 ≠ iter k 4504059111329 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1657: u = 409824419 + 1657*452984832 = 751005691043, B = 432579278040850, arrivals 228/125. -/
theorem cell28_arrivals :
    iter 228 432579278040850 = 1 ∧ iter 125 3893213502367649 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 432579278040850 ↔ P 3893213502367649 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 432579278040850 ≠ iter k 3893213502367649 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1657: [2, 9, 12, 13, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7639570 ≠ iter k 68756129 ∧
    iter k 977727250 ≠ iter k 8799545249 ∧
    iter k 7822929682 ≠ iter k 70406367137 ∧
    iter k 15639277330 ≠ iter k 140753495969 ∧
    iter k 31281409810 ≠ iter k 281532688289 ∧
    iter k 250327887634 ≠ iter k 2252950988705 ∧
    iter k 500451012370 ≠ iter k 4504059111329 ∧
    iter k 432579278040850 ≠ iter k 3893213502367649 :=
  ⟨cell2_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1657
