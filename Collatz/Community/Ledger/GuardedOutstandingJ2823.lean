set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2823.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2823, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2823 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2823.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2823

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










/-- Cell 0 at j = 2823: u = 0 + 2823*2 = 5646, B = 3252178, arrivals 98/98. -/
theorem cell0_arrivals :
    iter 98 3252178 = 1 ∧ iter 98 29269601 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3252178 ↔ P 29269601 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 23, value 618104. -/
theorem cell0_meet : iter 23 3252178 = iter 23 29269601 := by
  decide +kernel
/-- Cell 1 at j = 2823: u = 1 + 2823*4 = 11293, B = 6504850, arrivals 64/175. -/
theorem cell1_arrivals :
    iter 64 6504850 = 1 ∧ iter 175 58543649 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6504850 ↔ P 58543649 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6504850 ≠ iter k 58543649 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2823: u = 7 + 2823*8 = 22591, B = 13012498, arrivals 138/157. -/
theorem cell2_arrivals :
    iter 138 13012498 = 1 ∧ iter 157 117112481 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13012498 ↔ P 117112481 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13012498 ≠ iter k 117112481 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2823: u = 11 + 2823*16 = 45179, B = 26023186, arrivals 50/101. -/
theorem cell3_arrivals :
    iter 50 26023186 = 1 ∧ iter 101 234208673 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26023186 ↔ P 234208673 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26023186 ≠ iter k 234208673 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2823: u = 19 + 2823*32 = 90355, B = 52044562, arrivals 105/121. -/
theorem cell4_arrivals :
    iter 105 52044562 = 1 ∧ iter 121 468401057 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52044562 ↔ P 468401057 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 120, value 2. -/
theorem cell4_meet : iter 120 52044562 = iter 120 468401057 := by
  decide +kernel
/-- Cell 5 at j = 2823: u = 3 + 2823*64 = 180675, B = 104068882, arrivals 141/122. -/
theorem cell5_arrivals :
    iter 141 104068882 = 1 ∧ iter 122 936619937 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104068882 ↔ P 936619937 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 104068882 ≠ iter k 936619937 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2823: u = 99 + 2823*128 = 361443, B = 208191250, arrivals 161/104. -/
theorem cell6_arrivals :
    iter 161 208191250 = 1 ∧ iter 104 1873721249 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208191250 ↔ P 1873721249 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 208191250 ≠ iter k 1873721249 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2823: u = 35 + 2823*256 = 722723, B = 416288530, arrivals 105/151. -/
theorem cell7_arrivals :
    iter 105 416288530 = 1 ∧ iter 151 3746596769 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 416288530 ↔ P 3746596769 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 150, value 2. -/
theorem cell7_meet : iter 150 416288530 = iter 150 3746596769 := by
  decide +kernel
/-- Cell 8 at j = 2823: u = 419 + 2823*512 = 1445795, B = 832778002, arrivals 163/163. -/
theorem cell8_arrivals :
    iter 163 832778002 = 1 ∧ iter 163 7495002017 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 832778002 ↔ P 7495002017 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 39, value 5281832. -/
theorem cell8_meet : iter 39 832778002 = iter 39 7495002017 := by
  decide +kernel
/-- Cell 9 at j = 2823: u = 675 + 2823*1024 = 2891427, B = 1665462034, arrivals 191/126. -/
theorem cell9_arrivals :
    iter 191 1665462034 = 1 ∧ iter 126 14989158305 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1665462034 ↔ P 14989158305 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1665462034 ≠ iter k 14989158305 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2823: u = 163 + 2823*2048 = 5781667, B = 3330240274, arrivals 108/108. -/
theorem cell10_arrivals :
    iter 108 3330240274 = 1 ∧ iter 108 29972162465 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3330240274 ↔ P 29972162465 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 83, value 1397. -/
theorem cell10_meet : iter 83 3330240274 = iter 83 29972162465 := by
  decide +kernel
/-- Cell 11 at j = 2823: u = 1187 + 2823*4096 = 11564195, B = 6660976402, arrivals 185/109. -/
theorem cell11_arrivals :
    iter 185 6660976402 = 1 ∧ iter 109 59948787617 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6660976402 ↔ P 59948787617 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 184, value 2. -/
theorem cell11_meet : iter 184 6660976402 = iter 184 59948787617 := by
  decide +kernel
/-- Cell 12 at j = 2823: u = 7331 + 2823*8192 = 23133347, B = 13324807954, arrivals 167/110. -/
theorem cell12_arrivals :
    iter 167 13324807954 = 1 ∧ iter 110 119923271585 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13324807954 ↔ P 119923271585 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13324807954 ≠ iter k 119923271585 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2823: u = 3235 + 2823*16384 = 46255267, B = 26643033874, arrivals 187/187. -/
theorem cell13_arrivals :
    iter 187 26643033874 = 1 ∧ iter 187 239787304865 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26643033874 ↔ P 239787304865 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 51, value 3341675. -/
theorem cell13_meet : iter 51 26643033874 = iter 51 239787304865 := by
  decide +kernel
/-- Cell 14 at j = 2823: u = 11427 + 2823*32768 = 92515491, B = 53288922898, arrivals 158/115. -/
theorem cell14_arrivals :
    iter 158 53288922898 = 1 ∧ iter 115 479600306081 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53288922898 ↔ P 479600306081 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 53288922898 ≠ iter k 479600306081 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2823: u = 27811 + 2823*131072 = 370044067, B = 213145382674, arrivals 198/114. -/
theorem cell16_arrivals :
    iter 198 213145382674 = 1 ∧ iter 114 1918308444065 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213145382674 ↔ P 1918308444065 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 197, value 2. -/
theorem cell16_meet : iter 197 213145382674 = iter 197 1918308444065 := by
  decide +kernel
/-- Cell 17 at j = 2823: u = 224419 + 2823*262144 = 740256931, B = 426387992338, arrivals 199/199. -/
theorem cell17_arrivals :
    iter 199 426387992338 = 1 ∧ iter 199 3837491931041 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 426387992338 ↔ P 3837491931041 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 87, value 301502. -/
theorem cell17_meet : iter 87 426387992338 = iter 87 3837491931041 := by
  decide +kernel
/-- Cell 18 at j = 2823: u = 93347 + 2823*524288 = 1480158371, B = 852571221778, arrivals 162/265. -/
theorem cell18_arrivals :
    iter 162 852571221778 = 1 ∧ iter 265 7673140996001 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 852571221778 ↔ P 7673140996001 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 852571221778 ≠ iter k 7673140996001 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2823: u = 409824419 + 2823*452984832 = 1279186005155, B = 736811138969362, arrivals 205/205. -/
theorem cell28_arrivals :
    iter 205 736811138969362 = 1 ∧ iter 205 6631300250724257 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 736811138969362 ↔ P 6631300250724257 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 140, value 5447. -/
theorem cell28_meet : iter 140 736811138969362 = iter 140 6631300250724257 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2823: [1, 2, 3, 5, 6, 9, 12, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6504850 ≠ iter k 58543649 ∧
    iter k 13012498 ≠ iter k 117112481 ∧
    iter k 26023186 ≠ iter k 234208673 ∧
    iter k 104068882 ≠ iter k 936619937 ∧
    iter k 208191250 ≠ iter k 1873721249 ∧
    iter k 1665462034 ≠ iter k 14989158305 ∧
    iter k 13324807954 ≠ iter k 119923271585 ∧
    iter k 53288922898 ≠ iter k 479600306081 ∧
    iter k 852571221778 ≠ iter k 7673140996001 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2823
