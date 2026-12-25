set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2439.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2439, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2439 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2439.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2439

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










/-- Cell 0 at j = 2439: u = 0 + 2439*2 = 4878, B = 2809810, arrivals 74/74. -/
theorem cell0_arrivals :
    iter 74 2809810 = 1 ∧ iter 74 25288289 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2809810 ↔ P 25288289 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 36, value 15842. -/
theorem cell0_meet : iter 36 2809810 = iter 36 25288289 := by
  decide +kernel
/-- Cell 1 at j = 2439: u = 1 + 2439*4 = 9757, B = 5620114, arrivals 105/75. -/
theorem cell1_arrivals :
    iter 105 5620114 = 1 ∧ iter 75 50581025 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5620114 ↔ P 50581025 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 104, value 2. -/
theorem cell1_meet : iter 104 5620114 = iter 104 50581025 := by
  decide +kernel
/-- Cell 2 at j = 2439: u = 7 + 2439*8 = 19519, B = 11243026, arrivals 144/114. -/
theorem cell2_arrivals :
    iter 144 11243026 = 1 ∧ iter 114 101187233 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11243026 ↔ P 101187233 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 143, value 2. -/
theorem cell2_meet : iter 143 11243026 = iter 143 101187233 := by
  decide +kernel
/-- Cell 3 at j = 2439: u = 11 + 2439*16 = 39035, B = 22484242, arrivals 145/77. -/
theorem cell3_arrivals :
    iter 145 22484242 = 1 ∧ iter 77 202358177 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22484242 ↔ P 202358177 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 144, value 2. -/
theorem cell3_meet : iter 144 22484242 = iter 144 202358177 := by
  decide +kernel
/-- Cell 4 at j = 2439: u = 19 + 2439*32 = 78067, B = 44966674, arrivals 108/181. -/
theorem cell4_arrivals :
    iter 108 44966674 = 1 ∧ iter 181 404700065 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44966674 ↔ P 404700065 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 44966674 ≠ iter k 404700065 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2439: u = 3 + 2439*64 = 156099, B = 89913106, arrivals 182/98. -/
theorem cell5_arrivals :
    iter 182 89913106 = 1 ∧ iter 98 809217953 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89913106 ↔ P 809217953 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 181, value 2. -/
theorem cell5_meet : iter 181 89913106 = iter 181 809217953 := by
  decide +kernel
/-- Cell 6 at j = 2439: u = 99 + 2439*128 = 312291, B = 179879698, arrivals 370/99. -/
theorem cell6_arrivals :
    iter 370 179879698 = 1 ∧ iter 99 1618917281 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179879698 ↔ P 1618917281 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 179879698 ≠ iter k 1618917281 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2439: u = 35 + 2439*256 = 624419, B = 359665426, arrivals 184/184. -/
theorem cell7_arrivals :
    iter 184 359665426 = 1 ∧ iter 184 3236988833 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 359665426 ↔ P 3236988833 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 27, value 12817001. -/
theorem cell7_meet : iter 27 359665426 = iter 27 3236988833 := by
  decide +kernel
/-- Cell 8 at j = 2439: u = 419 + 2439*512 = 1249187, B = 719531794, arrivals 96/82. -/
theorem cell8_arrivals :
    iter 96 719531794 = 1 ∧ iter 82 6475786145 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 719531794 ↔ P 6475786145 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 95, value 2. -/
theorem cell8_meet : iter 95 719531794 = iter 95 6475786145 := by
  decide +kernel
/-- Cell 9 at j = 2439: u = 675 + 2439*1024 = 2498211, B = 1438969618, arrivals 113/102. -/
theorem cell9_arrivals :
    iter 113 1438969618 = 1 ∧ iter 102 12950726561 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1438969618 ↔ P 12950726561 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1438969618 ≠ iter k 12950726561 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2439: u = 163 + 2439*2048 = 4995235, B = 2877255442, arrivals 84/187. -/
theorem cell10_arrivals :
    iter 84 2877255442 = 1 ∧ iter 187 25895298977 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2877255442 ↔ P 25895298977 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2877255442 ≠ iter k 25895298977 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2439: u = 1187 + 2439*4096 = 9991331, B = 5755006738, arrivals 115/134. -/
theorem cell11_arrivals :
    iter 115 5755006738 = 1 ∧ iter 134 51795060641 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5755006738 ↔ P 51795060641 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5755006738 ≠ iter k 51795060641 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2439: u = 7331 + 2439*8192 = 19987619, B = 11512868626, arrivals 124/216. -/
theorem cell12_arrivals :
    iter 124 11512868626 = 1 ∧ iter 216 103615817633 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11512868626 ↔ P 103615817633 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 215, value 2. -/
theorem cell12_meet : iter 215 11512868626 = iter 215 103615817633 := by
  decide +kernel
/-- Cell 13 at j = 2439: u = 3235 + 2439*16384 = 39963811, B = 23019155218, arrivals 106/171. -/
theorem cell13_arrivals :
    iter 106 23019155218 = 1 ∧ iter 171 207172396961 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23019155218 ↔ P 207172396961 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23019155218 ≠ iter k 207172396961 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2439: u = 11427 + 2439*32768 = 79932579, B = 46041165586, arrivals 191/186. -/
theorem cell14_arrivals :
    iter 191 46041165586 = 1 ∧ iter 186 414370490273 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46041165586 ↔ P 414370490273 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 46041165586 ≠ iter k 414370490273 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2439: u = 27811 + 2439*131072 = 319712419, B = 184154353426, arrivals 109/109. -/
theorem cell16_arrivals :
    iter 109 184154353426 = 1 ∧ iter 109 1657389180833 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184154353426 ↔ P 1657389180833 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 410156588. -/
theorem cell16_meet : iter 31 184154353426 = iter 31 1657389180833 := by
  decide +kernel
/-- Cell 17 at j = 2439: u = 224419 + 2439*262144 = 639593635, B = 368405933842, arrivals 232/159. -/
theorem cell17_arrivals :
    iter 232 368405933842 = 1 ∧ iter 159 3315653404577 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 368405933842 ↔ P 3315653404577 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 368405933842 ≠ iter k 3315653404577 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2439: u = 93347 + 2439*524288 = 1278831779, B = 736607104786, arrivals 187/187. -/
theorem cell18_arrivals :
    iter 187 736607104786 = 1 ∧ iter 187 6629463943073 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 736607104786 ↔ P 6629463943073 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 88, value 260435. -/
theorem cell18_meet : iter 88 736607104786 = iter 88 6629463943073 := by
  decide +kernel
/-- Cell 28 at j = 2439: u = 409824419 + 2439*452984832 = 1105239829667, B = 636618141888274, arrivals 181/211. -/
theorem cell28_arrivals :
    iter 181 636618141888274 = 1 ∧ iter 211 5729563276994465 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 636618141888274 ↔ P 5729563276994465 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 210, value 2. -/
theorem cell28_meet : iter 210 636618141888274 = iter 210 5729563276994465 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2439: [4, 6, 9, 10, 11, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 44966674 ≠ iter k 404700065 ∧
    iter k 179879698 ≠ iter k 1618917281 ∧
    iter k 1438969618 ≠ iter k 12950726561 ∧
    iter k 2877255442 ≠ iter k 25895298977 ∧
    iter k 5755006738 ≠ iter k 51795060641 ∧
    iter k 23019155218 ≠ iter k 207172396961 ∧
    iter k 46041165586 ≠ iter k 414370490273 ∧
    iter k 368405933842 ≠ iter k 3315653404577 :=
  ⟨cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2439
