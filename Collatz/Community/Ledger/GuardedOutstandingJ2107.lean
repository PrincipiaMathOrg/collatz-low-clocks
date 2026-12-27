set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2107.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2107, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2107 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2107.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2107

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










/-- Cell 0 at j = 2107: u = 0 + 2107*2 = 4214, B = 2427346, arrivals 153/153. -/
theorem cell0_arrivals :
    iter 153 2427346 = 1 ∧ iter 153 21846113 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2427346 ↔ P 21846113 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 45, value 19487. -/
theorem cell0_meet : iter 45 2427346 = iter 45 21846113 := by
  decide +kernel
/-- Cell 1 at j = 2107: u = 1 + 2107*4 = 8429, B = 4855186, arrivals 108/127. -/
theorem cell1_arrivals :
    iter 108 4855186 = 1 ∧ iter 127 43696673 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4855186 ↔ P 43696673 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4855186 ≠ iter k 43696673 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2107: u = 7 + 2107*8 = 16863, B = 9713170, arrivals 147/128. -/
theorem cell2_arrivals :
    iter 147 9713170 = 1 ∧ iter 128 87418529 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9713170 ↔ P 87418529 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9713170 ≠ iter k 87418529 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2107: u = 11 + 2107*16 = 33723, B = 19424530, arrivals 132/175. -/
theorem cell3_arrivals :
    iter 132 19424530 = 1 ∧ iter 175 174820769 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19424530 ↔ P 174820769 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 19424530 ≠ iter k 174820769 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2107: u = 19 + 2107*32 = 67443, B = 38847250, arrivals 149/133. -/
theorem cell4_arrivals :
    iter 149 38847250 = 1 ∧ iter 133 349625249 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38847250 ↔ P 349625249 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 148, value 2. -/
theorem cell4_meet : iter 148 38847250 = iter 148 349625249 := by
  decide +kernel
/-- Cell 5 at j = 2107: u = 3 + 2107*64 = 134851, B = 77674258, arrivals 85/134. -/
theorem cell5_arrivals :
    iter 85 77674258 = 1 ∧ iter 134 699068321 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77674258 ↔ P 699068321 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 77674258 ≠ iter k 699068321 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2107: u = 99 + 2107*128 = 269795, B = 155402002, arrivals 151/205. -/
theorem cell6_arrivals :
    iter 151 155402002 = 1 ∧ iter 205 1398618017 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155402002 ↔ P 1398618017 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 204, value 2. -/
theorem cell6_meet : iter 204 155402002 = iter 204 1398618017 := by
  decide +kernel
/-- Cell 7 at j = 2107: u = 35 + 2107*256 = 539427, B = 310710034, arrivals 87/179. -/
theorem cell7_arrivals :
    iter 87 310710034 = 1 ∧ iter 179 2796390305 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310710034 ↔ P 2796390305 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 178, value 2. -/
theorem cell7_meet : iter 178 310710034 = iter 178 2796390305 := by
  decide +kernel
/-- Cell 8 at j = 2107: u = 419 + 2107*512 = 1079203, B = 621621010, arrivals 142/137. -/
theorem cell8_arrivals :
    iter 142 621621010 = 1 ∧ iter 137 5594589089 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 621621010 ↔ P 5594589089 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 621621010 ≠ iter k 5594589089 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2107: u = 675 + 2107*1024 = 2158243, B = 1243148050, arrivals 154/154. -/
theorem cell9_arrivals :
    iter 154 1243148050 = 1 ∧ iter 154 11188332449 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1243148050 ↔ P 11188332449 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 82, value 9377. -/
theorem cell9_meet : iter 82 1243148050 = iter 82 11188332449 := by
  decide +kernel
/-- Cell 10 at j = 2107: u = 163 + 2107*2048 = 4315299, B = 2485612306, arrivals 144/190. -/
theorem cell10_arrivals :
    iter 144 2485612306 = 1 ∧ iter 190 22370510753 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2485612306 ↔ P 22370510753 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 189, value 2. -/
theorem cell10_meet : iter 189 2485612306 = iter 189 22370510753 := by
  decide +kernel
/-- Cell 11 at j = 2107: u = 1187 + 2107*4096 = 8631459, B = 4971720466, arrivals 175/140. -/
theorem cell11_arrivals :
    iter 175 4971720466 = 1 ∧ iter 140 44745484193 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4971720466 ↔ P 44745484193 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4971720466 ≠ iter k 44745484193 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2107: u = 7331 + 2107*8192 = 17267875, B = 9946296082, arrivals 157/141. -/
theorem cell12_arrivals :
    iter 157 9946296082 = 1 ∧ iter 141 89516664737 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9946296082 ↔ P 89516664737 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 156, value 2. -/
theorem cell12_meet : iter 156 9946296082 = iter 156 89516664737 := by
  decide +kernel
/-- Cell 13 at j = 2107: u = 3235 + 2107*16384 = 34524323, B = 19886010130, arrivals 204/142. -/
theorem cell13_arrivals :
    iter 204 19886010130 = 1 ∧ iter 142 178974091169 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19886010130 ↔ P 178974091169 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 203, value 2. -/
theorem cell13_meet : iter 203 19886010130 = iter 203 178974091169 := by
  decide +kernel
/-- Cell 14 at j = 2107: u = 11427 + 2107*32768 = 69053603, B = 39774875410, arrivals 143/232. -/
theorem cell14_arrivals :
    iter 143 39774875410 = 1 ∧ iter 232 357973878689 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39774875410 ↔ P 357973878689 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 39774875410 ≠ iter k 357973878689 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2107: u = 27811 + 2107*131072 = 276196515, B = 159089192722, arrivals 145/145. -/
theorem cell16_arrivals :
    iter 145 159089192722 = 1 ∧ iter 145 1431802734497 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159089192722 ↔ P 1431802734497 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 314960330. -/
theorem cell16_meet : iter 28 159089192722 = iter 28 1431802734497 := by
  decide +kernel
/-- Cell 17 at j = 2107: u = 224419 + 2107*262144 = 552561827, B = 318275612434, arrivals 146/216. -/
theorem cell17_arrivals :
    iter 146 318275612434 = 1 ∧ iter 216 2864480511905 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 318275612434 ↔ P 2864480511905 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 215, value 2. -/
theorem cell17_meet : iter 215 318275612434 = iter 215 2864480511905 := by
  decide +kernel
/-- Cell 18 at j = 2107: u = 93347 + 2107*524288 = 1104768163, B = 636346461970, arrivals 190/217. -/
theorem cell18_arrivals :
    iter 190 636346461970 = 1 ∧ iter 217 5727118157729 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 636346461970 ↔ P 5727118157729 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 636346461970 ≠ iter k 5727118157729 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2107: u = 409824419 + 2107*452984832 = 954848865443, B = 549992946495250, arrivals 233/233. -/
theorem cell28_arrivals :
    iter 233 549992946495250 = 1 ∧ iter 233 4949936518457249 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 549992946495250 ↔ P 4949936518457249 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 54, value 2095336319240. -/
theorem cell28_meet : iter 54 549992946495250 = iter 54 4949936518457249 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2107: [1, 2, 3, 5, 8, 11, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4855186 ≠ iter k 43696673 ∧
    iter k 9713170 ≠ iter k 87418529 ∧
    iter k 19424530 ≠ iter k 174820769 ∧
    iter k 77674258 ≠ iter k 699068321 ∧
    iter k 621621010 ≠ iter k 5594589089 ∧
    iter k 4971720466 ≠ iter k 44745484193 ∧
    iter k 39774875410 ≠ iter k 357973878689 ∧
    iter k 636346461970 ≠ iter k 5727118157729 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell11_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2107
