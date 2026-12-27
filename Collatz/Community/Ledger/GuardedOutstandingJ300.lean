set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 300.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 300, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 300 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 300.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ300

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










/-- Cell 0 at j = 300: u = 0 + 300*2 = 600, B = 345682, arrivals 90/104. -/
theorem cell0_arrivals :
    iter 90 345682 = 1 ∧ iter 104 3111137 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 345682 ↔ P 3111137 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 103, value 2. -/
theorem cell0_meet : iter 103 345682 = iter 103 3111137 := by
  decide +kernel
/-- Cell 1 at j = 300: u = 1 + 300*4 = 1201, B = 691858, arrivals 148/140. -/
theorem cell1_arrivals :
    iter 148 691858 = 1 ∧ iter 140 6226721 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 691858 ↔ P 6226721 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 147, value 2. -/
theorem cell1_meet : iter 147 691858 = iter 147 6226721 := by
  decide +kernel
/-- Cell 2 at j = 300: u = 7 + 300*8 = 2407, B = 1386514, arrivals 122/122. -/
theorem cell2_arrivals :
    iter 122 1386514 = 1 ∧ iter 122 12478625 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1386514 ↔ P 12478625 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 93, value 911. -/
theorem cell2_meet : iter 93 1386514 = iter 93 12478625 := by
  decide +kernel
/-- Cell 3 at j = 300: u = 11 + 300*16 = 4811, B = 2771218, arrivals 58/107. -/
theorem cell3_arrivals :
    iter 58 2771218 = 1 ∧ iter 107 24940961 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2771218 ↔ P 24940961 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2771218 ≠ iter k 24940961 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 300: u = 19 + 300*32 = 9619, B = 5540626, arrivals 59/132. -/
theorem cell4_arrivals :
    iter 59 5540626 = 1 ∧ iter 132 49865633 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5540626 ↔ P 49865633 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 5540626 ≠ iter k 49865633 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 300: u = 3 + 300*64 = 19203, B = 11061010, arrivals 133/179. -/
theorem cell5_arrivals :
    iter 133 11061010 = 1 ∧ iter 179 99549089 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11061010 ↔ P 99549089 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 178, value 2. -/
theorem cell5_meet : iter 178 11061010 = iter 178 99549089 := by
  decide +kernel
/-- Cell 6 at j = 300: u = 99 + 300*128 = 38499, B = 22175506, arrivals 96/96. -/
theorem cell6_arrivals :
    iter 96 22175506 = 1 ∧ iter 96 199579553 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22175506 ↔ P 199579553 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 1873172. -/
theorem cell6_meet : iter 21 22175506 = iter 21 199579553 := by
  decide +kernel
/-- Cell 7 at j = 300: u = 35 + 300*256 = 76835, B = 44257042, arrivals 135/135. -/
theorem cell7_arrivals :
    iter 135 44257042 = 1 ∧ iter 135 398313377 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44257042 ↔ P 398313377 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 4430702. -/
theorem cell7_meet : iter 16 44257042 = iter 16 398313377 := by
  decide +kernel
/-- Cell 8 at j = 300: u = 419 + 300*512 = 154019, B = 88715026, arrivals 174/128. -/
theorem cell8_arrivals :
    iter 174 88715026 = 1 ∧ iter 128 798435233 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88715026 ↔ P 798435233 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 173, value 2. -/
theorem cell8_meet : iter 173 88715026 = iter 173 798435233 := by
  decide +kernel
/-- Cell 9 at j = 300: u = 675 + 300*1024 = 307875, B = 177336082, arrivals 137/137. -/
theorem cell9_arrivals :
    iter 137 177336082 = 1 ∧ iter 137 1596024737 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177336082 ↔ P 1596024737 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 71, value 47. -/
theorem cell9_meet : iter 71 177336082 = iter 71 1596024737 := by
  decide +kernel
/-- Cell 10 at j = 300: u = 163 + 300*2048 = 614563, B = 353988370, arrivals 138/114. -/
theorem cell10_arrivals :
    iter 138 353988370 = 1 ∧ iter 114 3185895329 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 353988370 ↔ P 3185895329 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 137, value 2. -/
theorem cell10_meet : iter 137 353988370 = iter 137 3185895329 := by
  decide +kernel
/-- Cell 11 at j = 300: u = 1187 + 300*4096 = 1229987, B = 708472594, arrivals 185/139. -/
theorem cell11_arrivals :
    iter 185 708472594 = 1 ∧ iter 139 6376253345 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 708472594 ↔ P 6376253345 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 184, value 2. -/
theorem cell11_meet : iter 184 708472594 = iter 184 6376253345 := by
  decide +kernel
/-- Cell 12 at j = 300: u = 7331 + 300*8192 = 2464931, B = 1419800338, arrivals 102/270. -/
theorem cell12_arrivals :
    iter 102 1419800338 = 1 ∧ iter 270 12778203041 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1419800338 ↔ P 12778203041 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 269, value 2. -/
theorem cell12_meet : iter 269 1419800338 = iter 269 12778203041 := by
  decide +kernel
/-- Cell 13 at j = 300: u = 3235 + 300*16384 = 4918435, B = 2833018642, arrivals 206/206. -/
theorem cell13_arrivals :
    iter 206 2833018642 = 1 ∧ iter 206 25497167777 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2833018642 ↔ P 25497167777 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 92, value 136910. -/
theorem cell13_meet : iter 92 2833018642 = iter 92 25497167777 := by
  decide +kernel
/-- Cell 14 at j = 300: u = 11427 + 300*32768 = 9841827, B = 5668892434, arrivals 118/161. -/
theorem cell14_arrivals :
    iter 118 5668892434 = 1 ∧ iter 161 51020031905 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5668892434 ↔ P 51020031905 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 5668892434 ≠ iter k 51020031905 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 300: u = 27811 + 300*131072 = 39349411, B = 22665260818, arrivals 152/152. -/
theorem cell16_arrivals :
    iter 152 22665260818 = 1 ∧ iter 152 203987347361 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22665260818 ↔ P 203987347361 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 97, value 308063. -/
theorem cell16_meet : iter 97 22665260818 = iter 97 203987347361 := by
  decide +kernel
/-- Cell 17 at j = 300: u = 224419 + 300*262144 = 78867619, B = 45427748626, arrivals 145/137. -/
theorem cell17_arrivals :
    iter 145 45427748626 = 1 ∧ iter 137 408849737633 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45427748626 ↔ P 408849737633 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 144, value 2. -/
theorem cell17_meet : iter 144 45427748626 = iter 144 408849737633 := by
  decide +kernel
/-- Cell 18 at j = 300: u = 93347 + 300*524288 = 157379747, B = 90650734354, arrivals 108/146. -/
theorem cell18_arrivals :
    iter 108 90650734354 = 1 ∧ iter 146 815856609185 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90650734354 ↔ P 815856609185 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 145, value 2. -/
theorem cell18_meet : iter 145 90650734354 = iter 145 815856609185 := by
  decide +kernel
/-- Cell 28 at j = 300: u = 409824419 + 300*452984832 = 136305274019, B = 78511837835026, arrivals 243/178. -/
theorem cell28_arrivals :
    iter 243 78511837835026 = 1 ∧ iter 178 706606540515233 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78511837835026 ↔ P 706606540515233 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 78511837835026 ≠ iter k 706606540515233 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 300: [3, 4, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2771218 ≠ iter k 24940961 ∧
    iter k 5540626 ≠ iter k 49865633 ∧
    iter k 5668892434 ≠ iter k 51020031905 ∧
    iter k 78511837835026 ≠ iter k 706606540515233 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ300
