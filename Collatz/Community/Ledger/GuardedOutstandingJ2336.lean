set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2336.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2336, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2336 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2336.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2336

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










/-- Cell 0 at j = 2336: u = 0 + 2336*2 = 4672, B = 2691154, arrivals 150/96. -/
theorem cell0_arrivals :
    iter 150 2691154 = 1 ∧ iter 96 24220385 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2691154 ↔ P 24220385 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 149, value 2. -/
theorem cell0_meet : iter 149 2691154 = iter 149 24220385 := by
  decide +kernel
/-- Cell 1 at j = 2336: u = 1 + 2336*4 = 9345, B = 5382802, arrivals 86/94. -/
theorem cell1_arrivals :
    iter 86 5382802 = 1 ∧ iter 94 48445217 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5382802 ↔ P 48445217 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 93, value 2. -/
theorem cell1_meet : iter 93 5382802 = iter 93 48445217 := by
  decide +kernel
/-- Cell 2 at j = 2336: u = 7 + 2336*8 = 18695, B = 10768402, arrivals 171/171. -/
theorem cell2_arrivals :
    iter 171 10768402 = 1 ∧ iter 171 96915617 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10768402 ↔ P 96915617 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 63, value 6491. -/
theorem cell2_meet : iter 63 10768402 = iter 63 96915617 := by
  decide +kernel
/-- Cell 3 at j = 2336: u = 11 + 2336*16 = 37387, B = 21534994, arrivals 172/134. -/
theorem cell3_arrivals :
    iter 172 21534994 = 1 ∧ iter 134 193814945 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21534994 ↔ P 193814945 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 171, value 2. -/
theorem cell3_meet : iter 171 21534994 = iter 171 193814945 := by
  decide +kernel
/-- Cell 4 at j = 2336: u = 19 + 2336*32 = 74771, B = 43068178, arrivals 127/89. -/
theorem cell4_arrivals :
    iter 127 43068178 = 1 ∧ iter 89 387613601 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43068178 ↔ P 387613601 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 126, value 2. -/
theorem cell4_meet : iter 126 43068178 = iter 126 387613601 := by
  decide +kernel
/-- Cell 5 at j = 2336: u = 3 + 2336*64 = 149507, B = 86116114, arrivals 150/150. -/
theorem cell5_arrivals :
    iter 150 86116114 = 1 ∧ iter 150 775045025 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86116114 ↔ P 775045025 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 71, value 443414. -/
theorem cell5_meet : iter 71 86116114 = iter 71 775045025 := by
  decide +kernel
/-- Cell 6 at j = 2336: u = 99 + 2336*128 = 299107, B = 172285714, arrivals 167/167. -/
theorem cell6_arrivals :
    iter 167 172285714 = 1 ∧ iter 167 1550571425 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172285714 ↔ P 1550571425 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 29, value 13814003. -/
theorem cell6_meet : iter 29 172285714 = iter 29 1550571425 := by
  decide +kernel
/-- Cell 7 at j = 2336: u = 35 + 2336*256 = 598051, B = 344477458, arrivals 176/176. -/
theorem cell7_arrivals :
    iter 176 344477458 = 1 ∧ iter 176 3100297121 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 344477458 ↔ P 3100297121 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 34486643. -/
theorem cell7_meet : iter 16 344477458 = iter 16 3100297121 := by
  decide +kernel
/-- Cell 8 at j = 2336: u = 419 + 2336*512 = 1196451, B = 689155858, arrivals 185/185. -/
theorem cell8_arrivals :
    iter 185 689155858 = 1 ∧ iter 185 6202402721 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 689155858 ↔ P 6202402721 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 51745052. -/
theorem cell8_meet : iter 18 689155858 = iter 18 6202402721 := by
  decide +kernel
/-- Cell 9 at j = 2336: u = 675 + 2336*1024 = 2392739, B = 1378217746, arrivals 75/178. -/
theorem cell9_arrivals :
    iter 75 1378217746 = 1 ∧ iter 178 12403959713 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1378217746 ↔ P 12403959713 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1378217746 ≠ iter k 12403959713 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2336: u = 163 + 2336*2048 = 4784291, B = 2755751698, arrivals 179/155. -/
theorem cell10_arrivals :
    iter 179 2755751698 = 1 ∧ iter 155 24801765281 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2755751698 ↔ P 24801765281 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 178, value 2. -/
theorem cell10_meet : iter 178 2755751698 = iter 178 24801765281 := by
  decide +kernel
/-- Cell 11 at j = 2336: u = 1187 + 2336*4096 = 9569443, B = 5511999250, arrivals 134/156. -/
theorem cell11_arrivals :
    iter 134 5511999250 = 1 ∧ iter 156 49607993249 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5511999250 ↔ P 49607993249 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 155, value 2. -/
theorem cell11_meet : iter 155 5511999250 = iter 155 49607993249 := by
  decide +kernel
/-- Cell 12 at j = 2336: u = 7331 + 2336*8192 = 19143843, B = 11026853650, arrivals 181/181. -/
theorem cell12_arrivals :
    iter 181 11026853650 = 1 ∧ iter 181 99241682849 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11026853650 ↔ P 99241682849 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 67, value 46154. -/
theorem cell12_meet : iter 67 11026853650 = iter 67 99241682849 := by
  decide +kernel
/-- Cell 13 at j = 2336: u = 3235 + 2336*16384 = 38276259, B = 22047125266, arrivals 182/158. -/
theorem cell13_arrivals :
    iter 182 22047125266 = 1 ∧ iter 158 198424127393 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22047125266 ↔ P 198424127393 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 181, value 2. -/
theorem cell13_meet : iter 181 22047125266 = iter 181 198424127393 := by
  decide +kernel
/-- Cell 14 at j = 2336: u = 11427 + 2336*32768 = 76557475, B = 44097105682, arrivals 175/159. -/
theorem cell14_arrivals :
    iter 175 44097105682 = 1 ∧ iter 159 396873951137 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44097105682 ↔ P 396873951137 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 174, value 2. -/
theorem cell14_meet : iter 174 44097105682 = iter 174 396873951137 := by
  decide +kernel
/-- Cell 16 at j = 2336: u = 27811 + 2336*131072 = 306212003, B = 176378113810, arrivals 147/161. -/
theorem cell16_arrivals :
    iter 147 176378113810 = 1 ∧ iter 161 1587403024289 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176378113810 ↔ P 1587403024289 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 160, value 2. -/
theorem cell16_meet : iter 160 176378113810 = iter 160 1587403024289 := by
  decide +kernel
/-- Cell 17 at j = 2336: u = 224419 + 2336*262144 = 612592803, B = 352853454610, arrivals 113/167. -/
theorem cell17_arrivals :
    iter 113 352853454610 = 1 ∧ iter 167 3175681091489 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 352853454610 ↔ P 3175681091489 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 166, value 2. -/
theorem cell17_meet : iter 166 352853454610 = iter 166 3175681091489 := by
  decide +kernel
/-- Cell 18 at j = 2336: u = 93347 + 2336*524288 = 1224830115, B = 705502146322, arrivals 114/233. -/
theorem cell18_arrivals :
    iter 114 705502146322 = 1 ∧ iter 233 6349519316897 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 705502146322 ↔ P 6349519316897 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 705502146322 ≠ iter k 6349519316897 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2336: u = 409824419 + 2336*452984832 = 1058582391971, B = 609743457775378, arrivals 238/257. -/
theorem cell28_arrivals :
    iter 238 609743457775378 = 1 ∧ iter 257 5487691119978401 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 609743457775378 ↔ P 5487691119978401 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 609743457775378 ≠ iter k 5487691119978401 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 3 opposite-parity cells at j = 2336: [9, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1378217746 ≠ iter k 12403959713 ∧
    iter k 705502146322 ≠ iter k 6349519316897 ∧
    iter k 609743457775378 ≠ iter k 5487691119978401 :=
  ⟨cell9_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2336
