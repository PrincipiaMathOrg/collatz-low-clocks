set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3610.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3610, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3610 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3610.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3610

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










/-- Cell 0 at j = 3610: u = 0 + 3610*2 = 7220, B = 4158802, arrivals 92/233. -/
theorem cell0_arrivals :
    iter 92 4158802 = 1 ∧ iter 233 37429217 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4158802 ↔ P 37429217 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4158802 ≠ iter k 37429217 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3610: u = 1 + 3610*4 = 14441, B = 8318098, arrivals 107/107. -/
theorem cell1_arrivals :
    iter 107 8318098 = 1 ∧ iter 107 74862881 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8318098 ↔ P 74862881 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 32, value 750323. -/
theorem cell1_meet : iter 32 8318098 = iter 32 74862881 := by
  decide +kernel
/-- Cell 2 at j = 3610: u = 7 + 3610*8 = 28887, B = 16638994, arrivals 224/132. -/
theorem cell2_arrivals :
    iter 224 16638994 = 1 ∧ iter 132 149750945 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16638994 ↔ P 149750945 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 223, value 2. -/
theorem cell2_meet : iter 223 16638994 = iter 223 149750945 := by
  decide +kernel
/-- Cell 3 at j = 3610: u = 11 + 3610*16 = 57771, B = 33276178, arrivals 68/163. -/
theorem cell3_arrivals :
    iter 68 33276178 = 1 ∧ iter 163 299485601 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33276178 ↔ P 299485601 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33276178 ≠ iter k 299485601 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3610: u = 19 + 3610*32 = 115539, B = 66550546, arrivals 126/134. -/
theorem cell4_arrivals :
    iter 126 66550546 = 1 ∧ iter 134 598954913 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66550546 ↔ P 598954913 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 133, value 2. -/
theorem cell4_meet : iter 133 66550546 = iter 133 598954913 := by
  decide +kernel
/-- Cell 5 at j = 3610: u = 3 + 3610*64 = 231043, B = 133080850, arrivals 173/295. -/
theorem cell5_arrivals :
    iter 173 133080850 = 1 ∧ iter 295 1197727649 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133080850 ↔ P 1197727649 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 294, value 2. -/
theorem cell5_meet : iter 294 133080850 = iter 294 1197727649 := by
  decide +kernel
/-- Cell 6 at j = 3610: u = 99 + 3610*128 = 462179, B = 266215186, arrivals 101/101. -/
theorem cell6_arrivals :
    iter 101 266215186 = 1 ∧ iter 101 2395936673 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266215186 ↔ P 2395936673 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 37, value 6753800. -/
theorem cell6_meet : iter 37 266215186 = iter 37 2395936673 := by
  decide +kernel
/-- Cell 7 at j = 3610: u = 35 + 3610*256 = 924195, B = 532336402, arrivals 167/167. -/
theorem cell7_arrivals :
    iter 167 532336402 = 1 ∧ iter 167 4791027617 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 532336402 ↔ P 4791027617 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 33, value 8003090. -/
theorem cell7_meet : iter 33 532336402 = iter 33 4791027617 := by
  decide +kernel
/-- Cell 8 at j = 3610: u = 419 + 3610*512 = 1848739, B = 1064873746, arrivals 287/165. -/
theorem cell8_arrivals :
    iter 287 1064873746 = 1 ∧ iter 165 9583863713 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1064873746 ↔ P 9583863713 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 286, value 2. -/
theorem cell8_meet : iter 286 1064873746 = iter 286 9583863713 := by
  decide +kernel
/-- Cell 9 at j = 3610: u = 675 + 3610*1024 = 3697315, B = 2129653522, arrivals 231/296. -/
theorem cell9_arrivals :
    iter 231 2129653522 = 1 ∧ iter 296 19166881697 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2129653522 ↔ P 19166881697 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2129653522 ≠ iter k 19166881697 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3610: u = 163 + 3610*2048 = 7393443, B = 4258623250, arrivals 121/132. -/
theorem cell10_arrivals :
    iter 121 4258623250 = 1 ∧ iter 132 38327609249 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4258623250 ↔ P 38327609249 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4258623250 ≠ iter k 38327609249 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3610: u = 1187 + 3610*4096 = 14787747, B = 8517742354, arrivals 133/133. -/
theorem cell11_arrivals :
    iter 133 8517742354 = 1 ∧ iter 133 76659681185 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8517742354 ↔ P 76659681185 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 58, value 18253397. -/
theorem cell11_meet : iter 58 8517742354 = iter 58 76659681185 := by
  decide +kernel
/-- Cell 12 at j = 3610: u = 7331 + 3610*8192 = 29580451, B = 17038339858, arrivals 150/150. -/
theorem cell12_arrivals :
    iter 150 17038339858 = 1 ∧ iter 150 153345058721 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17038339858 ↔ P 153345058721 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 131, value 65. -/
theorem cell12_meet : iter 131 17038339858 = iter 131 153345058721 := by
  decide +kernel
/-- Cell 13 at j = 3610: u = 3235 + 3610*16384 = 59149475, B = 34070097682, arrivals 135/154. -/
theorem cell13_arrivals :
    iter 135 34070097682 = 1 ∧ iter 154 306630879137 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34070097682 ↔ P 306630879137 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 34070097682 ≠ iter k 306630879137 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3610: u = 11427 + 3610*32768 = 118303907, B = 68143050514, arrivals 136/204. -/
theorem cell14_arrivals :
    iter 136 68143050514 = 1 ∧ iter 204 613287454625 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68143050514 ↔ P 613287454625 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 203, value 2. -/
theorem cell14_meet : iter 203 68143050514 = iter 203 613287454625 := by
  decide +kernel
/-- Cell 16 at j = 3610: u = 27811 + 3610*131072 = 473197731, B = 272561893138, arrivals 146/249. -/
theorem cell16_arrivals :
    iter 146 272561893138 = 1 ∧ iter 249 2453057038241 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272561893138 ↔ P 2453057038241 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 272561893138 ≠ iter k 2453057038241 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3610: u = 224419 + 3610*262144 = 946564259, B = 545221013266, arrivals 155/239. -/
theorem cell17_arrivals :
    iter 155 545221013266 = 1 ∧ iter 239 4906989119393 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 545221013266 ↔ P 4906989119393 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 238, value 2. -/
theorem cell17_meet : iter 238 545221013266 = iter 238 4906989119393 := by
  decide +kernel
/-- Cell 18 at j = 3610: u = 93347 + 3610*524288 = 1892773027, B = 1090237263634, arrivals 178/297. -/
theorem cell18_arrivals :
    iter 178 1090237263634 = 1 ∧ iter 297 9812135372705 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1090237263634 ↔ P 9812135372705 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1090237263634 ≠ iter k 9812135372705 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3610: u = 409824419 + 3610*452984832 = 1635685067939, B = 942154599132946, arrivals 161/161. -/
theorem cell28_arrivals :
    iter 161 942154599132946 = 1 ∧ iter 161 8479391392196513 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 942154599132946 ↔ P 8479391392196513 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 117, value 329732. -/
theorem cell28_meet : iter 117 942154599132946 = iter 117 8479391392196513 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3610: [0, 3, 9, 10, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4158802 ≠ iter k 37429217 ∧
    iter k 33276178 ≠ iter k 299485601 ∧
    iter k 2129653522 ≠ iter k 19166881697 ∧
    iter k 4258623250 ≠ iter k 38327609249 ∧
    iter k 34070097682 ≠ iter k 306630879137 ∧
    iter k 272561893138 ≠ iter k 2453057038241 ∧
    iter k 1090237263634 ≠ iter k 9812135372705 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3610
