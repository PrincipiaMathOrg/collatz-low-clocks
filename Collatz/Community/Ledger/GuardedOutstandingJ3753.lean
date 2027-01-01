set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3753.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3753, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3753 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3753.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3753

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










/-- Cell 0 at j = 3753: u = 0 + 3753*2 = 7506, B = 4323538, arrivals 49/84. -/
theorem cell0_arrivals :
    iter 49 4323538 = 1 ∧ iter 84 38911841 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4323538 ↔ P 38911841 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4323538 ≠ iter k 38911841 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3753: u = 1 + 3753*4 = 15013, B = 8647570, arrivals 50/120. -/
theorem cell1_arrivals :
    iter 50 8647570 = 1 ∧ iter 120 77828129 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8647570 ↔ P 77828129 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 119, value 2. -/
theorem cell1_meet : iter 119 8647570 = iter 119 77828129 := by
  decide +kernel
/-- Cell 2 at j = 3753: u = 7 + 3753*8 = 30031, B = 17297938, arrivals 83/140. -/
theorem cell2_arrivals :
    iter 83 17297938 = 1 ∧ iter 140 155681441 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17297938 ↔ P 155681441 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17297938 ≠ iter k 155681441 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3753: u = 11 + 3753*16 = 60059, B = 34594066, arrivals 125/84. -/
theorem cell3_arrivals :
    iter 125 34594066 = 1 ∧ iter 84 311346593 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34594066 ↔ P 311346593 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34594066 ≠ iter k 311346593 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3753: u = 19 + 3753*32 = 120115, B = 69186322, arrivals 191/142. -/
theorem cell4_arrivals :
    iter 191 69186322 = 1 ∧ iter 142 622676897 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69186322 ↔ P 622676897 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 69186322 ≠ iter k 622676897 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3753: u = 3 + 3753*64 = 240195, B = 138352402, arrivals 89/154. -/
theorem cell5_arrivals :
    iter 89 138352402 = 1 ∧ iter 154 1245171617 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138352402 ↔ P 1245171617 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 138352402 ≠ iter k 1245171617 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3753: u = 99 + 3753*128 = 480483, B = 276758290, arrivals 144/144. -/
theorem cell6_arrivals :
    iter 144 276758290 = 1 ∧ iter 144 2490824609 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276758290 ↔ P 2490824609 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 70133546. -/
theorem cell6_meet : iter 21 276758290 = iter 21 2490824609 := by
  decide +kernel
/-- Cell 7 at j = 3753: u = 35 + 3753*256 = 960803, B = 553422610, arrivals 156/156. -/
theorem cell7_arrivals :
    iter 156 553422610 = 1 ∧ iter 156 4980803489 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 553422610 ↔ P 4980803489 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 83107127. -/
theorem cell7_meet : iter 17 553422610 = iter 17 4980803489 := by
  decide +kernel
/-- Cell 8 at j = 3753: u = 419 + 3753*512 = 1921955, B = 1107046162, arrivals 230/230. -/
theorem cell8_arrivals :
    iter 230 1107046162 = 1 ∧ iter 230 9963415457 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1107046162 ↔ P 9963415457 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 62341661. -/
theorem cell8_meet : iter 20 1107046162 = iter 20 9963415457 := by
  decide +kernel
/-- Cell 9 at j = 3753: u = 675 + 3753*1024 = 3843747, B = 2213998354, arrivals 147/147. -/
theorem cell9_arrivals :
    iter 147 2213998354 = 1 ∧ iter 147 19925985185 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2213998354 ↔ P 19925985185 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 62339015. -/
theorem cell9_meet : iter 21 2213998354 = iter 21 19925985185 := by
  decide +kernel
/-- Cell 10 at j = 3753: u = 163 + 3753*2048 = 7686307, B = 4427312914, arrivals 159/91. -/
theorem cell10_arrivals :
    iter 159 4427312914 = 1 ∧ iter 91 39845816225 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4427312914 ↔ P 39845816225 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 158, value 2. -/
theorem cell10_meet : iter 158 4427312914 = iter 158 39845816225 := by
  decide +kernel
/-- Cell 11 at j = 3753: u = 1187 + 3753*4096 = 15373475, B = 8855121682, arrivals 141/130. -/
theorem cell11_arrivals :
    iter 141 8855121682 = 1 ∧ iter 130 79696095137 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8855121682 ↔ P 79696095137 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8855121682 ≠ iter k 79696095137 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3753: u = 7331 + 3753*8192 = 30751907, B = 17713098514, arrivals 131/234. -/
theorem cell12_arrivals :
    iter 131 17713098514 = 1 ∧ iter 234 159417886625 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17713098514 ↔ P 159417886625 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17713098514 ≠ iter k 159417886625 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3753: u = 3235 + 3753*16384 = 61492387, B = 35419614994, arrivals 135/146. -/
theorem cell13_arrivals :
    iter 135 35419614994 = 1 ∧ iter 146 318776534945 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35419614994 ↔ P 318776534945 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 35419614994 ≠ iter k 318776534945 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3753: u = 11427 + 3753*32768 = 122989731, B = 70842085138, arrivals 144/236. -/
theorem cell14_arrivals :
    iter 144 70842085138 = 1 ∧ iter 236 637578766241 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70842085138 ↔ P 637578766241 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 235, value 2. -/
theorem cell14_meet : iter 235 70842085138 = iter 235 637578766241 := by
  decide +kernel
/-- Cell 16 at j = 3753: u = 27811 + 3753*131072 = 491941027, B = 283358031634, arrivals 265/138. -/
theorem cell16_arrivals :
    iter 265 283358031634 = 1 ∧ iter 138 2550222284705 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283358031634 ↔ P 2550222284705 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 283358031634 ≠ iter k 2550222284705 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3753: u = 224419 + 3753*262144 = 984050851, B = 566813290258, arrivals 266/109. -/
theorem cell17_arrivals :
    iter 266 566813290258 = 1 ∧ iter 109 5101319612321 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 566813290258 ↔ P 5101319612321 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 566813290258 ≠ iter k 5101319612321 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3753: u = 93347 + 3753*524288 = 1967746211, B = 1133421817618, arrivals 183/183. -/
theorem cell18_arrivals :
    iter 183 1133421817618 = 1 ∧ iter 183 10200796358561 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1133421817618 ↔ P 10200796358561 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 122, value 9038. -/
theorem cell18_meet : iter 122 1133421817618 = iter 122 10200796358561 := by
  decide +kernel
/-- Cell 28 at j = 3753: u = 409824419 + 3753*452984832 = 1700461898915, B = 979466053775122, arrivals 245/245. -/
theorem cell28_arrivals :
    iter 245 979466053775122 = 1 ∧ iter 245 8815194483976097 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 979466053775122 ↔ P 8815194483976097 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 306774759854. -/
theorem cell28_meet : iter 37 979466053775122 = iter 37 8815194483976097 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 3753: [0, 2, 3, 4, 5, 11, 12, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4323538 ≠ iter k 38911841 ∧
    iter k 17297938 ≠ iter k 155681441 ∧
    iter k 34594066 ≠ iter k 311346593 ∧
    iter k 69186322 ≠ iter k 622676897 ∧
    iter k 138352402 ≠ iter k 1245171617 ∧
    iter k 8855121682 ≠ iter k 79696095137 ∧
    iter k 17713098514 ≠ iter k 159417886625 ∧
    iter k 35419614994 ≠ iter k 318776534945 ∧
    iter k 283358031634 ≠ iter k 2550222284705 ∧
    iter k 566813290258 ≠ iter k 5101319612321 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3753
