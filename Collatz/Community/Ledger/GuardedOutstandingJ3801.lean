set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3801.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3801, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3801 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3801.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3801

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










/-- Cell 0 at j = 3801: u = 0 + 3801*2 = 7602, B = 4378834, arrivals 62/111. -/
theorem cell0_arrivals :
    iter 62 4378834 = 1 ∧ iter 111 39409505 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4378834 ↔ P 39409505 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4378834 ≠ iter k 39409505 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3801: u = 1 + 3801*4 = 15205, B = 8758162, arrivals 112/112. -/
theorem cell1_arrivals :
    iter 112 8758162 = 1 ∧ iter 112 78823457 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8758162 ↔ P 78823457 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 42, value 2315. -/
theorem cell1_meet : iter 42 8758162 = iter 42 78823457 := by
  decide +kernel
/-- Cell 2 at j = 3801: u = 7 + 3801*8 = 30415, B = 17519122, arrivals 75/205. -/
theorem cell2_arrivals :
    iter 75 17519122 = 1 ∧ iter 205 157672097 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17519122 ↔ P 157672097 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 204, value 2. -/
theorem cell2_meet : iter 204 17519122 = iter 204 157672097 := by
  decide +kernel
/-- Cell 3 at j = 3801: u = 11 + 3801*16 = 60827, B = 35036434, arrivals 206/117. -/
theorem cell3_arrivals :
    iter 206 35036434 = 1 ∧ iter 117 315327905 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35036434 ↔ P 315327905 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 35036434 ≠ iter k 315327905 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3801: u = 19 + 3801*32 = 121651, B = 70071058, arrivals 207/115. -/
theorem cell4_arrivals :
    iter 207 70071058 = 1 ∧ iter 115 630639521 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70071058 ↔ P 630639521 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 206, value 2. -/
theorem cell4_meet : iter 206 70071058 = iter 206 630639521 := by
  decide +kernel
/-- Cell 5 at j = 3801: u = 3 + 3801*64 = 243267, B = 140121874, arrivals 135/208. -/
theorem cell5_arrivals :
    iter 135 140121874 = 1 ∧ iter 208 1261096865 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140121874 ↔ P 1261096865 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 140121874 ≠ iter k 1261096865 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3801: u = 99 + 3801*128 = 486627, B = 280297234, arrivals 120/120. -/
theorem cell6_arrivals :
    iter 120 280297234 = 1 ∧ iter 120 2522675105 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280297234 ↔ P 2522675105 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 102, value 1073. -/
theorem cell6_meet : iter 102 280297234 = iter 102 2522675105 := by
  decide +kernel
/-- Cell 7 at j = 3801: u = 35 + 3801*256 = 973091, B = 560500498, arrivals 210/210. -/
theorem cell7_arrivals :
    iter 210 560500498 = 1 ∧ iter 210 5044504481 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 560500498 ↔ P 5044504481 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 84170009. -/
theorem cell7_meet : iter 17 560500498 = iter 17 5044504481 := by
  decide +kernel
/-- Cell 8 at j = 3801: u = 419 + 3801*512 = 1946531, B = 1121201938, arrivals 211/211. -/
theorem cell8_arrivals :
    iter 211 1121201938 = 1 ∧ iter 211 10090817441 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1121201938 ↔ P 10090817441 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 33, value 1872893. -/
theorem cell8_meet : iter 33 1121201938 = iter 33 10090817441 := by
  decide +kernel
/-- Cell 9 at j = 3801: u = 675 + 3801*1024 = 3892899, B = 2242309906, arrivals 223/82. -/
theorem cell9_arrivals :
    iter 223 2242309906 = 1 ∧ iter 82 20180789153 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2242309906 ↔ P 20180789153 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2242309906 ≠ iter k 20180789153 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3801: u = 163 + 3801*2048 = 7784611, B = 4483936018, arrivals 213/140. -/
theorem cell10_arrivals :
    iter 213 4483936018 = 1 ∧ iter 140 40355424161 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4483936018 ↔ P 40355424161 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4483936018 ≠ iter k 40355424161 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3801: u = 1187 + 3801*4096 = 15570083, B = 8968367890, arrivals 125/125. -/
theorem cell11_arrivals :
    iter 125 8968367890 = 1 ∧ iter 125 80715311009 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8968367890 ↔ P 80715311009 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 479393741. -/
theorem cell11_meet : iter 28 8968367890 = iter 28 80715311009 := by
  decide +kernel
/-- Cell 12 at j = 3801: u = 7331 + 3801*8192 = 31145123, B = 17939590930, arrivals 215/215. -/
theorem cell12_arrivals :
    iter 215 17939590930 = 1 ∧ iter 215 161456318369 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17939590930 ↔ P 161456318369 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 87, value 114167. -/
theorem cell12_meet : iter 87 17939590930 = iter 87 161456318369 := by
  decide +kernel
/-- Cell 13 at j = 3801: u = 3235 + 3801*16384 = 62278819, B = 35872599826, arrivals 127/143. -/
theorem cell13_arrivals :
    iter 127 35872599826 = 1 ∧ iter 143 322853398433 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35872599826 ↔ P 322853398433 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 142, value 2. -/
theorem cell13_meet : iter 142 35872599826 = iter 142 322853398433 := by
  decide +kernel
/-- Cell 14 at j = 3801: u = 11427 + 3801*32768 = 124562595, B = 71748054802, arrivals 144/217. -/
theorem cell14_arrivals :
    iter 144 71748054802 = 1 ∧ iter 217 645732493217 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71748054802 ↔ P 645732493217 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 71748054802 ≠ iter k 645732493217 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3801: u = 27811 + 3801*131072 = 498232483, B = 286981910290, arrivals 219/146. -/
theorem cell16_arrivals :
    iter 219 286981910290 = 1 ∧ iter 146 2582837192609 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286981910290 ↔ P 2582837192609 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 286981910290 ≠ iter k 2582837192609 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3801: u = 224419 + 3801*262144 = 996633763, B = 574061047570, arrivals 220/220. -/
theorem cell17_arrivals :
    iter 220 574061047570 = 1 ∧ iter 220 5166549428129 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 574061047570 ↔ P 5166549428129 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 77, value 5131640. -/
theorem cell17_meet : iter 77 574061047570 = iter 77 5166549428129 := by
  decide +kernel
/-- Cell 18 at j = 3801: u = 93347 + 3801*524288 = 1992912035, B = 1147917332242, arrivals 248/183. -/
theorem cell18_arrivals :
    iter 248 1147917332242 = 1 ∧ iter 183 10331255990177 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1147917332242 ↔ P 10331255990177 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1147917332242 ≠ iter k 10331255990177 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3801: u = 409824419 + 3801*452984832 = 1722205170851, B = 991990178410258, arrivals 237/237. -/
theorem cell28_arrivals :
    iter 237 991990178410258 = 1 ∧ iter 237 8927911605692321 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 991990178410258 ↔ P 8927911605692321 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 207131594870. -/
theorem cell28_meet : iter 36 991990178410258 = iter 36 8927911605692321 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3801: [0, 3, 5, 9, 10, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4378834 ≠ iter k 39409505 ∧
    iter k 35036434 ≠ iter k 315327905 ∧
    iter k 140121874 ≠ iter k 1261096865 ∧
    iter k 2242309906 ≠ iter k 20180789153 ∧
    iter k 4483936018 ≠ iter k 40355424161 ∧
    iter k 71748054802 ≠ iter k 645732493217 ∧
    iter k 286981910290 ≠ iter k 2582837192609 ∧
    iter k 1147917332242 ≠ iter k 10331255990177 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3801
