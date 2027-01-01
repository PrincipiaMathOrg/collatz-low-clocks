set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3752.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3752, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3752 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3752.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3752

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










/-- Cell 0 at j = 3752: u = 0 + 3752*2 = 7504, B = 4322386, arrivals 65/149. -/
theorem cell0_arrivals :
    iter 65 4322386 = 1 ∧ iter 149 38901473 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4322386 ↔ P 38901473 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 148, value 2. -/
theorem cell0_meet : iter 148 4322386 = iter 148 38901473 := by
  decide +kernel
/-- Cell 1 at j = 3752: u = 1 + 3752*4 = 15009, B = 8645266, arrivals 158/120. -/
theorem cell1_arrivals :
    iter 158 8645266 = 1 ∧ iter 120 77807393 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8645266 ↔ P 77807393 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 157, value 2. -/
theorem cell1_meet : iter 157 8645266 = iter 157 77807393 := by
  decide +kernel
/-- Cell 2 at j = 3752: u = 7 + 3752*8 = 30023, B = 17293330, arrivals 86/132. -/
theorem cell2_arrivals :
    iter 86 17293330 = 1 ∧ iter 132 155639969 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17293330 ↔ P 155639969 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 131, value 2. -/
theorem cell2_meet : iter 131 17293330 = iter 131 155639969 := by
  decide +kernel
/-- Cell 3 at j = 3752: u = 11 + 3752*16 = 60043, B = 34584850, arrivals 290/95. -/
theorem cell3_arrivals :
    iter 290 34584850 = 1 ∧ iter 95 311263649 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34584850 ↔ P 311263649 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34584850 ≠ iter k 311263649 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3752: u = 19 + 3752*32 = 120083, B = 69167890, arrivals 85/77. -/
theorem cell4_arrivals :
    iter 85 69167890 = 1 ∧ iter 77 622511009 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69167890 ↔ P 622511009 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 84, value 2. -/
theorem cell4_meet : iter 84 69167890 = iter 84 622511009 := by
  decide +kernel
/-- Cell 5 at j = 3752: u = 3 + 3752*64 = 240131, B = 138315538, arrivals 181/162. -/
theorem cell5_arrivals :
    iter 181 138315538 = 1 ∧ iter 162 1244839841 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138315538 ↔ P 1244839841 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 138315538 ≠ iter k 1244839841 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3752: u = 99 + 3752*128 = 480355, B = 276684562, arrivals 106/125. -/
theorem cell6_arrivals :
    iter 106 276684562 = 1 ∧ iter 125 2490161057 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276684562 ↔ P 2490161057 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 276684562 ≠ iter k 2490161057 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3752: u = 35 + 3752*256 = 960547, B = 553275154, arrivals 156/156. -/
theorem cell7_arrivals :
    iter 156 553275154 = 1 ∧ iter 156 4979476385 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 553275154 ↔ P 4979476385 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 55389989. -/
theorem cell7_meet : iter 16 553275154 = iter 16 4979476385 := by
  decide +kernel
/-- Cell 8 at j = 3752: u = 419 + 3752*512 = 1921443, B = 1106751250, arrivals 157/157. -/
theorem cell8_arrivals :
    iter 157 1106751250 = 1 ∧ iter 157 9960761249 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1106751250 ↔ P 9960761249 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 83100071. -/
theorem cell8_meet : iter 18 1106751250 = iter 18 9960761249 := by
  decide +kernel
/-- Cell 9 at j = 3752: u = 675 + 3752*1024 = 3842723, B = 2213408530, arrivals 196/196. -/
theorem cell9_arrivals :
    iter 196 2213408530 = 1 ∧ iter 196 19920676769 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2213408530 ↔ P 19920676769 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 157753595. -/
theorem cell9_meet : iter 26 2213408530 = iter 26 19920676769 := by
  decide +kernel
/-- Cell 10 at j = 3752: u = 163 + 3752*2048 = 7684259, B = 4426133266, arrivals 148/197. -/
theorem cell10_arrivals :
    iter 148 4426133266 = 1 ∧ iter 197 39835199393 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4426133266 ↔ P 39835199393 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4426133266 ≠ iter k 39835199393 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3752: u = 1187 + 3752*4096 = 15369379, B = 8852762386, arrivals 130/160. -/
theorem cell11_arrivals :
    iter 130 8852762386 = 1 ∧ iter 160 79674861473 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8852762386 ↔ P 79674861473 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 159, value 2. -/
theorem cell11_meet : iter 159 8852762386 = iter 159 79674861473 := by
  decide +kernel
/-- Cell 12 at j = 3752: u = 7331 + 3752*8192 = 30743715, B = 17708379922, arrivals 96/177. -/
theorem cell12_arrivals :
    iter 96 17708379922 = 1 ∧ iter 177 159375419297 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17708379922 ↔ P 159375419297 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17708379922 ≠ iter k 159375419297 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3752: u = 3235 + 3752*16384 = 61476003, B = 35410177810, arrivals 132/200. -/
theorem cell13_arrivals :
    iter 132 35410177810 = 1 ∧ iter 200 318691600289 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35410177810 ↔ P 318691600289 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 199, value 2. -/
theorem cell13_meet : iter 199 35410177810 = iter 199 318691600289 := by
  decide +kernel
/-- Cell 14 at j = 3752: u = 11427 + 3752*32768 = 122956963, B = 70823210770, arrivals 171/133. -/
theorem cell14_arrivals :
    iter 171 70823210770 = 1 ∧ iter 133 637408896929 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70823210770 ↔ P 637408896929 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 170, value 2. -/
theorem cell14_meet : iter 170 70823210770 = iter 170 637408896929 := by
  decide +kernel
/-- Cell 16 at j = 3752: u = 27811 + 3752*131072 = 491809955, B = 283282534162, arrivals 135/135. -/
theorem cell16_arrivals :
    iter 135 283282534162 = 1 ∧ iter 135 2549542807457 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283282534162 ↔ P 2549542807457 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 110, value 4232. -/
theorem cell16_meet : iter 110 283282534162 = iter 110 2549542807457 := by
  decide +kernel
/-- Cell 17 at j = 3752: u = 224419 + 3752*262144 = 983788707, B = 566662295314, arrivals 147/182. -/
theorem cell17_arrivals :
    iter 147 566662295314 = 1 ∧ iter 182 5099960657825 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 566662295314 ↔ P 5099960657825 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 566662295314 ≠ iter k 5099960657825 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3752: u = 93347 + 3752*524288 = 1967221923, B = 1133119827730, arrivals 167/148. -/
theorem cell18_arrivals :
    iter 167 1133119827730 = 1 ∧ iter 148 10198078449569 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1133119827730 ↔ P 10198078449569 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1133119827730 ≠ iter k 10198078449569 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3752: u = 409824419 + 3752*452984832 = 1700008914083, B = 979205134511890, arrivals 310/272. -/
theorem cell28_arrivals :
    iter 310 979205134511890 = 1 ∧ iter 272 8812846210607009 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 979205134511890 ↔ P 8812846210607009 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 309, value 2. -/
theorem cell28_meet : iter 309 979205134511890 = iter 309 8812846210607009 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3752: [3, 5, 6, 10, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 34584850 ≠ iter k 311263649 ∧
    iter k 138315538 ≠ iter k 1244839841 ∧
    iter k 276684562 ≠ iter k 2490161057 ∧
    iter k 4426133266 ≠ iter k 39835199393 ∧
    iter k 17708379922 ≠ iter k 159375419297 ∧
    iter k 566662295314 ≠ iter k 5099960657825 ∧
    iter k 1133119827730 ≠ iter k 10198078449569 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3752
