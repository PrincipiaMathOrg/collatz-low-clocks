set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1378.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1378, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1378 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1378.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1378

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










/-- Cell 0 at j = 1378: u = 0 + 1378*2 = 2756, B = 1587538, arrivals 70/116. -/
theorem cell0_arrivals :
    iter 70 1587538 = 1 ∧ iter 116 14287841 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1587538 ↔ P 14287841 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 115, value 2. -/
theorem cell0_meet : iter 115 1587538 = iter 115 14287841 := by
  decide +kernel
/-- Cell 1 at j = 1378: u = 1 + 1378*4 = 5513, B = 3175570, arrivals 98/166. -/
theorem cell1_arrivals :
    iter 98 3175570 = 1 ∧ iter 166 28580129 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3175570 ↔ P 28580129 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 165, value 2. -/
theorem cell1_meet : iter 165 3175570 = iter 165 28580129 := by
  decide +kernel
/-- Cell 2 at j = 1378: u = 7 + 1378*8 = 11031, B = 6353938, arrivals 102/102. -/
theorem cell2_arrivals :
    iter 102 6353938 = 1 ∧ iter 102 57185441 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6353938 ↔ P 57185441 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 42, value 15113. -/
theorem cell2_meet : iter 42 6353938 = iter 42 57185441 := by
  decide +kernel
/-- Cell 3 at j = 1378: u = 11 + 1378*16 = 22059, B = 12706066, arrivals 119/100. -/
theorem cell3_arrivals :
    iter 119 12706066 = 1 ∧ iter 100 114354593 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12706066 ↔ P 114354593 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12706066 ≠ iter k 114354593 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1378: u = 19 + 1378*32 = 44115, B = 25410322, arrivals 104/120. -/
theorem cell4_arrivals :
    iter 104 25410322 = 1 ∧ iter 120 228692897 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25410322 ↔ P 228692897 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 119, value 2. -/
theorem cell4_meet : iter 119 25410322 = iter 119 228692897 := by
  decide +kernel
/-- Cell 5 at j = 1378: u = 3 + 1378*64 = 88195, B = 50800402, arrivals 151/75. -/
theorem cell5_arrivals :
    iter 151 50800402 = 1 ∧ iter 75 457203617 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50800402 ↔ P 457203617 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 150, value 2. -/
theorem cell5_meet : iter 150 50800402 = iter 150 457203617 := by
  decide +kernel
/-- Cell 6 at j = 1378: u = 99 + 1378*128 = 176483, B = 101654290, arrivals 171/125. -/
theorem cell6_arrivals :
    iter 171 101654290 = 1 ∧ iter 125 914888609 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101654290 ↔ P 914888609 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 170, value 2. -/
theorem cell6_meet : iter 170 101654290 = iter 170 914888609 := by
  decide +kernel
/-- Cell 7 at j = 1378: u = 35 + 1378*256 = 352803, B = 203214610, arrivals 180/107. -/
theorem cell7_arrivals :
    iter 180 203214610 = 1 ∧ iter 107 1828931489 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203214610 ↔ P 1828931489 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 203214610 ≠ iter k 1828931489 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1378: u = 419 + 1378*512 = 705955, B = 406630162, arrivals 162/162. -/
theorem cell8_arrivals :
    iter 162 406630162 = 1 ∧ iter 162 3659671457 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 406630162 ↔ P 3659671457 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 79, value 220826. -/
theorem cell8_meet : iter 79 406630162 = iter 79 3659671457 := by
  decide +kernel
/-- Cell 9 at j = 1378: u = 675 + 1378*1024 = 1411747, B = 813166354, arrivals 220/182. -/
theorem cell9_arrivals :
    iter 220 813166354 = 1 ∧ iter 182 7318497185 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 813166354 ↔ P 7318497185 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 219, value 2. -/
theorem cell9_meet : iter 219 813166354 = iter 219 7318497185 := by
  decide +kernel
/-- Cell 10 at j = 1378: u = 163 + 1378*2048 = 2822307, B = 1625648914, arrivals 126/164. -/
theorem cell10_arrivals :
    iter 126 1625648914 = 1 ∧ iter 164 14630840225 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1625648914 ↔ P 14630840225 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 163, value 2. -/
theorem cell10_meet : iter 163 1625648914 = iter 163 14630840225 := by
  decide +kernel
/-- Cell 11 at j = 1378: u = 1187 + 1378*4096 = 5645475, B = 3251793682, arrivals 127/127. -/
theorem cell11_arrivals :
    iter 127 3251793682 = 1 ∧ iter 127 29266143137 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3251793682 ↔ P 29266143137 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 85, value 744992. -/
theorem cell11_meet : iter 85 3251793682 = iter 85 29266143137 := by
  decide +kernel
/-- Cell 12 at j = 1378: u = 7331 + 1378*8192 = 11295907, B = 6506442514, arrivals 166/120. -/
theorem cell12_arrivals :
    iter 166 6506442514 = 1 ∧ iter 120 58557982625 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6506442514 ↔ P 58557982625 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 165, value 2. -/
theorem cell12_meet : iter 165 6506442514 = iter 165 58557982625 := by
  decide +kernel
/-- Cell 13 at j = 1378: u = 3235 + 1378*16384 = 22580387, B = 13006302994, arrivals 113/170. -/
theorem cell13_arrivals :
    iter 113 13006302994 = 1 ∧ iter 170 117056726945 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13006302994 ↔ P 117056726945 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 13006302994 ≠ iter k 117056726945 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1378: u = 11427 + 1378*32768 = 45165731, B = 26015461138, arrivals 68/130. -/
theorem cell14_arrivals :
    iter 68 26015461138 = 1 ∧ iter 130 234139150241 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26015461138 ↔ P 234139150241 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 129, value 2. -/
theorem cell14_meet : iter 129 26015461138 = iter 129 234139150241 := by
  decide +kernel
/-- Cell 16 at j = 1378: u = 27811 + 1378*131072 = 180645027, B = 104051535634, arrivals 235/235. -/
theorem cell16_arrivals :
    iter 235 104051535634 = 1 ∧ iter 235 936463820705 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104051535634 ↔ P 936463820705 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 63, value 2322719. -/
theorem cell16_meet : iter 63 104051535634 = iter 63 936463820705 := by
  decide +kernel
/-- Cell 17 at j = 1378: u = 224419 + 1378*262144 = 361458851, B = 208200298258, arrivals 117/190. -/
theorem cell17_arrivals :
    iter 117 208200298258 = 1 ∧ iter 190 1873802684321 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208200298258 ↔ P 1873802684321 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 208200298258 ≠ iter k 1873802684321 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1378: u = 93347 + 1378*524288 = 722562211, B = 416195833618, arrivals 175/134. -/
theorem cell18_arrivals :
    iter 175 416195833618 = 1 ∧ iter 134 3745762502561 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 416195833618 ↔ P 3745762502561 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 416195833618 ≠ iter k 3745762502561 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1378: u = 409824419 + 1378*452984832 = 624622922915, B = 359782803599122, arrivals 242/242. -/
theorem cell28_arrivals :
    iter 242 359782803599122 = 1 ∧ iter 242 3238045232392097 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 359782803599122 ↔ P 3238045232392097 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 153, value 57503. -/
theorem cell28_meet : iter 153 359782803599122 = iter 153 3238045232392097 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1378: [3, 7, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12706066 ≠ iter k 114354593 ∧
    iter k 203214610 ≠ iter k 1828931489 ∧
    iter k 13006302994 ≠ iter k 117056726945 ∧
    iter k 208200298258 ≠ iter k 1873802684321 ∧
    iter k 416195833618 ≠ iter k 3745762502561 :=
  ⟨cell3_never_meet k, cell7_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1378
