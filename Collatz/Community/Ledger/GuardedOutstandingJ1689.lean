set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1689.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1689, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1689 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1689.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1689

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










/-- Cell 0 at j = 1689: u = 0 + 1689*2 = 3378, B = 1945810, arrivals 121/113. -/
theorem cell0_arrivals :
    iter 121 1945810 = 1 ∧ iter 113 17512289 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1945810 ↔ P 17512289 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 120, value 2. -/
theorem cell0_meet : iter 120 1945810 = iter 120 17512289 := by
  decide +kernel
/-- Cell 1 at j = 1689: u = 1 + 1689*4 = 6757, B = 3892114, arrivals 65/65. -/
theorem cell1_arrivals :
    iter 65 3892114 = 1 ∧ iter 65 35029025 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3892114 ↔ P 35029025 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 28, value 7706. -/
theorem cell1_meet : iter 28 3892114 = iter 28 35029025 := by
  decide +kernel
/-- Cell 2 at j = 1689: u = 7 + 1689*8 = 13519, B = 7787026, arrivals 50/207. -/
theorem cell2_arrivals :
    iter 50 7787026 = 1 ∧ iter 207 70083233 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7787026 ↔ P 70083233 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7787026 ≠ iter k 70083233 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1689: u = 11 + 1689*16 = 27035, B = 15572242, arrivals 119/119. -/
theorem cell3_arrivals :
    iter 119 15572242 = 1 ∧ iter 119 140150177 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15572242 ↔ P 140150177 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 47, value 281252. -/
theorem cell3_meet : iter 47 15572242 = iter 47 140150177 := by
  decide +kernel
/-- Cell 4 at j = 1689: u = 19 + 1689*32 = 54067, B = 31142674, arrivals 120/120. -/
theorem cell4_arrivals :
    iter 120 31142674 = 1 ∧ iter 120 280284065 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31142674 ↔ P 280284065 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 56, value 88985. -/
theorem cell4_meet : iter 56 31142674 = iter 56 280284065 := by
  decide +kernel
/-- Cell 5 at j = 1689: u = 3 + 1689*64 = 108099, B = 62265106, arrivals 72/126. -/
theorem cell5_arrivals :
    iter 72 62265106 = 1 ∧ iter 126 560385953 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62265106 ↔ P 560385953 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 125, value 2. -/
theorem cell5_meet : iter 125 62265106 = iter 125 560385953 := by
  decide +kernel
/-- Cell 6 at j = 1689: u = 99 + 1689*128 = 216291, B = 124583698, arrivals 138/146. -/
theorem cell6_arrivals :
    iter 138 124583698 = 1 ∧ iter 146 1121253281 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124583698 ↔ P 1121253281 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 145, value 2. -/
theorem cell6_meet : iter 145 124583698 = iter 145 1121253281 := by
  decide +kernel
/-- Cell 7 at j = 1689: u = 35 + 1689*256 = 432419, B = 249073426, arrivals 147/147. -/
theorem cell7_arrivals :
    iter 147 249073426 = 1 ∧ iter 147 2241660833 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249073426 ↔ P 2241660833 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 37403201. -/
theorem cell7_meet : iter 17 249073426 = iter 17 2241660833 := by
  decide +kernel
/-- Cell 8 at j = 1689: u = 419 + 1689*512 = 865187, B = 498347794, arrivals 148/213. -/
theorem cell8_arrivals :
    iter 148 498347794 = 1 ∧ iter 213 4485130145 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 498347794 ↔ P 4485130145 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 498347794 ≠ iter k 4485130145 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1689: u = 675 + 1689*1024 = 1730211, B = 996601618, arrivals 149/84. -/
theorem cell9_arrivals :
    iter 149 996601618 = 1 ∧ iter 84 8969414561 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 996601618 ↔ P 8969414561 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 996601618 ≠ iter k 8969414561 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1689: u = 163 + 1689*2048 = 3459235, B = 1992519442, arrivals 169/142. -/
theorem cell10_arrivals :
    iter 169 1992519442 = 1 ∧ iter 142 17932674977 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1992519442 ↔ P 17932674977 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1992519442 ≠ iter k 17932674977 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1689: u = 1187 + 1689*4096 = 6919331, B = 3985534738, arrivals 170/170. -/
theorem cell11_arrivals :
    iter 170 3985534738 = 1 ∧ iter 170 35869812641 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3985534738 ↔ P 35869812641 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 94685402. -/
theorem cell11_meet : iter 26 3985534738 = iter 26 35869812641 := by
  decide +kernel
/-- Cell 12 at j = 1689: u = 7331 + 1689*8192 = 13843619, B = 7973924626, arrivals 144/309. -/
theorem cell12_arrivals :
    iter 144 7973924626 = 1 ∧ iter 309 71765321633 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7973924626 ↔ P 71765321633 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7973924626 ≠ iter k 71765321633 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1689: u = 3235 + 1689*16384 = 27675811, B = 15941267218, arrivals 218/129. -/
theorem cell13_arrivals :
    iter 218 15941267218 = 1 ∧ iter 129 143471404961 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15941267218 ↔ P 143471404961 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15941267218 ≠ iter k 143471404961 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1689: u = 11427 + 1689*32768 = 55356579, B = 31885389586, arrivals 219/130. -/
theorem cell14_arrivals :
    iter 219 31885389586 = 1 ∧ iter 130 286968506273 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31885389586 ↔ P 286968506273 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 31885389586 ≠ iter k 286968506273 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1689: u = 27811 + 1689*131072 = 221408419, B = 127531249426, arrivals 129/129. -/
theorem cell16_arrivals :
    iter 129 127531249426 = 1 ∧ iter 129 1147781244833 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127531249426 ↔ P 1147781244833 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 106516181. -/
theorem cell16_meet : iter 34 127531249426 = iter 34 1147781244833 := by
  decide +kernel
/-- Cell 17 at j = 1689: u = 224419 + 1689*262144 = 442985635, B = 255159725842, arrivals 149/149. -/
theorem cell17_arrivals :
    iter 149 255159725842 = 1 ∧ iter 149 2296437532577 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255159725842 ↔ P 2296437532577 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 52, value 48004697. -/
theorem cell17_meet : iter 52 255159725842 = iter 52 2296437532577 := by
  decide +kernel
/-- Cell 18 at j = 1689: u = 93347 + 1689*524288 = 885615779, B = 510114688786, arrivals 150/234. -/
theorem cell18_arrivals :
    iter 150 510114688786 = 1 ∧ iter 234 4591032199073 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 510114688786 ↔ P 4591032199073 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 233, value 2. -/
theorem cell18_meet : iter 233 510114688786 = iter 233 4591032199073 := by
  decide +kernel
/-- Cell 28 at j = 1689: u = 409824419 + 1689*452984832 = 765501205667, B = 440928694464274, arrivals 209/209. -/
theorem cell28_arrivals :
    iter 209 440928694464274 = 1 ∧ iter 209 3968358250178465 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 440928694464274 ↔ P 3968358250178465 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 92067709637. -/
theorem cell28_meet : iter 36 440928694464274 = iter 36 3968358250178465 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1689: [2, 8, 9, 10, 12, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7787026 ≠ iter k 70083233 ∧
    iter k 498347794 ≠ iter k 4485130145 ∧
    iter k 996601618 ≠ iter k 8969414561 ∧
    iter k 1992519442 ≠ iter k 17932674977 ∧
    iter k 7973924626 ≠ iter k 71765321633 ∧
    iter k 15941267218 ≠ iter k 143471404961 ∧
    iter k 31885389586 ≠ iter k 286968506273 :=
  ⟨cell2_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1689
