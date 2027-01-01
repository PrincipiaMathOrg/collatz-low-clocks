set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4200.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4200, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4200 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4200.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4200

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










/-- Cell 0 at j = 4200: u = 0 + 4200*2 = 8400, B = 4838482, arrivals 127/116. -/
theorem cell0_arrivals :
    iter 127 4838482 = 1 ∧ iter 116 43546337 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4838482 ↔ P 43546337 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4838482 ≠ iter k 43546337 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4200: u = 1 + 4200*4 = 16801, B = 9677458, arrivals 128/128. -/
theorem cell1_arrivals :
    iter 128 9677458 = 1 ∧ iter 128 87097121 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9677458 ↔ P 87097121 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 42, value 2558. -/
theorem cell1_meet : iter 42 9677458 = iter 42 87097121 := by
  decide +kernel
/-- Cell 2 at j = 4200: u = 7 + 4200*8 = 33607, B = 19357714, arrivals 129/91. -/
theorem cell2_arrivals :
    iter 129 19357714 = 1 ∧ iter 91 174219425 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19357714 ↔ P 174219425 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 128, value 2. -/
theorem cell2_meet : iter 128 19357714 = iter 128 174219425 := by
  decide +kernel
/-- Cell 3 at j = 4200: u = 11 + 4200*16 = 67211, B = 38713618, arrivals 92/241. -/
theorem cell3_arrivals :
    iter 92 38713618 = 1 ∧ iter 241 348422561 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38713618 ↔ P 348422561 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 38713618 ≠ iter k 348422561 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4200: u = 19 + 4200*32 = 134419, B = 77425426, arrivals 120/120. -/
theorem cell4_arrivals :
    iter 120 77425426 = 1 ∧ iter 120 696828833 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77425426 ↔ P 696828833 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 95, value 12629. -/
theorem cell4_meet : iter 95 77425426 = iter 95 696828833 := by
  decide +kernel
/-- Cell 5 at j = 4200: u = 3 + 4200*64 = 268803, B = 154830610, arrivals 121/121. -/
theorem cell5_arrivals :
    iter 121 154830610 = 1 ∧ iter 121 1393475489 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154830610 ↔ P 1393475489 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 48, value 4194605. -/
theorem cell5_meet : iter 48 154830610 = iter 48 1393475489 := by
  decide +kernel
/-- Cell 6 at j = 4200: u = 99 + 4200*128 = 537699, B = 309714706, arrivals 87/122. -/
theorem cell6_arrivals :
    iter 87 309714706 = 1 ∧ iter 122 2787432353 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309714706 ↔ P 2787432353 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 309714706 ≠ iter k 2787432353 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4200: u = 35 + 4200*256 = 1075235, B = 619335442, arrivals 134/134. -/
theorem cell7_arrivals :
    iter 134 619335442 = 1 ∧ iter 134 5574018977 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 619335442 ↔ P 5574018977 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 62003477. -/
theorem cell7_meet : iter 16 619335442 = iter 16 5574018977 := by
  decide +kernel
/-- Cell 8 at j = 4200: u = 419 + 4200*512 = 2150819, B = 1238871826, arrivals 246/246. -/
theorem cell8_arrivals :
    iter 246 1238871826 = 1 ∧ iter 246 11149846433 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1238871826 ↔ P 11149846433 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 93020303. -/
theorem cell8_meet : iter 18 1238871826 = iter 18 11149846433 := by
  decide +kernel
/-- Cell 9 at j = 4200: u = 675 + 4200*1024 = 4301475, B = 2477649682, arrivals 125/98. -/
theorem cell9_arrivals :
    iter 125 2477649682 = 1 ∧ iter 98 22298847137 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2477649682 ↔ P 22298847137 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2477649682 ≠ iter k 22298847137 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4200: u = 163 + 4200*2048 = 8601763, B = 4954615570, arrivals 137/126. -/
theorem cell10_arrivals :
    iter 137 4954615570 = 1 ∧ iter 126 44591540129 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4954615570 ↔ P 44591540129 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4954615570 ≠ iter k 44591540129 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4200: u = 1187 + 4200*4096 = 17204387, B = 9909726994, arrivals 138/146. -/
theorem cell11_arrivals :
    iter 138 9909726994 = 1 ∧ iter 146 89187542945 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9909726994 ↔ P 89187542945 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 145, value 2. -/
theorem cell11_meet : iter 145 9909726994 = iter 145 89187542945 := by
  decide +kernel
/-- Cell 12 at j = 4200: u = 7331 + 4200*8192 = 34413731, B = 19822309138, arrivals 112/112. -/
theorem cell12_arrivals :
    iter 112 19822309138 = 1 ∧ iter 112 178400782241 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19822309138 ↔ P 178400782241 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 83, value 74756. -/
theorem cell12_meet : iter 83 19822309138 = iter 83 178400782241 := by
  decide +kernel
/-- Cell 13 at j = 4200: u = 3235 + 4200*16384 = 68816035, B = 39638036242, arrivals 129/232. -/
theorem cell13_arrivals :
    iter 129 39638036242 = 1 ∧ iter 232 356742326177 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39638036242 ↔ P 356742326177 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 39638036242 ≠ iter k 356742326177 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4200: u = 11427 + 4200*32768 = 137637027, B = 79278927634, arrivals 103/103. -/
theorem cell14_arrivals :
    iter 103 79278927634 = 1 ∧ iter 103 713510348705 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79278927634 ↔ P 713510348705 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 31, value 176573477. -/
theorem cell14_meet : iter 31 79278927634 = iter 31 713510348705 := by
  decide +kernel
/-- Cell 16 at j = 4200: u = 27811 + 4200*131072 = 550530211, B = 317105401618, arrivals 143/235. -/
theorem cell16_arrivals :
    iter 143 317105401618 = 1 ∧ iter 235 2853948614561 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 317105401618 ↔ P 2853948614561 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 234, value 2. -/
theorem cell16_meet : iter 234 317105401618 = iter 234 2853948614561 := by
  decide +kernel
/-- Cell 17 at j = 4200: u = 224419 + 4200*262144 = 1101229219, B = 634308030226, arrivals 106/171. -/
theorem cell17_arrivals :
    iter 106 634308030226 = 1 ∧ iter 171 5708772272033 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 634308030226 ↔ P 5708772272033 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 634308030226 ≠ iter k 5708772272033 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4200: u = 93347 + 4200*524288 = 2202102947, B = 1268411297554, arrivals 229/229. -/
theorem cell18_arrivals :
    iter 229 1268411297554 = 1 ∧ iter 229 11415701677985 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1268411297554 ↔ P 11415701677985 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 38, value 595911269. -/
theorem cell18_meet : iter 38 1268411297554 = iter 38 11415701677985 := by
  decide +kernel
/-- Cell 28 at j = 4200: u = 409824419 + 4200*452984832 = 1902946118819, B = 1096096964439826, arrivals 261/261. -/
theorem cell28_arrivals :
    iter 261 1096096964439826 = 1 ∧ iter 261 9864872679958433 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1096096964439826 ↔ P 9864872679958433 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 171, value 4385. -/
theorem cell28_meet : iter 171 1096096964439826 = iter 171 9864872679958433 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 4200: [0, 3, 6, 9, 10, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4838482 ≠ iter k 43546337 ∧
    iter k 38713618 ≠ iter k 348422561 ∧
    iter k 309714706 ≠ iter k 2787432353 ∧
    iter k 2477649682 ≠ iter k 22298847137 ∧
    iter k 4954615570 ≠ iter k 44591540129 ∧
    iter k 39638036242 ≠ iter k 356742326177 ∧
    iter k 634308030226 ≠ iter k 5708772272033 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ4200
