set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3713.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3713, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3713 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3713.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3713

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










/-- Cell 0 at j = 3713: u = 0 + 3713*2 = 7426, B = 4277458, arrivals 122/119. -/
theorem cell0_arrivals :
    iter 122 4277458 = 1 ∧ iter 119 38497121 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4277458 ↔ P 38497121 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4277458 ≠ iter k 38497121 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3713: u = 1 + 3713*4 = 14853, B = 8555410, arrivals 85/158. -/
theorem cell1_arrivals :
    iter 85 8555410 = 1 ∧ iter 158 76998689 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8555410 ↔ P 76998689 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8555410 ≠ iter k 76998689 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3713: u = 7 + 3713*8 = 29711, B = 17113618, arrivals 132/102. -/
theorem cell2_arrivals :
    iter 132 17113618 = 1 ∧ iter 102 154022561 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17113618 ↔ P 154022561 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 131, value 2. -/
theorem cell2_meet : iter 131 17113618 = iter 131 154022561 := by
  decide +kernel
/-- Cell 3 at j = 3713: u = 11 + 3713*16 = 59419, B = 34225426, arrivals 122/103. -/
theorem cell3_arrivals :
    iter 122 34225426 = 1 ∧ iter 103 308028833 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34225426 ↔ P 308028833 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34225426 ≠ iter k 308028833 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3713: u = 19 + 3713*32 = 118835, B = 68449042, arrivals 169/88. -/
theorem cell4_arrivals :
    iter 169 68449042 = 1 ∧ iter 88 616041377 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68449042 ↔ P 616041377 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 68449042 ≠ iter k 616041377 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3713: u = 3 + 3713*64 = 237635, B = 136877842, arrivals 189/124. -/
theorem cell5_arrivals :
    iter 189 136877842 = 1 ∧ iter 124 1231900577 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136877842 ↔ P 1231900577 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 136877842 ≠ iter k 1231900577 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3713: u = 99 + 3713*128 = 475363, B = 273809170, arrivals 90/171. -/
theorem cell6_arrivals :
    iter 90 273809170 = 1 ∧ iter 171 2464282529 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273809170 ↔ P 2464282529 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 273809170 ≠ iter k 2464282529 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3713: u = 35 + 3713*256 = 950563, B = 547524370, arrivals 64/64. -/
theorem cell7_arrivals :
    iter 64 547524370 = 1 ∧ iter 64 4927719329 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 547524370 ↔ P 4927719329 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 82221392. -/
theorem cell7_meet : iter 17 547524370 = iter 17 4927719329 := by
  decide +kernel
/-- Cell 8 at j = 3713: u = 419 + 3713*512 = 1901475, B = 1095249682, arrivals 165/165. -/
theorem cell8_arrivals :
    iter 165 1095249682 = 1 ∧ iter 165 9857247137 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1095249682 ↔ P 9857247137 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 51, value 412112. -/
theorem cell8_meet : iter 51 1095249682 = iter 51 9857247137 := by
  decide +kernel
/-- Cell 9 at j = 3713: u = 675 + 3713*1024 = 3802787, B = 2190405394, arrivals 204/109. -/
theorem cell9_arrivals :
    iter 204 2190405394 = 1 ∧ iter 109 19713648545 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2190405394 ↔ P 19713648545 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2190405394 ≠ iter k 19713648545 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3713: u = 163 + 3713*2048 = 7604387, B = 4380126994, arrivals 178/129. -/
theorem cell10_arrivals :
    iter 178 4380126994 = 1 ∧ iter 129 39421142945 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4380126994 ↔ P 39421142945 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4380126994 ≠ iter k 39421142945 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3713: u = 1187 + 3713*4096 = 15209635, B = 8760749842, arrivals 130/168. -/
theorem cell11_arrivals :
    iter 130 8760749842 = 1 ∧ iter 168 78846748577 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8760749842 ↔ P 78846748577 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 167, value 2. -/
theorem cell11_meet : iter 167 8760749842 = iter 167 78846748577 := by
  decide +kernel
/-- Cell 12 at j = 3713: u = 7331 + 3713*8192 = 30424227, B = 17524354834, arrivals 69/196. -/
theorem cell12_arrivals :
    iter 69 17524354834 = 1 ∧ iter 196 157719193505 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17524354834 ↔ P 157719193505 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17524354834 ≠ iter k 157719193505 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3713: u = 3235 + 3713*16384 = 60837027, B = 35042127634, arrivals 357/105. -/
theorem cell13_arrivals :
    iter 357 35042127634 = 1 ∧ iter 105 315379148705 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35042127634 ↔ P 315379148705 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 356, value 2. -/
theorem cell13_meet : iter 356 35042127634 = iter 356 315379148705 := by
  decide +kernel
/-- Cell 14 at j = 3713: u = 11427 + 3713*32768 = 121679011, B = 70087110418, arrivals 106/106. -/
theorem cell14_arrivals :
    iter 106 70087110418 = 1 ∧ iter 106 630783993761 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70087110418 ↔ P 630783993761 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 36, value 43903424. -/
theorem cell14_meet : iter 36 70087110418 = iter 36 630783993761 := by
  decide +kernel
/-- Cell 16 at j = 3713: u = 27811 + 3713*131072 = 486698147, B = 280338132754, arrivals 135/135. -/
theorem cell16_arrivals :
    iter 135 280338132754 = 1 ∧ iter 135 2523043194785 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280338132754 ↔ P 2523043194785 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 68, value 1760042. -/
theorem cell16_meet : iter 68 280338132754 = iter 68 2523043194785 := by
  decide +kernel
/-- Cell 17 at j = 3713: u = 224419 + 3713*262144 = 973565091, B = 560773492498, arrivals 136/220. -/
theorem cell17_arrivals :
    iter 136 560773492498 = 1 ∧ iter 220 5046961432481 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 560773492498 ↔ P 5046961432481 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 219, value 2. -/
theorem cell17_meet : iter 219 560773492498 = iter 219 5046961432481 := by
  decide +kernel
/-- Cell 18 at j = 3713: u = 93347 + 3713*524288 = 1946774691, B = 1121342222098, arrivals 137/297. -/
theorem cell18_arrivals :
    iter 137 1121342222098 = 1 ∧ iter 297 10092079998881 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1121342222098 ↔ P 10092079998881 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 296, value 2. -/
theorem cell18_meet : iter 296 1121342222098 = iter 296 10092079998881 := by
  decide +kernel
/-- Cell 28 at j = 3713: u = 409824419 + 3713*452984832 = 1682342505635, B = 969029283245842, arrivals 207/207. -/
theorem cell28_arrivals :
    iter 207 969029283245842 = 1 ∧ iter 207 8721263549212577 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 969029283245842 ↔ P 8721263549212577 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 71, value 6844313117. -/
theorem cell28_meet : iter 71 969029283245842 = iter 71 8721263549212577 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3713: [0, 1, 3, 4, 5, 6, 9, 10, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4277458 ≠ iter k 38497121 ∧
    iter k 8555410 ≠ iter k 76998689 ∧
    iter k 34225426 ≠ iter k 308028833 ∧
    iter k 68449042 ≠ iter k 616041377 ∧
    iter k 136877842 ≠ iter k 1231900577 ∧
    iter k 273809170 ≠ iter k 2464282529 ∧
    iter k 2190405394 ≠ iter k 19713648545 ∧
    iter k 4380126994 ≠ iter k 39421142945 ∧
    iter k 17524354834 ≠ iter k 157719193505 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ3713
