set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4107.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4107, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4107 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4107.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4107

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










/-- Cell 0 at j = 4107: u = 0 + 4107*2 = 8214, B = 4731346, arrivals 154/84. -/
theorem cell0_arrivals :
    iter 154 4731346 = 1 ∧ iter 84 42582113 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4731346 ↔ P 42582113 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 153, value 2. -/
theorem cell0_meet : iter 153 4731346 = iter 153 42582113 := by
  decide +kernel
/-- Cell 1 at j = 4107: u = 1 + 4107*4 = 16429, B = 9463186, arrivals 101/147. -/
theorem cell1_arrivals :
    iter 101 9463186 = 1 ∧ iter 147 85168673 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9463186 ↔ P 85168673 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 146, value 2. -/
theorem cell1_meet : iter 146 9463186 = iter 146 85168673 := by
  decide +kernel
/-- Cell 2 at j = 4107: u = 7 + 4107*8 = 32863, B = 18929170, arrivals 175/175. -/
theorem cell2_arrivals :
    iter 175 18929170 = 1 ∧ iter 175 170362529 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18929170 ↔ P 170362529 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 37, value 1440686. -/
theorem cell2_meet : iter 37 18929170 = iter 37 170362529 := by
  decide +kernel
/-- Cell 3 at j = 4107: u = 11 + 4107*16 = 65723, B = 37856530, arrivals 73/119. -/
theorem cell3_arrivals :
    iter 73 37856530 = 1 ∧ iter 119 340708769 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37856530 ↔ P 340708769 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 118, value 2. -/
theorem cell3_meet : iter 118 37856530 = iter 118 340708769 := by
  decide +kernel
/-- Cell 4 at j = 4107: u = 19 + 4107*32 = 131443, B = 75711250, arrivals 120/104. -/
theorem cell4_arrivals :
    iter 120 75711250 = 1 ∧ iter 104 681401249 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75711250 ↔ P 681401249 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 119, value 2. -/
theorem cell4_meet : iter 119 75711250 = iter 119 681401249 := by
  decide +kernel
/-- Cell 5 at j = 4107: u = 3 + 4107*64 = 262851, B = 151402258, arrivals 105/105. -/
theorem cell5_arrivals :
    iter 105 151402258 = 1 ∧ iter 105 1362620321 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151402258 ↔ P 1362620321 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 40, value 12963476. -/
theorem cell5_meet : iter 40 151402258 = iter 40 1362620321 := by
  decide +kernel
/-- Cell 6 at j = 4107: u = 99 + 4107*128 = 525795, B = 302858002, arrivals 179/236. -/
theorem cell6_arrivals :
    iter 179 302858002 = 1 ∧ iter 236 2725722017 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302858002 ↔ P 2725722017 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 302858002 ≠ iter k 2725722017 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4107: u = 35 + 4107*256 = 1051427, B = 605622034, arrivals 191/107. -/
theorem cell7_arrivals :
    iter 191 605622034 = 1 ∧ iter 107 5450598305 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 605622034 ↔ P 5450598305 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 190, value 2. -/
theorem cell7_meet : iter 190 605622034 = iter 190 5450598305 := by
  decide +kernel
/-- Cell 8 at j = 4107: u = 419 + 4107*512 = 2103203, B = 1211445010, arrivals 124/162. -/
theorem cell8_arrivals :
    iter 124 1211445010 = 1 ∧ iter 162 10903005089 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1211445010 ↔ P 10903005089 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 161, value 2. -/
theorem cell8_meet : iter 161 1211445010 = iter 161 10903005089 := by
  decide +kernel
/-- Cell 9 at j = 4107: u = 675 + 4107*1024 = 4206243, B = 2422796050, arrivals 163/125. -/
theorem cell9_arrivals :
    iter 163 2422796050 = 1 ∧ iter 125 21805164449 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2422796050 ↔ P 21805164449 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 162, value 2. -/
theorem cell9_meet : iter 162 2422796050 = iter 162 21805164449 := by
  decide +kernel
/-- Cell 10 at j = 4107: u = 163 + 4107*2048 = 8411299, B = 4844908306, arrivals 221/110. -/
theorem cell10_arrivals :
    iter 221 4844908306 = 1 ∧ iter 110 43604174753 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4844908306 ↔ P 43604174753 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4844908306 ≠ iter k 43604174753 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4107: u = 1187 + 4107*4096 = 16823459, B = 9690312466, arrivals 184/195. -/
theorem cell11_arrivals :
    iter 184 9690312466 = 1 ∧ iter 195 87212812193 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9690312466 ↔ P 87212812193 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9690312466 ≠ iter k 87212812193 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4107: u = 7331 + 4107*8192 = 33651875, B = 19383480082, arrivals 196/196. -/
theorem cell12_arrivals :
    iter 196 19383480082 = 1 ∧ iter 196 174451320737 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19383480082 ↔ P 174451320737 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 139, value 1883. -/
theorem cell12_meet : iter 139 19383480082 = iter 139 174451320737 := by
  decide +kernel
/-- Cell 13 at j = 4107: u = 3235 + 4107*16384 = 67292323, B = 38760378130, arrivals 197/224. -/
theorem cell13_arrivals :
    iter 197 38760378130 = 1 ∧ iter 224 348843403169 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38760378130 ↔ P 348843403169 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38760378130 ≠ iter k 348843403169 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4107: u = 11427 + 4107*32768 = 134589603, B = 77523611410, arrivals 114/114. -/
theorem cell14_arrivals :
    iter 114 77523611410 = 1 ∧ iter 114 697712502689 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77523611410 ↔ P 697712502689 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 62, value 10383248. -/
theorem cell14_meet : iter 62 77523611410 = iter 62 697712502689 := by
  decide +kernel
/-- Cell 16 at j = 4107: u = 27811 + 4107*131072 = 538340515, B = 310084136722, arrivals 116/208. -/
theorem cell16_arrivals :
    iter 116 310084136722 = 1 ∧ iter 208 2790757230497 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310084136722 ↔ P 2790757230497 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 207, value 2. -/
theorem cell16_meet : iter 207 310084136722 = iter 207 2790757230497 := by
  decide +kernel
/-- Cell 17 at j = 4107: u = 224419 + 4107*262144 = 1076849827, B = 620265500434, arrivals 133/201. -/
theorem cell17_arrivals :
    iter 133 620265500434 = 1 ∧ iter 201 5582389503905 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 620265500434 ↔ P 5582389503905 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 200, value 2. -/
theorem cell17_meet : iter 200 620265500434 = iter 200 5582389503905 := by
  decide +kernel
/-- Cell 18 at j = 4107: u = 93347 + 4107*524288 = 2153344163, B = 1240326237970, arrivals 229/172. -/
theorem cell18_arrivals :
    iter 229 1240326237970 = 1 ∧ iter 172 11162936141729 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1240326237970 ↔ P 11162936141729 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1240326237970 ≠ iter k 11162936141729 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4107: u = 409824419 + 4107*452984832 = 1860818529443, B = 1071831472959250, arrivals 207/207. -/
theorem cell28_arrivals :
    iter 207 1071831472959250 = 1 ∧ iter 207 9646483256633249 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1071831472959250 ↔ P 9646483256633249 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 424875595448. -/
theorem cell28_meet : iter 43 1071831472959250 = iter 43 9646483256633249 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 4107: [6, 10, 11, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 302858002 ≠ iter k 2725722017 ∧
    iter k 4844908306 ≠ iter k 43604174753 ∧
    iter k 9690312466 ≠ iter k 87212812193 ∧
    iter k 38760378130 ≠ iter k 348843403169 ∧
    iter k 1240326237970 ≠ iter k 11162936141729 :=
  ⟨cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4107
