set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1799.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1799, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1799 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1799.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1799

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










/-- Cell 0 at j = 1799: u = 0 + 1799*2 = 3598, B = 2072530, arrivals 72/72. -/
theorem cell0_arrivals :
    iter 72 2072530 = 1 ∧ iter 72 18652769 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2072530 ↔ P 18652769 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 29, value 166178. -/
theorem cell0_meet : iter 29 2072530 = iter 29 18652769 := by
  decide +kernel
/-- Cell 1 at j = 1799: u = 1 + 1799*4 = 7197, B = 4145554, arrivals 46/92. -/
theorem cell1_arrivals :
    iter 46 4145554 = 1 ∧ iter 92 37309985 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4145554 ↔ P 37309985 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 91, value 2. -/
theorem cell1_meet : iter 91 4145554 = iter 91 37309985 := by
  decide +kernel
/-- Cell 2 at j = 1799: u = 7 + 1799*8 = 14399, B = 8293906, arrivals 107/123. -/
theorem cell2_arrivals :
    iter 107 8293906 = 1 ∧ iter 123 74645153 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8293906 ↔ P 74645153 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 122, value 2. -/
theorem cell2_meet : iter 122 8293906 = iter 122 74645153 := by
  decide +kernel
/-- Cell 3 at j = 1799: u = 11 + 1799*16 = 28795, B = 16586002, arrivals 86/170. -/
theorem cell3_arrivals :
    iter 86 16586002 = 1 ∧ iter 170 149274017 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16586002 ↔ P 149274017 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 169, value 2. -/
theorem cell3_meet : iter 169 16586002 = iter 169 149274017 := by
  decide +kernel
/-- Cell 4 at j = 1799: u = 19 + 1799*32 = 57587, B = 33170194, arrivals 109/217. -/
theorem cell4_arrivals :
    iter 109 33170194 = 1 ∧ iter 217 298531745 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33170194 ↔ P 298531745 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 216, value 2. -/
theorem cell4_meet : iter 216 33170194 = iter 216 298531745 := by
  decide +kernel
/-- Cell 5 at j = 1799: u = 3 + 1799*64 = 115139, B = 66320146, arrivals 88/199. -/
theorem cell5_arrivals :
    iter 88 66320146 = 1 ∧ iter 199 596881313 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66320146 ↔ P 596881313 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 66320146 ≠ iter k 596881313 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1799: u = 99 + 1799*128 = 230371, B = 132693778, arrivals 127/173. -/
theorem cell6_arrivals :
    iter 127 132693778 = 1 ∧ iter 173 1194244001 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132693778 ↔ P 1194244001 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 172, value 2. -/
theorem cell6_meet : iter 172 132693778 = iter 172 1194244001 := by
  decide +kernel
/-- Cell 7 at j = 1799: u = 35 + 1799*256 = 460579, B = 265293586, arrivals 117/117. -/
theorem cell7_arrivals :
    iter 117 265293586 = 1 ∧ iter 117 2387642273 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265293586 ↔ P 2387642273 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 27, value 28361927. -/
theorem cell7_meet : iter 27 265293586 = iter 27 2387642273 := by
  decide +kernel
/-- Cell 8 at j = 1799: u = 419 + 1799*512 = 921507, B = 530788114, arrivals 129/175. -/
theorem cell8_arrivals :
    iter 129 530788114 = 1 ∧ iter 175 4777093025 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 530788114 ↔ P 4777093025 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 174, value 2. -/
theorem cell8_meet : iter 174 530788114 = iter 174 4777093025 := by
  decide +kernel
/-- Cell 9 at j = 1799: u = 675 + 1799*1024 = 1842851, B = 1061482258, arrivals 138/100. -/
theorem cell9_arrivals :
    iter 138 1061482258 = 1 ∧ iter 100 9553340321 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1061482258 ↔ P 9553340321 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 137, value 2. -/
theorem cell9_meet : iter 137 1061482258 = iter 137 9553340321 := by
  decide +kernel
/-- Cell 10 at j = 1799: u = 163 + 1799*2048 = 3684515, B = 2122280722, arrivals 55/204. -/
theorem cell10_arrivals :
    iter 55 2122280722 = 1 ∧ iter 204 19100526497 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2122280722 ↔ P 19100526497 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2122280722 ≠ iter k 19100526497 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1799: u = 1187 + 1799*4096 = 7369891, B = 4245057298, arrivals 116/197. -/
theorem cell11_arrivals :
    iter 116 4245057298 = 1 ∧ iter 197 38205515681 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4245057298 ↔ P 38205515681 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4245057298 ≠ iter k 38205515681 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1799: u = 7331 + 1799*8192 = 14744739, B = 8492969746, arrivals 114/117. -/
theorem cell12_arrivals :
    iter 114 8492969746 = 1 ∧ iter 117 76436727713 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8492969746 ↔ P 76436727713 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8492969746 ≠ iter k 76436727713 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1799: u = 3235 + 1799*16384 = 29478051, B = 16979357458, arrivals 188/123. -/
theorem cell13_arrivals :
    iter 188 16979357458 = 1 ∧ iter 123 152814217121 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16979357458 ↔ P 152814217121 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 16979357458 ≠ iter k 152814217121 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1799: u = 11427 + 1799*32768 = 58961059, B = 33961570066, arrivals 265/181. -/
theorem cell14_arrivals :
    iter 265 33961570066 = 1 ∧ iter 181 305654130593 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33961570066 ↔ P 305654130593 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 264, value 2. -/
theorem cell14_meet : iter 264 33961570066 = iter 264 305654130593 := by
  decide +kernel
/-- Cell 16 at j = 1799: u = 27811 + 1799*131072 = 235826339, B = 135835971346, arrivals 202/183. -/
theorem cell16_arrivals :
    iter 202 135835971346 = 1 ∧ iter 183 1222523742113 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135835971346 ↔ P 1222523742113 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 135835971346 ≠ iter k 1222523742113 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1799: u = 224419 + 1799*262144 = 471821475, B = 271769169682, arrivals 203/203. -/
theorem cell17_arrivals :
    iter 203 271769169682 = 1 ∧ iter 203 2445922527137 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271769169682 ↔ P 2445922527137 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 128, value 8228. -/
theorem cell17_meet : iter 128 271769169682 = iter 128 2445922527137 := by
  decide +kernel
/-- Cell 18 at j = 1799: u = 93347 + 1799*524288 = 943287459, B = 543333576466, arrivals 128/90. -/
theorem cell18_arrivals :
    iter 128 543333576466 = 1 ∧ iter 90 4890002188193 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 543333576466 ↔ P 4890002188193 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 127, value 2. -/
theorem cell18_meet : iter 127 543333576466 = iter 127 4890002188193 := by
  decide +kernel
/-- Cell 28 at j = 1799: u = 409824419 + 1799*452984832 = 815329537187, B = 469629813419794, arrivals 128/144. -/
theorem cell28_arrivals :
    iter 128 469629813419794 = 1 ∧ iter 144 4226668320778145 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 469629813419794 ↔ P 4226668320778145 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 143, value 2. -/
theorem cell28_meet : iter 143 469629813419794 = iter 143 4226668320778145 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1799: [5, 10, 11, 12, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 66320146 ≠ iter k 596881313 ∧
    iter k 2122280722 ≠ iter k 19100526497 ∧
    iter k 4245057298 ≠ iter k 38205515681 ∧
    iter k 8492969746 ≠ iter k 76436727713 ∧
    iter k 16979357458 ≠ iter k 152814217121 ∧
    iter k 135835971346 ≠ iter k 1222523742113 :=
  ⟨cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1799
