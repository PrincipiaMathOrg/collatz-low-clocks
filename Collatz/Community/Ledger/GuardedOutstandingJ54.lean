set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 54.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 54, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 54 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 54.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ54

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










/-- Cell 0 at j = 54: u = 0 + 54*2 = 108, B = 62290, arrivals 59/135. -/
theorem cell0_arrivals :
    iter 59 62290 = 1 ∧ iter 135 560609 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62290 ↔ P 560609 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 134, value 2. -/
theorem cell0_meet : iter 134 62290 = iter 134 560609 := by
  decide +kernel
/-- Cell 1 at j = 54: u = 1 + 54*4 = 217, B = 125074, arrivals 90/60. -/
theorem cell1_arrivals :
    iter 90 125074 = 1 ∧ iter 60 1125665 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125074 ↔ P 1125665 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 89, value 2. -/
theorem cell1_meet : iter 89 125074 = iter 89 1125665 := by
  decide +kernel
/-- Cell 2 at j = 54: u = 7 + 54*8 = 439, B = 252946, arrivals 56/156. -/
theorem cell2_arrivals :
    iter 56 252946 = 1 ∧ iter 156 2276513 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252946 ↔ P 2276513 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 155, value 2. -/
theorem cell2_meet : iter 155 252946 = iter 155 2276513 := by
  decide +kernel
/-- Cell 3 at j = 54: u = 11 + 54*16 = 875, B = 504082, arrivals 62/165. -/
theorem cell3_arrivals :
    iter 62 504082 = 1 ∧ iter 165 4536737 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 504082 ↔ P 4536737 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 504082 ≠ iter k 4536737 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 54: u = 19 + 54*32 = 1747, B = 1006354, arrivals 63/120. -/
theorem cell4_arrivals :
    iter 63 1006354 = 1 ∧ iter 120 9057185 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1006354 ↔ P 9057185 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 1006354 ≠ iter k 9057185 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 54: u = 3 + 54*64 = 3459, B = 1992466, arrivals 64/121. -/
theorem cell5_arrivals :
    iter 64 1992466 = 1 ∧ iter 121 17932193 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1992466 ↔ P 17932193 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 1992466 ≠ iter k 17932193 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 54: u = 99 + 54*128 = 7011, B = 4038418, arrivals 160/92. -/
theorem cell6_arrivals :
    iter 160 4038418 = 1 ∧ iter 92 36345761 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4038418 ↔ P 36345761 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 159, value 2. -/
theorem cell6_meet : iter 159 4038418 = iter 159 36345761 := by
  decide +kernel
/-- Cell 7 at j = 54: u = 35 + 54*256 = 13859, B = 7982866, arrivals 123/85. -/
theorem cell7_arrivals :
    iter 123 7982866 = 1 ∧ iter 85 71845793 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7982866 ↔ P 71845793 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 122, value 2. -/
theorem cell7_meet : iter 122 7982866 = iter 122 71845793 := by
  decide +kernel
/-- Cell 8 at j = 54: u = 419 + 54*512 = 28067, B = 16166674, arrivals 94/97. -/
theorem cell8_arrivals :
    iter 94 16166674 = 1 ∧ iter 97 145500065 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16166674 ↔ P 145500065 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 16166674 ≠ iter k 145500065 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 54: u = 675 + 54*1024 = 55971, B = 32239378, arrivals 125/71. -/
theorem cell9_arrivals :
    iter 125 32239378 = 1 ∧ iter 71 290154401 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32239378 ↔ P 290154401 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 124, value 2. -/
theorem cell9_meet : iter 124 32239378 = iter 124 290154401 := by
  decide +kernel
/-- Cell 10 at j = 54: u = 163 + 54*2048 = 110755, B = 63794962, arrivals 153/107. -/
theorem cell10_arrivals :
    iter 153 63794962 = 1 ∧ iter 107 574154657 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63794962 ↔ P 574154657 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 152, value 2. -/
theorem cell10_meet : iter 152 63794962 = iter 152 574154657 := by
  decide +kernel
/-- Cell 11 at j = 54: u = 1187 + 54*4096 = 222371, B = 128085778, arrivals 84/84. -/
theorem cell11_arrivals :
    iter 84 128085778 = 1 ∧ iter 84 1152772001 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128085778 ↔ P 1152772001 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 570557. -/
theorem cell11_meet : iter 30 128085778 = iter 30 1152772001 := by
  decide +kernel
/-- Cell 12 at j = 54: u = 7331 + 54*8192 = 449699, B = 259026706, arrivals 166/82. -/
theorem cell12_arrivals :
    iter 166 259026706 = 1 ∧ iter 82 2331240353 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259026706 ↔ P 2331240353 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 165, value 2. -/
theorem cell12_meet : iter 165 259026706 = iter 165 2331240353 := by
  decide +kernel
/-- Cell 13 at j = 54: u = 3235 + 54*16384 = 887971, B = 511471378, arrivals 175/102. -/
theorem cell13_arrivals :
    iter 175 511471378 = 1 ∧ iter 102 4603242401 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 511471378 ↔ P 4603242401 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 511471378 ≠ iter k 4603242401 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 54: u = 11427 + 54*32768 = 1780899, B = 1025797906, arrivals 176/222. -/
theorem cell14_arrivals :
    iter 176 1025797906 = 1 ∧ iter 222 9232181153 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1025797906 ↔ P 9232181153 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 221, value 2. -/
theorem cell14_meet : iter 221 1025797906 = iter 221 9232181153 := by
  decide +kernel
/-- Cell 16 at j = 54: u = 27811 + 54*131072 = 7105699, B = 4092882706, arrivals 159/159. -/
theorem cell16_arrivals :
    iter 159 4092882706 = 1 ∧ iter 159 36835944353 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4092882706 ↔ P 36835944353 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 36, value 23074490. -/
theorem cell16_meet : iter 36 4092882706 = iter 36 36835944353 := by
  decide +kernel
/-- Cell 17 at j = 54: u = 224419 + 54*262144 = 14380195, B = 8282992402, arrivals 198/263. -/
theorem cell17_arrivals :
    iter 198 8282992402 = 1 ∧ iter 263 74546931617 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8282992402 ↔ P 74546931617 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 8282992402 ≠ iter k 74546931617 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 54: u = 93347 + 54*524288 = 28404899, B = 16361221906, arrivals 172/172. -/
theorem cell18_arrivals :
    iter 172 16361221906 = 1 ∧ iter 172 147250997153 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16361221906 ↔ P 147250997153 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 54, value 2308601. -/
theorem cell18_meet : iter 54 16361221906 = iter 54 147250997153 := by
  decide +kernel
/-- Cell 28 at j = 54: u = 409824419 + 54*452984832 = 24871005347, B = 14325699079954, arrivals 185/261. -/
theorem cell28_arrivals :
    iter 185 14325699079954 = 1 ∧ iter 261 128931291719585 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14325699079954 ↔ P 128931291719585 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 260, value 2. -/
theorem cell28_meet : iter 260 14325699079954 = iter 260 128931291719585 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 54: [3, 4, 5, 8, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 504082 ≠ iter k 4536737 ∧
    iter k 1006354 ≠ iter k 9057185 ∧
    iter k 1992466 ≠ iter k 17932193 ∧
    iter k 16166674 ≠ iter k 145500065 ∧
    iter k 511471378 ≠ iter k 4603242401 ∧
    iter k 8282992402 ≠ iter k 74546931617 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ54
