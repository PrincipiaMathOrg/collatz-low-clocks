set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 405.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 405, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 405 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 405.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ405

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










/-- Cell 0 at j = 405: u = 0 + 405*2 = 810, B = 466642, arrivals 73/73. -/
theorem cell0_arrivals :
    iter 73 466642 = 1 ∧ iter 73 4199777 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 466642 ↔ P 4199777 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 37, value 1316. -/
theorem cell0_meet : iter 37 466642 = iter 37 4199777 := by
  decide +kernel
/-- Cell 1 at j = 405: u = 1 + 405*4 = 1621, B = 933778, arrivals 74/66. -/
theorem cell1_arrivals :
    iter 74 933778 = 1 ∧ iter 66 8404001 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 933778 ↔ P 8404001 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 73, value 2. -/
theorem cell1_meet : iter 73 933778 = iter 73 8404001 := by
  decide +kernel
/-- Cell 2 at j = 405: u = 7 + 405*8 = 3247, B = 1870354, arrivals 159/151. -/
theorem cell2_arrivals :
    iter 159 1870354 = 1 ∧ iter 151 16833185 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1870354 ↔ P 16833185 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 158, value 2. -/
theorem cell2_meet : iter 158 1870354 = iter 158 16833185 := by
  decide +kernel
/-- Cell 3 at j = 405: u = 11 + 405*16 = 6491, B = 3738898, arrivals 160/114. -/
theorem cell3_arrivals :
    iter 160 3738898 = 1 ∧ iter 114 33650081 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3738898 ↔ P 33650081 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 159, value 2. -/
theorem cell3_meet : iter 159 3738898 = iter 159 33650081 := by
  decide +kernel
/-- Cell 4 at j = 405: u = 19 + 405*32 = 12979, B = 7475986, arrivals 91/77. -/
theorem cell4_arrivals :
    iter 91 7475986 = 1 ∧ iter 77 67283873 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7475986 ↔ P 67283873 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 90, value 2. -/
theorem cell4_meet : iter 90 7475986 = iter 90 67283873 := by
  decide +kernel
/-- Cell 5 at j = 405: u = 3 + 405*64 = 25923, B = 14931730, arrivals 154/181. -/
theorem cell5_arrivals :
    iter 154 14931730 = 1 ∧ iter 181 134385569 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14931730 ↔ P 134385569 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 14931730 ≠ iter k 134385569 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 405: u = 99 + 405*128 = 51939, B = 29916946, arrivals 125/98. -/
theorem cell6_arrivals :
    iter 125 29916946 = 1 ∧ iter 98 269252513 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29916946 ↔ P 269252513 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 29916946 ≠ iter k 269252513 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 405: u = 35 + 405*256 = 103715, B = 59739922, arrivals 156/221. -/
theorem cell7_arrivals :
    iter 156 59739922 = 1 ∧ iter 221 537659297 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59739922 ↔ P 537659297 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 59739922 ≠ iter k 537659297 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 405: u = 419 + 405*512 = 207779, B = 119680786, arrivals 100/100. -/
theorem cell8_arrivals :
    iter 100 119680786 = 1 ∧ iter 100 1077127073 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119680786 ↔ P 1077127073 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 5054735. -/
theorem cell8_meet : iter 22 119680786 = iter 22 1077127073 := by
  decide +kernel
/-- Cell 9 at j = 405: u = 675 + 405*1024 = 415395, B = 239267602, arrivals 158/82. -/
theorem cell9_arrivals :
    iter 158 239267602 = 1 ∧ iter 82 2153408417 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239267602 ↔ P 2153408417 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 157, value 2. -/
theorem cell9_meet : iter 157 239267602 = iter 157 2153408417 := by
  decide +kernel
/-- Cell 10 at j = 405: u = 163 + 405*2048 = 829603, B = 477851410, arrivals 159/224. -/
theorem cell10_arrivals :
    iter 159 477851410 = 1 ∧ iter 224 4300662689 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 477851410 ↔ P 4300662689 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 477851410 ≠ iter k 4300662689 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 405: u = 1187 + 405*4096 = 1660067, B = 956198674, arrivals 187/252. -/
theorem cell11_arrivals :
    iter 187 956198674 = 1 ∧ iter 252 8605788065 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 956198674 ↔ P 8605788065 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 956198674 ≠ iter k 8605788065 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 405: u = 7331 + 405*8192 = 3325091, B = 1915252498, arrivals 134/215. -/
theorem cell12_arrivals :
    iter 134 1915252498 = 1 ∧ iter 215 17237272481 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1915252498 ↔ P 17237272481 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1915252498 ≠ iter k 17237272481 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 405: u = 3235 + 405*16384 = 6638755, B = 3823922962, arrivals 78/227. -/
theorem cell13_arrivals :
    iter 78 3823922962 = 1 ∧ iter 227 34415306657 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3823922962 ↔ P 34415306657 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 3823922962 ≠ iter k 34415306657 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 405: u = 11427 + 405*32768 = 13282467, B = 7650701074, arrivals 209/117. -/
theorem cell14_arrivals :
    iter 209 7650701074 = 1 ∧ iter 117 68856309665 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7650701074 ↔ P 68856309665 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 208, value 2. -/
theorem cell14_meet : iter 208 7650701074 = iter 208 68856309665 := by
  decide +kernel
/-- Cell 16 at j = 405: u = 27811 + 405*131072 = 53111971, B = 30592495378, arrivals 81/192. -/
theorem cell16_arrivals :
    iter 81 30592495378 = 1 ∧ iter 192 275332458401 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30592495378 ↔ P 275332458401 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 30592495378 ≠ iter k 275332458401 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 405: u = 224419 + 405*262144 = 106392739, B = 61282217746, arrivals 174/174. -/
theorem cell17_arrivals :
    iter 174 61282217746 = 1 ∧ iter 174 551539959713 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61282217746 ↔ P 551539959713 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 39, value 14395475. -/
theorem cell17_meet : iter 39 61282217746 = iter 39 551539959713 := by
  decide +kernel
/-- Cell 18 at j = 405: u = 93347 + 405*524288 = 212429987, B = 122359672594, arrivals 175/362. -/
theorem cell18_arrivals :
    iter 175 122359672594 = 1 ∧ iter 362 1101237053345 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122359672594 ↔ P 1101237053345 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 122359672594 ≠ iter k 1101237053345 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 405: u = 409824419 + 405*452984832 = 183868681379, B = 105908360474386, arrivals 183/145. -/
theorem cell28_arrivals :
    iter 183 105908360474386 = 1 ∧ iter 145 953175244269473 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105908360474386 ↔ P 953175244269473 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 182, value 2. -/
theorem cell28_meet : iter 182 105908360474386 = iter 182 953175244269473 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 405: [5, 6, 7, 10, 11, 12, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14931730 ≠ iter k 134385569 ∧
    iter k 29916946 ≠ iter k 269252513 ∧
    iter k 59739922 ≠ iter k 537659297 ∧
    iter k 477851410 ≠ iter k 4300662689 ∧
    iter k 956198674 ≠ iter k 8605788065 ∧
    iter k 1915252498 ≠ iter k 17237272481 ∧
    iter k 3823922962 ≠ iter k 34415306657 ∧
    iter k 30592495378 ≠ iter k 275332458401 ∧
    iter k 122359672594 ≠ iter k 1101237053345 :=
  ⟨cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ405
