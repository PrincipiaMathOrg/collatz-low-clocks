set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 679.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 679, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 679 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 679.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ679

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










/-- Cell 0 at j = 679: u = 0 + 679*2 = 1358, B = 782290, arrivals 69/69. -/
theorem cell0_arrivals :
    iter 69 782290 = 1 ∧ iter 69 7040609 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 782290 ↔ P 7040609 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 30, value 94088. -/
theorem cell0_meet : iter 30 782290 = iter 30 7040609 := by
  decide +kernel
/-- Cell 1 at j = 679: u = 1 + 679*4 = 2717, B = 1565074, arrivals 127/135. -/
theorem cell1_arrivals :
    iter 127 1565074 = 1 ∧ iter 135 14085665 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1565074 ↔ P 14085665 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 134, value 2. -/
theorem cell1_meet : iter 134 1565074 = iter 134 14085665 := by
  decide +kernel
/-- Cell 2 at j = 679: u = 7 + 679*8 = 5439, B = 3132946, arrivals 117/117. -/
theorem cell2_arrivals :
    iter 117 3132946 = 1 ∧ iter 117 28196513 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3132946 ↔ P 28196513 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 24, value 297722. -/
theorem cell2_meet : iter 24 3132946 = iter 24 28196513 := by
  decide +kernel
/-- Cell 3 at j = 679: u = 11 + 679*16 = 10875, B = 6264082, arrivals 137/194. -/
theorem cell3_arrivals :
    iter 137 6264082 = 1 ∧ iter 194 56376737 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6264082 ↔ P 56376737 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6264082 ≠ iter k 56376737 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 679: u = 19 + 679*32 = 21747, B = 12526354, arrivals 149/138. -/
theorem cell4_arrivals :
    iter 149 12526354 = 1 ∧ iter 138 112737185 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12526354 ↔ P 112737185 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 12526354 ≠ iter k 112737185 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 679: u = 3 + 679*64 = 43459, B = 25032466, arrivals 131/131. -/
theorem cell5_arrivals :
    iter 131 25032466 = 1 ∧ iter 131 225292193 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25032466 ↔ P 225292193 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 32, value 752672. -/
theorem cell5_meet : iter 32 25032466 = iter 32 225292193 := by
  decide +kernel
/-- Cell 6 at j = 679: u = 99 + 679*128 = 87011, B = 50118418, arrivals 140/121. -/
theorem cell6_arrivals :
    iter 140 50118418 = 1 ∧ iter 121 451065761 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50118418 ↔ P 451065761 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 50118418 ≠ iter k 451065761 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 679: u = 35 + 679*256 = 173859, B = 100142866, arrivals 122/95. -/
theorem cell7_arrivals :
    iter 122 100142866 = 1 ∧ iter 95 901285793 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100142866 ↔ P 901285793 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 100142866 ≠ iter k 901285793 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 679: u = 419 + 679*512 = 348067, B = 200486674, arrivals 134/126. -/
theorem cell8_arrivals :
    iter 134 200486674 = 1 ∧ iter 126 1804380065 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200486674 ↔ P 1804380065 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 133, value 2. -/
theorem cell8_meet : iter 133 200486674 = iter 133 1804380065 := by
  decide +kernel
/-- Cell 9 at j = 679: u = 675 + 679*1024 = 695971, B = 400879378, arrivals 78/154. -/
theorem cell9_arrivals :
    iter 78 400879378 = 1 ∧ iter 154 3607914401 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 400879378 ↔ P 3607914401 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 153, value 2. -/
theorem cell9_meet : iter 153 400879378 = iter 153 3607914401 := by
  decide +kernel
/-- Cell 10 at j = 679: u = 163 + 679*2048 = 1390755, B = 801074962, arrivals 79/220. -/
theorem cell10_arrivals :
    iter 79 801074962 = 1 ∧ iter 220 7209674657 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 801074962 ↔ P 7209674657 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 801074962 ≠ iter k 7209674657 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 679: u = 1187 + 679*4096 = 2782371, B = 1602645778, arrivals 145/221. -/
theorem cell11_arrivals :
    iter 145 1602645778 = 1 ∧ iter 221 14423812001 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1602645778 ↔ P 14423812001 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 220, value 2. -/
theorem cell11_meet : iter 220 1602645778 = iter 220 14423812001 := by
  decide +kernel
/-- Cell 12 at j = 679: u = 7331 + 679*8192 = 5569699, B = 3208146706, arrivals 84/157. -/
theorem cell12_arrivals :
    iter 84 3208146706 = 1 ∧ iter 157 28873320353 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3208146706 ↔ P 28873320353 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3208146706 ≠ iter k 28873320353 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 679: u = 3235 + 679*16384 = 11127971, B = 6409711378, arrivals 166/120. -/
theorem cell13_arrivals :
    iter 166 6409711378 = 1 ∧ iter 120 57687402401 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6409711378 ↔ P 57687402401 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 165, value 2. -/
theorem cell13_meet : iter 165 6409711378 = iter 165 57687402401 := by
  decide +kernel
/-- Cell 14 at j = 679: u = 11427 + 679*32768 = 22260899, B = 12822277906, arrivals 243/148. -/
theorem cell14_arrivals :
    iter 243 12822277906 = 1 ∧ iter 148 115400501153 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12822277906 ↔ P 115400501153 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 12822277906 ≠ iter k 115400501153 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 679: u = 27811 + 679*131072 = 89025699, B = 51278802706, arrivals 123/123. -/
theorem cell16_arrivals :
    iter 123 51278802706 = 1 ∧ iter 123 461509224353 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51278802706 ↔ P 461509224353 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 76140254. -/
theorem cell16_meet : iter 30 51278802706 = iter 30 461509224353 := by
  decide +kernel
/-- Cell 17 at j = 679: u = 224419 + 679*262144 = 178220195, B = 102654832402, arrivals 89/246. -/
theorem cell17_arrivals :
    iter 89 102654832402 = 1 ∧ iter 246 923893491617 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102654832402 ↔ P 923893491617 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 102654832402 ≠ iter k 923893491617 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 679: u = 93347 + 679*524288 = 356084899, B = 205104901906, arrivals 209/106. -/
theorem cell18_arrivals :
    iter 209 205104901906 = 1 ∧ iter 106 1845944117153 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205104901906 ↔ P 1845944117153 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 205104901906 ≠ iter k 1845944117153 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 679: u = 409824419 + 679*452984832 = 307986525347, B = 177400238599954, arrivals 233/157. -/
theorem cell28_arrivals :
    iter 233 177400238599954 = 1 ∧ iter 157 1596602147399585 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177400238599954 ↔ P 1596602147399585 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 232, value 2. -/
theorem cell28_meet : iter 232 177400238599954 = iter 232 1596602147399585 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 679: [3, 4, 6, 7, 10, 12, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6264082 ≠ iter k 56376737 ∧
    iter k 12526354 ≠ iter k 112737185 ∧
    iter k 50118418 ≠ iter k 451065761 ∧
    iter k 100142866 ≠ iter k 901285793 ∧
    iter k 801074962 ≠ iter k 7209674657 ∧
    iter k 3208146706 ≠ iter k 28873320353 ∧
    iter k 12822277906 ≠ iter k 115400501153 ∧
    iter k 102654832402 ≠ iter k 923893491617 ∧
    iter k 205104901906 ≠ iter k 1845944117153 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ679
