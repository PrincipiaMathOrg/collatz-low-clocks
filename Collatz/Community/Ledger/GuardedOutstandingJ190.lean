set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 190.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 190, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 190 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 190.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ190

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










/-- Cell 0 at j = 190: u = 0 + 190*2 = 380, B = 218962, arrivals 140/140. -/
theorem cell0_arrivals :
    iter 140 218962 = 1 ∧ iter 140 1970657 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218962 ↔ P 1970657 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 58, value 470. -/
theorem cell0_meet : iter 58 218962 = iter 58 1970657 := by
  decide +kernel
/-- Cell 1 at j = 190: u = 1 + 190*4 = 761, B = 438418, arrivals 98/95. -/
theorem cell1_arrivals :
    iter 98 438418 = 1 ∧ iter 95 3945761 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 438418 ↔ P 3945761 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 438418 ≠ iter k 3945761 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 190: u = 7 + 190*8 = 1527, B = 879634, arrivals 47/131. -/
theorem cell2_arrivals :
    iter 47 879634 = 1 ∧ iter 131 7916705 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 879634 ↔ P 7916705 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 130, value 2. -/
theorem cell2_meet : iter 130 879634 = iter 130 7916705 := by
  decide +kernel
/-- Cell 3 at j = 190: u = 11 + 190*16 = 3051, B = 1757458, arrivals 86/86. -/
theorem cell3_arrivals :
    iter 86 1757458 = 1 ∧ iter 86 15817121 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1757458 ↔ P 15817121 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 26, value 41753. -/
theorem cell3_meet : iter 26 1757458 = iter 26 15817121 := by
  decide +kernel
/-- Cell 4 at j = 190: u = 19 + 190*32 = 6099, B = 3513106, arrivals 87/125. -/
theorem cell4_arrivals :
    iter 87 3513106 = 1 ∧ iter 125 31617953 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3513106 ↔ P 31617953 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 124, value 2. -/
theorem cell4_meet : iter 124 3513106 = iter 124 31617953 := by
  decide +kernel
/-- Cell 5 at j = 190: u = 3 + 190*64 = 12163, B = 7005970, arrivals 126/80. -/
theorem cell5_arrivals :
    iter 126 7005970 = 1 ∧ iter 80 63053729 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7005970 ↔ P 63053729 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 125, value 2. -/
theorem cell5_meet : iter 125 7005970 = iter 125 63053729 := by
  decide +kernel
/-- Cell 6 at j = 190: u = 99 + 190*128 = 24419, B = 14065426, arrivals 70/89. -/
theorem cell6_arrivals :
    iter 70 14065426 = 1 ∧ iter 89 126588833 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14065426 ↔ P 126588833 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 14065426 ≠ iter k 126588833 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 190: u = 35 + 190*256 = 48675, B = 28036882, arrivals 104/104. -/
theorem cell7_arrivals :
    iter 104 28036882 = 1 ∧ iter 104 252331937 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28036882 ↔ P 252331937 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 37, value 26345. -/
theorem cell7_meet : iter 37 28036882 = iter 37 252331937 := by
  decide +kernel
/-- Cell 8 at j = 190: u = 419 + 190*512 = 97699, B = 56274706, arrivals 129/129. -/
theorem cell8_arrivals :
    iter 129 56274706 = 1 ∧ iter 129 506472353 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56274706 ↔ P 506472353 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 6338054. -/
theorem cell8_meet : iter 19 56274706 = iter 19 506472353 := by
  decide +kernel
/-- Cell 9 at j = 190: u = 675 + 190*1024 = 195235, B = 112455442, arrivals 73/195. -/
theorem cell9_arrivals :
    iter 73 112455442 = 1 ∧ iter 195 1012098977 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112455442 ↔ P 1012098977 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 194, value 2. -/
theorem cell9_meet : iter 194 112455442 = iter 194 1012098977 := by
  decide +kernel
/-- Cell 10 at j = 190: u = 163 + 190*2048 = 389283, B = 224227090, arrivals 131/169. -/
theorem cell10_arrivals :
    iter 131 224227090 = 1 ∧ iter 169 2018043809 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224227090 ↔ P 2018043809 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 168, value 2. -/
theorem cell10_meet : iter 168 224227090 = iter 168 2018043809 := by
  decide +kernel
/-- Cell 11 at j = 190: u = 1187 + 190*4096 = 779427, B = 448950034, arrivals 197/197. -/
theorem cell11_arrivals :
    iter 197 448950034 = 1 ∧ iter 197 4040550305 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 448950034 ↔ P 4040550305 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 5999528. -/
theorem cell11_meet : iter 30 448950034 = iter 30 4040550305 := by
  decide +kernel
/-- Cell 12 at j = 190: u = 7331 + 190*8192 = 1563811, B = 900755218, arrivals 141/236. -/
theorem cell12_arrivals :
    iter 141 900755218 = 1 ∧ iter 236 8106796961 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 900755218 ↔ P 8106796961 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 900755218 ≠ iter k 8106796961 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 190: u = 3235 + 190*16384 = 3116195, B = 1794928402, arrivals 96/142. -/
theorem cell13_arrivals :
    iter 96 1794928402 = 1 ∧ iter 142 16154355617 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1794928402 ↔ P 16154355617 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 141, value 2. -/
theorem cell13_meet : iter 141 1794928402 = iter 141 16154355617 := by
  decide +kernel
/-- Cell 14 at j = 190: u = 11427 + 190*32768 = 6237347, B = 3592711954, arrivals 127/127. -/
theorem cell14_arrivals :
    iter 127 3592711954 = 1 ∧ iter 127 32334407585 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3592711954 ↔ P 32334407585 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 98, value 911. -/
theorem cell14_meet : iter 98 3592711954 = iter 98 32334407585 := by
  decide +kernel
/-- Cell 16 at j = 190: u = 27811 + 190*131072 = 24931491, B = 14360538898, arrivals 156/221. -/
theorem cell16_arrivals :
    iter 156 14360538898 = 1 ∧ iter 221 129244850081 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14360538898 ↔ P 129244850081 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 14360538898 ≠ iter k 129244850081 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 190: u = 224419 + 190*262144 = 50031779, B = 28818304786, arrivals 84/146. -/
theorem cell17_arrivals :
    iter 84 28818304786 = 1 ∧ iter 146 259364743073 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28818304786 ↔ P 259364743073 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 145, value 2. -/
theorem cell17_meet : iter 145 28818304786 = iter 145 259364743073 := by
  decide +kernel
/-- Cell 18 at j = 190: u = 93347 + 190*524288 = 99708067, B = 57431846674, arrivals 158/185. -/
theorem cell18_arrivals :
    iter 158 57431846674 = 1 ∧ iter 185 516886620065 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57431846674 ↔ P 516886620065 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 57431846674 ≠ iter k 516886620065 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 190: u = 409824419 + 190*452984832 = 86476942499, B = 49810718879506, arrivals 120/293. -/
theorem cell28_arrivals :
    iter 120 49810718879506 = 1 ∧ iter 293 448296469915553 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49810718879506 ↔ P 448296469915553 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 49810718879506 ≠ iter k 448296469915553 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 190: [1, 6, 12, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 438418 ≠ iter k 3945761 ∧
    iter k 14065426 ≠ iter k 126588833 ∧
    iter k 900755218 ≠ iter k 8106796961 ∧
    iter k 14360538898 ≠ iter k 129244850081 ∧
    iter k 57431846674 ≠ iter k 516886620065 ∧
    iter k 49810718879506 ≠ iter k 448296469915553 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ190
