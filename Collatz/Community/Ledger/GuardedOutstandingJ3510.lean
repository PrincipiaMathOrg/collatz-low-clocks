set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3510.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3510, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3510 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3510.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3510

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










/-- Cell 0 at j = 3510: u = 0 + 3510*2 = 7020, B = 4043602, arrivals 95/95. -/
theorem cell0_arrivals :
    iter 95 4043602 = 1 ∧ iter 95 36392417 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4043602 ↔ P 36392417 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 33, value 547121. -/
theorem cell0_meet : iter 33 4043602 = iter 33 36392417 := by
  decide +kernel
/-- Cell 1 at j = 3510: u = 1 + 3510*4 = 14041, B = 8087698, arrivals 66/169. -/
theorem cell1_arrivals :
    iter 66 8087698 = 1 ∧ iter 169 72789281 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8087698 ↔ P 72789281 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8087698 ≠ iter k 72789281 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3510: u = 7 + 3510*8 = 28087, B = 16178194, arrivals 62/162. -/
theorem cell2_arrivals :
    iter 62 16178194 = 1 ∧ iter 162 145603745 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16178194 ↔ P 145603745 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 161, value 2. -/
theorem cell2_meet : iter 161 16178194 = iter 161 145603745 := by
  decide +kernel
/-- Cell 3 at j = 3510: u = 11 + 3510*16 = 56171, B = 32354578, arrivals 87/125. -/
theorem cell3_arrivals :
    iter 87 32354578 = 1 ∧ iter 125 291191201 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32354578 ↔ P 291191201 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 124, value 2. -/
theorem cell3_meet : iter 124 32354578 = iter 124 291191201 := by
  decide +kernel
/-- Cell 4 at j = 3510: u = 19 + 3510*32 = 112339, B = 64707346, arrivals 99/191. -/
theorem cell4_arrivals :
    iter 99 64707346 = 1 ∧ iter 191 582366113 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64707346 ↔ P 582366113 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 190, value 2. -/
theorem cell4_meet : iter 190 64707346 = iter 190 582366113 := by
  decide +kernel
/-- Cell 5 at j = 3510: u = 3 + 3510*64 = 224643, B = 129394450, arrivals 81/165. -/
theorem cell5_arrivals :
    iter 81 129394450 = 1 ∧ iter 165 1164550049 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129394450 ↔ P 1164550049 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 164, value 2. -/
theorem cell5_meet : iter 164 129394450 = iter 164 1164550049 := by
  decide +kernel
/-- Cell 6 at j = 3510: u = 99 + 3510*128 = 449379, B = 258842386, arrivals 147/147. -/
theorem cell6_arrivals :
    iter 147 258842386 = 1 ∧ iter 147 2329581473 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258842386 ↔ P 2329581473 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 72, value 8228. -/
theorem cell6_meet : iter 72 258842386 = iter 72 2329581473 := by
  decide +kernel
/-- Cell 7 at j = 3510: u = 35 + 3510*256 = 898595, B = 517590802, arrivals 175/83. -/
theorem cell7_arrivals :
    iter 175 517590802 = 1 ∧ iter 83 4658317217 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 517590802 ↔ P 4658317217 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 174, value 2. -/
theorem cell7_meet : iter 174 517590802 = iter 174 4658317217 := by
  decide +kernel
/-- Cell 8 at j = 3510: u = 419 + 3510*512 = 1797539, B = 1035382546, arrivals 157/168. -/
theorem cell8_arrivals :
    iter 157 1035382546 = 1 ∧ iter 168 9318442913 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1035382546 ↔ P 9318442913 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1035382546 ≠ iter k 9318442913 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3510: u = 675 + 3510*1024 = 3594915, B = 2070671122, arrivals 85/177. -/
theorem cell9_arrivals :
    iter 85 2070671122 = 1 ∧ iter 177 18636040097 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2070671122 ↔ P 18636040097 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 176, value 2. -/
theorem cell9_meet : iter 176 2070671122 = iter 176 18636040097 := by
  decide +kernel
/-- Cell 10 at j = 3510: u = 163 + 3510*2048 = 7188643, B = 4140658450, arrivals 178/197. -/
theorem cell10_arrivals :
    iter 178 4140658450 = 1 ∧ iter 197 37265926049 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4140658450 ↔ P 37265926049 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4140658450 ≠ iter k 37265926049 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3510: u = 1187 + 3510*4096 = 14378147, B = 8281812754, arrivals 179/263. -/
theorem cell11_arrivals :
    iter 179 8281812754 = 1 ∧ iter 263 74536314785 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8281812754 ↔ P 74536314785 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 262, value 2. -/
theorem cell11_meet : iter 262 8281812754 = iter 262 74536314785 := by
  decide +kernel
/-- Cell 12 at j = 3510: u = 7331 + 3510*8192 = 28761251, B = 16566480658, arrivals 172/172. -/
theorem cell12_arrivals :
    iter 172 16566480658 = 1 ∧ iter 172 149098325921 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16566480658 ↔ P 149098325921 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 111, value 270506. -/
theorem cell12_meet : iter 111 16566480658 = iter 111 149098325921 := by
  decide +kernel
/-- Cell 13 at j = 3510: u = 3235 + 3510*16384 = 57511075, B = 33126379282, arrivals 181/143. -/
theorem cell13_arrivals :
    iter 181 33126379282 = 1 ∧ iter 143 298137413537 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33126379282 ↔ P 298137413537 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 180, value 2. -/
theorem cell13_meet : iter 180 33126379282 = iter 180 298137413537 := by
  decide +kernel
/-- Cell 14 at j = 3510: u = 11427 + 3510*32768 = 115027107, B = 66255613714, arrivals 201/331. -/
theorem cell14_arrivals :
    iter 201 66255613714 = 1 ∧ iter 331 596300523425 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66255613714 ↔ P 596300523425 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 330, value 2. -/
theorem cell14_meet : iter 330 66255613714 = iter 330 596300523425 := by
  decide +kernel
/-- Cell 16 at j = 3510: u = 27811 + 3510*131072 = 460090531, B = 265012145938, arrivals 184/184. -/
theorem cell16_arrivals :
    iter 184 265012145938 = 1 ∧ iter 184 2385109313441 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265012145938 ↔ P 2385109313441 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 39, value 62252570. -/
theorem cell16_meet : iter 39 265012145938 = iter 39 2385109313441 := by
  decide +kernel
/-- Cell 17 at j = 3510: u = 224419 + 3510*262144 = 920349859, B = 530121518866, arrivals 112/185. -/
theorem cell17_arrivals :
    iter 112 530121518866 = 1 ∧ iter 185 4771093669793 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 530121518866 ↔ P 4771093669793 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 530121518866 ≠ iter k 4771093669793 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3510: u = 93347 + 3510*524288 = 1840344227, B = 1060038274834, arrivals 251/113. -/
theorem cell18_arrivals :
    iter 251 1060038274834 = 1 ∧ iter 113 9540344473505 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1060038274834 ↔ P 9540344473505 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 250, value 2. -/
theorem cell18_meet : iter 250 1060038274834 = iter 250 9540344473505 := by
  decide +kernel
/-- Cell 28 at j = 3510: u = 409824419 + 3510*452984832 = 1590386584739, B = 916062672809746, arrivals 210/183. -/
theorem cell28_arrivals :
    iter 210 916062672809746 = 1 ∧ iter 183 8244564055287713 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 916062672809746 ↔ P 8244564055287713 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 916062672809746 ≠ iter k 8244564055287713 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 3510: [1, 8, 10, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8087698 ≠ iter k 72789281 ∧
    iter k 1035382546 ≠ iter k 9318442913 ∧
    iter k 4140658450 ≠ iter k 37265926049 ∧
    iter k 530121518866 ≠ iter k 4771093669793 ∧
    iter k 916062672809746 ≠ iter k 8244564055287713 :=
  ⟨cell1_never_meet k, cell8_never_meet k, cell10_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3510
