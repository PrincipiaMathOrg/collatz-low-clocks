set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3779.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3779, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3779 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3779.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3779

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










/-- Cell 0 at j = 3779: u = 0 + 3779*2 = 7558, B = 4353490, arrivals 81/119. -/
theorem cell0_arrivals :
    iter 81 4353490 = 1 ∧ iter 119 39181409 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4353490 ↔ P 39181409 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 118, value 2. -/
theorem cell0_meet : iter 118 4353490 = iter 118 39181409 := by
  decide +kernel
/-- Cell 1 at j = 3779: u = 1 + 3779*4 = 15117, B = 8707474, arrivals 120/85. -/
theorem cell1_arrivals :
    iter 120 8707474 = 1 ∧ iter 85 78367265 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8707474 ↔ P 78367265 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8707474 ≠ iter k 78367265 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3779: u = 7 + 3779*8 = 30239, B = 17417746, arrivals 148/148. -/
theorem cell2_arrivals :
    iter 148 17417746 = 1 ∧ iter 148 156759713 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17417746 ↔ P 156759713 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 47, value 943751. -/
theorem cell2_meet : iter 47 17417746 = iter 47 156759713 := by
  decide +kernel
/-- Cell 3 at j = 3779: u = 11 + 3779*16 = 60475, B = 34833682, arrivals 141/141. -/
theorem cell3_arrivals :
    iter 141 34833682 = 1 ∧ iter 141 313503137 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34833682 ↔ P 313503137 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 81, value 1577. -/
theorem cell3_meet : iter 81 34833682 = iter 81 313503137 := by
  decide +kernel
/-- Cell 4 at j = 3779: u = 19 + 3779*32 = 120947, B = 69665554, arrivals 150/88. -/
theorem cell4_arrivals :
    iter 150 69665554 = 1 ∧ iter 88 626989985 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69665554 ↔ P 626989985 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 149, value 2. -/
theorem cell4_meet : iter 149 69665554 = iter 149 626989985 := by
  decide +kernel
/-- Cell 5 at j = 3779: u = 3 + 3779*64 = 241859, B = 139310866, arrivals 143/143. -/
theorem cell5_arrivals :
    iter 143 139310866 = 1 ∧ iter 143 1253797793 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139310866 ↔ P 1253797793 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 77, value 47. -/
theorem cell5_meet : iter 77 139310866 = iter 77 1253797793 := by
  decide +kernel
/-- Cell 6 at j = 3779: u = 99 + 3779*128 = 483811, B = 278675218, arrivals 152/125. -/
theorem cell6_arrivals :
    iter 152 278675218 = 1 ∧ iter 125 2508076961 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278675218 ↔ P 2508076961 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 278675218 ≠ iter k 2508076961 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3779: u = 35 + 3779*256 = 967459, B = 557256466, arrivals 126/91. -/
theorem cell7_arrivals :
    iter 126 557256466 = 1 ∧ iter 91 5015308193 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 557256466 ↔ P 5015308193 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 557256466 ≠ iter k 5015308193 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3779: u = 419 + 3779*512 = 1935267, B = 1114713874, arrivals 57/146. -/
theorem cell8_arrivals :
    iter 57 1114713874 = 1 ∧ iter 146 10032424865 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1114713874 ↔ P 10032424865 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1114713874 ≠ iter k 10032424865 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3779: u = 675 + 3779*1024 = 3870371, B = 2229333778, arrivals 147/166. -/
theorem cell9_arrivals :
    iter 147 2229333778 = 1 ∧ iter 166 20064004001 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2229333778 ↔ P 20064004001 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2229333778 ≠ iter k 20064004001 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3779: u = 163 + 3779*2048 = 7739555, B = 4457983762, arrivals 148/156. -/
theorem cell10_arrivals :
    iter 148 4457983762 = 1 ∧ iter 156 40121853857 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4457983762 ↔ P 40121853857 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 155, value 2. -/
theorem cell10_meet : iter 155 4457983762 = iter 155 40121853857 := by
  decide +kernel
/-- Cell 11 at j = 3779: u = 1187 + 3779*4096 = 15479971, B = 8916463378, arrivals 149/195. -/
theorem cell11_arrivals :
    iter 149 8916463378 = 1 ∧ iter 195 80248170401 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8916463378 ↔ P 80248170401 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 194, value 2. -/
theorem cell11_meet : iter 194 8916463378 = iter 194 80248170401 := by
  decide +kernel
/-- Cell 12 at j = 3779: u = 7331 + 3779*8192 = 30964899, B = 17835781906, arrivals 158/131. -/
theorem cell12_arrivals :
    iter 158 17835781906 = 1 ∧ iter 131 160522037153 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17835781906 ↔ P 160522037153 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17835781906 ≠ iter k 160522037153 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3779: u = 3235 + 3779*16384 = 61918371, B = 35664981778, arrivals 197/132. -/
theorem cell13_arrivals :
    iter 197 35664981778 = 1 ∧ iter 132 320984836001 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35664981778 ↔ P 320984836001 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 35664981778 ≠ iter k 320984836001 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3779: u = 11427 + 3779*32768 = 123841699, B = 71332818706, arrivals 133/133. -/
theorem cell14_arrivals :
    iter 133 71332818706 = 1 ∧ iter 133 641995368353 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71332818706 ↔ P 641995368353 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 93, value 7094. -/
theorem cell14_meet : iter 93 71332818706 = iter 93 641995368353 := by
  decide +kernel
/-- Cell 16 at j = 3779: u = 27811 + 3779*131072 = 495348899, B = 285320965906, arrivals 135/135. -/
theorem cell16_arrivals :
    iter 135 285320965906 = 1 ∧ iter 135 2567888693153 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285320965906 ↔ P 2567888693153 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 36, value 178728545. -/
theorem cell16_meet : iter 36 285320965906 = iter 36 2567888693153 := by
  decide +kernel
/-- Cell 17 at j = 3779: u = 224419 + 3779*262144 = 990866595, B = 570739158802, arrivals 136/136. -/
theorem cell17_arrivals :
    iter 136 570739158802 = 1 ∧ iter 136 5136652429217 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 570739158802 ↔ P 5136652429217 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 44, value 37706978. -/
theorem cell17_meet : iter 44 570739158802 = iter 44 5136652429217 := by
  decide +kernel
/-- Cell 18 at j = 3779: u = 93347 + 3779*524288 = 1981377699, B = 1141273554706, arrivals 213/213. -/
theorem cell18_arrivals :
    iter 213 1141273554706 = 1 ∧ iter 213 10271461992353 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1141273554706 ↔ P 10271461992353 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 67, value 530759. -/
theorem cell18_meet : iter 67 1141273554706 = iter 67 10271461992353 := by
  decide +kernel
/-- Cell 28 at j = 3779: u = 409824419 + 3779*452984832 = 1712239504547, B = 986249954619154, arrivals 245/207. -/
theorem cell28_arrivals :
    iter 245 986249954619154 = 1 ∧ iter 207 8876249591572385 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 986249954619154 ↔ P 8876249591572385 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 244, value 2. -/
theorem cell28_meet : iter 244 986249954619154 = iter 244 8876249591572385 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3779: [1, 6, 7, 8, 9, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8707474 ≠ iter k 78367265 ∧
    iter k 278675218 ≠ iter k 2508076961 ∧
    iter k 557256466 ≠ iter k 5015308193 ∧
    iter k 1114713874 ≠ iter k 10032424865 ∧
    iter k 2229333778 ≠ iter k 20064004001 ∧
    iter k 17835781906 ≠ iter k 160522037153 ∧
    iter k 35664981778 ≠ iter k 320984836001 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ3779
