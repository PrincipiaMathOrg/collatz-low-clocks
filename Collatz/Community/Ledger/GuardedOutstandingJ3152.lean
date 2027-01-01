set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3152.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3152, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3152 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3152.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3152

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










/-- Cell 0 at j = 3152: u = 0 + 3152*2 = 6304, B = 3631186, arrivals 114/163. -/
theorem cell0_arrivals :
    iter 114 3631186 = 1 ∧ iter 163 32680673 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3631186 ↔ P 32680673 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3631186 ≠ iter k 32680673 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3152: u = 1 + 3152*4 = 12609, B = 7262866, arrivals 145/115. -/
theorem cell1_arrivals :
    iter 145 7262866 = 1 ∧ iter 115 65365793 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7262866 ↔ P 65365793 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 144, value 2. -/
theorem cell1_meet : iter 144 7262866 = iter 144 65365793 := by
  decide +kernel
/-- Cell 2 at j = 3152: u = 7 + 3152*8 = 25223, B = 14528530, arrivals 146/238. -/
theorem cell2_arrivals :
    iter 146 14528530 = 1 ∧ iter 238 130756769 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14528530 ↔ P 130756769 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 237, value 2. -/
theorem cell2_meet : iter 237 14528530 = iter 237 130756769 := by
  decide +kernel
/-- Cell 3 at j = 3152: u = 11 + 3152*16 = 50443, B = 29055250, arrivals 128/128. -/
theorem cell3_arrivals :
    iter 128 29055250 = 1 ∧ iter 128 261497249 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29055250 ↔ P 261497249 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 45, value 77744. -/
theorem cell3_meet : iter 45 29055250 = iter 45 261497249 := by
  decide +kernel
/-- Cell 4 at j = 3152: u = 19 + 3152*32 = 100883, B = 58108690, arrivals 56/118. -/
theorem cell4_arrivals :
    iter 56 58108690 = 1 ∧ iter 118 522978209 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58108690 ↔ P 522978209 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 117, value 2. -/
theorem cell4_meet : iter 117 58108690 = iter 117 522978209 := by
  decide +kernel
/-- Cell 5 at j = 3152: u = 3 + 3152*64 = 201731, B = 116197138, arrivals 119/119. -/
theorem cell5_arrivals :
    iter 119 116197138 = 1 ∧ iter 119 1045774241 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116197138 ↔ P 1045774241 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 57, value 166007. -/
theorem cell5_meet : iter 57 116197138 = iter 57 1045774241 := by
  decide +kernel
/-- Cell 6 at j = 3152: u = 99 + 3152*128 = 403555, B = 232447762, arrivals 120/139. -/
theorem cell6_arrivals :
    iter 120 232447762 = 1 ∧ iter 139 2092029857 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232447762 ↔ P 2092029857 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 232447762 ≠ iter k 2092029857 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3152: u = 35 + 3152*256 = 806947, B = 464801554, arrivals 140/140. -/
theorem cell7_arrivals :
    iter 140 464801554 = 1 ∧ iter 140 4183213985 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 464801554 ↔ P 4183213985 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 46532639. -/
theorem cell7_meet : iter 16 464801554 = iter 16 4183213985 := by
  decide +kernel
/-- Cell 8 at j = 3152: u = 419 + 3152*512 = 1614243, B = 929804050, arrivals 290/290. -/
theorem cell8_arrivals :
    iter 290 929804050 = 1 ∧ iter 290 8368236449 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 929804050 ↔ P 8368236449 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 69814046. -/
theorem cell8_meet : iter 18 929804050 = iter 18 8368236449 := by
  decide +kernel
/-- Cell 9 at j = 3152: u = 675 + 3152*1024 = 3228323, B = 1859514130, arrivals 134/199. -/
theorem cell9_arrivals :
    iter 134 1859514130 = 1 ∧ iter 199 16735627169 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1859514130 ↔ P 16735627169 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1859514130 ≠ iter k 16735627169 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3152: u = 163 + 3152*2048 = 6455459, B = 3718344466, arrivals 124/162. -/
theorem cell10_arrivals :
    iter 124 3718344466 = 1 ∧ iter 162 33465100193 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3718344466 ↔ P 33465100193 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 161, value 2. -/
theorem cell10_meet : iter 161 3718344466 = iter 161 33465100193 := by
  decide +kernel
/-- Cell 11 at j = 3152: u = 1187 + 3152*4096 = 12911779, B = 7437184786, arrivals 155/109. -/
theorem cell11_arrivals :
    iter 155 7437184786 = 1 ∧ iter 109 66934663073 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7437184786 ↔ P 66934663073 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 154, value 2. -/
theorem cell11_meet : iter 154 7437184786 = iter 154 66934663073 := by
  decide +kernel
/-- Cell 12 at j = 3152: u = 7331 + 3152*8192 = 25828515, B = 14877224722, arrivals 156/126. -/
theorem cell12_arrivals :
    iter 156 14877224722 = 1 ∧ iter 126 133895022497 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14877224722 ↔ P 133895022497 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 155, value 2. -/
theorem cell12_meet : iter 155 14877224722 = iter 155 133895022497 := by
  decide +kernel
/-- Cell 13 at j = 3152: u = 3235 + 3152*16384 = 51645603, B = 29747867410, arrivals 165/165. -/
theorem cell13_arrivals :
    iter 165 29747867410 = 1 ∧ iter 165 267730806689 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29747867410 ↔ P 267730806689 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 159, value 20. -/
theorem cell13_meet : iter 159 29747867410 = iter 159 267730806689 := by
  decide +kernel
/-- Cell 14 at j = 3152: u = 11427 + 3152*32768 = 103296163, B = 59498589970, arrivals 288/177. -/
theorem cell14_arrivals :
    iter 288 59498589970 = 1 ∧ iter 177 535487309729 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59498589970 ↔ P 535487309729 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 59498589970 ≠ iter k 535487309729 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3152: u = 27811 + 3152*131072 = 413166755, B = 237984050962, arrivals 130/130. -/
theorem cell16_arrivals :
    iter 130 237984050962 = 1 ∧ iter 130 2141856458657 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237984050962 ↔ P 2141856458657 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 93, value 2630. -/
theorem cell16_meet : iter 93 237984050962 = iter 93 2141856458657 := by
  decide +kernel
/-- Cell 17 at j = 3152: u = 224419 + 3152*262144 = 826502307, B = 476065328914, arrivals 188/207. -/
theorem cell17_arrivals :
    iter 188 476065328914 = 1 ∧ iter 207 4284587960225 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 476065328914 ↔ P 4284587960225 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 476065328914 ≠ iter k 4284587960225 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3152: u = 93347 + 3152*524288 = 1652649123, B = 951925894930, arrivals 208/208. -/
theorem cell18_arrivals :
    iter 208 951925894930 = 1 ∧ iter 208 8567333054369 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 951925894930 ↔ P 8567333054369 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 111, value 191909. -/
theorem cell18_meet : iter 111 951925894930 = iter 111 8567333054369 := by
  decide +kernel
/-- Cell 28 at j = 3152: u = 409824419 + 3152*452984832 = 1428218014883, B = 822653576572690, arrivals 251/137. -/
theorem cell28_arrivals :
    iter 251 822653576572690 = 1 ∧ iter 137 7403882189154209 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 822653576572690 ↔ P 7403882189154209 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 250, value 2. -/
theorem cell28_meet : iter 250 822653576572690 = iter 250 7403882189154209 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3152: [0, 6, 9, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3631186 ≠ iter k 32680673 ∧
    iter k 232447762 ≠ iter k 2092029857 ∧
    iter k 1859514130 ≠ iter k 16735627169 ∧
    iter k 59498589970 ≠ iter k 535487309729 ∧
    iter k 476065328914 ≠ iter k 4284587960225 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell9_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3152
