set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1139.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1139, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1139 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1139.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1139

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










/-- Cell 0 at j = 1139: u = 0 + 1139*2 = 2278, B = 1312210, arrivals 95/98. -/
theorem cell0_arrivals :
    iter 95 1312210 = 1 ∧ iter 98 11809889 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1312210 ↔ P 11809889 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1312210 ≠ iter k 11809889 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1139: u = 1 + 1139*4 = 4557, B = 2624914, arrivals 99/161. -/
theorem cell1_arrivals :
    iter 99 2624914 = 1 ∧ iter 161 23624225 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2624914 ↔ P 23624225 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 160, value 2. -/
theorem cell1_meet : iter 160 2624914 = iter 160 23624225 := by
  decide +kernel
/-- Cell 2 at j = 1139: u = 7 + 1139*8 = 9119, B = 5252626, arrivals 162/132. -/
theorem cell2_arrivals :
    iter 162 5252626 = 1 ∧ iter 132 47273633 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5252626 ↔ P 47273633 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 161, value 2. -/
theorem cell2_meet : iter 161 5252626 = iter 161 47273633 := by
  decide +kernel
/-- Cell 3 at j = 1139: u = 11 + 1139*16 = 18235, B = 10503442, arrivals 52/117. -/
theorem cell3_arrivals :
    iter 52 10503442 = 1 ∧ iter 117 94530977 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10503442 ↔ P 94530977 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10503442 ≠ iter k 94530977 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1139: u = 19 + 1139*32 = 36467, B = 21005074, arrivals 126/107. -/
theorem cell4_arrivals :
    iter 126 21005074 = 1 ∧ iter 107 189045665 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21005074 ↔ P 189045665 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 21005074 ≠ iter k 189045665 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1139: u = 3 + 1139*64 = 72899, B = 41989906, arrivals 81/103. -/
theorem cell5_arrivals :
    iter 81 41989906 = 1 ∧ iter 103 377909153 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41989906 ↔ P 377909153 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 102, value 2. -/
theorem cell5_meet : iter 102 41989906 = iter 102 377909153 := by
  decide +kernel
/-- Cell 6 at j = 1139: u = 99 + 1139*128 = 145891, B = 84033298, arrivals 204/204. -/
theorem cell6_arrivals :
    iter 204 84033298 = 1 ∧ iter 204 756299681 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84033298 ↔ P 756299681 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 2661869. -/
theorem cell6_meet : iter 24 84033298 = iter 24 756299681 := by
  decide +kernel
/-- Cell 7 at j = 1139: u = 35 + 1139*256 = 291619, B = 167972626, arrivals 91/91. -/
theorem cell7_arrivals :
    iter 91 167972626 = 1 ∧ iter 91 1511753633 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167972626 ↔ P 1511753633 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 56754776. -/
theorem cell7_meet : iter 19 167972626 = iter 19 1511753633 := by
  decide +kernel
/-- Cell 8 at j = 1139: u = 419 + 1139*512 = 583587, B = 336146194, arrivals 92/138. -/
theorem cell8_arrivals :
    iter 92 336146194 = 1 ∧ iter 138 3025315745 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 336146194 ↔ P 3025315745 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 137, value 2. -/
theorem cell8_meet : iter 137 336146194 = iter 137 3025315745 := by
  decide +kernel
/-- Cell 9 at j = 1139: u = 675 + 1139*1024 = 1167011, B = 672198418, arrivals 131/207. -/
theorem cell9_arrivals :
    iter 131 672198418 = 1 ∧ iter 207 6049785761 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 672198418 ↔ P 6049785761 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 206, value 2. -/
theorem cell9_meet : iter 206 672198418 = iter 206 6049785761 := by
  decide +kernel
/-- Cell 10 at j = 1139: u = 163 + 1139*2048 = 2332835, B = 1343713042, arrivals 108/108. -/
theorem cell10_arrivals :
    iter 108 1343713042 = 1 ∧ iter 108 12093417377 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1343713042 ↔ P 12093417377 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 96, value 452. -/
theorem cell10_meet : iter 96 1343713042 = iter 96 12093417377 := by
  decide +kernel
/-- Cell 11 at j = 1139: u = 1187 + 1139*4096 = 4666531, B = 2687921938, arrivals 179/141. -/
theorem cell11_arrivals :
    iter 179 2687921938 = 1 ∧ iter 141 24191297441 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2687921938 ↔ P 24191297441 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 178, value 2. -/
theorem cell11_meet : iter 178 2687921938 = iter 178 24191297441 := by
  decide +kernel
/-- Cell 12 at j = 1139: u = 7331 + 1139*8192 = 9338019, B = 5378699026, arrivals 110/142. -/
theorem cell12_arrivals :
    iter 110 5378699026 = 1 ∧ iter 142 48408291233 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5378699026 ↔ P 48408291233 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 141, value 2. -/
theorem cell12_meet : iter 141 5378699026 = iter 141 48408291233 := by
  decide +kernel
/-- Cell 13 at j = 1139: u = 3235 + 1139*16384 = 18664611, B = 10750816018, arrivals 192/111. -/
theorem cell13_arrivals :
    iter 192 10750816018 = 1 ∧ iter 111 96757344161 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10750816018 ↔ P 96757344161 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 10750816018 ≠ iter k 96757344161 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1139: u = 11427 + 1139*32768 = 37334179, B = 21504487186, arrivals 182/144. -/
theorem cell14_arrivals :
    iter 182 21504487186 = 1 ∧ iter 144 193540384673 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21504487186 ↔ P 193540384673 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 181, value 2. -/
theorem cell14_meet : iter 181 21504487186 = iter 181 193540384673 := by
  decide +kernel
/-- Cell 16 at j = 1139: u = 27811 + 1139*131072 = 149318819, B = 86007639826, arrivals 184/184. -/
theorem cell16_arrivals :
    iter 184 86007639826 = 1 ∧ iter 184 774068758433 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86007639826 ↔ P 774068758433 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 574679873. -/
theorem cell16_meet : iter 31 86007639826 = iter 31 774068758433 := by
  decide +kernel
/-- Cell 17 at j = 1139: u = 224419 + 1139*262144 = 298806435, B = 172112506642, arrivals 185/131. -/
theorem cell17_arrivals :
    iter 185 172112506642 = 1 ∧ iter 131 1549012559777 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172112506642 ↔ P 1549012559777 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 184, value 2. -/
theorem cell17_meet : iter 184 172112506642 = iter 184 1549012559777 := by
  decide +kernel
/-- Cell 18 at j = 1139: u = 93347 + 1139*524288 = 597257379, B = 344020250386, arrivals 197/243. -/
theorem cell18_arrivals :
    iter 197 344020250386 = 1 ∧ iter 243 3096182253473 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 344020250386 ↔ P 3096182253473 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 242, value 2. -/
theorem cell18_meet : iter 242 344020250386 = iter 242 3096182253473 := by
  decide +kernel
/-- Cell 28 at j = 1139: u = 409824419 + 1139*452984832 = 516359548067, B = 297423099686674, arrivals 229/229. -/
theorem cell28_arrivals :
    iter 229 297423099686674 = 1 ∧ iter 229 2676807897180065 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297423099686674 ↔ P 2676807897180065 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 53, value 83933927993. -/
theorem cell28_meet : iter 53 297423099686674 = iter 53 2676807897180065 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1139: [0, 3, 4, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1312210 ≠ iter k 11809889 ∧
    iter k 10503442 ≠ iter k 94530977 ∧
    iter k 21005074 ≠ iter k 189045665 ∧
    iter k 10750816018 ≠ iter k 96757344161 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1139
