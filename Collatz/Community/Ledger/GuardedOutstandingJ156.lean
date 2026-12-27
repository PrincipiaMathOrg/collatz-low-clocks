set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 156.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 156, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 156 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 156.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ156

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










/-- Cell 0 at j = 156: u = 0 + 156*2 = 312, B = 179794, arrivals 89/78. -/
theorem cell0_arrivals :
    iter 89 179794 = 1 ∧ iter 78 1618145 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179794 ↔ P 1618145 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 179794 ≠ iter k 1618145 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 156: u = 1 + 156*4 = 625, B = 360082, arrivals 52/47. -/
theorem cell1_arrivals :
    iter 52 360082 = 1 ∧ iter 47 3240737 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 360082 ↔ P 3240737 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 360082 ≠ iter k 3240737 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 156: u = 7 + 156*8 = 1255, B = 722962, arrivals 80/156. -/
theorem cell2_arrivals :
    iter 80 722962 = 1 ∧ iter 156 6506657 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 722962 ↔ P 6506657 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 155, value 2. -/
theorem cell2_meet : iter 155 722962 = iter 155 6506657 := by
  decide +kernel
/-- Cell 3 at j = 156: u = 11 + 156*16 = 2507, B = 1444114, arrivals 81/165. -/
theorem cell3_arrivals :
    iter 81 1444114 = 1 ∧ iter 165 12997025 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1444114 ↔ P 12997025 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 164, value 2. -/
theorem cell3_meet : iter 164 1444114 = iter 164 12997025 := by
  decide +kernel
/-- Cell 4 at j = 156: u = 19 + 156*32 = 5011, B = 2886418, arrivals 139/139. -/
theorem cell4_arrivals :
    iter 139 2886418 = 1 ∧ iter 139 25977761 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2886418 ↔ P 25977761 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 73, value 47. -/
theorem cell4_meet : iter 73 2886418 = iter 73 25977761 := by
  decide +kernel
/-- Cell 5 at j = 156: u = 3 + 156*64 = 9987, B = 5752594, arrivals 86/140. -/
theorem cell5_arrivals :
    iter 86 5752594 = 1 ∧ iter 140 51773345 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5752594 ↔ P 51773345 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 139, value 2. -/
theorem cell5_meet : iter 139 5752594 = iter 139 51773345 := by
  decide +kernel
/-- Cell 6 at j = 156: u = 99 + 156*128 = 20067, B = 11558674, arrivals 52/84. -/
theorem cell6_arrivals :
    iter 52 11558674 = 1 ∧ iter 84 104028065 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11558674 ↔ P 104028065 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 83, value 2. -/
theorem cell6_meet : iter 83 11558674 = iter 83 104028065 := by
  decide +kernel
/-- Cell 7 at j = 156: u = 35 + 156*256 = 39971, B = 23023378, arrivals 77/77. -/
theorem cell7_arrivals :
    iter 77 23023378 = 1 ∧ iter 77 207210401 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23023378 ↔ P 207210401 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 2304938. -/
theorem cell7_meet : iter 16 23023378 = iter 16 207210401 := by
  decide +kernel
/-- Cell 8 at j = 156: u = 419 + 156*512 = 80291, B = 46247698, arrivals 89/105. -/
theorem cell8_arrivals :
    iter 89 46247698 = 1 ∧ iter 105 416229281 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46247698 ↔ P 416229281 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 104, value 2. -/
theorem cell8_meet : iter 104 46247698 = iter 104 416229281 := by
  decide +kernel
/-- Cell 9 at j = 156: u = 675 + 156*1024 = 160419, B = 92401426, arrivals 90/90. -/
theorem cell9_arrivals :
    iter 90 92401426 = 1 ∧ iter 90 831612833 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92401426 ↔ P 831612833 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 37, value 781400. -/
theorem cell9_meet : iter 37 92401426 = iter 37 831612833 := by
  decide +kernel
/-- Cell 10 at j = 156: u = 163 + 156*2048 = 319651, B = 184119058, arrivals 183/183. -/
theorem cell10_arrivals :
    iter 183 184119058 = 1 ∧ iter 183 1657071521 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184119058 ↔ P 1657071521 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 101, value 470. -/
theorem cell10_meet : iter 101 184119058 = iter 101 1657071521 := by
  decide +kernel
/-- Cell 11 at j = 156: u = 1187 + 156*4096 = 640163, B = 368733970, arrivals 157/73. -/
theorem cell11_arrivals :
    iter 157 368733970 = 1 ∧ iter 73 3318605729 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 368733970 ↔ P 3318605729 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 156, value 2. -/
theorem cell11_meet : iter 156 368733970 = iter 156 3318605729 := by
  decide +kernel
/-- Cell 12 at j = 156: u = 7331 + 156*8192 = 1285283, B = 740323090, arrivals 147/166. -/
theorem cell12_arrivals :
    iter 147 740323090 = 1 ∧ iter 166 6662907809 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 740323090 ↔ P 6662907809 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 740323090 ≠ iter k 6662907809 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 156: u = 3235 + 156*16384 = 2559139, B = 1474064146, arrivals 140/251. -/
theorem cell13_arrivals :
    iter 140 1474064146 = 1 ∧ iter 251 13266577313 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1474064146 ↔ P 13266577313 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1474064146 ≠ iter k 13266577313 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 156: u = 11427 + 156*32768 = 5123235, B = 2950983442, arrivals 160/160. -/
theorem cell14_arrivals :
    iter 160 2950983442 = 1 ∧ iter 160 26558850977 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2950983442 ↔ P 26558850977 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 95, value 1982. -/
theorem cell14_meet : iter 95 2950983442 = iter 95 26558850977 := by
  decide +kernel
/-- Cell 16 at j = 156: u = 27811 + 156*131072 = 20475043, B = 11793624850, arrivals 143/143. -/
theorem cell16_arrivals :
    iter 143 11793624850 = 1 ∧ iter 143 106142623649 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11793624850 ↔ P 106142623649 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 54, value 61634. -/
theorem cell16_meet : iter 54 11793624850 = iter 54 106142623649 := by
  decide +kernel
/-- Cell 17 at j = 156: u = 224419 + 156*262144 = 41118883, B = 23684476690, arrivals 79/179. -/
theorem cell17_arrivals :
    iter 79 23684476690 = 1 ∧ iter 179 213160290209 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23684476690 ↔ P 213160290209 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 178, value 2. -/
theorem cell17_meet : iter 178 23684476690 = iter 178 213160290209 := by
  decide +kernel
/-- Cell 18 at j = 156: u = 93347 + 156*524288 = 81882275, B = 47164190482, arrivals 164/164. -/
theorem cell18_arrivals :
    iter 164 47164190482 = 1 ∧ iter 164 424477714337 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47164190482 ↔ P 424477714337 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 51, value 17746553. -/
theorem cell18_meet : iter 51 47164190482 = iter 51 424477714337 := by
  decide +kernel
/-- Cell 28 at j = 156: u = 409824419 + 156*452984832 = 71075458211, B = 40939463929618, arrivals 177/185. -/
theorem cell28_arrivals :
    iter 177 40939463929618 = 1 ∧ iter 185 368455175366561 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40939463929618 ↔ P 368455175366561 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 184, value 2. -/
theorem cell28_meet : iter 184 40939463929618 = iter 184 368455175366561 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 156: [0, 1, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 179794 ≠ iter k 1618145 ∧
    iter k 360082 ≠ iter k 3240737 ∧
    iter k 740323090 ≠ iter k 6662907809 ∧
    iter k 1474064146 ≠ iter k 13266577313 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ156
