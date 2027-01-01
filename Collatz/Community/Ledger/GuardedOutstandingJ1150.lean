set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1150.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1150, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1150 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1150.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1150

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










/-- Cell 0 at j = 1150: u = 0 + 1150*2 = 2300, B = 1324882, arrivals 95/84. -/
theorem cell0_arrivals :
    iter 95 1324882 = 1 ∧ iter 84 11923937 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1324882 ↔ P 11923937 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1324882 ≠ iter k 11923937 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1150: u = 1 + 1150*4 = 4601, B = 2650258, arrivals 85/85. -/
theorem cell1_arrivals :
    iter 85 2650258 = 1 ∧ iter 85 23852321 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2650258 ↔ P 23852321 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 23, value 503705. -/
theorem cell1_meet : iter 23 2650258 = iter 23 23852321 := by
  decide +kernel
/-- Cell 2 at j = 1150: u = 7 + 1150*8 = 9207, B = 5303314, arrivals 105/113. -/
theorem cell2_arrivals :
    iter 105 5303314 = 1 ∧ iter 113 47729825 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5303314 ↔ P 47729825 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 112, value 2. -/
theorem cell2_meet : iter 112 5303314 = iter 112 47729825 := by
  decide +kernel
/-- Cell 3 at j = 1150: u = 11 + 1150*16 = 18411, B = 10604818, arrivals 106/114. -/
theorem cell3_arrivals :
    iter 106 10604818 = 1 ∧ iter 114 95443361 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10604818 ↔ P 95443361 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 113, value 2. -/
theorem cell3_meet : iter 113 10604818 = iter 113 95443361 := by
  decide +kernel
/-- Cell 4 at j = 1150: u = 19 + 1150*32 = 36819, B = 21207826, arrivals 107/91. -/
theorem cell4_arrivals :
    iter 107 21207826 = 1 ∧ iter 91 190870433 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21207826 ↔ P 190870433 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 106, value 2. -/
theorem cell4_meet : iter 106 21207826 = iter 106 190870433 := by
  decide +kernel
/-- Cell 5 at j = 1150: u = 3 + 1150*64 = 73603, B = 42395410, arrivals 230/89. -/
theorem cell5_arrivals :
    iter 230 42395410 = 1 ∧ iter 89 381558689 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42395410 ↔ P 381558689 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 42395410 ≠ iter k 381558689 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1150: u = 99 + 1150*128 = 147299, B = 84844306, arrivals 90/117. -/
theorem cell6_arrivals :
    iter 90 84844306 = 1 ∧ iter 117 763598753 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84844306 ↔ P 763598753 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 84844306 ≠ iter k 763598753 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1150: u = 35 + 1150*256 = 294435, B = 169594642, arrivals 91/91. -/
theorem cell7_arrivals :
    iter 91 169594642 = 1 ∧ iter 91 1526351777 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169594642 ↔ P 1526351777 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 76, value 38. -/
theorem cell7_meet : iter 76 169594642 = iter 76 1526351777 := by
  decide +kernel
/-- Cell 8 at j = 1150: u = 419 + 1150*512 = 589219, B = 339390226, arrivals 92/92. -/
theorem cell8_arrivals :
    iter 92 339390226 = 1 ∧ iter 92 3054512033 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 339390226 ↔ P 3054512033 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 38224514. -/
theorem cell8_meet : iter 19 339390226 = iter 19 3054512033 := by
  decide +kernel
/-- Cell 9 at j = 1150: u = 675 + 1150*1024 = 1178275, B = 678686482, arrivals 196/242. -/
theorem cell9_arrivals :
    iter 196 678686482 = 1 ∧ iter 242 6108178337 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 678686482 ↔ P 6108178337 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 241, value 2. -/
theorem cell9_meet : iter 241 678686482 = iter 241 6108178337 := by
  decide +kernel
/-- Cell 10 at j = 1150: u = 163 + 1150*2048 = 2355363, B = 1356689170, arrivals 105/159. -/
theorem cell10_arrivals :
    iter 105 1356689170 = 1 ∧ iter 159 12210202529 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1356689170 ↔ P 12210202529 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 158, value 2. -/
theorem cell10_meet : iter 158 1356689170 = iter 158 12210202529 := by
  decide +kernel
/-- Cell 11 at j = 1150: u = 1187 + 1150*4096 = 4711587, B = 2713874194, arrivals 171/160. -/
theorem cell11_arrivals :
    iter 171 2713874194 = 1 ∧ iter 160 24424867745 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2713874194 ↔ P 24424867745 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2713874194 ≠ iter k 24424867745 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1150: u = 7331 + 1150*8192 = 9428131, B = 5430603538, arrivals 96/199. -/
theorem cell12_arrivals :
    iter 96 5430603538 = 1 ∧ iter 199 48875431841 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5430603538 ↔ P 48875431841 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5430603538 ≠ iter k 48875431841 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1150: u = 3235 + 1150*16384 = 18844835, B = 10854625042, arrivals 135/135. -/
theorem cell13_arrivals :
    iter 135 10854625042 = 1 ∧ iter 135 97691625377 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10854625042 ↔ P 97691625377 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 85, value 828938. -/
theorem cell13_meet : iter 85 10854625042 = iter 85 97691625377 := by
  decide +kernel
/-- Cell 14 at j = 1150: u = 11427 + 1150*32768 = 37694627, B = 21712105234, arrivals 79/79. -/
theorem cell14_arrivals :
    iter 79 21712105234 = 1 ∧ iter 79 195408947105 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21712105234 ↔ P 195408947105 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 42, value 5737808. -/
theorem cell14_meet : iter 42 21712105234 = iter 42 195408947105 := by
  decide +kernel
/-- Cell 16 at j = 1150: u = 27811 + 1150*131072 = 150760611, B = 86838112018, arrivals 176/249. -/
theorem cell16_arrivals :
    iter 176 86838112018 = 1 ∧ iter 249 781543008161 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86838112018 ↔ P 781543008161 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 86838112018 ≠ iter k 781543008161 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1150: u = 224419 + 1150*262144 = 301690019, B = 173773451026, arrivals 131/166. -/
theorem cell17_arrivals :
    iter 131 173773451026 = 1 ∧ iter 166 1563961059233 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173773451026 ↔ P 1563961059233 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 173773451026 ≠ iter k 1563961059233 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1150: u = 93347 + 1150*524288 = 603024547, B = 347342139154, arrivals 167/167. -/
theorem cell18_arrivals :
    iter 167 347342139154 = 1 ∧ iter 167 3126079252385 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 347342139154 ↔ P 3126079252385 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 140, value 209. -/
theorem cell18_meet : iter 140 347342139154 = iter 140 3126079252385 := by
  decide +kernel
/-- Cell 28 at j = 1150: u = 409824419 + 1150*452984832 = 521342381219, B = 300293211582226, arrivals 202/202. -/
theorem cell28_arrivals :
    iter 202 300293211582226 = 1 ∧ iter 202 2702638904240033 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300293211582226 ↔ P 2702638904240033 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 57, value 15889478339. -/
theorem cell28_meet : iter 57 300293211582226 = iter 57 2702638904240033 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1150: [0, 5, 6, 11, 12, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1324882 ≠ iter k 11923937 ∧
    iter k 42395410 ≠ iter k 381558689 ∧
    iter k 84844306 ≠ iter k 763598753 ∧
    iter k 2713874194 ≠ iter k 24424867745 ∧
    iter k 5430603538 ≠ iter k 48875431841 ∧
    iter k 86838112018 ≠ iter k 781543008161 ∧
    iter k 173773451026 ≠ iter k 1563961059233 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1150
