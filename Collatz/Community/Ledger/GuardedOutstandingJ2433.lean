set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2433.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2433, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2433 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2433.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2433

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










/-- Cell 0 at j = 2433: u = 0 + 2433*2 = 4866, B = 2802898, arrivals 261/120. -/
theorem cell0_arrivals :
    iter 261 2802898 = 1 ∧ iter 120 25226081 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2802898 ↔ P 25226081 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2802898 ≠ iter k 25226081 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2433: u = 1 + 2433*4 = 9733, B = 5606290, arrivals 89/121. -/
theorem cell1_arrivals :
    iter 89 5606290 = 1 ∧ iter 121 50456609 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5606290 ↔ P 50456609 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 120, value 2. -/
theorem cell1_meet : iter 120 5606290 = iter 120 50456609 := by
  decide +kernel
/-- Cell 2 at j = 2433: u = 7 + 2433*8 = 19471, B = 11215378, arrivals 152/152. -/
theorem cell2_arrivals :
    iter 152 11215378 = 1 ∧ iter 152 100938401 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11215378 ↔ P 100938401 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 46, value 135047. -/
theorem cell2_meet : iter 46 11215378 = iter 46 100938401 := by
  decide +kernel
/-- Cell 3 at j = 2433: u = 11 + 2433*16 = 38939, B = 22428946, arrivals 199/91. -/
theorem cell3_arrivals :
    iter 199 22428946 = 1 ∧ iter 91 201860513 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22428946 ↔ P 201860513 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 198, value 2. -/
theorem cell3_meet : iter 198 22428946 = iter 198 201860513 := by
  decide +kernel
/-- Cell 4 at j = 2433: u = 19 + 2433*32 = 77875, B = 44856082, arrivals 78/124. -/
theorem cell4_arrivals :
    iter 78 44856082 = 1 ∧ iter 124 403704737 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44856082 ↔ P 403704737 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 123, value 2. -/
theorem cell4_meet : iter 123 44856082 = iter 123 403704737 := by
  decide +kernel
/-- Cell 5 at j = 2433: u = 3 + 2433*64 = 155715, B = 89691922, arrivals 125/109. -/
theorem cell5_arrivals :
    iter 125 89691922 = 1 ∧ iter 109 807227297 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89691922 ↔ P 807227297 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 124, value 2. -/
theorem cell5_meet : iter 124 89691922 = iter 124 807227297 := by
  decide +kernel
/-- Cell 6 at j = 2433: u = 99 + 2433*128 = 311523, B = 179437330, arrivals 110/194. -/
theorem cell6_arrivals :
    iter 110 179437330 = 1 ∧ iter 194 1614935969 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179437330 ↔ P 1614935969 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 193, value 2. -/
theorem cell6_meet : iter 193 179437330 = iter 193 1614935969 := by
  decide +kernel
/-- Cell 7 at j = 2433: u = 35 + 2433*256 = 622883, B = 358780690, arrivals 95/95. -/
theorem cell7_arrivals :
    iter 95 358780690 = 1 ∧ iter 95 3229026209 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 358780690 ↔ P 3229026209 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 53877872. -/
theorem cell7_meet : iter 17 358780690 = iter 17 3229026209 := by
  decide +kernel
/-- Cell 8 at j = 2433: u = 419 + 2433*512 = 1246115, B = 717762322, arrivals 96/101. -/
theorem cell8_arrivals :
    iter 96 717762322 = 1 ∧ iter 101 6459860897 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 717762322 ↔ P 6459860897 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 717762322 ≠ iter k 6459860897 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2433: u = 675 + 2433*1024 = 2492067, B = 1435430674, arrivals 197/102. -/
theorem cell9_arrivals :
    iter 197 1435430674 = 1 ∧ iter 102 12918876065 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1435430674 ↔ P 12918876065 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1435430674 ≠ iter k 12918876065 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2433: u = 163 + 2433*2048 = 4982947, B = 2870177554, arrivals 271/114. -/
theorem cell10_arrivals :
    iter 271 2870177554 = 1 ∧ iter 114 25831597985 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2870177554 ↔ P 25831597985 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2870177554 ≠ iter k 25831597985 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2433: u = 1187 + 2433*4096 = 9966755, B = 5740850962, arrivals 199/161. -/
theorem cell11_arrivals :
    iter 199 5740850962 = 1 ∧ iter 161 51667658657 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5740850962 ↔ P 51667658657 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 198, value 2. -/
theorem cell11_meet : iter 198 5740850962 = iter 198 51667658657 := by
  decide +kernel
/-- Cell 12 at j = 2433: u = 7331 + 2433*8192 = 19938467, B = 11484557074, arrivals 116/200. -/
theorem cell12_arrivals :
    iter 116 11484557074 = 1 ∧ iter 200 103361013665 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11484557074 ↔ P 103361013665 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 199, value 2. -/
theorem cell12_meet : iter 199 11484557074 = iter 199 103361013665 := by
  decide +kernel
/-- Cell 13 at j = 2433: u = 3235 + 2433*16384 = 39865507, B = 22962532114, arrivals 182/182. -/
theorem cell13_arrivals :
    iter 182 22962532114 = 1 ∧ iter 182 206662789025 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22962532114 ↔ P 206662789025 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 95, value 416135. -/
theorem cell13_meet : iter 95 22962532114 = iter 95 206662789025 := by
  decide +kernel
/-- Cell 14 at j = 2433: u = 11427 + 2433*32768 = 79735971, B = 45927919378, arrivals 275/275. -/
theorem cell14_arrivals :
    iter 275 45927919378 = 1 ∧ iter 275 413351274401 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45927919378 ↔ P 413351274401 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 34, value 38359748. -/
theorem cell14_meet : iter 34 45927919378 = iter 34 413351274401 := by
  decide +kernel
/-- Cell 16 at j = 2433: u = 27811 + 2433*131072 = 318925987, B = 183701368594, arrivals 136/188. -/
theorem cell16_arrivals :
    iter 136 183701368594 = 1 ∧ iter 188 1653312317345 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183701368594 ↔ P 1653312317345 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 187, value 2. -/
theorem cell16_meet : iter 187 183701368594 = iter 187 1653312317345 := by
  decide +kernel
/-- Cell 17 at j = 2433: u = 224419 + 2433*262144 = 638020771, B = 367499964178, arrivals 121/121. -/
theorem cell17_arrivals :
    iter 121 367499964178 = 1 ∧ iter 121 3307499677601 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 367499964178 ↔ P 3307499677601 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 72, value 1297838. -/
theorem cell17_meet : iter 72 367499964178 = iter 72 3307499677601 := by
  decide +kernel
/-- Cell 18 at j = 2433: u = 93347 + 2433*524288 = 1275686051, B = 734795165458, arrivals 106/187. -/
theorem cell18_arrivals :
    iter 106 734795165458 = 1 ∧ iter 187 6613156489121 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 734795165458 ↔ P 6613156489121 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 734795165458 ≠ iter k 6613156489121 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2433: u = 409824419 + 2433*452984832 = 1102521920675, B = 635052626308882, arrivals 219/284. -/
theorem cell28_arrivals :
    iter 219 635052626308882 = 1 ∧ iter 284 5715473636779937 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 635052626308882 ↔ P 5715473636779937 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 635052626308882 ≠ iter k 5715473636779937 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2433: [0, 8, 9, 10, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2802898 ≠ iter k 25226081 ∧
    iter k 717762322 ≠ iter k 6459860897 ∧
    iter k 1435430674 ≠ iter k 12918876065 ∧
    iter k 2870177554 ≠ iter k 25831597985 ∧
    iter k 734795165458 ≠ iter k 6613156489121 ∧
    iter k 635052626308882 ≠ iter k 5715473636779937 :=
  ⟨cell0_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2433
