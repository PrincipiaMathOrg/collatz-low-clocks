set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2810.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2810, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2810 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2810.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2810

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










/-- Cell 0 at j = 2810: u = 0 + 2810*2 = 5620, B = 3237202, arrivals 79/82. -/
theorem cell0_arrivals :
    iter 79 3237202 = 1 ∧ iter 82 29134817 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3237202 ↔ P 29134817 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3237202 ≠ iter k 29134817 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2810: u = 1 + 2810*4 = 11241, B = 6474898, arrivals 132/72. -/
theorem cell1_arrivals :
    iter 132 6474898 = 1 ∧ iter 72 58274081 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6474898 ↔ P 58274081 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 131, value 2. -/
theorem cell1_meet : iter 131 6474898 = iter 131 58274081 := by
  decide +kernel
/-- Cell 2 at j = 2810: u = 7 + 2810*8 = 22487, B = 12952594, arrivals 111/203. -/
theorem cell2_arrivals :
    iter 111 12952594 = 1 ∧ iter 203 116573345 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12952594 ↔ P 116573345 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 202, value 2. -/
theorem cell2_meet : iter 202 12952594 = iter 202 116573345 := by
  decide +kernel
/-- Cell 3 at j = 2810: u = 11 + 2810*16 = 44971, B = 25903378, arrivals 112/150. -/
theorem cell3_arrivals :
    iter 112 25903378 = 1 ∧ iter 150 233130401 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25903378 ↔ P 233130401 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 149, value 2. -/
theorem cell3_meet : iter 149 25903378 = iter 149 233130401 := by
  decide +kernel
/-- Cell 4 at j = 2810: u = 19 + 2810*32 = 89939, B = 51804946, arrivals 178/113. -/
theorem cell4_arrivals :
    iter 178 51804946 = 1 ∧ iter 113 466244513 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51804946 ↔ P 466244513 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 51804946 ≠ iter k 466244513 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2810: u = 3 + 2810*64 = 179843, B = 103589650, arrivals 87/114. -/
theorem cell5_arrivals :
    iter 87 103589650 = 1 ∧ iter 114 932306849 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103589650 ↔ P 932306849 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 103589650 ≠ iter k 932306849 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2810: u = 99 + 2810*128 = 359779, B = 207232786, arrivals 161/137. -/
theorem cell6_arrivals :
    iter 161 207232786 = 1 ∧ iter 137 1865095073 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207232786 ↔ P 1865095073 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 160, value 2. -/
theorem cell6_meet : iter 160 207232786 = iter 160 1865095073 := by
  decide +kernel
/-- Cell 7 at j = 2810: u = 35 + 2810*256 = 719395, B = 414371602, arrivals 138/86. -/
theorem cell7_arrivals :
    iter 138 414371602 = 1 ∧ iter 86 3729344417 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 414371602 ↔ P 3729344417 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 137, value 2. -/
theorem cell7_meet : iter 137 414371602 = iter 137 3729344417 := by
  decide +kernel
/-- Cell 8 at j = 2810: u = 419 + 2810*512 = 1439139, B = 828944146, arrivals 125/125. -/
theorem cell8_arrivals :
    iter 125 828944146 = 1 ∧ iter 125 7460497313 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 828944146 ↔ P 7460497313 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 315095123. -/
theorem cell8_meet : iter 22 828944146 = iter 22 7460497313 := by
  decide +kernel
/-- Cell 9 at j = 2810: u = 675 + 2810*1024 = 2878115, B = 1657794322, arrivals 140/156. -/
theorem cell9_arrivals :
    iter 140 1657794322 = 1 ∧ iter 156 14920148897 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1657794322 ↔ P 14920148897 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 155, value 2. -/
theorem cell9_meet : iter 155 1657794322 = iter 155 14920148897 := by
  decide +kernel
/-- Cell 10 at j = 2810: u = 163 + 2810*2048 = 5755043, B = 3314904850, arrivals 314/314. -/
theorem cell10_arrivals :
    iter 314 3314904850 = 1 ∧ iter 314 29834143649 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3314904850 ↔ P 29834143649 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 58, value 789311. -/
theorem cell10_meet : iter 58 3314904850 = iter 58 29834143649 := by
  decide +kernel
/-- Cell 11 at j = 2810: u = 1187 + 2810*4096 = 11510947, B = 6630305554, arrivals 128/93. -/
theorem cell11_arrivals :
    iter 128 6630305554 = 1 ∧ iter 93 59672749985 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6630305554 ↔ P 59672749985 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6630305554 ≠ iter k 59672749985 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2810: u = 7331 + 2810*8192 = 23026851, B = 13263466258, arrivals 186/186. -/
theorem cell12_arrivals :
    iter 186 13263466258 = 1 ∧ iter 186 119371196321 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13263466258 ↔ P 119371196321 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 41, value 21030632. -/
theorem cell12_meet : iter 41 13263466258 = iter 41 119371196321 := by
  decide +kernel
/-- Cell 13 at j = 2810: u = 3235 + 2810*16384 = 46042275, B = 26520350482, arrivals 187/187. -/
theorem cell13_arrivals :
    iter 187 26520350482 = 1 ∧ iter 187 238683154337 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26520350482 ↔ P 238683154337 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 86, value 1012643. -/
theorem cell13_meet : iter 86 26520350482 = iter 86 238683154337 := by
  decide +kernel
/-- Cell 14 at j = 2810: u = 11427 + 2810*32768 = 92089507, B = 53043556114, arrivals 96/161. -/
theorem cell14_arrivals :
    iter 96 53043556114 = 1 ∧ iter 161 477392005025 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53043556114 ↔ P 477392005025 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 53043556114 ≠ iter k 477392005025 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2810: u = 27811 + 2810*131072 = 368340131, B = 212163915538, arrivals 95/231. -/
theorem cell16_arrivals :
    iter 95 212163915538 = 1 ∧ iter 231 1909475239841 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212163915538 ↔ P 1909475239841 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 230, value 2. -/
theorem cell16_meet : iter 230 212163915538 = iter 230 1909475239841 := by
  decide +kernel
/-- Cell 17 at j = 2810: u = 224419 + 2810*262144 = 736849059, B = 424425058066, arrivals 191/191. -/
theorem cell17_arrivals :
    iter 191 424425058066 = 1 ∧ iter 191 3819825522593 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 424425058066 ↔ P 3819825522593 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 91, value 18758. -/
theorem cell17_meet : iter 91 424425058066 = iter 91 3819825522593 := by
  decide +kernel
/-- Cell 18 at j = 2810: u = 93347 + 2810*524288 = 1473342627, B = 848645353234, arrivals 154/219. -/
theorem cell18_arrivals :
    iter 154 848645353234 = 1 ∧ iter 219 7637808179105 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 848645353234 ↔ P 7637808179105 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 848645353234 ≠ iter k 7637808179105 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2810: u = 409824419 + 2810*452984832 = 1273297202339, B = 733419188547346, arrivals 224/189. -/
theorem cell28_arrivals :
    iter 224 733419188547346 = 1 ∧ iter 189 6600772696926113 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 733419188547346 ↔ P 6600772696926113 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 733419188547346 ≠ iter k 6600772696926113 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2810: [0, 4, 5, 11, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3237202 ≠ iter k 29134817 ∧
    iter k 51804946 ≠ iter k 466244513 ∧
    iter k 103589650 ≠ iter k 932306849 ∧
    iter k 6630305554 ≠ iter k 59672749985 ∧
    iter k 53043556114 ≠ iter k 477392005025 ∧
    iter k 848645353234 ≠ iter k 7637808179105 ∧
    iter k 733419188547346 ≠ iter k 6600772696926113 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell11_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2810
