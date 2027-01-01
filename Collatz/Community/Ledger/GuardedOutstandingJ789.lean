set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 789.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 789, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 789 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 789.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ789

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










/-- Cell 0 at j = 789: u = 0 + 789*2 = 1578, B = 909010, arrivals 74/77. -/
theorem cell0_arrivals :
    iter 74 909010 = 1 ∧ iter 77 8181089 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 909010 ↔ P 8181089 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 909010 ≠ iter k 8181089 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 789: u = 1 + 789*4 = 3157, B = 1818514, arrivals 75/113. -/
theorem cell1_arrivals :
    iter 75 1818514 = 1 ∧ iter 113 16366625 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1818514 ↔ P 16366625 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 112, value 2. -/
theorem cell1_meet : iter 112 1818514 = iter 112 16366625 := by
  decide +kernel
/-- Cell 2 at j = 789: u = 7 + 789*8 = 6319, B = 3639826, arrivals 133/179. -/
theorem cell2_arrivals :
    iter 133 3639826 = 1 ∧ iter 179 32758433 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3639826 ↔ P 32758433 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 178, value 2. -/
theorem cell2_meet : iter 178 3639826 = iter 178 32758433 := by
  decide +kernel
/-- Cell 3 at j = 789: u = 11 + 789*16 = 12635, B = 7277842, arrivals 199/80. -/
theorem cell3_arrivals :
    iter 199 7277842 = 1 ∧ iter 80 65500577 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7277842 ↔ P 65500577 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 7277842 ≠ iter k 65500577 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 789: u = 19 + 789*32 = 25267, B = 14553874, arrivals 154/81. -/
theorem cell4_arrivals :
    iter 154 14553874 = 1 ∧ iter 81 130984865 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14553874 ↔ P 130984865 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 14553874 ≠ iter k 130984865 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 789: u = 3 + 789*64 = 50499, B = 29087506, arrivals 231/128. -/
theorem cell5_arrivals :
    iter 231 29087506 = 1 ∧ iter 128 261787553 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29087506 ↔ P 261787553 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 29087506 ≠ iter k 261787553 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 789: u = 99 + 789*128 = 101091, B = 58228498, arrivals 202/137. -/
theorem cell6_arrivals :
    iter 202 58228498 = 1 ∧ iter 137 524056481 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58228498 ↔ P 524056481 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 58228498 ≠ iter k 524056481 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 789: u = 35 + 789*256 = 202019, B = 116363026, arrivals 195/111. -/
theorem cell7_arrivals :
    iter 195 116363026 = 1 ∧ iter 111 1047267233 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116363026 ↔ P 1047267233 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 194, value 2. -/
theorem cell7_meet : iter 194 116363026 = iter 194 1047267233 := by
  decide +kernel
/-- Cell 8 at j = 789: u = 419 + 789*512 = 404387, B = 232926994, arrivals 85/85. -/
theorem cell8_arrivals :
    iter 85 232926994 = 1 ∧ iter 85 2096342945 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232926994 ↔ P 2096342945 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 9837704. -/
theorem cell8_meet : iter 22 232926994 = iter 22 2096342945 := by
  decide +kernel
/-- Cell 9 at j = 789: u = 675 + 789*1024 = 808611, B = 465760018, arrivals 205/159. -/
theorem cell9_arrivals :
    iter 205 465760018 = 1 ∧ iter 159 4191840161 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 465760018 ↔ P 4191840161 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 204, value 2. -/
theorem cell9_meet : iter 204 465760018 = iter 204 4191840161 := by
  decide +kernel
/-- Cell 10 at j = 789: u = 163 + 789*2048 = 1616035, B = 930836242, arrivals 136/136. -/
theorem cell10_arrivals :
    iter 136 930836242 = 1 ∧ iter 136 8377526177 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 930836242 ↔ P 8377526177 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 65, value 1262315. -/
theorem cell10_meet : iter 65 930836242 = iter 65 8377526177 := by
  decide +kernel
/-- Cell 11 at j = 789: u = 1187 + 789*4096 = 3232931, B = 1862168338, arrivals 115/88. -/
theorem cell11_arrivals :
    iter 115 1862168338 = 1 ∧ iter 88 16759515041 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1862168338 ↔ P 16759515041 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1862168338 ≠ iter k 16759515041 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 789: u = 7331 + 789*8192 = 6470819, B = 3727191826, arrivals 162/162. -/
theorem cell12_arrivals :
    iter 162 3727191826 = 1 ∧ iter 162 33544726433 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3727191826 ↔ P 33544726433 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 50, value 8414624. -/
theorem cell12_meet : iter 50 3727191826 = iter 50 33544726433 := by
  decide +kernel
/-- Cell 13 at j = 789: u = 3235 + 789*16384 = 12930211, B = 7447801618, arrivals 90/155. -/
theorem cell13_arrivals :
    iter 90 7447801618 = 1 ∧ iter 155 67030214561 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7447801618 ↔ P 67030214561 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7447801618 ≠ iter k 67030214561 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 789: u = 11427 + 789*32768 = 25865379, B = 14898458386, arrivals 140/140. -/
theorem cell14_arrivals :
    iter 140 14898458386 = 1 ∧ iter 140 134086125473 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14898458386 ↔ P 134086125473 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 64, value 498863. -/
theorem cell14_meet : iter 64 14898458386 = iter 64 134086125473 := by
  decide +kernel
/-- Cell 16 at j = 789: u = 27811 + 789*131072 = 103443619, B = 59583524626, arrivals 166/142. -/
theorem cell16_arrivals :
    iter 166 59583524626 = 1 ∧ iter 142 536251721633 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59583524626 ↔ P 536251721633 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 165, value 2. -/
theorem cell16_meet : iter 165 59583524626 = iter 165 536251721633 := by
  decide +kernel
/-- Cell 17 at j = 789: u = 224419 + 789*262144 = 207056035, B = 119264276242, arrivals 213/243. -/
theorem cell17_arrivals :
    iter 213 119264276242 = 1 ∧ iter 243 1073378486177 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119264276242 ↔ P 1073378486177 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 242, value 2. -/
theorem cell17_meet : iter 242 119264276242 = iter 242 1073378486177 := by
  decide +kernel
/-- Cell 18 at j = 789: u = 93347 + 789*524288 = 413756579, B = 238323789586, arrivals 95/271. -/
theorem cell18_arrivals :
    iter 95 238323789586 = 1 ∧ iter 271 2144914106273 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238323789586 ↔ P 2144914106273 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 270, value 2. -/
theorem cell18_meet : iter 270 238323789586 = iter 270 2144914106273 := by
  decide +kernel
/-- Cell 28 at j = 789: u = 409824419 + 789*452984832 = 357814856867, B = 206101357555474, arrivals 200/200. -/
theorem cell28_arrivals :
    iter 200 206101357555474 = 1 ∧ iter 200 1854912217999265 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206101357555474 ↔ P 1854912217999265 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 58, value 201953423. -/
theorem cell28_meet : iter 58 206101357555474 = iter 58 1854912217999265 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 789: [0, 3, 4, 5, 6, 11, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 909010 ≠ iter k 8181089 ∧
    iter k 7277842 ≠ iter k 65500577 ∧
    iter k 14553874 ≠ iter k 130984865 ∧
    iter k 29087506 ≠ iter k 261787553 ∧
    iter k 58228498 ≠ iter k 524056481 ∧
    iter k 1862168338 ≠ iter k 16759515041 ∧
    iter k 7447801618 ≠ iter k 67030214561 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell11_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ789
