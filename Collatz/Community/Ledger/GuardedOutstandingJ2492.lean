set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2492.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2492, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2492 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2492.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2492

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










/-- Cell 0 at j = 2492: u = 0 + 2492*2 = 4984, B = 2870866, arrivals 74/196. -/
theorem cell0_arrivals :
    iter 74 2870866 = 1 ∧ iter 196 25837793 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2870866 ↔ P 25837793 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 195, value 2. -/
theorem cell0_meet : iter 195 2870866 = iter 195 25837793 := by
  decide +kernel
/-- Cell 1 at j = 2492: u = 1 + 2492*4 = 9969, B = 5742226, arrivals 140/94. -/
theorem cell1_arrivals :
    iter 140 5742226 = 1 ∧ iter 94 51680033 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5742226 ↔ P 51680033 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 139, value 2. -/
theorem cell1_meet : iter 139 5742226 = iter 139 51680033 := by
  decide +kernel
/-- Cell 2 at j = 2492: u = 7 + 2492*8 = 19943, B = 11487250, arrivals 122/114. -/
theorem cell2_arrivals :
    iter 122 11487250 = 1 ∧ iter 114 103385249 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11487250 ↔ P 103385249 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 121, value 2. -/
theorem cell2_meet : iter 121 11487250 = iter 121 103385249 := by
  decide +kernel
/-- Cell 3 at j = 2492: u = 11 + 2492*16 = 39883, B = 22972690, arrivals 161/264. -/
theorem cell3_arrivals :
    iter 161 22972690 = 1 ∧ iter 264 206754209 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22972690 ↔ P 206754209 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22972690 ≠ iter k 206754209 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2492: u = 19 + 2492*32 = 79763, B = 45943570, arrivals 78/162. -/
theorem cell4_arrivals :
    iter 78 45943570 = 1 ∧ iter 162 413492129 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45943570 ↔ P 413492129 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 161, value 2. -/
theorem cell4_meet : iter 161 45943570 = iter 161 413492129 := by
  decide +kernel
/-- Cell 5 at j = 2492: u = 3 + 2492*64 = 159491, B = 91866898, arrivals 125/79. -/
theorem cell5_arrivals :
    iter 125 91866898 = 1 ∧ iter 79 826802081 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91866898 ↔ P 826802081 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 124, value 2. -/
theorem cell5_meet : iter 124 91866898 = iter 124 826802081 := by
  decide +kernel
/-- Cell 6 at j = 2492: u = 99 + 2492*128 = 319075, B = 183787282, arrivals 145/126. -/
theorem cell6_arrivals :
    iter 145 183787282 = 1 ∧ iter 126 1654085537 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183787282 ↔ P 1654085537 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 183787282 ≠ iter k 1654085537 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2492: u = 35 + 2492*256 = 637987, B = 367480594, arrivals 119/119. -/
theorem cell7_arrivals :
    iter 119 367480594 = 1 ∧ iter 119 3307325345 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 367480594 ↔ P 3307325345 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 36789554. -/
theorem cell7_meet : iter 16 367480594 = iter 16 3307325345 := by
  decide +kernel
/-- Cell 8 at j = 2492: u = 419 + 2492*512 = 1276323, B = 735162130, arrivals 166/166. -/
theorem cell8_arrivals :
    iter 166 735162130 = 1 ∧ iter 166 6616459169 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 735162130 ↔ P 6616459169 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 34, value 1842059. -/
theorem cell8_meet : iter 34 735162130 = iter 34 6616459169 := by
  decide +kernel
/-- Cell 9 at j = 2492: u = 675 + 2492*1024 = 2552483, B = 1470230290, arrivals 205/167. -/
theorem cell9_arrivals :
    iter 205 1470230290 = 1 ∧ iter 167 13232072609 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1470230290 ↔ P 13232072609 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 204, value 2. -/
theorem cell9_meet : iter 204 1470230290 = iter 204 13232072609 := by
  decide +kernel
/-- Cell 10 at j = 2492: u = 163 + 2492*2048 = 5103779, B = 2939776786, arrivals 84/206. -/
theorem cell10_arrivals :
    iter 84 2939776786 = 1 ∧ iter 206 26457991073 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2939776786 ↔ P 26457991073 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 205, value 2. -/
theorem cell10_meet : iter 205 2939776786 = iter 205 26457991073 := by
  decide +kernel
/-- Cell 11 at j = 2492: u = 1187 + 2492*4096 = 10208419, B = 5880049426, arrivals 169/169. -/
theorem cell11_arrivals :
    iter 169 5880049426 = 1 ∧ iter 169 52920444833 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5880049426 ↔ P 52920444833 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 37, value 5525003. -/
theorem cell11_meet : iter 37 5880049426 = iter 37 52920444833 := by
  decide +kernel
/-- Cell 12 at j = 2492: u = 7331 + 2492*8192 = 20421795, B = 11762954002, arrivals 94/273. -/
theorem cell12_arrivals :
    iter 94 11762954002 = 1 ∧ iter 273 105866586017 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11762954002 ↔ P 105866586017 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11762954002 ≠ iter k 105866586017 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2492: u = 3235 + 2492*16384 = 40832163, B = 23519325970, arrivals 87/87. -/
theorem cell13_arrivals :
    iter 87 23519325970 = 1 ∧ iter 87 211673933729 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23519325970 ↔ P 211673933729 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 38, value 99446357. -/
theorem cell13_meet : iter 38 23519325970 = iter 38 211673933729 := by
  decide +kernel
/-- Cell 14 at j = 2492: u = 11427 + 2492*32768 = 81669283, B = 47041507090, arrivals 210/164. -/
theorem cell14_arrivals :
    iter 210 47041507090 = 1 ∧ iter 164 423373563809 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47041507090 ↔ P 423373563809 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 209, value 2. -/
theorem cell14_meet : iter 209 47041507090 = iter 209 423373563809 := by
  decide +kernel
/-- Cell 16 at j = 2492: u = 27811 + 2492*131072 = 326659235, B = 188155719442, arrivals 258/258. -/
theorem cell16_arrivals :
    iter 258 188155719442 = 1 ∧ iter 258 1693401474977 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188155719442 ↔ P 1693401474977 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 419068604. -/
theorem cell16_meet : iter 31 188155719442 = iter 31 1693401474977 := by
  decide +kernel
/-- Cell 17 at j = 2492: u = 224419 + 2492*262144 = 653487267, B = 376408665874, arrivals 137/156. -/
theorem cell17_arrivals :
    iter 137 376408665874 = 1 ∧ iter 156 3387677992865 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 376408665874 ↔ P 3387677992865 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 376408665874 ≠ iter k 3387677992865 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2492: u = 93347 + 2492*524288 = 1306619043, B = 752612568850, arrivals 168/214. -/
theorem cell18_arrivals :
    iter 168 752612568850 = 1 ∧ iter 214 6773513119649 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 752612568850 ↔ P 6773513119649 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 213, value 2. -/
theorem cell18_meet : iter 213 752612568850 = iter 213 6773513119649 := by
  decide +kernel
/-- Cell 28 at j = 2492: u = 409824419 + 2492*452984832 = 1129248025763, B = 650446862839570, arrivals 181/246. -/
theorem cell28_arrivals :
    iter 181 650446862839570 = 1 ∧ iter 246 5854021765556129 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 650446862839570 ↔ P 5854021765556129 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 650446862839570 ≠ iter k 5854021765556129 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 2492: [3, 6, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 22972690 ≠ iter k 206754209 ∧
    iter k 183787282 ≠ iter k 1654085537 ∧
    iter k 11762954002 ≠ iter k 105866586017 ∧
    iter k 376408665874 ≠ iter k 3387677992865 ∧
    iter k 650446862839570 ≠ iter k 5854021765556129 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2492
