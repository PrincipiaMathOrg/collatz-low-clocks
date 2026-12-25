set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 905.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 905, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 905 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 905.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ905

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










/-- Cell 0 at j = 905: u = 0 + 905*2 = 1810, B = 1042642, arrivals 101/101. -/
theorem cell0_arrivals :
    iter 101 1042642 = 1 ∧ iter 101 9383777 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1042642 ↔ P 9383777 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 40, value 9920. -/
theorem cell0_meet : iter 40 1042642 = iter 40 9383777 := by
  decide +kernel
/-- Cell 1 at j = 905: u = 1 + 905*4 = 3621, B = 2085778, arrivals 56/137. -/
theorem cell1_arrivals :
    iter 56 2085778 = 1 ∧ iter 137 18772001 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2085778 ↔ P 18772001 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2085778 ≠ iter k 18772001 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 905: u = 7 + 905*8 = 7247, B = 4174354, arrivals 119/138. -/
theorem cell2_arrivals :
    iter 119 4174354 = 1 ∧ iter 138 37569185 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4174354 ↔ P 37569185 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4174354 ≠ iter k 37569185 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 905: u = 11 + 905*16 = 14491, B = 8346898, arrivals 74/158. -/
theorem cell3_arrivals :
    iter 74 8346898 = 1 ∧ iter 158 75122081 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8346898 ↔ P 75122081 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 157, value 2. -/
theorem cell3_meet : iter 157 8346898 = iter 157 75122081 := by
  decide +kernel
/-- Cell 4 at j = 905: u = 19 + 905*32 = 28979, B = 16691986, arrivals 159/113. -/
theorem cell4_arrivals :
    iter 159 16691986 = 1 ∧ iter 113 150227873 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16691986 ↔ P 150227873 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 158, value 2. -/
theorem cell4_meet : iter 158 16691986 = iter 158 150227873 := by
  decide +kernel
/-- Cell 5 at j = 905: u = 3 + 905*64 = 57923, B = 33363730, arrivals 179/125. -/
theorem cell5_arrivals :
    iter 179 33363730 = 1 ∧ iter 125 300273569 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33363730 ↔ P 300273569 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 178, value 2. -/
theorem cell5_meet : iter 178 33363730 = iter 178 300273569 := by
  decide +kernel
/-- Cell 6 at j = 905: u = 99 + 905*128 = 115939, B = 66780946, arrivals 134/134. -/
theorem cell6_arrivals :
    iter 134 66780946 = 1 ∧ iter 134 601028513 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66780946 ↔ P 601028513 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 27, value 2379800. -/
theorem cell6_meet : iter 27 66780946 = iter 27 601028513 := by
  decide +kernel
/-- Cell 7 at j = 905: u = 35 + 905*256 = 231715, B = 133467922, arrivals 97/97. -/
theorem cell7_arrivals :
    iter 97 133467922 = 1 ∧ iter 97 1201211297 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133467922 ↔ P 1201211297 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 20042795. -/
theorem cell7_meet : iter 17 133467922 = iter 17 1201211297 := by
  decide +kernel
/-- Cell 8 at j = 905: u = 419 + 905*512 = 463779, B = 267136786, arrivals 136/136. -/
theorem cell8_arrivals :
    iter 136 267136786 = 1 ∧ iter 136 2404231073 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267136786 ↔ P 2404231073 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 15043412. -/
theorem cell8_meet : iter 20 267136786 = iter 20 2404231073 := by
  decide +kernel
/-- Cell 9 at j = 905: u = 675 + 905*1024 = 927395, B = 534179602, arrivals 164/164. -/
theorem cell9_arrivals :
    iter 164 534179602 = 1 ∧ iter 164 4807616417 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 534179602 ↔ P 4807616417 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 15040766. -/
theorem cell9_meet : iter 21 534179602 = iter 21 4807616417 := by
  decide +kernel
/-- Cell 10 at j = 905: u = 163 + 905*2048 = 1853603, B = 1067675410, arrivals 111/100. -/
theorem cell10_arrivals :
    iter 111 1067675410 = 1 ∧ iter 100 9609078689 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1067675410 ↔ P 9609078689 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1067675410 ≠ iter k 9609078689 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 905: u = 1187 + 905*4096 = 3708067, B = 2135846674, arrivals 101/223. -/
theorem cell11_arrivals :
    iter 101 2135846674 = 1 ∧ iter 223 19222620065 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2135846674 ↔ P 19222620065 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 222, value 2. -/
theorem cell11_meet : iter 222 2135846674 = iter 222 19222620065 := by
  decide +kernel
/-- Cell 12 at j = 905: u = 7331 + 905*8192 = 7421091, B = 4274548498, arrivals 140/148. -/
theorem cell12_arrivals :
    iter 140 4274548498 = 1 ∧ iter 148 38470936481 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4274548498 ↔ P 38470936481 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 147, value 2. -/
theorem cell12_meet : iter 147 4274548498 = iter 147 38470936481 := by
  decide +kernel
/-- Cell 13 at j = 905: u = 3235 + 905*16384 = 14830755, B = 8542514962, arrivals 141/149. -/
theorem cell13_arrivals :
    iter 141 8542514962 = 1 ∧ iter 149 76882634657 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8542514962 ↔ P 76882634657 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 148, value 2. -/
theorem cell13_meet : iter 148 8542514962 = iter 148 76882634657 := by
  decide +kernel
/-- Cell 14 at j = 905: u = 11427 + 905*32768 = 29666467, B = 17087885074, arrivals 150/207. -/
theorem cell14_arrivals :
    iter 150 17087885074 = 1 ∧ iter 207 153790965665 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17087885074 ↔ P 153790965665 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 17087885074 ≠ iter k 153790965665 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 905: u = 27811 + 905*131072 = 118647971, B = 68341231378, arrivals 152/136. -/
theorem cell16_arrivals :
    iter 152 68341231378 = 1 ∧ iter 136 615071082401 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68341231378 ↔ P 615071082401 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 151, value 2. -/
theorem cell16_meet : iter 151 68341231378 = iter 151 615071082401 := by
  decide +kernel
/-- Cell 17 at j = 905: u = 224419 + 905*262144 = 237464739, B = 136779689746, arrivals 126/275. -/
theorem cell17_arrivals :
    iter 126 136779689746 = 1 ∧ iter 275 1231017207713 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136779689746 ↔ P 1231017207713 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 136779689746 ≠ iter k 1231017207713 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 905: u = 93347 + 905*524288 = 474573987, B = 273354616594, arrivals 138/138. -/
theorem cell18_arrivals :
    iter 138 273354616594 = 1 ∧ iter 138 2460191549345 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273354616594 ↔ P 2460191549345 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 88, value 10739. -/
theorem cell18_meet : iter 88 273354616594 = iter 88 2460191549345 := by
  decide +kernel
/-- Cell 28 at j = 905: u = 409824419 + 905*452984832 = 410361097379, B = 236367992090386, arrivals 235/235. -/
theorem cell28_arrivals :
    iter 235 236367992090386 = 1 ∧ iter 235 2127311928813473 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236367992090386 ↔ P 2127311928813473 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 111047851631. -/
theorem cell28_meet : iter 38 236367992090386 = iter 38 2127311928813473 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 905: [1, 2, 10, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2085778 ≠ iter k 18772001 ∧
    iter k 4174354 ≠ iter k 37569185 ∧
    iter k 1067675410 ≠ iter k 9609078689 ∧
    iter k 17087885074 ≠ iter k 153790965665 ∧
    iter k 136779689746 ≠ iter k 1231017207713 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ905
