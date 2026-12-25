set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1058.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1058, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1058 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1058.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1058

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










/-- Cell 0 at j = 1058: u = 0 + 1058*2 = 2116, B = 1218898, arrivals 133/133. -/
theorem cell0_arrivals :
    iter 133 1218898 = 1 ∧ iter 133 10970081 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1218898 ↔ P 10970081 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 25, value 173747. -/
theorem cell0_meet : iter 25 1218898 = iter 25 10970081 := by
  decide +kernel
/-- Cell 1 at j = 1058: u = 1 + 1058*4 = 4233, B = 2438290, arrivals 77/96. -/
theorem cell1_arrivals :
    iter 77 2438290 = 1 ∧ iter 96 21944609 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2438290 ↔ P 21944609 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2438290 ≠ iter k 21944609 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1058: u = 7 + 1058*8 = 8471, B = 4879378, arrivals 78/116. -/
theorem cell2_arrivals :
    iter 78 4879378 = 1 ∧ iter 116 43914401 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4879378 ↔ P 43914401 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 115, value 2. -/
theorem cell2_meet : iter 115 4879378 = iter 115 43914401 := by
  decide +kernel
/-- Cell 3 at j = 1058: u = 11 + 1058*16 = 16939, B = 9756946, arrivals 144/101. -/
theorem cell3_arrivals :
    iter 144 9756946 = 1 ∧ iter 101 87812513 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9756946 ↔ P 87812513 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9756946 ≠ iter k 87812513 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1058: u = 19 + 1058*32 = 33875, B = 19512082, arrivals 99/156. -/
theorem cell4_arrivals :
    iter 99 19512082 = 1 ∧ iter 156 175608737 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19512082 ↔ P 175608737 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 19512082 ≠ iter k 175608737 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1058: u = 3 + 1058*64 = 67715, B = 39003922, arrivals 176/176. -/
theorem cell5_arrivals :
    iter 176 39003922 = 1 ∧ iter 176 351035297 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39003922 ↔ P 351035297 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 42, value 30923. -/
theorem cell5_meet : iter 42 39003922 = iter 42 351035297 := by
  decide +kernel
/-- Cell 6 at j = 1058: u = 99 + 1058*128 = 135523, B = 78061330, arrivals 104/139. -/
theorem cell6_arrivals :
    iter 104 78061330 = 1 ∧ iter 139 702551969 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78061330 ↔ P 702551969 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 78061330 ≠ iter k 702551969 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1058: u = 35 + 1058*256 = 270883, B = 156028690, arrivals 132/132. -/
theorem cell7_arrivals :
    iter 132 156028690 = 1 ∧ iter 132 1404258209 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156028690 ↔ P 1404258209 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 33, value 86879. -/
theorem cell7_meet : iter 33 156028690 = iter 33 1404258209 := by
  decide +kernel
/-- Cell 8 at j = 1058: u = 419 + 1058*512 = 542115, B = 312258322, arrivals 179/106. -/
theorem cell8_arrivals :
    iter 179 312258322 = 1 ∧ iter 106 2810324897 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312258322 ↔ P 2810324897 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 312258322 ≠ iter k 2810324897 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1058: u = 675 + 1058*1024 = 1084067, B = 624422674, arrivals 104/104. -/
theorem cell9_arrivals :
    iter 104 624422674 = 1 ∧ iter 104 5619804065 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 624422674 ↔ P 5619804065 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 32, value 18775010. -/
theorem cell9_meet : iter 32 624422674 = iter 32 5619804065 := by
  decide +kernel
/-- Cell 10 at j = 1058: u = 163 + 1058*2048 = 2166947, B = 1248161554, arrivals 70/162. -/
theorem cell10_arrivals :
    iter 70 1248161554 = 1 ∧ iter 162 11233453985 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1248161554 ↔ P 11233453985 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 161, value 2. -/
theorem cell10_meet : iter 161 1248161554 = iter 161 11233453985 := by
  decide +kernel
/-- Cell 11 at j = 1058: u = 1187 + 1058*4096 = 4334755, B = 2496818962, arrivals 71/155. -/
theorem cell11_arrivals :
    iter 71 2496818962 = 1 ∧ iter 155 22471370657 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2496818962 ↔ P 22471370657 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 154, value 2. -/
theorem cell11_meet : iter 154 2496818962 = iter 154 22471370657 := by
  decide +kernel
/-- Cell 12 at j = 1058: u = 7331 + 1058*8192 = 8674467, B = 4996493074, arrivals 126/126. -/
theorem cell12_arrivals :
    iter 126 4996493074 = 1 ∧ iter 126 44968437665 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4996493074 ↔ P 44968437665 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 50, value 1253360. -/
theorem cell12_meet : iter 50 4996493074 = iter 50 44968437665 := by
  decide +kernel
/-- Cell 13 at j = 1058: u = 3235 + 1058*16384 = 17337507, B = 9986404114, arrivals 173/173. -/
theorem cell13_arrivals :
    iter 173 9986404114 = 1 ∧ iter 173 89877637025 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9986404114 ↔ P 89877637025 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 61, value 2675090. -/
theorem cell13_meet : iter 61 9986404114 = iter 61 89877637025 := by
  decide +kernel
/-- Cell 14 at j = 1058: u = 11427 + 1058*32768 = 34679971, B = 19975663378, arrivals 155/112. -/
theorem cell14_arrivals :
    iter 155 19975663378 = 1 ∧ iter 112 179780970401 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19975663378 ↔ P 179780970401 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 19975663378 ≠ iter k 179780970401 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1058: u = 27811 + 1058*131072 = 138701987, B = 79892344594, arrivals 214/160. -/
theorem cell16_arrivals :
    iter 214 79892344594 = 1 ∧ iter 160 719031101345 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79892344594 ↔ P 719031101345 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 213, value 2. -/
theorem cell16_meet : iter 213 79892344594 = iter 213 719031101345 := by
  decide +kernel
/-- Cell 17 at j = 1058: u = 224419 + 1058*262144 = 277572771, B = 159881916178, arrivals 145/131. -/
theorem cell17_arrivals :
    iter 145 159881916178 = 1 ∧ iter 131 1438937245601 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159881916178 ↔ P 1438937245601 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 144, value 2. -/
theorem cell17_meet : iter 144 159881916178 = iter 144 1438937245601 := by
  decide +kernel
/-- Cell 18 at j = 1058: u = 93347 + 1058*524288 = 554790051, B = 319559069458, arrivals 162/170. -/
theorem cell18_arrivals :
    iter 162 319559069458 = 1 ∧ iter 170 2876031625121 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 319559069458 ↔ P 2876031625121 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 169, value 2. -/
theorem cell18_meet : iter 169 319559069458 = iter 169 2876031625121 := by
  decide +kernel
/-- Cell 28 at j = 1058: u = 409824419 + 1058*452984832 = 479667776675, B = 276288639364882, arrivals 175/175. -/
theorem cell28_arrivals :
    iter 175 276288639364882 = 1 ∧ iter 175 2486597754283937 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276288639364882 ↔ P 2486597754283937 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 70, value 1300962377. -/
theorem cell28_meet : iter 70 276288639364882 = iter 70 2486597754283937 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1058: [1, 3, 4, 6, 8, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2438290 ≠ iter k 21944609 ∧
    iter k 9756946 ≠ iter k 87812513 ∧
    iter k 19512082 ≠ iter k 175608737 ∧
    iter k 78061330 ≠ iter k 702551969 ∧
    iter k 312258322 ≠ iter k 2810324897 ∧
    iter k 19975663378 ≠ iter k 179780970401 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1058
