set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 148.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 148, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 148 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 148.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ148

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










/-- Cell 0 at j = 148: u = 0 + 148*2 = 296, B = 170578, arrivals 108/184. -/
theorem cell0_arrivals :
    iter 108 170578 = 1 ∧ iter 184 1535201 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170578 ↔ P 1535201 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 183, value 2. -/
theorem cell0_meet : iter 183 170578 = iter 183 1535201 := by
  decide +kernel
/-- Cell 1 at j = 148: u = 1 + 148*4 = 593, B = 341650, arrivals 39/128. -/
theorem cell1_arrivals :
    iter 39 341650 = 1 ∧ iter 128 3074849 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 341650 ↔ P 3074849 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 341650 ≠ iter k 3074849 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 148: u = 7 + 148*8 = 1191, B = 686098, arrivals 129/156. -/
theorem cell2_arrivals :
    iter 129 686098 = 1 ∧ iter 156 6174881 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 686098 ↔ P 6174881 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 686098 ≠ iter k 6174881 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 148: u = 11 + 148*16 = 2379, B = 1370386, arrivals 168/168. -/
theorem cell3_arrivals :
    iter 168 1370386 = 1 ∧ iter 168 12333473 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1370386 ↔ P 12333473 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 46, value 49502. -/
theorem cell3_meet : iter 46 1370386 = iter 46 12333473 := by
  decide +kernel
/-- Cell 4 at j = 148: u = 19 + 148*32 = 4755, B = 2738962, arrivals 74/112. -/
theorem cell4_arrivals :
    iter 74 2738962 = 1 ∧ iter 112 24650657 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2738962 ↔ P 24650657 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 111, value 2. -/
theorem cell4_meet : iter 111 2738962 = iter 111 24650657 := by
  decide +kernel
/-- Cell 5 at j = 148: u = 3 + 148*64 = 9475, B = 5457682, arrivals 132/132. -/
theorem cell5_arrivals :
    iter 132 5457682 = 1 ∧ iter 132 49119137 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5457682 ↔ P 49119137 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 30, value 1969211. -/
theorem cell5_meet : iter 30 5457682 = iter 30 49119137 := by
  decide +kernel
/-- Cell 6 at j = 148: u = 99 + 148*128 = 19043, B = 10968850, arrivals 133/160. -/
theorem cell6_arrivals :
    iter 133 10968850 = 1 ∧ iter 160 98719649 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10968850 ↔ P 98719649 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 10968850 ≠ iter k 98719649 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 148: u = 35 + 148*256 = 37923, B = 21843730, arrivals 77/77. -/
theorem cell7_arrivals :
    iter 77 21843730 = 1 ∧ iter 77 196593569 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21843730 ↔ P 196593569 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 2186840. -/
theorem cell7_meet : iter 16 21843730 = iter 16 196593569 := by
  decide +kernel
/-- Cell 8 at j = 148: u = 419 + 148*512 = 76195, B = 43888402, arrivals 162/173. -/
theorem cell8_arrivals :
    iter 162 43888402 = 1 ∧ iter 173 394995617 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43888402 ↔ P 394995617 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 43888402 ≠ iter k 394995617 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 148: u = 675 + 148*1024 = 152227, B = 87682834, arrivals 155/155. -/
theorem cell9_arrivals :
    iter 155 87682834 = 1 ∧ iter 155 789145505 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87682834 ↔ P 789145505 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 34, value 659108. -/
theorem cell9_meet : iter 34 87682834 = iter 34 789145505 := by
  decide +kernel
/-- Cell 10 at j = 148: u = 163 + 148*2048 = 303267, B = 174681874, arrivals 83/202. -/
theorem cell10_arrivals :
    iter 83 174681874 = 1 ∧ iter 202 1572136865 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174681874 ↔ P 1572136865 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 174681874 ≠ iter k 1572136865 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 148: u = 1187 + 148*4096 = 607395, B = 349859602, arrivals 157/138. -/
theorem cell11_arrivals :
    iter 157 349859602 = 1 ∧ iter 138 3148736417 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 349859602 ↔ P 3148736417 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 349859602 ≠ iter k 3148736417 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 148: u = 7331 + 148*8192 = 1219747, B = 702574354, arrivals 139/120. -/
theorem cell12_arrivals :
    iter 139 702574354 = 1 ∧ iter 120 6323169185 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 702574354 ↔ P 6323169185 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 702574354 ≠ iter k 6323169185 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 148: u = 3235 + 148*16384 = 2428067, B = 1398566674, arrivals 270/135. -/
theorem cell13_arrivals :
    iter 270 1398566674 = 1 ∧ iter 135 12587100065 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1398566674 ↔ P 12587100065 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1398566674 ≠ iter k 12587100065 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 148: u = 11427 + 148*32768 = 4861091, B = 2799988498, arrivals 160/244. -/
theorem cell14_arrivals :
    iter 160 2799988498 = 1 ∧ iter 244 25199896481 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2799988498 ↔ P 25199896481 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 243, value 2. -/
theorem cell14_meet : iter 243 2799988498 = iter 243 25199896481 := by
  decide +kernel
/-- Cell 16 at j = 148: u = 27811 + 148*131072 = 19426467, B = 11189645074, arrivals 162/181. -/
theorem cell16_arrivals :
    iter 162 11189645074 = 1 ∧ iter 181 100706805665 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11189645074 ↔ P 100706805665 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 11189645074 ≠ iter k 100706805665 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 148: u = 224419 + 148*262144 = 39021731, B = 22476517138, arrivals 106/155. -/
theorem cell17_arrivals :
    iter 106 22476517138 = 1 ∧ iter 155 202288654241 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22476517138 ↔ P 202288654241 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 22476517138 ≠ iter k 202288654241 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 148: u = 93347 + 148*524288 = 77687971, B = 44748271378, arrivals 202/183. -/
theorem cell18_arrivals :
    iter 202 44748271378 = 1 ∧ iter 183 402734442401 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44748271378 ↔ P 402734442401 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 44748271378 ≠ iter k 402734442401 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 148: u = 409824419 + 148*452984832 = 67451579555, B = 38852109823762, arrivals 253/150. -/
theorem cell28_arrivals :
    iter 253 38852109823762 = 1 ∧ iter 150 349668988413857 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38852109823762 ↔ P 349668988413857 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 38852109823762 ≠ iter k 349668988413857 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 12 opposite-parity cells at j = 148: [1, 2, 6, 8, 10, 11, 12, 13, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 341650 ≠ iter k 3074849 ∧
    iter k 686098 ≠ iter k 6174881 ∧
    iter k 10968850 ≠ iter k 98719649 ∧
    iter k 43888402 ≠ iter k 394995617 ∧
    iter k 174681874 ≠ iter k 1572136865 ∧
    iter k 349859602 ≠ iter k 3148736417 ∧
    iter k 702574354 ≠ iter k 6323169185 ∧
    iter k 1398566674 ≠ iter k 12587100065 ∧
    iter k 11189645074 ≠ iter k 100706805665 ∧
    iter k 22476517138 ≠ iter k 202288654241 ∧
    iter k 44748271378 ≠ iter k 402734442401 ∧
    iter k 38852109823762 ≠ iter k 349668988413857 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ148
