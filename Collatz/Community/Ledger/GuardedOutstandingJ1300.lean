set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1300.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1300, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1300 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1300.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1300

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










/-- Cell 0 at j = 1300: u = 0 + 1300*2 = 2600, B = 1497682, arrivals 176/176. -/
theorem cell0_arrivals :
    iter 176 1497682 = 1 ∧ iter 176 13479137 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1497682 ↔ P 13479137 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 93, value 8795. -/
theorem cell0_meet : iter 93 1497682 = iter 93 13479137 := by
  decide +kernel
/-- Cell 1 at j = 1300: u = 1 + 1300*4 = 5201, B = 2995858, arrivals 120/109. -/
theorem cell1_arrivals :
    iter 120 2995858 = 1 ∧ iter 109 26962721 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2995858 ↔ P 26962721 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2995858 ≠ iter k 26962721 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1300: u = 7 + 1300*8 = 10407, B = 5994514, arrivals 94/110. -/
theorem cell2_arrivals :
    iter 94 5994514 = 1 ∧ iter 110 53950625 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5994514 ↔ P 53950625 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 109, value 2. -/
theorem cell2_meet : iter 109 5994514 = iter 109 53950625 := by
  decide +kernel
/-- Cell 3 at j = 1300: u = 11 + 1300*16 = 20811, B = 11987218, arrivals 95/95. -/
theorem cell3_arrivals :
    iter 95 11987218 = 1 ∧ iter 95 107884961 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11987218 ↔ P 107884961 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 60, value 57800. -/
theorem cell3_meet : iter 60 11987218 = iter 60 107884961 := by
  decide +kernel
/-- Cell 4 at j = 1300: u = 19 + 1300*32 = 41619, B = 23972626, arrivals 169/142. -/
theorem cell4_arrivals :
    iter 169 23972626 = 1 ∧ iter 142 215753633 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23972626 ↔ P 215753633 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 23972626 ≠ iter k 215753633 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1300: u = 3 + 1300*64 = 83203, B = 47925010, arrivals 86/151. -/
theorem cell5_arrivals :
    iter 86 47925010 = 1 ∧ iter 151 431325089 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47925010 ↔ P 431325089 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 47925010 ≠ iter k 431325089 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1300: u = 99 + 1300*128 = 166499, B = 95903506, arrivals 114/82. -/
theorem cell6_arrivals :
    iter 114 95903506 = 1 ∧ iter 82 863131553 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95903506 ↔ P 863131553 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 113, value 2. -/
theorem cell6_meet : iter 113 95903506 = iter 113 863131553 := by
  decide +kernel
/-- Cell 7 at j = 1300: u = 35 + 1300*256 = 332835, B = 191713042, arrivals 83/83. -/
theorem cell7_arrivals :
    iter 83 191713042 = 1 ∧ iter 83 1725417377 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191713042 ↔ P 1725417377 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 19192952. -/
theorem cell7_meet : iter 16 191713042 = iter 16 1725417377 := by
  decide +kernel
/-- Cell 8 at j = 1300: u = 419 + 1300*512 = 666019, B = 383627026, arrivals 192/84. -/
theorem cell8_arrivals :
    iter 192 383627026 = 1 ∧ iter 84 3452643233 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 383627026 ↔ P 3452643233 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 191, value 2. -/
theorem cell8_meet : iter 191 383627026 = iter 191 3452643233 := by
  decide +kernel
/-- Cell 9 at j = 1300: u = 675 + 1300*1024 = 1331875, B = 767160082, arrivals 147/147. -/
theorem cell9_arrivals :
    iter 147 767160082 = 1 ∧ iter 147 6904440737 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 767160082 ↔ P 6904440737 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 27338438. -/
theorem cell9_meet : iter 27 767160082 = iter 27 6904440737 := by
  decide +kernel
/-- Cell 10 at j = 1300: u = 163 + 1300*2048 = 2662563, B = 1533636370, arrivals 137/118. -/
theorem cell10_arrivals :
    iter 137 1533636370 = 1 ∧ iter 118 13802727329 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1533636370 ↔ P 13802727329 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1533636370 ≠ iter k 13802727329 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1300: u = 1187 + 1300*4096 = 5325987, B = 3067768594, arrivals 149/171. -/
theorem cell11_arrivals :
    iter 149 3067768594 = 1 ∧ iter 171 27609917345 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3067768594 ↔ P 27609917345 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 170, value 2. -/
theorem cell11_meet : iter 170 3067768594 = iter 170 27609917345 := by
  decide +kernel
/-- Cell 12 at j = 1300: u = 7331 + 1300*8192 = 10656931, B = 6138392338, arrivals 88/158. -/
theorem cell12_arrivals :
    iter 88 6138392338 = 1 ∧ iter 158 55245531041 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6138392338 ↔ P 55245531041 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 157, value 2. -/
theorem cell12_meet : iter 157 6138392338 = iter 157 55245531041 := by
  decide +kernel
/-- Cell 13 at j = 1300: u = 3235 + 1300*16384 = 21302435, B = 12270202642, arrivals 262/189. -/
theorem cell13_arrivals :
    iter 262 12270202642 = 1 ∧ iter 189 110431823777 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12270202642 ↔ P 110431823777 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 12270202642 ≠ iter k 110431823777 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1300: u = 11427 + 1300*32768 = 42609827, B = 24543260434, arrivals 141/141. -/
theorem cell14_arrivals :
    iter 141 24543260434 = 1 ∧ iter 141 220889343905 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24543260434 ↔ P 220889343905 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 88, value 8678. -/
theorem cell14_meet : iter 88 24543260434 = iter 88 220889343905 := by
  decide +kernel
/-- Cell 16 at j = 1300: u = 27811 + 1300*131072 = 170421411, B = 98162732818, arrivals 92/162. -/
theorem cell16_arrivals :
    iter 92 98162732818 = 1 ∧ iter 162 883464595361 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98162732818 ↔ P 883464595361 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 161, value 2. -/
theorem cell16_meet : iter 161 98162732818 = iter 161 883464595361 := by
  decide +kernel
/-- Cell 17 at j = 1300: u = 224419 + 1300*262144 = 341011619, B = 196422692626, arrivals 128/266. -/
theorem cell17_arrivals :
    iter 128 196422692626 = 1 ∧ iter 266 1767804233633 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196422692626 ↔ P 1767804233633 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 265, value 2. -/
theorem cell17_meet : iter 265 196422692626 = iter 265 1767804233633 := by
  decide +kernel
/-- Cell 18 at j = 1300: u = 93347 + 1300*524288 = 681667747, B = 392640622354, arrivals 94/137. -/
theorem cell18_arrivals :
    iter 94 392640622354 = 1 ∧ iter 137 3533765601185 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 392640622354 ↔ P 3533765601185 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 392640622354 ≠ iter k 3533765601185 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1300: u = 409824419 + 1300*452984832 = 589290106019, B = 339431101067026, arrivals 150/169. -/
theorem cell28_arrivals :
    iter 150 339431101067026 = 1 ∧ iter 169 3054879909603233 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 339431101067026 ↔ P 3054879909603233 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 339431101067026 ≠ iter k 3054879909603233 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1300: [1, 4, 5, 10, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2995858 ≠ iter k 26962721 ∧
    iter k 23972626 ≠ iter k 215753633 ∧
    iter k 47925010 ≠ iter k 431325089 ∧
    iter k 1533636370 ≠ iter k 13802727329 ∧
    iter k 12270202642 ≠ iter k 110431823777 ∧
    iter k 392640622354 ≠ iter k 3533765601185 ∧
    iter k 339431101067026 ≠ iter k 3054879909603233 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1300
