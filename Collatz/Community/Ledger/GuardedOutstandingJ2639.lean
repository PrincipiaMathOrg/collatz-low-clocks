set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2639.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2639, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2639 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2639.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2639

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










/-- Cell 0 at j = 2639: u = 0 + 2639*2 = 5278, B = 3040210, arrivals 58/58. -/
theorem cell0_arrivals :
    iter 58 3040210 = 1 ∧ iter 58 27361889 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3040210 ↔ P 27361889 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 21, value 256808. -/
theorem cell0_meet : iter 21 3040210 = iter 21 27361889 := by
  decide +kernel
/-- Cell 1 at j = 2639: u = 1 + 2639*4 = 10557, B = 6080914, arrivals 129/129. -/
theorem cell1_arrivals :
    iter 129 6080914 = 1 ∧ iter 129 54728225 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6080914 ↔ P 54728225 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 105, value 236. -/
theorem cell1_meet : iter 105 6080914 = iter 105 54728225 := by
  decide +kernel
/-- Cell 2 at j = 2639: u = 7 + 2639*8 = 21119, B = 12164626, arrivals 149/149. -/
theorem cell2_arrivals :
    iter 149 12164626 = 1 ∧ iter 149 109481633 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12164626 ↔ P 109481633 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 42, value 86798. -/
theorem cell2_meet : iter 42 12164626 = iter 42 109481633 := by
  decide +kernel
/-- Cell 3 at j = 2639: u = 11 + 2639*16 = 42235, B = 24327442, arrivals 150/150. -/
theorem cell3_arrivals :
    iter 150 24327442 = 1 ∧ iter 150 218946977 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24327442 ↔ P 218946977 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 55, value 5150. -/
theorem cell3_meet : iter 55 24327442 = iter 55 218946977 := by
  decide +kernel
/-- Cell 4 at j = 2639: u = 19 + 2639*32 = 84467, B = 48653074, arrivals 94/151. -/
theorem cell4_arrivals :
    iter 94 48653074 = 1 ∧ iter 151 437877665 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48653074 ↔ P 437877665 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 48653074 ≠ iter k 437877665 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2639: u = 3 + 2639*64 = 168899, B = 97285906, arrivals 147/171. -/
theorem cell5_arrivals :
    iter 147 97285906 = 1 ∧ iter 171 875573153 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97285906 ↔ P 875573153 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 170, value 2. -/
theorem cell5_meet : iter 170 97285906 = iter 170 875573153 := by
  decide +kernel
/-- Cell 6 at j = 2639: u = 99 + 2639*128 = 337891, B = 194625298, arrivals 164/164. -/
theorem cell6_arrivals :
    iter 164 194625298 = 1 ∧ iter 164 1751627681 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194625298 ↔ P 1751627681 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 71, value 37118. -/
theorem cell6_meet : iter 71 194625298 = iter 71 1751627681 := by
  decide +kernel
/-- Cell 7 at j = 2639: u = 35 + 2639*256 = 675619, B = 389156626, arrivals 100/100. -/
theorem cell7_arrivals :
    iter 100 389156626 = 1 ∧ iter 100 3502409633 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 389156626 ↔ P 3502409633 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 87659111. -/
theorem cell7_meet : iter 18 389156626 = iter 18 3502409633 := by
  decide +kernel
/-- Cell 8 at j = 2639: u = 419 + 2639*512 = 1351587, B = 778514194, arrivals 166/150. -/
theorem cell8_arrivals :
    iter 166 778514194 = 1 ∧ iter 150 7006627745 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 778514194 ↔ P 7006627745 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 165, value 2. -/
theorem cell8_meet : iter 165 778514194 = iter 165 7006627745 := by
  decide +kernel
/-- Cell 9 at j = 2639: u = 675 + 2639*1024 = 2703011, B = 1556934418, arrivals 99/251. -/
theorem cell9_arrivals :
    iter 99 1556934418 = 1 ∧ iter 251 14012409761 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1556934418 ↔ P 14012409761 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 250, value 2. -/
theorem cell9_meet : iter 250 1556934418 = iter 250 14012409761 := by
  decide +kernel
/-- Cell 10 at j = 2639: u = 163 + 2639*2048 = 5404835, B = 3113185042, arrivals 138/119. -/
theorem cell10_arrivals :
    iter 138 3113185042 = 1 ∧ iter 119 28018665377 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3113185042 ↔ P 28018665377 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3113185042 ≠ iter k 28018665377 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2639: u = 1187 + 2639*4096 = 10810531, B = 6226865938, arrivals 120/85. -/
theorem cell11_arrivals :
    iter 120 6226865938 = 1 ∧ iter 85 56041793441 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6226865938 ↔ P 56041793441 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6226865938 ≠ iter k 56041793441 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2639: u = 7331 + 2639*8192 = 21626019, B = 12456587026, arrivals 140/186. -/
theorem cell12_arrivals :
    iter 140 12456587026 = 1 ∧ iter 186 112109283233 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12456587026 ↔ P 112109283233 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 185, value 2. -/
theorem cell12_meet : iter 185 12456587026 = iter 185 112109283233 := by
  decide +kernel
/-- Cell 13 at j = 2639: u = 3235 + 2639*16384 = 43240611, B = 24906592018, arrivals 122/155. -/
theorem cell13_arrivals :
    iter 122 24906592018 = 1 ∧ iter 155 224159328161 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24906592018 ↔ P 224159328161 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24906592018 ≠ iter k 224159328161 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2639: u = 11427 + 2639*32768 = 86486179, B = 49816039186, arrivals 123/123. -/
theorem cell14_arrivals :
    iter 123 49816039186 = 1 ∧ iter 123 448344352673 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49816039186 ↔ P 448344352673 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 39, value 105318146. -/
theorem cell14_meet : iter 39 49816039186 = iter 39 448344352673 := by
  decide +kernel
/-- Cell 16 at j = 2639: u = 27811 + 2639*131072 = 345926819, B = 199253847826, arrivals 144/144. -/
theorem cell16_arrivals :
    iter 144 199253847826 = 1 ∧ iter 144 1793284630433 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199253847826 ↔ P 1793284630433 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 110946710. -/
theorem cell16_meet : iter 33 199253847826 = iter 33 1793284630433 := by
  decide +kernel
/-- Cell 17 at j = 2639: u = 224419 + 2639*262144 = 692022435, B = 398604922642, arrivals 183/159. -/
theorem cell17_arrivals :
    iter 183 398604922642 = 1 ∧ iter 159 3587444303777 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 398604922642 ↔ P 3587444303777 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 182, value 2. -/
theorem cell17_meet : iter 182 398604922642 = iter 182 3587444303777 := by
  decide +kernel
/-- Cell 18 at j = 2639: u = 93347 + 2639*524288 = 1383689379, B = 797005082386, arrivals 127/146. -/
theorem cell18_arrivals :
    iter 127 797005082386 = 1 ∧ iter 146 7173045741473 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 797005082386 ↔ P 7173045741473 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 797005082386 ≠ iter k 7173045741473 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2639: u = 409824419 + 2639*452984832 = 1195836796067, B = 688801994534674, arrivals 165/249. -/
theorem cell28_arrivals :
    iter 165 688801994534674 = 1 ∧ iter 249 6199217950812065 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 688801994534674 ↔ P 6199217950812065 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 248, value 2. -/
theorem cell28_meet : iter 248 688801994534674 = iter 248 6199217950812065 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2639: [4, 10, 11, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 48653074 ≠ iter k 437877665 ∧
    iter k 3113185042 ≠ iter k 28018665377 ∧
    iter k 6226865938 ≠ iter k 56041793441 ∧
    iter k 24906592018 ≠ iter k 224159328161 ∧
    iter k 797005082386 ≠ iter k 7173045741473 :=
  ⟨cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2639
