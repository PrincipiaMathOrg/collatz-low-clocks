set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1788.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1788, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1788 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1788.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1788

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










/-- Cell 0 at j = 1788: u = 0 + 1788*2 = 3576, B = 2059858, arrivals 129/137. -/
theorem cell0_arrivals :
    iter 129 2059858 = 1 ∧ iter 137 18538721 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2059858 ↔ P 18538721 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 136, value 2. -/
theorem cell0_meet : iter 136 2059858 = iter 136 18538721 := by
  decide +kernel
/-- Cell 1 at j = 1788: u = 1 + 1788*4 = 7153, B = 4120210, arrivals 76/103. -/
theorem cell1_arrivals :
    iter 76 4120210 = 1 ∧ iter 103 37081889 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4120210 ↔ P 37081889 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4120210 ≠ iter k 37081889 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1788: u = 7 + 1788*8 = 14311, B = 8243218, arrivals 112/112. -/
theorem cell2_arrivals :
    iter 112 8243218 = 1 ∧ iter 112 74188961 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8243218 ↔ P 74188961 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 39, value 52283. -/
theorem cell2_meet : iter 39 8243218 = iter 39 74188961 := by
  decide +kernel
/-- Cell 3 at j = 1788: u = 11 + 1788*16 = 28619, B = 16484626, arrivals 170/140. -/
theorem cell3_arrivals :
    iter 170 16484626 = 1 ∧ iter 140 148361633 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16484626 ↔ P 148361633 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 169, value 2. -/
theorem cell3_meet : iter 169 16484626 = iter 169 148361633 := by
  decide +kernel
/-- Cell 4 at j = 1788: u = 19 + 1788*32 = 57235, B = 32967442, arrivals 141/141. -/
theorem cell4_arrivals :
    iter 141 32967442 = 1 ∧ iter 141 296706977 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32967442 ↔ P 296706977 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 36, value 1672751. -/
theorem cell4_meet : iter 36 32967442 = iter 36 296706977 := by
  decide +kernel
/-- Cell 5 at j = 1788: u = 3 + 1788*64 = 114435, B = 65914642, arrivals 134/218. -/
theorem cell5_arrivals :
    iter 134 65914642 = 1 ∧ iter 218 593231777 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65914642 ↔ P 593231777 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 217, value 2. -/
theorem cell5_meet : iter 217 65914642 = iter 217 593231777 := by
  decide +kernel
/-- Cell 6 at j = 1788: u = 99 + 1788*128 = 228963, B = 131882770, arrivals 78/78. -/
theorem cell6_arrivals :
    iter 78 131882770 = 1 ∧ iter 78 1186944929 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131882770 ↔ P 1186944929 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 27, value 14099285. -/
theorem cell6_meet : iter 27 131882770 = iter 27 1186944929 := by
  decide +kernel
/-- Cell 7 at j = 1788: u = 35 + 1788*256 = 457763, B = 263671570, arrivals 163/163. -/
theorem cell7_arrivals :
    iter 163 263671570 = 1 ∧ iter 163 2373044129 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263671570 ↔ P 2373044129 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 26396930. -/
theorem cell7_meet : iter 16 263671570 = iter 16 2373044129 := by
  decide +kernel
/-- Cell 8 at j = 1788: u = 419 + 1788*512 = 915875, B = 527544082, arrivals 137/137. -/
theorem cell8_arrivals :
    iter 137 527544082 = 1 ∧ iter 137 4747896737 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 527544082 ↔ P 4747896737 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 43, value 69707. -/
theorem cell8_meet : iter 43 527544082 = iter 43 4747896737 := by
  decide +kernel
/-- Cell 9 at j = 1788: u = 675 + 1788*1024 = 1831587, B = 1054994194, arrivals 81/203. -/
theorem cell9_arrivals :
    iter 81 1054994194 = 1 ∧ iter 203 9494947745 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1054994194 ↔ P 9494947745 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 202, value 2. -/
theorem cell9_meet : iter 202 1054994194 = iter 202 9494947745 := by
  decide +kernel
/-- Cell 10 at j = 1788: u = 163 + 1788*2048 = 3661987, B = 2109304594, arrivals 223/147. -/
theorem cell10_arrivals :
    iter 223 2109304594 = 1 ∧ iter 147 18983741345 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2109304594 ↔ P 18983741345 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 222, value 2. -/
theorem cell10_meet : iter 222 2109304594 = iter 222 18983741345 := by
  decide +kernel
/-- Cell 11 at j = 1788: u = 1187 + 1788*4096 = 7324835, B = 4219105042, arrivals 151/151. -/
theorem cell11_arrivals :
    iter 151 4219105042 = 1 ∧ iter 151 37971945377 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4219105042 ↔ P 37971945377 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 75175796. -/
theorem cell11_meet : iter 28 4219105042 = iter 28 37971945377 := by
  decide +kernel
/-- Cell 12 at j = 1788: u = 7331 + 1788*8192 = 14654627, B = 8441065234, arrivals 122/271. -/
theorem cell12_arrivals :
    iter 122 8441065234 = 1 ∧ iter 271 75969587105 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8441065234 ↔ P 75969587105 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8441065234 ≠ iter k 75969587105 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1788: u = 3235 + 1788*16384 = 29297827, B = 16875548434, arrivals 123/207. -/
theorem cell13_arrivals :
    iter 123 16875548434 = 1 ∧ iter 207 151879935905 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16875548434 ↔ P 151879935905 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 206, value 2. -/
theorem cell13_meet : iter 206 16875548434 = iter 206 151879935905 := by
  decide +kernel
/-- Cell 14 at j = 1788: u = 11427 + 1788*32768 = 58600611, B = 33753952018, arrivals 181/154. -/
theorem cell14_arrivals :
    iter 181 33753952018 = 1 ∧ iter 154 303785568161 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33753952018 ↔ P 303785568161 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 33753952018 ≠ iter k 303785568161 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1788: u = 27811 + 1788*131072 = 234384547, B = 135005499154, arrivals 156/156. -/
theorem cell16_arrivals :
    iter 156 135005499154 = 1 ∧ iter 156 1215049492385 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135005499154 ↔ P 1215049492385 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 451035182. -/
theorem cell16_meet : iter 32 135005499154 = iter 32 1215049492385 := by
  decide +kernel
/-- Cell 17 at j = 1788: u = 224419 + 1788*262144 = 468937891, B = 270108225298, arrivals 111/165. -/
theorem cell17_arrivals :
    iter 111 270108225298 = 1 ∧ iter 165 2430974027681 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270108225298 ↔ P 2430974027681 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 164, value 2. -/
theorem cell17_meet : iter 164 270108225298 = iter 164 2430974027681 := by
  decide +kernel
/-- Cell 18 at j = 1788: u = 93347 + 1788*524288 = 937520291, B = 540011687698, arrivals 155/158. -/
theorem cell18_arrivals :
    iter 155 540011687698 = 1 ∧ iter 158 4860105189281 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 540011687698 ↔ P 4860105189281 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 540011687698 ≠ iter k 4860105189281 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1788: u = 409824419 + 1788*452984832 = 810346704035, B = 466759701524242, arrivals 179/179. -/
theorem cell28_arrivals :
    iter 179 466759701524242 = 1 ∧ iter 179 4200837313718177 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 466759701524242 ↔ P 4200837313718177 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 111, value 129071. -/
theorem cell28_meet : iter 111 466759701524242 = iter 111 4200837313718177 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1788: [1, 12, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4120210 ≠ iter k 37081889 ∧
    iter k 8441065234 ≠ iter k 75969587105 ∧
    iter k 33753952018 ≠ iter k 303785568161 ∧
    iter k 540011687698 ≠ iter k 4860105189281 :=
  ⟨cell1_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1788
