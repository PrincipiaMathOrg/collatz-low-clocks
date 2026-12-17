set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 334.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 334, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 334 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 334.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ334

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










/-- Cell 0 at j = 334: u = 0 + 334*2 = 668, B = 384850, arrivals 68/68. -/
theorem cell0_arrivals :
    iter 68 384850 = 1 ∧ iter 68 3463649 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 384850 ↔ P 3463649 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 31, value 7715. -/
theorem cell0_meet : iter 31 384850 = iter 31 3463649 := by
  decide +kernel
/-- Cell 1 at j = 334: u = 1 + 334*4 = 1337, B = 770194, arrivals 107/126. -/
theorem cell1_arrivals :
    iter 107 770194 = 1 ∧ iter 126 6931745 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 770194 ↔ P 6931745 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 770194 ≠ iter k 6931745 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 334: u = 7 + 334*8 = 2679, B = 1543186, arrivals 89/146. -/
theorem cell2_arrivals :
    iter 89 1543186 = 1 ∧ iter 146 13888673 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1543186 ↔ P 13888673 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1543186 ≠ iter k 13888673 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 334: u = 11 + 334*16 = 5355, B = 3084562, arrivals 93/109. -/
theorem cell3_arrivals :
    iter 93 3084562 = 1 ∧ iter 109 27761057 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3084562 ↔ P 27761057 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 108, value 2. -/
theorem cell3_meet : iter 108 3084562 = iter 108 27761057 := by
  decide +kernel
/-- Cell 4 at j = 334: u = 19 + 334*32 = 10707, B = 6167314, arrivals 102/94. -/
theorem cell4_arrivals :
    iter 102 6167314 = 1 ∧ iter 94 55505825 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6167314 ↔ P 55505825 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 101, value 2. -/
theorem cell4_meet : iter 101 6167314 = iter 101 55505825 := by
  decide +kernel
/-- Cell 5 at j = 334: u = 3 + 334*64 = 21379, B = 12314386, arrivals 130/214. -/
theorem cell5_arrivals :
    iter 130 12314386 = 1 ∧ iter 214 110829473 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12314386 ↔ P 110829473 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 213, value 2. -/
theorem cell5_meet : iter 213 12314386 = iter 213 110829473 := by
  decide +kernel
/-- Cell 6 at j = 334: u = 99 + 334*128 = 42851, B = 24682258, arrivals 96/158. -/
theorem cell6_arrivals :
    iter 96 24682258 = 1 ∧ iter 158 222140321 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24682258 ↔ P 222140321 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 157, value 2. -/
theorem cell6_meet : iter 157 24682258 = iter 157 222140321 := by
  decide +kernel
/-- Cell 7 at j = 334: u = 35 + 334*256 = 85539, B = 49270546, arrivals 59/59. -/
theorem cell7_arrivals :
    iter 59 49270546 = 1 ∧ iter 59 443434913 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49270546 ↔ P 443434913 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 22, value 693650. -/
theorem cell7_meet : iter 22 49270546 = iter 22 443434913 := by
  decide +kernel
/-- Cell 8 at j = 334: u = 419 + 334*512 = 171427, B = 98742034, arrivals 114/114. -/
theorem cell8_arrivals :
    iter 114 98742034 = 1 ∧ iter 114 888678305 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98742034 ↔ P 888678305 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 11121023. -/
theorem cell8_meet : iter 19 98742034 = iter 19 888678305 := by
  decide +kernel
/-- Cell 9 at j = 334: u = 675 + 334*1024 = 342691, B = 197390098, arrivals 172/172. -/
theorem cell9_arrivals :
    iter 172 197390098 = 1 ∧ iter 172 1776510881 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197390098 ↔ P 1776510881 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 81, value 80396. -/
theorem cell9_meet : iter 81 197390098 = iter 81 1776510881 := by
  decide +kernel
/-- Cell 10 at j = 334: u = 163 + 334*2048 = 684195, B = 394096402, arrivals 154/162. -/
theorem cell10_arrivals :
    iter 154 394096402 = 1 ∧ iter 162 3546867617 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 394096402 ↔ P 3546867617 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 161, value 2. -/
theorem cell10_meet : iter 161 394096402 = iter 161 3546867617 := by
  decide +kernel
/-- Cell 11 at j = 334: u = 1187 + 334*4096 = 1369251, B = 788688658, arrivals 117/147. -/
theorem cell11_arrivals :
    iter 117 788688658 = 1 ∧ iter 147 7098197921 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 788688658 ↔ P 7098197921 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 146, value 2. -/
theorem cell11_meet : iter 146 788688658 = iter 146 7098197921 := by
  decide +kernel
/-- Cell 12 at j = 334: u = 7331 + 334*8192 = 2743459, B = 1580232466, arrivals 99/99. -/
theorem cell12_arrivals :
    iter 99 1580232466 = 1 ∧ iter 99 14222092193 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1580232466 ↔ P 14222092193 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 36, value 329960. -/
theorem cell12_meet : iter 36 1580232466 = iter 36 14222092193 := by
  decide +kernel
/-- Cell 13 at j = 334: u = 3235 + 334*16384 = 5475491, B = 3153882898, arrivals 133/165. -/
theorem cell13_arrivals :
    iter 133 3153882898 = 1 ∧ iter 165 28384946081 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3153882898 ↔ P 28384946081 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 164, value 2. -/
theorem cell13_meet : iter 164 3153882898 = iter 164 28384946081 := by
  decide +kernel
/-- Cell 14 at j = 334: u = 11427 + 334*32768 = 10955939, B = 6310620946, arrivals 158/134. -/
theorem cell14_arrivals :
    iter 158 6310620946 = 1 ∧ iter 134 56795588513 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6310620946 ↔ P 56795588513 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 157, value 2. -/
theorem cell14_meet : iter 157 6310620946 = iter 157 56795588513 := by
  decide +kernel
/-- Cell 16 at j = 334: u = 27811 + 334*131072 = 43805859, B = 25232174866, arrivals 122/122. -/
theorem cell16_arrivals :
    iter 122 25232174866 = 1 ∧ iter 122 227089573793 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25232174866 ↔ P 227089573793 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 112, value 11. -/
theorem cell16_meet : iter 112 25232174866 = iter 112 227089573793 := by
  decide +kernel
/-- Cell 17 at j = 334: u = 224419 + 334*262144 = 87780515, B = 50561576722, arrivals 142/207. -/
theorem cell17_arrivals :
    iter 142 50561576722 = 1 ∧ iter 207 455054190497 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50561576722 ↔ P 455054190497 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 50561576722 ≠ iter k 455054190497 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 334: u = 93347 + 334*524288 = 175205539, B = 100918390546, arrivals 227/227. -/
theorem cell18_arrivals :
    iter 227 100918390546 = 1 ∧ iter 227 908265514913 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100918390546 ↔ P 908265514913 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 149, value 776. -/
theorem cell18_meet : iter 149 100918390546 = iter 149 908265514913 := by
  decide +kernel
/-- Cell 28 at j = 334: u = 409824419 + 334*452984832 = 151706758307, B = 87383092784914, arrivals 213/297. -/
theorem cell28_arrivals :
    iter 213 87383092784914 = 1 ∧ iter 297 786447835064225 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87383092784914 ↔ P 786447835064225 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 296, value 2. -/
theorem cell28_meet : iter 296 87383092784914 = iter 296 786447835064225 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 334: [1, 2, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 770194 ≠ iter k 6931745 ∧
    iter k 1543186 ≠ iter k 13888673 ∧
    iter k 50561576722 ≠ iter k 455054190497 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ334
