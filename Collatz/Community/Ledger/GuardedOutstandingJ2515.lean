set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2515.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2515, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2515 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2515.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2515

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










/-- Cell 0 at j = 2515: u = 0 + 2515*2 = 5030, B = 2897362, arrivals 120/120. -/
theorem cell0_arrivals :
    iter 120 2897362 = 1 ∧ iter 120 26076257 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2897362 ↔ P 26076257 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 32, value 261353. -/
theorem cell0_meet : iter 32 2897362 = iter 32 26076257 := by
  decide +kernel
/-- Cell 1 at j = 2515: u = 1 + 2515*4 = 10061, B = 5795218, arrivals 148/102. -/
theorem cell1_arrivals :
    iter 148 5795218 = 1 ∧ iter 102 52156961 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5795218 ↔ P 52156961 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 147, value 2. -/
theorem cell1_meet : iter 147 5795218 = iter 147 52156961 := by
  decide +kernel
/-- Cell 2 at j = 2515: u = 7 + 2515*8 = 20127, B = 11593234, arrivals 57/122. -/
theorem cell2_arrivals :
    iter 57 11593234 = 1 ∧ iter 122 104339105 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11593234 ↔ P 104339105 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11593234 ≠ iter k 104339105 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2515: u = 11 + 2515*16 = 40251, B = 23184658, arrivals 150/85. -/
theorem cell3_arrivals :
    iter 150 23184658 = 1 ∧ iter 85 208661921 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23184658 ↔ P 208661921 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23184658 ≠ iter k 208661921 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2515: u = 19 + 2515*32 = 80499, B = 46367506, arrivals 151/124. -/
theorem cell4_arrivals :
    iter 151 46367506 = 1 ∧ iter 124 417307553 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46367506 ↔ P 417307553 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 46367506 ≠ iter k 417307553 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2515: u = 3 + 2515*64 = 160963, B = 92714770, arrivals 87/125. -/
theorem cell5_arrivals :
    iter 87 92714770 = 1 ∧ iter 125 834432929 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92714770 ↔ P 834432929 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 124, value 2. -/
theorem cell5_meet : iter 124 92714770 = iter 124 834432929 := by
  decide +kernel
/-- Cell 6 at j = 2515: u = 99 + 2515*128 = 322019, B = 185483026, arrivals 145/145. -/
theorem cell6_arrivals :
    iter 145 185483026 = 1 ∧ iter 145 1669347233 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185483026 ↔ P 1669347233 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 62, value 8282. -/
theorem cell6_meet : iter 62 185483026 = iter 62 1669347233 := by
  decide +kernel
/-- Cell 7 at j = 2515: u = 35 + 2515*256 = 643875, B = 370872082, arrivals 138/138. -/
theorem cell7_arrivals :
    iter 138 370872082 = 1 ∧ iter 138 3337848737 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 370872082 ↔ P 3337848737 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 125310665. -/
theorem cell7_meet : iter 19 370872082 = iter 19 3337848737 := by
  decide +kernel
/-- Cell 8 at j = 2515: u = 419 + 2515*512 = 1288099, B = 741945106, arrivals 166/128. -/
theorem cell8_arrivals :
    iter 166 741945106 = 1 ∧ iter 128 6677505953 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 741945106 ↔ P 6677505953 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 165, value 2. -/
theorem cell8_meet : iter 165 741945106 = iter 165 6677505953 := by
  decide +kernel
/-- Cell 9 at j = 2515: u = 675 + 2515*1024 = 2576035, B = 1483796242, arrivals 91/140. -/
theorem cell9_arrivals :
    iter 91 1483796242 = 1 ∧ iter 140 13354166177 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1483796242 ↔ P 13354166177 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1483796242 ≠ iter k 13354166177 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2515: u = 163 + 2515*2048 = 5150883, B = 2966908690, arrivals 149/179. -/
theorem cell10_arrivals :
    iter 149 2966908690 = 1 ∧ iter 179 26702178209 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2966908690 ↔ P 26702178209 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 178, value 2. -/
theorem cell10_meet : iter 178 2966908690 = iter 178 26702178209 := by
  decide +kernel
/-- Cell 11 at j = 2515: u = 1187 + 2515*4096 = 10302627, B = 5934313234, arrivals 158/161. -/
theorem cell11_arrivals :
    iter 158 5934313234 = 1 ∧ iter 161 53408819105 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5934313234 ↔ P 53408819105 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5934313234 ≠ iter k 53408819105 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2515: u = 7331 + 2515*8192 = 20610211, B = 11871481618, arrivals 132/132. -/
theorem cell12_arrivals :
    iter 132 11871481618 = 1 ∧ iter 132 106843334561 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11871481618 ↔ P 106843334561 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 117, value 38. -/
theorem cell12_meet : iter 117 11871481618 = iter 117 106843334561 := by
  decide +kernel
/-- Cell 13 at j = 2515: u = 3235 + 2515*16384 = 41208995, B = 23736381202, arrivals 133/182. -/
theorem cell13_arrivals :
    iter 133 23736381202 = 1 ∧ iter 182 213627430817 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23736381202 ↔ P 213627430817 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23736381202 ≠ iter k 213627430817 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2515: u = 11427 + 2515*32768 = 82422947, B = 47475617554, arrivals 161/172. -/
theorem cell14_arrivals :
    iter 161 47475617554 = 1 ∧ iter 172 427280557985 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47475617554 ↔ P 427280557985 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 47475617554 ≠ iter k 427280557985 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2515: u = 27811 + 2515*131072 = 329673891, B = 189892161298, arrivals 136/136. -/
theorem cell16_arrivals :
    iter 136 189892161298 = 1 ∧ iter 136 1709029451681 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189892161298 ↔ P 1709029451681 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 845872166. -/
theorem cell16_meet : iter 30 189892161298 = iter 30 1709029451681 := by
  decide +kernel
/-- Cell 17 at j = 2515: u = 224419 + 2515*262144 = 659516579, B = 379881549586, arrivals 175/167. -/
theorem cell17_arrivals :
    iter 175 379881549586 = 1 ∧ iter 167 3418933946273 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 379881549586 ↔ P 3418933946273 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 174, value 2. -/
theorem cell17_meet : iter 174 379881549586 = iter 174 3418933946273 := by
  decide +kernel
/-- Cell 18 at j = 2515: u = 93347 + 2515*524288 = 1318677667, B = 759558336274, arrivals 165/187. -/
theorem cell18_arrivals :
    iter 165 759558336274 = 1 ∧ iter 187 6836025026465 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 759558336274 ↔ P 6836025026465 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 186, value 2. -/
theorem cell18_meet : iter 186 759558336274 = iter 186 6836025026465 := by
  decide +kernel
/-- Cell 28 at j = 2515: u = 409824419 + 2515*452984832 = 1139666676899, B = 656448005893906, arrivals 284/265. -/
theorem cell28_arrivals :
    iter 284 656448005893906 = 1 ∧ iter 265 5908032053045153 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 656448005893906 ↔ P 5908032053045153 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 656448005893906 ≠ iter k 5908032053045153 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2515: [2, 3, 4, 9, 11, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11593234 ≠ iter k 104339105 ∧
    iter k 23184658 ≠ iter k 208661921 ∧
    iter k 46367506 ≠ iter k 417307553 ∧
    iter k 1483796242 ≠ iter k 13354166177 ∧
    iter k 5934313234 ≠ iter k 53408819105 ∧
    iter k 23736381202 ≠ iter k 213627430817 ∧
    iter k 47475617554 ≠ iter k 427280557985 ∧
    iter k 656448005893906 ≠ iter k 5908032053045153 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2515
