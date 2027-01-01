set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2566.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2566, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2566 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2566.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2566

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










/-- Cell 0 at j = 2566: u = 0 + 2566*2 = 5132, B = 2956114, arrivals 120/158. -/
theorem cell0_arrivals :
    iter 120 2956114 = 1 ∧ iter 158 26605025 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2956114 ↔ P 26605025 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 157, value 2. -/
theorem cell0_meet : iter 157 2956114 = iter 157 26605025 := by
  decide +kernel
/-- Cell 1 at j = 2566: u = 1 + 2566*4 = 10265, B = 5912722, arrivals 159/140. -/
theorem cell1_arrivals :
    iter 159 5912722 = 1 ∧ iter 140 53214497 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5912722 ↔ P 53214497 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5912722 ≠ iter k 53214497 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2566: u = 7 + 2566*8 = 20535, B = 11828242, arrivals 98/133. -/
theorem cell2_arrivals :
    iter 98 11828242 = 1 ∧ iter 133 106454177 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11828242 ↔ P 106454177 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11828242 ≠ iter k 106454177 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2566: u = 11 + 2566*16 = 41067, B = 23654674, arrivals 115/85. -/
theorem cell3_arrivals :
    iter 115 23654674 = 1 ∧ iter 85 212892065 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23654674 ↔ P 212892065 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 114, value 2. -/
theorem cell3_meet : iter 114 23654674 = iter 114 212892065 := by
  decide +kernel
/-- Cell 4 at j = 2566: u = 19 + 2566*32 = 82131, B = 47307538, arrivals 116/132. -/
theorem cell4_arrivals :
    iter 116 47307538 = 1 ∧ iter 132 425767841 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47307538 ↔ P 425767841 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 131, value 2. -/
theorem cell4_meet : iter 131 47307538 = iter 131 425767841 := by
  decide +kernel
/-- Cell 5 at j = 2566: u = 3 + 2566*64 = 164227, B = 94594834, arrivals 125/144. -/
theorem cell5_arrivals :
    iter 125 94594834 = 1 ∧ iter 144 851353505 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94594834 ↔ P 851353505 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 94594834 ≠ iter k 851353505 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2566: u = 99 + 2566*128 = 328547, B = 189243154, arrivals 202/172. -/
theorem cell6_arrivals :
    iter 202 189243154 = 1 ∧ iter 172 1703188385 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189243154 ↔ P 1703188385 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 201, value 2. -/
theorem cell6_meet : iter 201 189243154 = iter 201 1703188385 := by
  decide +kernel
/-- Cell 7 at j = 2566: u = 35 + 2566*256 = 656931, B = 378392338, arrivals 173/81. -/
theorem cell7_arrivals :
    iter 173 378392338 = 1 ∧ iter 81 3405531041 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 378392338 ↔ P 3405531041 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 172, value 2. -/
theorem cell7_meet : iter 172 378392338 = iter 172 3405531041 := by
  decide +kernel
/-- Cell 8 at j = 2566: u = 419 + 2566*512 = 1314211, B = 756985618, arrivals 166/120. -/
theorem cell8_arrivals :
    iter 166 756985618 = 1 ∧ iter 120 6812870561 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 756985618 ↔ P 6812870561 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 165, value 2. -/
theorem cell8_meet : iter 165 756985618 = iter 165 6812870561 := by
  decide +kernel
/-- Cell 9 at j = 2566: u = 675 + 2566*1024 = 2628259, B = 1513877266, arrivals 205/213. -/
theorem cell9_arrivals :
    iter 205 1513877266 = 1 ∧ iter 213 13624895393 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1513877266 ↔ P 13624895393 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 212, value 2. -/
theorem cell9_meet : iter 212 1513877266 = iter 212 13624895393 := by
  decide +kernel
/-- Cell 10 at j = 2566: u = 163 + 2566*2048 = 5255331, B = 3027070738, arrivals 149/168. -/
theorem cell10_arrivals :
    iter 149 3027070738 = 1 ∧ iter 168 27243636641 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3027070738 ↔ P 27243636641 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3027070738 ≠ iter k 27243636641 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2566: u = 1187 + 2566*4096 = 10511523, B = 6054637330, arrivals 196/280. -/
theorem cell11_arrivals :
    iter 196 6054637330 = 1 ∧ iter 280 54491735969 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6054637330 ↔ P 54491735969 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 279, value 2. -/
theorem cell11_meet : iter 279 6054637330 = iter 279 54491735969 := by
  decide +kernel
/-- Cell 12 at j = 2566: u = 7331 + 2566*8192 = 21028003, B = 12112129810, arrivals 143/178. -/
theorem cell12_arrivals :
    iter 143 12112129810 = 1 ∧ iter 178 109009168289 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12112129810 ↔ P 109009168289 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12112129810 ≠ iter k 109009168289 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2566: u = 3235 + 2566*16384 = 42044579, B = 24217677586, arrivals 217/179. -/
theorem cell13_arrivals :
    iter 217 24217677586 = 1 ∧ iter 179 217959098273 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24217677586 ↔ P 217959098273 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 216, value 2. -/
theorem cell13_meet : iter 216 24217677586 = iter 216 217959098273 := by
  decide +kernel
/-- Cell 14 at j = 2566: u = 11427 + 2566*32768 = 84094115, B = 48438210322, arrivals 199/180. -/
theorem cell14_arrivals :
    iter 199 48438210322 = 1 ∧ iter 180 435943892897 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48438210322 ↔ P 435943892897 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 48438210322 ≠ iter k 435943892897 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2566: u = 27811 + 2566*131072 = 336358563, B = 193742532370, arrivals 136/196. -/
theorem cell16_arrivals :
    iter 136 193742532370 = 1 ∧ iter 196 1743682791329 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193742532370 ↔ P 1743682791329 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 195, value 2. -/
theorem cell16_meet : iter 195 193742532370 = iter 195 1743682791329 := by
  decide +kernel
/-- Cell 17 at j = 2566: u = 224419 + 2566*262144 = 672885923, B = 387582291730, arrivals 137/183. -/
theorem cell17_arrivals :
    iter 137 387582291730 = 1 ∧ iter 183 3488240625569 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 387582291730 ↔ P 3488240625569 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 182, value 2. -/
theorem cell17_meet : iter 182 387582291730 = iter 182 3488240625569 := by
  decide +kernel
/-- Cell 18 at j = 2566: u = 93347 + 2566*524288 = 1345416355, B = 774959820562, arrivals 184/176. -/
theorem cell18_arrivals :
    iter 184 774959820562 = 1 ∧ iter 176 6974638385057 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 774959820562 ↔ P 6974638385057 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 183, value 2. -/
theorem cell18_meet : iter 183 774959820562 = iter 183 6974638385057 := by
  decide +kernel
/-- Cell 28 at j = 2566: u = 409824419 + 2566*452984832 = 1162768903331, B = 669754888318738, arrivals 292/330. -/
theorem cell28_arrivals :
    iter 292 669754888318738 = 1 ∧ iter 330 6027793994868641 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 669754888318738 ↔ P 6027793994868641 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 329, value 2. -/
theorem cell28_meet : iter 329 669754888318738 = iter 329 6027793994868641 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2566: [1, 2, 5, 10, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5912722 ≠ iter k 53214497 ∧
    iter k 11828242 ≠ iter k 106454177 ∧
    iter k 94594834 ≠ iter k 851353505 ∧
    iter k 3027070738 ≠ iter k 27243636641 ∧
    iter k 12112129810 ≠ iter k 109009168289 ∧
    iter k 48438210322 ≠ iter k 435943892897 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2566
