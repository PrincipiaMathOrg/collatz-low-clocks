set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 618.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 618, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 618 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 618.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ618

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










/-- Cell 0 at j = 618: u = 0 + 618*2 = 1236, B = 712018, arrivals 156/102. -/
theorem cell0_arrivals :
    iter 156 712018 = 1 ∧ iter 102 6408161 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 712018 ↔ P 6408161 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 155, value 2. -/
theorem cell0_meet : iter 155 712018 = iter 155 6408161 := by
  decide +kernel
/-- Cell 1 at j = 618: u = 1 + 618*4 = 2473, B = 1424530, arrivals 84/68. -/
theorem cell1_arrivals :
    iter 84 1424530 = 1 ∧ iter 68 12820769 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1424530 ↔ P 12820769 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 83, value 2. -/
theorem cell1_meet : iter 83 1424530 = iter 83 12820769 := by
  decide +kernel
/-- Cell 2 at j = 618: u = 7 + 618*8 = 4951, B = 2851858, arrivals 85/177. -/
theorem cell2_arrivals :
    iter 85 2851858 = 1 ∧ iter 177 25666721 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2851858 ↔ P 25666721 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 176, value 2. -/
theorem cell2_meet : iter 176 2851858 = iter 176 25666721 := by
  decide +kernel
/-- Cell 3 at j = 618: u = 11 + 618*16 = 9899, B = 5701906, arrivals 159/140. -/
theorem cell3_arrivals :
    iter 159 5701906 = 1 ∧ iter 140 51317153 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5701906 ↔ P 51317153 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5701906 ≠ iter k 51317153 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 618: u = 19 + 618*32 = 19795, B = 11402002, arrivals 57/152. -/
theorem cell4_arrivals :
    iter 57 11402002 = 1 ∧ iter 152 102618017 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11402002 ↔ P 102618017 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 11402002 ≠ iter k 102618017 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 618: u = 3 + 618*64 = 39555, B = 22783762, arrivals 72/161. -/
theorem cell5_arrivals :
    iter 72 22783762 = 1 ∧ iter 161 205053857 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22783762 ↔ P 205053857 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 22783762 ≠ iter k 205053857 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 618: u = 99 + 618*128 = 79203, B = 45621010, arrivals 170/170. -/
theorem cell6_arrivals :
    iter 170 45621010 = 1 ∧ iter 170 410589089 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45621010 ↔ P 410589089 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 19508951. -/
theorem cell6_meet : iter 25 45621010 = iter 25 410589089 := by
  decide +kernel
/-- Cell 7 at j = 618: u = 35 + 618*256 = 158243, B = 91148050, arrivals 136/74. -/
theorem cell7_arrivals :
    iter 136 91148050 = 1 ∧ iter 74 820332449 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91148050 ↔ P 820332449 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 135, value 2. -/
theorem cell7_meet : iter 135 91148050 = iter 135 820332449 := by
  decide +kernel
/-- Cell 8 at j = 618: u = 419 + 618*512 = 316835, B = 182497042, arrivals 248/248. -/
theorem cell8_arrivals :
    iter 248 182497042 = 1 ∧ iter 248 1642473377 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182497042 ↔ P 1642473377 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 46246727. -/
theorem cell8_meet : iter 21 182497042 = iter 21 1642473377 := by
  decide +kernel
/-- Cell 9 at j = 618: u = 675 + 618*1024 = 633507, B = 364900114, arrivals 65/127. -/
theorem cell9_arrivals :
    iter 65 364900114 = 1 ∧ iter 127 3284101025 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 364900114 ↔ P 3284101025 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 126, value 2. -/
theorem cell9_meet : iter 126 364900114 = iter 126 3284101025 := by
  decide +kernel
/-- Cell 10 at j = 618: u = 163 + 618*2048 = 1265827, B = 729116434, arrivals 166/193. -/
theorem cell10_arrivals :
    iter 166 729116434 = 1 ∧ iter 193 6562047905 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 729116434 ↔ P 6562047905 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 729116434 ≠ iter k 6562047905 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 618: u = 1187 + 618*4096 = 2532515, B = 1458728722, arrivals 132/132. -/
theorem cell11_arrivals :
    iter 132 1458728722 = 1 ∧ iter 132 13128558497 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1458728722 ↔ P 13128558497 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 38, value 6167918. -/
theorem cell11_meet : iter 38 1458728722 = iter 38 13128558497 := by
  decide +kernel
/-- Cell 12 at j = 618: u = 7331 + 618*8192 = 5069987, B = 2920312594, arrivals 111/149. -/
theorem cell12_arrivals :
    iter 111 2920312594 = 1 ∧ iter 149 26282813345 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2920312594 ↔ P 26282813345 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 148, value 2. -/
theorem cell12_meet : iter 148 2920312594 = iter 148 26282813345 := by
  decide +kernel
/-- Cell 13 at j = 618: u = 3235 + 618*16384 = 10128547, B = 5834043154, arrivals 142/142. -/
theorem cell13_arrivals :
    iter 142 5834043154 = 1 ∧ iter 142 52506388385 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5834043154 ↔ P 52506388385 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 64, value 65117. -/
theorem cell13_meet : iter 64 5834043154 = iter 64 52506388385 := by
  decide +kernel
/-- Cell 14 at j = 618: u = 11427 + 618*32768 = 20262051, B = 11670941458, arrivals 113/135. -/
theorem cell14_arrivals :
    iter 113 11670941458 = 1 ∧ iter 135 105038473121 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11670941458 ↔ P 105038473121 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 134, value 2. -/
theorem cell14_meet : iter 134 11670941458 = iter 134 105038473121 := by
  decide +kernel
/-- Cell 16 at j = 618: u = 27811 + 618*131072 = 81030307, B = 46673456914, arrivals 145/210. -/
theorem cell16_arrivals :
    iter 145 46673456914 = 1 ∧ iter 210 420061112225 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46673456914 ↔ P 420061112225 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 46673456914 ≠ iter k 420061112225 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 618: u = 224419 + 618*262144 = 162229411, B = 93444140818, arrivals 73/135. -/
theorem cell17_arrivals :
    iter 73 93444140818 = 1 ∧ iter 135 840997267361 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93444140818 ↔ P 840997267361 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 134, value 2. -/
theorem cell17_meet : iter 134 93444140818 = iter 134 840997267361 := by
  decide +kernel
/-- Cell 18 at j = 618: u = 93347 + 618*524288 = 324103331, B = 186683518738, arrivals 155/166. -/
theorem cell18_arrivals :
    iter 155 186683518738 = 1 ∧ iter 166 1680151668641 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186683518738 ↔ P 1680151668641 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 186683518738 ≠ iter k 1680151668641 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 618: u = 409824419 + 618*452984832 = 280354450595, B = 161484163542802, arrivals 282/282. -/
theorem cell28_arrivals :
    iter 282 161484163542802 = 1 ∧ iter 282 1453357471885217 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161484163542802 ↔ P 1453357471885217 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 276, value 20. -/
theorem cell28_meet : iter 276 161484163542802 = iter 276 1453357471885217 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 618: [3, 4, 5, 10, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5701906 ≠ iter k 51317153 ∧
    iter k 11402002 ≠ iter k 102618017 ∧
    iter k 22783762 ≠ iter k 205053857 ∧
    iter k 729116434 ≠ iter k 6562047905 ∧
    iter k 46673456914 ≠ iter k 420061112225 ∧
    iter k 186683518738 ≠ iter k 1680151668641 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ618
