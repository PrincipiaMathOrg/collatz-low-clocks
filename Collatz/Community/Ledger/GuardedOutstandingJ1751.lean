set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1751.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1751, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1751 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1751.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1751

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










/-- Cell 0 at j = 1751: u = 0 + 1751*2 = 3502, B = 2017234, arrivals 83/83. -/
theorem cell0_arrivals :
    iter 83 2017234 = 1 ∧ iter 83 18155105 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2017234 ↔ P 18155105 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 18, value 454391. -/
theorem cell0_meet : iter 18 2017234 = iter 18 18155105 := by
  decide +kernel
/-- Cell 1 at j = 1751: u = 1 + 1751*4 = 7005, B = 4034962, arrivals 76/122. -/
theorem cell1_arrivals :
    iter 76 4034962 = 1 ∧ iter 122 36314657 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4034962 ↔ P 36314657 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 121, value 2. -/
theorem cell1_meet : iter 121 4034962 = iter 121 36314657 := by
  decide +kernel
/-- Cell 2 at j = 1751: u = 7 + 1751*8 = 14015, B = 8072722, arrivals 85/93. -/
theorem cell2_arrivals :
    iter 85 8072722 = 1 ∧ iter 93 72654497 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8072722 ↔ P 72654497 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 92, value 2. -/
theorem cell2_meet : iter 92 8072722 = iter 92 72654497 := by
  decide +kernel
/-- Cell 3 at j = 1751: u = 11 + 1751*16 = 28027, B = 16143634, arrivals 132/132. -/
theorem cell3_arrivals :
    iter 132 16143634 = 1 ∧ iter 132 145292705 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16143634 ↔ P 145292705 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 45, value 1166285. -/
theorem cell3_meet : iter 45 16143634 = iter 45 145292705 := by
  decide +kernel
/-- Cell 4 at j = 1751: u = 19 + 1751*32 = 56051, B = 32285458, arrivals 152/95. -/
theorem cell4_arrivals :
    iter 152 32285458 = 1 ∧ iter 95 290569121 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32285458 ↔ P 290569121 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 32285458 ≠ iter k 290569121 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1751: u = 3 + 1751*64 = 112067, B = 64550674, arrivals 115/237. -/
theorem cell5_arrivals :
    iter 115 64550674 = 1 ∧ iter 237 580956065 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64550674 ↔ P 580956065 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 236, value 2. -/
theorem cell5_meet : iter 236 64550674 = iter 236 580956065 := by
  decide +kernel
/-- Cell 6 at j = 1751: u = 99 + 1751*128 = 224227, B = 129154834, arrivals 181/100. -/
theorem cell6_arrivals :
    iter 181 129154834 = 1 ∧ iter 100 1162393505 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129154834 ↔ P 1162393505 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 129154834 ≠ iter k 1162393505 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1751: u = 35 + 1751*256 = 448291, B = 258215698, arrivals 136/166. -/
theorem cell7_arrivals :
    iter 136 258215698 = 1 ∧ iter 166 2323941281 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258215698 ↔ P 2323941281 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 165, value 2. -/
theorem cell7_meet : iter 165 258215698 = iter 165 2323941281 := by
  decide +kernel
/-- Cell 8 at j = 1751: u = 419 + 1751*512 = 896931, B = 516632338, arrivals 137/151. -/
theorem cell8_arrivals :
    iter 137 516632338 = 1 ∧ iter 151 4649691041 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 516632338 ↔ P 4649691041 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 150, value 2. -/
theorem cell8_meet : iter 150 516632338 = iter 150 4649691041 := by
  decide +kernel
/-- Cell 9 at j = 1751: u = 675 + 1751*1024 = 1793699, B = 1033170706, arrivals 157/157. -/
theorem cell9_arrivals :
    iter 157 1033170706 = 1 ∧ iter 157 9298536353 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1033170706 ↔ P 9298536353 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 6136328. -/
theorem cell9_meet : iter 28 1033170706 = iter 28 9298536353 := by
  decide +kernel
/-- Cell 10 at j = 1751: u = 163 + 1751*2048 = 3586211, B = 2065657618, arrivals 139/93. -/
theorem cell10_arrivals :
    iter 139 2065657618 = 1 ∧ iter 93 18590918561 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2065657618 ↔ P 18590918561 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 138, value 2. -/
theorem cell10_meet : iter 138 2065657618 = iter 138 18590918561 := by
  decide +kernel
/-- Cell 11 at j = 1751: u = 1187 + 1751*4096 = 7173283, B = 4131811090, arrivals 102/170. -/
theorem cell11_arrivals :
    iter 102 4131811090 = 1 ∧ iter 170 37186299809 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4131811090 ↔ P 37186299809 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 169, value 2. -/
theorem cell11_meet : iter 169 4131811090 = iter 169 37186299809 := by
  decide +kernel
/-- Cell 12 at j = 1751: u = 7331 + 1751*8192 = 14351523, B = 8266477330, arrivals 103/155. -/
theorem cell12_arrivals :
    iter 103 8266477330 = 1 ∧ iter 155 74398295969 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8266477330 ↔ P 74398295969 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 154, value 2. -/
theorem cell12_meet : iter 154 8266477330 = iter 154 74398295969 := by
  decide +kernel
/-- Cell 13 at j = 1751: u = 3235 + 1751*16384 = 28691619, B = 16526372626, arrivals 226/134. -/
theorem cell13_arrivals :
    iter 226 16526372626 = 1 ∧ iter 134 148737353633 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16526372626 ↔ P 148737353633 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 225, value 2. -/
theorem cell13_meet : iter 225 16526372626 = iter 225 148737353633 := by
  decide +kernel
/-- Cell 14 at j = 1751: u = 11427 + 1751*32768 = 57388195, B = 33055600402, arrivals 154/154. -/
theorem cell14_arrivals :
    iter 154 33055600402 = 1 ∧ iter 154 297500403617 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33055600402 ↔ P 297500403617 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 41, value 52413158. -/
theorem cell14_meet : iter 41 33055600402 = iter 41 297500403617 := by
  decide +kernel
/-- Cell 16 at j = 1751: u = 27811 + 1751*131072 = 229534883, B = 132212092690, arrivals 137/137. -/
theorem cell16_arrivals :
    iter 137 132212092690 = 1 ∧ iter 137 1189908834209 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132212092690 ↔ P 1189908834209 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 110, value 5924. -/
theorem cell16_meet : iter 110 132212092690 = iter 110 1189908834209 := by
  decide +kernel
/-- Cell 17 at j = 1751: u = 224419 + 1751*262144 = 459238563, B = 264521412370, arrivals 260/260. -/
theorem cell17_arrivals :
    iter 260 264521412370 = 1 ∧ iter 260 2380692711329 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264521412370 ↔ P 2380692711329 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 119, value 4099898. -/
theorem cell17_meet : iter 119 264521412370 = iter 119 2380692711329 := by
  decide +kernel
/-- Cell 18 at j = 1751: u = 93347 + 1751*524288 = 918121635, B = 528838061842, arrivals 147/147. -/
theorem cell18_arrivals :
    iter 147 528838061842 = 1 ∧ iter 147 4759542556577 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 528838061842 ↔ P 4759542556577 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 102, value 2774. -/
theorem cell18_meet : iter 102 528838061842 = iter 102 4759542556577 := by
  decide +kernel
/-- Cell 28 at j = 1751: u = 409824419 + 1751*452984832 = 793586265251, B = 457105688784658, arrivals 144/144. -/
theorem cell28_arrivals :
    iter 144 457105688784658 = 1 ∧ iter 144 4113951199061921 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 457105688784658 ↔ P 4113951199061921 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 107376223529. -/
theorem cell28_meet : iter 39 457105688784658 = iter 39 4113951199061921 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 1751: [4, 6]. -/
theorem never_meet_cells (k : Nat) :
    iter k 32285458 ≠ iter k 290569121 ∧
    iter k 129154834 ≠ iter k 1162393505 :=
  ⟨cell4_never_meet k, cell6_never_meet k⟩

end GuardedOutstandingJ1751
