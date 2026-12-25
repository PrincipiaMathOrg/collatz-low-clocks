set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1183.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1183, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1183 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1183.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1183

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










/-- Cell 0 at j = 1183: u = 0 + 1183*2 = 2366, B = 1362898, arrivals 92/92. -/
theorem cell0_arrivals :
    iter 92 1362898 = 1 ∧ iter 92 12266081 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1362898 ↔ P 12266081 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 28, value 218558. -/
theorem cell0_meet : iter 28 1362898 = iter 28 12266081 := by
  decide +kernel
/-- Cell 1 at j = 1183: u = 1 + 1183*4 = 4733, B = 2726290, arrivals 74/104. -/
theorem cell1_arrivals :
    iter 74 2726290 = 1 ∧ iter 104 24536609 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2726290 ↔ P 24536609 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 103, value 2. -/
theorem cell1_meet : iter 103 2726290 = iter 103 24536609 := by
  decide +kernel
/-- Cell 2 at j = 1183: u = 7 + 1183*8 = 9471, B = 5455378, arrivals 113/78. -/
theorem cell2_arrivals :
    iter 113 5455378 = 1 ∧ iter 78 49098401 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5455378 ↔ P 49098401 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5455378 ≠ iter k 49098401 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1183: u = 11 + 1183*16 = 18939, B = 10908946, arrivals 79/76. -/
theorem cell3_arrivals :
    iter 79 10908946 = 1 ∧ iter 76 98180513 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10908946 ↔ P 98180513 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10908946 ≠ iter k 98180513 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1183: u = 19 + 1183*32 = 37875, B = 21816082, arrivals 80/129. -/
theorem cell4_arrivals :
    iter 80 21816082 = 1 ∧ iter 129 196344737 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21816082 ↔ P 196344737 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 21816082 ≠ iter k 196344737 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1183: u = 3 + 1183*64 = 75715, B = 43611922, arrivals 192/192. -/
theorem cell5_arrivals :
    iter 192 43611922 = 1 ∧ iter 192 392507297 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43611922 ↔ P 392507297 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 31, value 2622629. -/
theorem cell5_meet : iter 31 43611922 = iter 31 392507297 := by
  decide +kernel
/-- Cell 6 at j = 1183: u = 99 + 1183*128 = 151523, B = 87277330, arrivals 128/82. -/
theorem cell6_arrivals :
    iter 128 87277330 = 1 ∧ iter 82 785495969 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87277330 ↔ P 785495969 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 127, value 2. -/
theorem cell6_meet : iter 127 87277330 = iter 127 785495969 := by
  decide +kernel
/-- Cell 7 at j = 1183: u = 35 + 1183*256 = 302883, B = 174460690, arrivals 216/216. -/
theorem cell7_arrivals :
    iter 216 174460690 = 1 ∧ iter 216 1570146209 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174460690 ↔ P 1570146209 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 39297980. -/
theorem cell7_meet : iter 18 174460690 = iter 18 1570146209 := by
  decide +kernel
/-- Cell 8 at j = 1183: u = 419 + 1183*512 = 606115, B = 349122322, arrivals 133/157. -/
theorem cell8_arrivals :
    iter 133 349122322 = 1 ∧ iter 157 3142100897 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 349122322 ↔ P 3142100897 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 156, value 2. -/
theorem cell8_meet : iter 156 349122322 = iter 156 3142100897 := by
  decide +kernel
/-- Cell 9 at j = 1183: u = 675 + 1183*1024 = 1212067, B = 698150674, arrivals 112/85. -/
theorem cell9_arrivals :
    iter 112 698150674 = 1 ∧ iter 85 6283356065 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 698150674 ↔ P 6283356065 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 698150674 ≠ iter k 6283356065 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1183: u = 163 + 1183*2048 = 2422947, B = 1395617554, arrivals 102/219. -/
theorem cell10_arrivals :
    iter 102 1395617554 = 1 ∧ iter 219 12560557985 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1395617554 ↔ P 12560557985 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1395617554 ≠ iter k 12560557985 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1183: u = 1187 + 1183*4096 = 4846755, B = 2791730962, arrivals 114/141. -/
theorem cell11_arrivals :
    iter 114 2791730962 = 1 ∧ iter 141 25125578657 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2791730962 ↔ P 25125578657 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2791730962 ≠ iter k 25125578657 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1183: u = 7331 + 1183*8192 = 9698467, B = 5586317074, arrivals 123/221. -/
theorem cell12_arrivals :
    iter 123 5586317074 = 1 ∧ iter 221 50276853665 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5586317074 ↔ P 50276853665 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 220, value 2. -/
theorem cell12_meet : iter 220 5586317074 = iter 220 50276853665 := by
  decide +kernel
/-- Cell 13 at j = 1183: u = 3235 + 1183*16384 = 19385507, B = 11166052114, arrivals 200/162. -/
theorem cell13_arrivals :
    iter 200 11166052114 = 1 ∧ iter 162 100494469025 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11166052114 ↔ P 100494469025 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 199, value 2. -/
theorem cell13_meet : iter 199 11166052114 = iter 199 100494469025 := by
  decide +kernel
/-- Cell 14 at j = 1183: u = 11427 + 1183*32768 = 38775971, B = 22334959378, arrivals 117/220. -/
theorem cell14_arrivals :
    iter 117 22334959378 = 1 ∧ iter 220 201014634401 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22334959378 ↔ P 201014634401 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 22334959378 ≠ iter k 201014634401 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1183: u = 27811 + 1183*131072 = 155085987, B = 89329528594, arrivals 108/230. -/
theorem cell16_arrivals :
    iter 108 89329528594 = 1 ∧ iter 230 803965757345 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89329528594 ↔ P 803965757345 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 229, value 2. -/
theorem cell16_meet : iter 229 89329528594 = iter 229 803965757345 := by
  decide +kernel
/-- Cell 17 at j = 1183: u = 224419 + 1183*262144 = 310340771, B = 178756284178, arrivals 128/231. -/
theorem cell17_arrivals :
    iter 128 178756284178 = 1 ∧ iter 231 1608806557601 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178756284178 ↔ P 1608806557601 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 178756284178 ≠ iter k 1608806557601 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1183: u = 93347 + 1183*524288 = 620326051, B = 357307805458, arrivals 121/224. -/
theorem cell18_arrivals :
    iter 121 357307805458 = 1 ∧ iter 224 3215770249121 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 357307805458 ↔ P 3215770249121 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 357307805458 ≠ iter k 3215770249121 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1183: u = 409824419 + 1183*452984832 = 536290880675, B = 308903547268882, arrivals 321/134. -/
theorem cell28_arrivals :
    iter 321 308903547268882 = 1 ∧ iter 134 2780131925419937 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308903547268882 ↔ P 2780131925419937 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 308903547268882 ≠ iter k 2780131925419937 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 1183: [2, 3, 4, 9, 10, 11, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5455378 ≠ iter k 49098401 ∧
    iter k 10908946 ≠ iter k 98180513 ∧
    iter k 21816082 ≠ iter k 196344737 ∧
    iter k 698150674 ≠ iter k 6283356065 ∧
    iter k 1395617554 ≠ iter k 12560557985 ∧
    iter k 2791730962 ≠ iter k 25125578657 ∧
    iter k 22334959378 ≠ iter k 201014634401 ∧
    iter k 178756284178 ≠ iter k 1608806557601 ∧
    iter k 357307805458 ≠ iter k 3215770249121 ∧
    iter k 308903547268882 ≠ iter k 2780131925419937 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1183
