set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2635.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2635, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2635 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2635.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2635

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










/-- Cell 0 at j = 2635: u = 0 + 2635*2 = 5270, B = 3035602, arrivals 90/147. -/
theorem cell0_arrivals :
    iter 90 3035602 = 1 ∧ iter 147 27320417 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3035602 ↔ P 27320417 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3035602 ≠ iter k 27320417 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2635: u = 1 + 2635*4 = 10541, B = 6071698, arrivals 91/129. -/
theorem cell1_arrivals :
    iter 91 6071698 = 1 ∧ iter 129 54645281 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6071698 ↔ P 54645281 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 128, value 2. -/
theorem cell1_meet : iter 128 6071698 = iter 128 54645281 := by
  decide +kernel
/-- Cell 2 at j = 2635: u = 7 + 2635*8 = 21087, B = 12146194, arrivals 92/92. -/
theorem cell2_arrivals :
    iter 92 12146194 = 1 ∧ iter 92 109315745 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12146194 ↔ P 109315745 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 34, value 273908. -/
theorem cell2_meet : iter 34 12146194 = iter 34 109315745 := by
  decide +kernel
/-- Cell 3 at j = 2635: u = 11 + 2635*16 = 42171, B = 24290578, arrivals 161/142. -/
theorem cell3_arrivals :
    iter 161 24290578 = 1 ∧ iter 142 218615201 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24290578 ↔ P 218615201 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24290578 ≠ iter k 218615201 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2635: u = 19 + 2635*32 = 84339, B = 48579346, arrivals 78/162. -/
theorem cell4_arrivals :
    iter 78 48579346 = 1 ∧ iter 162 437214113 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48579346 ↔ P 437214113 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 161, value 2. -/
theorem cell4_meet : iter 161 48579346 = iter 161 437214113 := by
  decide +kernel
/-- Cell 5 at j = 2635: u = 3 + 2635*64 = 168643, B = 97138450, arrivals 163/79. -/
theorem cell5_arrivals :
    iter 163 97138450 = 1 ∧ iter 79 874246049 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97138450 ↔ P 874246049 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 162, value 2. -/
theorem cell5_meet : iter 162 97138450 = iter 162 874246049 := by
  decide +kernel
/-- Cell 6 at j = 2635: u = 99 + 2635*128 = 337379, B = 194330386, arrivals 137/80. -/
theorem cell6_arrivals :
    iter 137 194330386 = 1 ∧ iter 80 1748973473 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194330386 ↔ P 1748973473 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 194330386 ≠ iter k 1748973473 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2635: u = 35 + 2635*256 = 674595, B = 388566802, arrivals 276/81. -/
theorem cell7_arrivals :
    iter 276 388566802 = 1 ∧ iter 81 3497101217 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 388566802 ↔ P 3497101217 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 388566802 ≠ iter k 3497101217 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2635: u = 419 + 2635*512 = 1349539, B = 777334546, arrivals 117/166. -/
theorem cell8_arrivals :
    iter 117 777334546 = 1 ∧ iter 166 6996010913 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 777334546 ↔ P 6996010913 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 777334546 ≠ iter k 6996010913 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2635: u = 675 + 2635*1024 = 2698915, B = 1554575122, arrivals 167/83. -/
theorem cell9_arrivals :
    iter 167 1554575122 = 1 ∧ iter 83 13991176097 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1554575122 ↔ P 13991176097 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 166, value 2. -/
theorem cell9_meet : iter 166 1554575122 = iter 166 13991176097 := by
  decide +kernel
/-- Cell 10 at j = 2635: u = 163 + 2635*2048 = 5396643, B = 3108466450, arrivals 152/168. -/
theorem cell10_arrivals :
    iter 152 3108466450 = 1 ∧ iter 168 27976198049 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3108466450 ↔ P 27976198049 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 167, value 2. -/
theorem cell10_meet : iter 167 3108466450 = iter 167 27976198049 := by
  decide +kernel
/-- Cell 11 at j = 2635: u = 1187 + 2635*4096 = 10794147, B = 6217428754, arrivals 177/153. -/
theorem cell11_arrivals :
    iter 177 6217428754 = 1 ∧ iter 153 55956858785 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6217428754 ↔ P 55956858785 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 176, value 2. -/
theorem cell11_meet : iter 176 6217428754 = iter 176 55956858785 := by
  decide +kernel
/-- Cell 12 at j = 2635: u = 7331 + 2635*8192 = 21593251, B = 12437712658, arrivals 143/102. -/
theorem cell12_arrivals :
    iter 143 12437712658 = 1 ∧ iter 102 111939413921 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12437712658 ↔ P 111939413921 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12437712658 ≠ iter k 111939413921 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2635: u = 3235 + 2635*16384 = 43175075, B = 24868843282, arrivals 282/282. -/
theorem cell13_arrivals :
    iter 282 24868843282 = 1 ∧ iter 282 223819589537 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24868843282 ↔ P 223819589537 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 69, value 18970220. -/
theorem cell13_meet : iter 69 24868843282 = iter 69 223819589537 := by
  decide +kernel
/-- Cell 14 at j = 2635: u = 11427 + 2635*32768 = 86355107, B = 49740541714, arrivals 142/172. -/
theorem cell14_arrivals :
    iter 142 49740541714 = 1 ∧ iter 172 447664875425 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49740541714 ↔ P 447664875425 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 171, value 2. -/
theorem cell14_meet : iter 171 49740541714 = iter 171 447664875425 := by
  decide +kernel
/-- Cell 16 at j = 2635: u = 27811 + 2635*131072 = 345402531, B = 198951857938, arrivals 174/90. -/
theorem cell16_arrivals :
    iter 174 198951857938 = 1 ∧ iter 90 1790566721441 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198951857938 ↔ P 1790566721441 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 173, value 2. -/
theorem cell16_meet : iter 173 198951857938 = iter 173 1790566721441 := by
  decide +kernel
/-- Cell 17 at j = 2635: u = 224419 + 2635*262144 = 690973859, B = 398000942866, arrivals 148/191. -/
theorem cell17_arrivals :
    iter 148 398000942866 = 1 ∧ iter 191 3582008485793 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 398000942866 ↔ P 3582008485793 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 398000942866 ≠ iter k 3582008485793 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2635: u = 93347 + 2635*524288 = 1381592227, B = 795797122834, arrivals 211/160. -/
theorem cell18_arrivals :
    iter 211 795797122834 = 1 ∧ iter 160 7162174105505 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 795797122834 ↔ P 7162174105505 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 795797122834 ≠ iter k 7162174105505 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2635: u = 409824419 + 2635*452984832 = 1194024856739, B = 687758317481746, arrivals 197/319. -/
theorem cell28_arrivals :
    iter 197 687758317481746 = 1 ∧ iter 319 6189824857335713 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 687758317481746 ↔ P 6189824857335713 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 318, value 2. -/
theorem cell28_meet : iter 318 687758317481746 = iter 318 6189824857335713 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2635: [0, 3, 6, 7, 8, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3035602 ≠ iter k 27320417 ∧
    iter k 24290578 ≠ iter k 218615201 ∧
    iter k 194330386 ≠ iter k 1748973473 ∧
    iter k 388566802 ≠ iter k 3497101217 ∧
    iter k 777334546 ≠ iter k 6996010913 ∧
    iter k 12437712658 ≠ iter k 111939413921 ∧
    iter k 398000942866 ≠ iter k 3582008485793 ∧
    iter k 795797122834 ≠ iter k 7162174105505 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2635
