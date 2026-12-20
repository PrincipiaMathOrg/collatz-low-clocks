set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 673.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 673, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 673 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 673.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ673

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










/-- Cell 0 at j = 673: u = 0 + 673*2 = 1346, B = 775378, arrivals 107/118. -/
theorem cell0_arrivals :
    iter 107 775378 = 1 ∧ iter 118 6978401 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 775378 ↔ P 6978401 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 775378 ≠ iter k 6978401 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 673: u = 1 + 673*4 = 2693, B = 1551250, arrivals 70/135. -/
theorem cell1_arrivals :
    iter 70 1551250 = 1 ∧ iter 135 13961249 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1551250 ↔ P 13961249 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1551250 ≠ iter k 13961249 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 673: u = 7 + 673*8 = 5391, B = 3105298, arrivals 128/109. -/
theorem cell2_arrivals :
    iter 128 3105298 = 1 ∧ iter 109 27947681 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3105298 ↔ P 27947681 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3105298 ≠ iter k 27947681 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 673: u = 11 + 673*16 = 10779, B = 6208786, arrivals 110/110. -/
theorem cell3_arrivals :
    iter 110 6208786 = 1 ∧ iter 110 55879073 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6208786 ↔ P 55879073 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 38, value 2126456. -/
theorem cell3_meet : iter 38 6208786 = iter 38 55879073 := by
  decide +kernel
/-- Cell 4 at j = 673: u = 19 + 673*32 = 21555, B = 12415762, arrivals 65/92. -/
theorem cell4_arrivals :
    iter 65 12415762 = 1 ∧ iter 92 111741857 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12415762 ↔ P 111741857 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 12415762 ≠ iter k 111741857 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 673: u = 3 + 673*64 = 43075, B = 24811282, arrivals 196/123. -/
theorem cell5_arrivals :
    iter 196 24811282 = 1 ∧ iter 123 223301537 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24811282 ↔ P 223301537 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 24811282 ≠ iter k 223301537 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 673: u = 99 + 673*128 = 86243, B = 49676050, arrivals 113/113. -/
theorem cell6_arrivals :
    iter 113 49676050 = 1 ∧ iter 113 447084449 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49676050 ↔ P 447084449 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 40, value 472601. -/
theorem cell6_meet : iter 40 49676050 = iter 40 447084449 := by
  decide +kernel
/-- Cell 7 at j = 673: u = 35 + 673*256 = 172323, B = 99258130, arrivals 152/152. -/
theorem cell7_arrivals :
    iter 152 99258130 = 1 ∧ iter 152 893323169 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99258130 ↔ P 893323169 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 14905532. -/
theorem cell7_meet : iter 17 99258130 = iter 17 893323169 := by
  decide +kernel
/-- Cell 8 at j = 673: u = 419 + 673*512 = 344995, B = 198717202, arrivals 115/115. -/
theorem cell8_arrivals :
    iter 115 198717202 = 1 ∧ iter 115 1788454817 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198717202 ↔ P 1788454817 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 25178546. -/
theorem cell8_meet : iter 22 198717202 = iter 22 1788454817 := by
  decide +kernel
/-- Cell 9 at j = 673: u = 675 + 673*1024 = 689827, B = 397340434, arrivals 211/70. -/
theorem cell9_arrivals :
    iter 211 397340434 = 1 ∧ iter 70 3576063905 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 397340434 ↔ P 3576063905 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 397340434 ≠ iter k 3576063905 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 673: u = 163 + 673*2048 = 1378467, B = 793997074, arrivals 117/174. -/
theorem cell10_arrivals :
    iter 117 793997074 = 1 ∧ iter 174 7145973665 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 793997074 ↔ P 7145973665 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 793997074 ≠ iter k 7145973665 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 673: u = 1187 + 673*4096 = 2757795, B = 1588490002, arrivals 83/145. -/
theorem cell11_arrivals :
    iter 83 1588490002 = 1 ∧ iter 145 14296410017 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1588490002 ↔ P 14296410017 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 144, value 2. -/
theorem cell11_meet : iter 144 1588490002 = iter 144 14296410017 := by
  decide +kernel
/-- Cell 12 at j = 673: u = 7331 + 673*8192 = 5520547, B = 3179835154, arrivals 100/146. -/
theorem cell12_arrivals :
    iter 100 3179835154 = 1 ∧ iter 146 28618516385 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3179835154 ↔ P 28618516385 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 145, value 2. -/
theorem cell12_meet : iter 145 3179835154 = iter 145 28618516385 := by
  decide +kernel
/-- Cell 13 at j = 673: u = 3235 + 673*16384 = 11029667, B = 6353088274, arrivals 185/185. -/
theorem cell13_arrivals :
    iter 185 6353088274 = 1 ∧ iter 185 57177794465 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6353088274 ↔ P 57177794465 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 50, value 43028777. -/
theorem cell13_meet : iter 50 6353088274 = iter 50 57177794465 := by
  decide +kernel
/-- Cell 14 at j = 673: u = 11427 + 673*32768 = 22064291, B = 12709031698, arrivals 148/148. -/
theorem cell14_arrivals :
    iter 148 12709031698 = 1 ∧ iter 148 114381285281 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12709031698 ↔ P 114381285281 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 125, value 344. -/
theorem cell14_meet : iter 125 12709031698 = iter 125 114381285281 := by
  decide +kernel
/-- Cell 16 at j = 673: u = 27811 + 673*131072 = 88239267, B = 50825817874, arrivals 207/207. -/
theorem cell16_arrivals :
    iter 207 50825817874 = 1 ∧ iter 207 457432360865 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50825817874 ↔ P 457432360865 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 43, value 6715811. -/
theorem cell16_meet : iter 43 50825817874 = iter 43 457432360865 := by
  decide +kernel
/-- Cell 17 at j = 673: u = 224419 + 673*262144 = 176647331, B = 101748862738, arrivals 105/208. -/
theorem cell17_arrivals :
    iter 105 101748862738 = 1 ∧ iter 208 915739764641 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101748862738 ↔ P 915739764641 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 101748862738 ≠ iter k 915739764641 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 673: u = 93347 + 673*524288 = 352939171, B = 203292962578, arrivals 209/228. -/
theorem cell18_arrivals :
    iter 209 203292962578 = 1 ∧ iter 228 1829636663201 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203292962578 ↔ P 1829636663201 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 203292962578 ≠ iter k 1829636663201 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 673: u = 409824419 + 673*452984832 = 305268616355, B = 175834723020562, arrivals 233/233. -/
theorem cell28_arrivals :
    iter 233 175834723020562 = 1 ∧ iter 233 1582512507185057 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175834723020562 ↔ P 1582512507185057 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 105, value 28006598. -/
theorem cell28_meet : iter 105 175834723020562 = iter 105 1582512507185057 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 673: [0, 1, 2, 4, 5, 9, 10, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 775378 ≠ iter k 6978401 ∧
    iter k 1551250 ≠ iter k 13961249 ∧
    iter k 3105298 ≠ iter k 27947681 ∧
    iter k 12415762 ≠ iter k 111741857 ∧
    iter k 24811282 ≠ iter k 223301537 ∧
    iter k 397340434 ≠ iter k 3576063905 ∧
    iter k 793997074 ≠ iter k 7145973665 ∧
    iter k 101748862738 ≠ iter k 915739764641 ∧
    iter k 203292962578 ≠ iter k 1829636663201 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ673
