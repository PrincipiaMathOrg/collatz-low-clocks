set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 626.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 626, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 626 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 626.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ626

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










/-- Cell 0 at j = 626: u = 0 + 626*2 = 1252, B = 721234, arrivals 110/118. -/
theorem cell0_arrivals :
    iter 110 721234 = 1 ∧ iter 118 6491105 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 721234 ↔ P 6491105 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 117, value 2. -/
theorem cell0_meet : iter 117 721234 = iter 117 6491105 := by
  decide +kernel
/-- Cell 1 at j = 626: u = 1 + 626*4 = 2505, B = 1442962, arrivals 84/138. -/
theorem cell1_arrivals :
    iter 84 1442962 = 1 ∧ iter 138 12986657 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1442962 ↔ P 12986657 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 137, value 2. -/
theorem cell1_meet : iter 137 1442962 = iter 137 12986657 := by
  decide +kernel
/-- Cell 2 at j = 626: u = 7 + 626*8 = 5015, B = 2888722, arrivals 82/104. -/
theorem cell2_arrivals :
    iter 82 2888722 = 1 ∧ iter 104 25998497 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2888722 ↔ P 25998497 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 103, value 2. -/
theorem cell2_meet : iter 103 2888722 = iter 103 25998497 := by
  decide +kernel
/-- Cell 3 at j = 626: u = 11 + 626*16 = 10027, B = 5775634, arrivals 105/105. -/
theorem cell3_arrivals :
    iter 105 5775634 = 1 ∧ iter 105 51980705 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5775634 ↔ P 51980705 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 62, value 62660. -/
theorem cell3_meet : iter 62 5775634 = iter 62 51980705 := by
  decide +kernel
/-- Cell 4 at j = 626: u = 19 + 626*32 = 20051, B = 11549458, arrivals 114/122. -/
theorem cell4_arrivals :
    iter 114 11549458 = 1 ∧ iter 122 103945121 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11549458 ↔ P 103945121 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 121, value 2. -/
theorem cell4_meet : iter 121 11549458 = iter 121 103945121 := by
  decide +kernel
/-- Cell 5 at j = 626: u = 3 + 626*64 = 40067, B = 23078674, arrivals 169/169. -/
theorem cell5_arrivals :
    iter 169 23078674 = 1 ∧ iter 169 207708065 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23078674 ↔ P 207708065 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 37, value 195167. -/
theorem cell5_meet : iter 37 23078674 = iter 37 207708065 := by
  decide +kernel
/-- Cell 6 at j = 626: u = 99 + 626*128 = 80227, B = 46210834, arrivals 162/162. -/
theorem cell6_arrivals :
    iter 162 46210834 = 1 ∧ iter 162 415897505 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46210834 ↔ P 415897505 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 40, value 439634. -/
theorem cell6_meet : iter 40 46210834 = iter 40 415897505 := by
  decide +kernel
/-- Cell 7 at j = 626: u = 35 + 626*256 = 160291, B = 92327698, arrivals 163/163. -/
theorem cell7_arrivals :
    iter 163 92327698 = 1 ∧ iter 163 830949281 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92327698 ↔ P 830949281 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 97, value 47. -/
theorem cell7_meet : iter 97 92327698 = iter 97 830949281 := by
  decide +kernel
/-- Cell 8 at j = 626: u = 419 + 626*512 = 320931, B = 184856338, arrivals 172/172. -/
theorem cell8_arrivals :
    iter 172 184856338 = 1 ∧ iter 172 1663707041 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184856338 ↔ P 1663707041 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 31229732. -/
theorem cell8_meet : iter 20 184856338 = iter 20 1663707041 := by
  decide +kernel
/-- Cell 9 at j = 626: u = 675 + 626*1024 = 641699, B = 369618706, arrivals 108/92. -/
theorem cell9_arrivals :
    iter 108 369618706 = 1 ∧ iter 92 3326568353 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 369618706 ↔ P 3326568353 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 107, value 2. -/
theorem cell9_meet : iter 107 369618706 = iter 107 3326568353 := by
  decide +kernel
/-- Cell 10 at j = 626: u = 163 + 626*2048 = 1282211, B = 738553618, arrivals 142/128. -/
theorem cell10_arrivals :
    iter 142 738553618 = 1 ∧ iter 128 6646982561 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 738553618 ↔ P 6646982561 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 141, value 2. -/
theorem cell10_meet : iter 141 738553618 = iter 141 6646982561 := by
  decide +kernel
/-- Cell 11 at j = 626: u = 1187 + 626*4096 = 2565283, B = 1477603090, arrivals 129/110. -/
theorem cell11_arrivals :
    iter 129 1477603090 = 1 ∧ iter 110 13298427809 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1477603090 ↔ P 13298427809 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1477603090 ≠ iter k 13298427809 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 626: u = 7331 + 626*8192 = 5135523, B = 2958061330, arrivals 176/168. -/
theorem cell12_arrivals :
    iter 176 2958061330 = 1 ∧ iter 168 26622551969 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2958061330 ↔ P 26622551969 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 175, value 2. -/
theorem cell12_meet : iter 175 2958061330 = iter 175 26622551969 := by
  decide +kernel
/-- Cell 13 at j = 626: u = 3235 + 626*16384 = 10259619, B = 5909540626, arrivals 96/169. -/
theorem cell13_arrivals :
    iter 96 5909540626 = 1 ∧ iter 169 53185865633 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5909540626 ↔ P 53185865633 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5909540626 ≠ iter k 53185865633 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 626: u = 11427 + 626*32768 = 20524195, B = 11821936402, arrivals 97/132. -/
theorem cell14_arrivals :
    iter 97 11821936402 = 1 ∧ iter 132 106397427617 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11821936402 ↔ P 106397427617 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 11821936402 ≠ iter k 106397427617 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 626: u = 27811 + 626*131072 = 82078883, B = 47277436690, arrivals 164/164. -/
theorem cell16_arrivals :
    iter 164 47277436690 = 1 ∧ iter 164 425496930209 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47277436690 ↔ P 425496930209 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 39, value 99951185. -/
theorem cell16_meet : iter 39 47277436690 = iter 39 425496930209 := by
  decide +kernel
/-- Cell 17 at j = 626: u = 224419 + 626*262144 = 164326563, B = 94652100370, arrivals 154/203. -/
theorem cell17_arrivals :
    iter 154 94652100370 = 1 ∧ iter 203 851868903329 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94652100370 ↔ P 851868903329 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 94652100370 ≠ iter k 851868903329 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 626: u = 93347 + 626*524288 = 328297635, B = 189099437842, arrivals 182/174. -/
theorem cell18_arrivals :
    iter 182 189099437842 = 1 ∧ iter 174 1701894940577 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189099437842 ↔ P 1701894940577 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 181, value 2. -/
theorem cell18_meet : iter 181 189099437842 = iter 181 1701894940577 := by
  decide +kernel
/-- Cell 28 at j = 626: u = 409824419 + 626*452984832 = 283978329251, B = 163571517648658, arrivals 179/179. -/
theorem cell28_arrivals :
    iter 179 163571517648658 = 1 ∧ iter 179 1472143658837921 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163571517648658 ↔ P 1472143658837921 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 44, value 10806665618. -/
theorem cell28_meet : iter 44 163571517648658 = iter 44 1472143658837921 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 626: [11, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1477603090 ≠ iter k 13298427809 ∧
    iter k 5909540626 ≠ iter k 53185865633 ∧
    iter k 11821936402 ≠ iter k 106397427617 ∧
    iter k 94652100370 ≠ iter k 851868903329 :=
  ⟨cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ626
