set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 469.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 469, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 469 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 469.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ469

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










/-- Cell 0 at j = 469: u = 0 + 469*2 = 938, B = 540370, arrivals 97/78. -/
theorem cell0_arrivals :
    iter 97 540370 = 1 ∧ iter 78 4863329 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 540370 ↔ P 4863329 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 540370 ≠ iter k 4863329 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 469: u = 1 + 469*4 = 1877, B = 1081234, arrivals 109/220. -/
theorem cell1_arrivals :
    iter 109 1081234 = 1 ∧ iter 220 9731105 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1081234 ↔ P 9731105 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1081234 ≠ iter k 9731105 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 469: u = 7 + 469*8 = 3759, B = 2165266, arrivals 137/118. -/
theorem cell2_arrivals :
    iter 137 2165266 = 1 ∧ iter 118 19487393 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2165266 ↔ P 19487393 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2165266 ≠ iter k 19487393 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 469: u = 11 + 469*16 = 7515, B = 4328722, arrivals 100/100. -/
theorem cell3_arrivals :
    iter 100 4328722 = 1 ∧ iter 100 38958497 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4328722 ↔ P 38958497 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 84, value 74. -/
theorem cell3_meet : iter 84 4328722 = iter 84 38958497 := by
  decide +kernel
/-- Cell 4 at j = 469: u = 19 + 469*32 = 15027, B = 8655634, arrivals 120/120. -/
theorem cell4_arrivals :
    iter 120 8655634 = 1 ∧ iter 120 77900705 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8655634 ↔ P 77900705 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 110, value 11. -/
theorem cell4_meet : iter 110 8655634 = iter 110 77900705 := by
  decide +kernel
/-- Cell 5 at j = 469: u = 3 + 469*64 = 30019, B = 17291026, arrivals 151/132. -/
theorem cell5_arrivals :
    iter 151 17291026 = 1 ∧ iter 132 155619233 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17291026 ↔ P 155619233 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 17291026 ≠ iter k 155619233 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 469: u = 99 + 469*128 = 60131, B = 34635538, arrivals 122/141. -/
theorem cell6_arrivals :
    iter 122 34635538 = 1 ∧ iter 141 311719841 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34635538 ↔ P 311719841 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 34635538 ≠ iter k 311719841 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 469: u = 35 + 469*256 = 120099, B = 69177106, arrivals 104/104. -/
theorem cell7_arrivals :
    iter 104 69177106 = 1 ∧ iter 104 622593953 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69177106 ↔ P 622593953 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 37, value 585002. -/
theorem cell7_meet : iter 37 69177106 = iter 37 622593953 := by
  decide +kernel
/-- Cell 8 at j = 469: u = 419 + 469*512 = 240547, B = 138555154, arrivals 143/143. -/
theorem cell8_arrivals :
    iter 143 138555154 = 1 ∧ iter 143 1246996385 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138555154 ↔ P 1246996385 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 77, value 47. -/
theorem cell8_meet : iter 77 138555154 = iter 77 1246996385 := by
  decide +kernel
/-- Cell 9 at j = 469: u = 675 + 469*1024 = 480931, B = 277016338, arrivals 106/106. -/
theorem cell9_arrivals :
    iter 106 277016338 = 1 ∧ iter 106 2493147041 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277016338 ↔ P 2493147041 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 5849912. -/
theorem cell9_meet : iter 23 277016338 = iter 23 2493147041 := by
  decide +kernel
/-- Cell 10 at j = 469: u = 163 + 469*2048 = 960675, B = 553348882, arrivals 164/256. -/
theorem cell10_arrivals :
    iter 164 553348882 = 1 ∧ iter 256 4980139937 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 553348882 ↔ P 4980139937 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 255, value 2. -/
theorem cell10_meet : iter 255 553348882 = iter 255 4980139937 := by
  decide +kernel
/-- Cell 11 at j = 469: u = 1187 + 469*4096 = 1922211, B = 1107193618, arrivals 130/230. -/
theorem cell11_arrivals :
    iter 130 1107193618 = 1 ∧ iter 230 9964742561 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1107193618 ↔ P 9964742561 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 229, value 2. -/
theorem cell11_meet : iter 229 1107193618 = iter 229 9964742561 := by
  decide +kernel
/-- Cell 12 at j = 469: u = 7331 + 469*8192 = 3849379, B = 2217242386, arrivals 109/109. -/
theorem cell12_arrivals :
    iter 109 2217242386 = 1 ∧ iter 109 19955181473 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2217242386 ↔ P 19955181473 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 82, value 16724. -/
theorem cell12_meet : iter 82 2217242386 = iter 82 19955181473 := by
  decide +kernel
/-- Cell 13 at j = 469: u = 3235 + 469*16384 = 7687331, B = 4427902738, arrivals 159/159. -/
theorem cell13_arrivals :
    iter 159 4427902738 = 1 ∧ iter 159 39851124641 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4427902738 ↔ P 39851124641 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 73, value 211106. -/
theorem cell13_meet : iter 73 4427902738 = iter 73 39851124641 := by
  decide +kernel
/-- Cell 14 at j = 469: u = 11427 + 469*32768 = 15379619, B = 8858660626, arrivals 168/233. -/
theorem cell14_arrivals :
    iter 168 8858660626 = 1 ∧ iter 233 79727945633 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8858660626 ↔ P 79727945633 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 8858660626 ≠ iter k 79727945633 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 469: u = 27811 + 469*131072 = 61500579, B = 35424333586, arrivals 94/135. -/
theorem cell16_arrivals :
    iter 94 35424333586 = 1 ∧ iter 135 318819002273 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35424333586 ↔ P 318819002273 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 35424333586 ≠ iter k 318819002273 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 469: u = 224419 + 469*262144 = 123169955, B = 70945894162, arrivals 133/95. -/
theorem cell17_arrivals :
    iter 133 70945894162 = 1 ∧ iter 95 638513047457 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70945894162 ↔ P 638513047457 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 132, value 2. -/
theorem cell17_meet : iter 132 70945894162 = iter 132 638513047457 := by
  decide +kernel
/-- Cell 18 at j = 469: u = 93347 + 469*524288 = 245984419, B = 141687025426, arrivals 99/164. -/
theorem cell18_arrivals :
    iter 99 141687025426 = 1 ∧ iter 164 1275183228833 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141687025426 ↔ P 1275183228833 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 141687025426 ≠ iter k 1275183228833 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 469: u = 409824419 + 469*452984832 = 212859710627, B = 122607193321234, arrivals 253/169. -/
theorem cell28_arrivals :
    iter 253 122607193321234 = 1 ∧ iter 169 1103464739891105 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122607193321234 ↔ P 1103464739891105 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 252, value 2. -/
theorem cell28_meet : iter 252 122607193321234 = iter 252 1103464739891105 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 469: [0, 1, 2, 5, 6, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 540370 ≠ iter k 4863329 ∧
    iter k 1081234 ≠ iter k 9731105 ∧
    iter k 2165266 ≠ iter k 19487393 ∧
    iter k 17291026 ≠ iter k 155619233 ∧
    iter k 34635538 ≠ iter k 311719841 ∧
    iter k 8858660626 ≠ iter k 79727945633 ∧
    iter k 35424333586 ≠ iter k 318819002273 ∧
    iter k 141687025426 ≠ iter k 1275183228833 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ469
