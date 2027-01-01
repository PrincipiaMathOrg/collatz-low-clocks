set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2376.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2376, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2376 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2376.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2376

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










/-- Cell 0 at j = 2376: u = 0 + 2376*2 = 4752, B = 2737234, arrivals 126/85. -/
theorem cell0_arrivals :
    iter 126 2737234 = 1 ∧ iter 85 24635105 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2737234 ↔ P 24635105 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2737234 ≠ iter k 24635105 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2376: u = 1 + 2376*4 = 9505, B = 5474962, arrivals 105/113. -/
theorem cell1_arrivals :
    iter 105 5474962 = 1 ∧ iter 113 49274657 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5474962 ↔ P 49274657 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 112, value 2. -/
theorem cell1_meet : iter 112 5474962 = iter 112 49274657 := by
  decide +kernel
/-- Cell 2 at j = 2376: u = 7 + 2376*8 = 19015, B = 10952722, arrivals 144/255. -/
theorem cell2_arrivals :
    iter 144 10952722 = 1 ∧ iter 255 98574497 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10952722 ↔ P 98574497 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10952722 ≠ iter k 98574497 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2376: u = 11 + 2376*16 = 38027, B = 21903634, arrivals 153/218. -/
theorem cell3_arrivals :
    iter 153 21903634 = 1 ∧ iter 218 197132705 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21903634 ↔ P 197132705 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 21903634 ≠ iter k 197132705 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2376: u = 19 + 2376*32 = 76051, B = 43805458, arrivals 200/219. -/
theorem cell4_arrivals :
    iter 200 43805458 = 1 ∧ iter 219 394249121 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43805458 ↔ P 394249121 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 43805458 ≠ iter k 394249121 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2376: u = 3 + 2376*64 = 152067, B = 87590674, arrivals 212/212. -/
theorem cell5_arrivals :
    iter 212 87590674 = 1 ∧ iter 212 788316065 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87590674 ↔ P 788316065 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 34, value 658415. -/
theorem cell5_meet : iter 34 87590674 = iter 34 788316065 := by
  decide +kernel
/-- Cell 6 at j = 2376: u = 99 + 2376*128 = 304227, B = 175234834, arrivals 118/164. -/
theorem cell6_arrivals :
    iter 118 175234834 = 1 ∧ iter 164 1577113505 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175234834 ↔ P 1577113505 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 163, value 2. -/
theorem cell6_meet : iter 163 175234834 = iter 163 1577113505 := by
  decide +kernel
/-- Cell 7 at j = 2376: u = 35 + 2376*256 = 608291, B = 350375698, arrivals 157/157. -/
theorem cell7_arrivals :
    iter 157 350375698 = 1 ∧ iter 157 3153381281 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 350375698 ↔ P 3153381281 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 35077133. -/
theorem cell7_meet : iter 16 350375698 = iter 16 3153381281 := by
  decide +kernel
/-- Cell 8 at j = 2376: u = 419 + 2376*512 = 1216931, B = 700952338, arrivals 101/101. -/
theorem cell8_arrivals :
    iter 101 700952338 = 1 ∧ iter 101 6308571041 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 700952338 ↔ P 6308571041 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 52630787. -/
theorem cell8_meet : iter 18 700952338 = iter 18 6308571041 := by
  decide +kernel
/-- Cell 9 at j = 2376: u = 675 + 2376*1024 = 2433699, B = 1401810706, arrivals 121/167. -/
theorem cell9_arrivals :
    iter 121 1401810706 = 1 ∧ iter 167 12616296353 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1401810706 ↔ P 12616296353 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 166, value 2. -/
theorem cell9_meet : iter 166 1401810706 = iter 166 12616296353 := by
  decide +kernel
/-- Cell 10 at j = 2376: u = 163 + 2376*2048 = 4866211, B = 2802937618, arrivals 133/152. -/
theorem cell10_arrivals :
    iter 133 2802937618 = 1 ∧ iter 152 25226438561 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2802937618 ↔ P 25226438561 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2802937618 ≠ iter k 25226438561 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2376: u = 1187 + 2376*4096 = 9733283, B = 5606371090, arrivals 104/169. -/
theorem cell11_arrivals :
    iter 104 5606371090 = 1 ∧ iter 169 50457339809 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5606371090 ↔ P 50457339809 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5606371090 ≠ iter k 50457339809 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2376: u = 7331 + 2376*8192 = 19471523, B = 11215597330, arrivals 170/227. -/
theorem cell12_arrivals :
    iter 170 11215597330 = 1 ∧ iter 227 100940375969 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11215597330 ↔ P 100940375969 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11215597330 ≠ iter k 100940375969 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2376: u = 3235 + 2376*16384 = 38931619, B = 22424612626, arrivals 247/209. -/
theorem cell13_arrivals :
    iter 247 22424612626 = 1 ∧ iter 209 201821513633 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22424612626 ↔ P 201821513633 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 246, value 2. -/
theorem cell13_meet : iter 246 22424612626 = iter 246 201821513633 := by
  decide +kernel
/-- Cell 14 at j = 2376: u = 11427 + 2376*32768 = 77868195, B = 44852080402, arrivals 107/107. -/
theorem cell14_arrivals :
    iter 107 44852080402 = 1 ∧ iter 107 403668723617 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44852080402 ↔ P 403668723617 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 29, value 133195340. -/
theorem cell14_meet : iter 29 44852080402 = iter 29 403668723617 := by
  decide +kernel
/-- Cell 16 at j = 2376: u = 27811 + 2376*131072 = 311454883, B = 179398012690, arrivals 166/231. -/
theorem cell16_arrivals :
    iter 166 179398012690 = 1 ∧ iter 231 1614582114209 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179398012690 ↔ P 1614582114209 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 179398012690 ≠ iter k 1614582114209 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2376: u = 224419 + 2376*262144 = 623078563, B = 358893252370, arrivals 159/159. -/
theorem cell17_arrivals :
    iter 159 358893252370 = 1 ∧ iter 159 3230039271329 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 358893252370 ↔ P 3230039271329 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 66, value 3004310. -/
theorem cell17_meet : iter 66 358893252370 = iter 66 3230039271329 := by
  decide +kernel
/-- Cell 18 at j = 2376: u = 93347 + 2376*524288 = 1245801635, B = 717581741842, arrivals 168/168. -/
theorem cell18_arrivals :
    iter 168 717581741842 = 1 ∧ iter 168 6458235676577 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 717581741842 ↔ P 6458235676577 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 42, value 21070406. -/
theorem cell18_meet : iter 42 717581741842 = iter 42 6458235676577 := by
  decide +kernel
/-- Cell 28 at j = 2376: u = 409824419 + 2376*452984832 = 1076701785251, B = 620180228304658, arrivals 238/238. -/
theorem cell28_arrivals :
    iter 238 620180228304658 = 1 ∧ iter 238 5581622054741921 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 620180228304658 ↔ P 5581622054741921 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 194244241412. -/
theorem cell28_meet : iter 37 620180228304658 = iter 37 5581622054741921 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2376: [0, 2, 3, 4, 10, 11, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2737234 ≠ iter k 24635105 ∧
    iter k 10952722 ≠ iter k 98574497 ∧
    iter k 21903634 ≠ iter k 197132705 ∧
    iter k 43805458 ≠ iter k 394249121 ∧
    iter k 2802937618 ≠ iter k 25226438561 ∧
    iter k 5606371090 ≠ iter k 50457339809 ∧
    iter k 11215597330 ≠ iter k 100940375969 ∧
    iter k 179398012690 ≠ iter k 1614582114209 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2376
