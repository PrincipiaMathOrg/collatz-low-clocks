set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1376.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1376, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1376 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1376.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1376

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










/-- Cell 0 at j = 1376: u = 0 + 1376*2 = 2752, B = 1585234, arrivals 70/184. -/
theorem cell0_arrivals :
    iter 70 1585234 = 1 ∧ iter 184 14267105 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1585234 ↔ P 14267105 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 183, value 2. -/
theorem cell0_meet : iter 183 1585234 = iter 183 14267105 := by
  decide +kernel
/-- Cell 1 at j = 1376: u = 1 + 1376*4 = 5505, B = 3170962, arrivals 55/71. -/
theorem cell1_arrivals :
    iter 55 3170962 = 1 ∧ iter 71 28538657 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3170962 ↔ P 28538657 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 70, value 2. -/
theorem cell1_meet : iter 70 3170962 = iter 70 28538657 := by
  decide +kernel
/-- Cell 2 at j = 1376: u = 7 + 1376*8 = 11015, B = 6344722, arrivals 137/175. -/
theorem cell2_arrivals :
    iter 137 6344722 = 1 ∧ iter 175 57102497 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6344722 ↔ P 57102497 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 174, value 2. -/
theorem cell2_meet : iter 174 6344722 = iter 174 57102497 := by
  decide +kernel
/-- Cell 3 at j = 1376: u = 11 + 1376*16 = 22027, B = 12687634, arrivals 195/176. -/
theorem cell3_arrivals :
    iter 195 12687634 = 1 ∧ iter 176 114188705 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12687634 ↔ P 114188705 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12687634 ≠ iter k 114188705 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1376: u = 19 + 1376*32 = 44051, B = 25373458, arrivals 120/169. -/
theorem cell4_arrivals :
    iter 120 25373458 = 1 ∧ iter 169 228361121 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25373458 ↔ P 228361121 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 25373458 ≠ iter k 228361121 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1376: u = 3 + 1376*64 = 88067, B = 50726674, arrivals 89/89. -/
theorem cell5_arrivals :
    iter 89 50726674 = 1 ∧ iter 89 456540065 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50726674 ↔ P 456540065 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 8569793. -/
theorem cell5_meet : iter 20 50726674 = iter 20 456540065 := by
  decide +kernel
/-- Cell 6 at j = 1376: u = 99 + 1376*128 = 176227, B = 101506834, arrivals 106/141. -/
theorem cell6_arrivals :
    iter 106 101506834 = 1 ∧ iter 141 913561505 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101506834 ↔ P 913561505 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 101506834 ≠ iter k 913561505 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1376: u = 35 + 1376*256 = 352291, B = 202919698, arrivals 123/123. -/
theorem cell7_arrivals :
    iter 123 202919698 = 1 ∧ iter 123 1826277281 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202919698 ↔ P 1826277281 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 20314883. -/
theorem cell7_meet : iter 16 202919698 = iter 16 1826277281 := by
  decide +kernel
/-- Cell 8 at j = 1376: u = 419 + 1376*512 = 704931, B = 406040338, arrivals 173/173. -/
theorem cell8_arrivals :
    iter 173 406040338 = 1 ∧ iter 173 3654363041 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 406040338 ↔ P 3654363041 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 30487412. -/
theorem cell8_meet : iter 18 406040338 = iter 18 3654363041 := by
  decide +kernel
/-- Cell 9 at j = 1376: u = 675 + 1376*1024 = 1409699, B = 811986706, arrivals 201/155. -/
theorem cell9_arrivals :
    iter 201 811986706 = 1 ∧ iter 155 7307880353 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 811986706 ↔ P 7307880353 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 200, value 2. -/
theorem cell9_meet : iter 200 811986706 = iter 200 7307880353 := by
  decide +kernel
/-- Cell 10 at j = 1376: u = 163 + 1376*2048 = 2818211, B = 1623289618, arrivals 110/164. -/
theorem cell10_arrivals :
    iter 110 1623289618 = 1 ∧ iter 164 14609606561 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1623289618 ↔ P 14609606561 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 163, value 2. -/
theorem cell10_meet : iter 163 1623289618 = iter 163 14609606561 := by
  decide +kernel
/-- Cell 11 at j = 1376: u = 1187 + 1376*4096 = 5637283, B = 3247075090, arrivals 127/127. -/
theorem cell11_arrivals :
    iter 127 3247075090 = 1 ∧ iter 127 29223675809 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3247075090 ↔ P 29223675809 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 35, value 12204047. -/
theorem cell11_meet : iter 35 3247075090 = iter 35 29223675809 := by
  decide +kernel
/-- Cell 12 at j = 1376: u = 7331 + 1376*8192 = 11279523, B = 6497005330, arrivals 147/204. -/
theorem cell12_arrivals :
    iter 147 6497005330 = 1 ∧ iter 204 58473047969 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6497005330 ↔ P 58473047969 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6497005330 ≠ iter k 58473047969 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1376: u = 3235 + 1376*16384 = 22547619, B = 12987428626, arrivals 167/167. -/
theorem cell13_arrivals :
    iter 167 12987428626 = 1 ∧ iter 167 116886857633 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12987428626 ↔ P 116886857633 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 107, value 4655. -/
theorem cell13_meet : iter 107 12987428626 = iter 107 116886857633 := by
  decide +kernel
/-- Cell 14 at j = 1376: u = 11427 + 1376*32768 = 45100195, B = 25977712402, arrivals 130/130. -/
theorem cell14_arrivals :
    iter 130 25977712402 = 1 ∧ iter 130 233799411617 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25977712402 ↔ P 233799411617 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 108, value 173. -/
theorem cell14_meet : iter 108 25977712402 = iter 108 233799411617 := by
  decide +kernel
/-- Cell 16 at j = 1376: u = 27811 + 1376*131072 = 180382883, B = 103900540690, arrivals 170/281. -/
theorem cell16_arrivals :
    iter 170 103900540690 = 1 ∧ iter 281 935104866209 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103900540690 ↔ P 935104866209 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 103900540690 ≠ iter k 935104866209 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1376: u = 224419 + 1376*262144 = 360934563, B = 207898308370, arrivals 133/171. -/
theorem cell17_arrivals :
    iter 133 207898308370 = 1 ∧ iter 171 1871084775329 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207898308370 ↔ P 1871084775329 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 170, value 2. -/
theorem cell17_meet : iter 170 207898308370 = iter 170 1871084775329 := by
  decide +kernel
/-- Cell 18 at j = 1376: u = 93347 + 1376*524288 = 721513635, B = 415591853842, arrivals 218/126. -/
theorem cell18_arrivals :
    iter 218 415591853842 = 1 ∧ iter 126 3740326684577 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 415591853842 ↔ P 3740326684577 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 217, value 2. -/
theorem cell18_meet : iter 217 415591853842 = iter 217 3740326684577 := by
  decide +kernel
/-- Cell 28 at j = 1376: u = 409824419 + 1376*452984832 = 623716953251, B = 359260965072658, arrivals 364/177. -/
theorem cell28_arrivals :
    iter 364 359260965072658 = 1 ∧ iter 177 3233348685653921 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 359260965072658 ↔ P 3233348685653921 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 359260965072658 ≠ iter k 3233348685653921 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1376: [3, 4, 6, 12, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12687634 ≠ iter k 114188705 ∧
    iter k 25373458 ≠ iter k 228361121 ∧
    iter k 101506834 ≠ iter k 913561505 ∧
    iter k 6497005330 ≠ iter k 58473047969 ∧
    iter k 103900540690 ≠ iter k 935104866209 ∧
    iter k 359260965072658 ≠ iter k 3233348685653921 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell12_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1376
