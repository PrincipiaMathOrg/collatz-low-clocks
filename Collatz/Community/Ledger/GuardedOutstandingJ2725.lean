set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2725.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2725, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2725 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2725.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2725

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










/-- Cell 0 at j = 2725: u = 0 + 2725*2 = 5450, B = 3139282, arrivals 109/90. -/
theorem cell0_arrivals :
    iter 109 3139282 = 1 ∧ iter 90 28253537 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3139282 ↔ P 28253537 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3139282 ≠ iter k 28253537 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2725: u = 1 + 2725*4 = 10901, B = 6279058, arrivals 110/94. -/
theorem cell1_arrivals :
    iter 110 6279058 = 1 ∧ iter 94 56511521 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6279058 ↔ P 56511521 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 109, value 2. -/
theorem cell1_meet : iter 109 6279058 = iter 109 56511521 := by
  decide +kernel
/-- Cell 2 at j = 2725: u = 7 + 2725*8 = 21807, B = 12560914, arrivals 130/195. -/
theorem cell2_arrivals :
    iter 130 12560914 = 1 ∧ iter 195 113048225 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12560914 ↔ P 113048225 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12560914 ≠ iter k 113048225 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2725: u = 11 + 2725*16 = 43611, B = 25120018, arrivals 104/131. -/
theorem cell3_arrivals :
    iter 104 25120018 = 1 ∧ iter 131 226080161 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25120018 ↔ P 226080161 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25120018 ≠ iter k 226080161 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2725: u = 19 + 2725*32 = 87219, B = 50238226, arrivals 151/151. -/
theorem cell4_arrivals :
    iter 151 50238226 = 1 ∧ iter 151 452144033 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50238226 ↔ P 452144033 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 35, value 5098115. -/
theorem cell4_meet : iter 35 50238226 = iter 35 452144033 := by
  decide +kernel
/-- Cell 5 at j = 2725: u = 3 + 2725*64 = 174403, B = 100456210, arrivals 160/98. -/
theorem cell5_arrivals :
    iter 160 100456210 = 1 ∧ iter 98 904105889 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100456210 ↔ P 904105889 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 159, value 2. -/
theorem cell5_meet : iter 159 100456210 = iter 159 904105889 := by
  decide +kernel
/-- Cell 6 at j = 2725: u = 99 + 2725*128 = 348899, B = 200965906, arrivals 153/153. -/
theorem cell6_arrivals :
    iter 153 200965906 = 1 ∧ iter 153 1808693153 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200965906 ↔ P 1808693153 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 25463468. -/
theorem cell6_meet : iter 22 200965906 = iter 22 1808693153 := by
  decide +kernel
/-- Cell 7 at j = 2725: u = 35 + 2725*256 = 697635, B = 401837842, arrivals 97/97. -/
theorem cell7_arrivals :
    iter 97 401837842 = 1 ∧ iter 97 3616540577 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 401837842 ↔ P 3616540577 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 82, value 38. -/
theorem cell7_meet : iter 82 401837842 = iter 82 3616540577 := by
  decide +kernel
/-- Cell 8 at j = 2725: u = 419 + 2725*512 = 1395619, B = 803876626, arrivals 155/174. -/
theorem cell8_arrivals :
    iter 155 803876626 = 1 ∧ iter 174 7234889633 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 803876626 ↔ P 7234889633 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 803876626 ≠ iter k 7234889633 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2725: u = 675 + 2725*1024 = 2791075, B = 1607659282, arrivals 221/99. -/
theorem cell9_arrivals :
    iter 221 1607659282 = 1 ∧ iter 99 14468933537 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1607659282 ↔ P 14468933537 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 220, value 2. -/
theorem cell9_meet : iter 220 1607659282 = iter 220 14468933537 := by
  decide +kernel
/-- Cell 10 at j = 2725: u = 163 + 2725*2048 = 5580963, B = 3214634770, arrivals 138/184. -/
theorem cell10_arrivals :
    iter 138 3214634770 = 1 ∧ iter 184 28931712929 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3214634770 ↔ P 28931712929 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 183, value 2. -/
theorem cell10_meet : iter 183 3214634770 = iter 183 28931712929 := by
  decide +kernel
/-- Cell 11 at j = 2725: u = 1187 + 2725*4096 = 11162787, B = 6429765394, arrivals 177/166. -/
theorem cell11_arrivals :
    iter 177 6429765394 = 1 ∧ iter 166 57867888545 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6429765394 ↔ P 57867888545 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6429765394 ≠ iter k 57867888545 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2725: u = 7331 + 2725*8192 = 22330531, B = 12862385938, arrivals 140/213. -/
theorem cell12_arrivals :
    iter 140 12862385938 = 1 ∧ iter 213 115761473441 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12862385938 ↔ P 115761473441 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12862385938 ≠ iter k 115761473441 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2725: u = 3235 + 2725*16384 = 44649635, B = 25718189842, arrivals 179/168. -/
theorem cell13_arrivals :
    iter 179 25718189842 = 1 ∧ iter 168 231463708577 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25718189842 ↔ P 231463708577 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25718189842 ≠ iter k 231463708577 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2725: u = 11427 + 2725*32768 = 89304227, B = 51439234834, arrivals 169/161. -/
theorem cell14_arrivals :
    iter 169 51439234834 = 1 ∧ iter 161 462953113505 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51439234834 ↔ P 462953113505 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 168, value 2. -/
theorem cell14_meet : iter 168 51439234834 = iter 168 462953113505 := by
  decide +kernel
/-- Cell 16 at j = 2725: u = 27811 + 2725*131072 = 357199011, B = 205746630418, arrivals 109/109. -/
theorem cell16_arrivals :
    iter 109 205746630418 = 1 ∧ iter 109 1851719673761 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205746630418 ↔ P 1851719673761 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 55, value 537617. -/
theorem cell16_meet : iter 55 205746630418 = iter 55 1851719673761 := by
  decide +kernel
/-- Cell 17 at j = 2725: u = 224419 + 2725*262144 = 714566819, B = 411590487826, arrivals 164/156. -/
theorem cell17_arrivals :
    iter 164 411590487826 = 1 ∧ iter 156 3704314390433 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 411590487826 ↔ P 3704314390433 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 163, value 2. -/
theorem cell17_meet : iter 163 411590487826 = iter 163 3704314390433 := by
  decide +kernel
/-- Cell 18 at j = 2725: u = 93347 + 2725*524288 = 1428778147, B = 822976212754, arrivals 173/192. -/
theorem cell18_arrivals :
    iter 173 822976212754 = 1 ∧ iter 192 7406785914785 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 822976212754 ↔ P 7406785914785 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 822976212754 ≠ iter k 7406785914785 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2725: u = 409824419 + 2725*452984832 = 1234793491619, B = 711241051172626, arrivals 189/227. -/
theorem cell28_arrivals :
    iter 189 711241051172626 = 1 ∧ iter 227 6401169460553633 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 711241051172626 ↔ P 6401169460553633 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 226, value 2. -/
theorem cell28_meet : iter 226 711241051172626 = iter 226 6401169460553633 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2725: [0, 2, 3, 8, 11, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3139282 ≠ iter k 28253537 ∧
    iter k 12560914 ≠ iter k 113048225 ∧
    iter k 25120018 ≠ iter k 226080161 ∧
    iter k 803876626 ≠ iter k 7234889633 ∧
    iter k 6429765394 ≠ iter k 57867888545 ∧
    iter k 12862385938 ≠ iter k 115761473441 ∧
    iter k 25718189842 ≠ iter k 231463708577 ∧
    iter k 822976212754 ≠ iter k 7406785914785 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2725
