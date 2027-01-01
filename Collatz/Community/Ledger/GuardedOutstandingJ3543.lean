set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3543.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3543, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3543 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3543.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3543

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










/-- Cell 0 at j = 3543: u = 0 + 3543*2 = 7086, B = 4081618, arrivals 168/76. -/
theorem cell0_arrivals :
    iter 168 4081618 = 1 ∧ iter 76 36734561 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4081618 ↔ P 36734561 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 167, value 2. -/
theorem cell0_meet : iter 167 4081618 = iter 167 36734561 := by
  decide +kernel
/-- Cell 1 at j = 3543: u = 1 + 3543*4 = 14173, B = 8163730, arrivals 123/150. -/
theorem cell1_arrivals :
    iter 123 8163730 = 1 ∧ iter 150 73473569 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8163730 ↔ P 73473569 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8163730 ≠ iter k 73473569 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3543: u = 7 + 3543*8 = 28351, B = 16330258, arrivals 189/132. -/
theorem cell2_arrivals :
    iter 189 16330258 = 1 ∧ iter 132 146972321 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16330258 ↔ P 146972321 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16330258 ≠ iter k 146972321 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3543: u = 11 + 3543*16 = 56699, B = 32658706, arrivals 152/114. -/
theorem cell3_arrivals :
    iter 152 32658706 = 1 ∧ iter 114 293928353 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32658706 ↔ P 293928353 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 151, value 2. -/
theorem cell3_meet : iter 151 32658706 = iter 151 293928353 := by
  decide +kernel
/-- Cell 4 at j = 3543: u = 19 + 3543*32 = 113395, B = 65315602, arrivals 115/134. -/
theorem cell4_arrivals :
    iter 115 65315602 = 1 ∧ iter 134 587840417 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65315602 ↔ P 587840417 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 65315602 ≠ iter k 587840417 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3543: u = 3 + 3543*64 = 226755, B = 130610962, arrivals 154/154. -/
theorem cell5_arrivals :
    iter 154 130610962 = 1 ∧ iter 154 1175498657 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130610962 ↔ P 1175498657 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 37, value 9940682. -/
theorem cell5_meet : iter 37 130610962 = iter 37 1175498657 := by
  decide +kernel
/-- Cell 6 at j = 3543: u = 99 + 3543*128 = 453603, B = 261275410, arrivals 155/212. -/
theorem cell6_arrivals :
    iter 155 261275410 = 1 ∧ iter 212 2351478689 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261275410 ↔ P 2351478689 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 261275410 ≠ iter k 2351478689 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3543: u = 35 + 3543*256 = 907043, B = 522456850, arrivals 194/156. -/
theorem cell7_arrivals :
    iter 194 522456850 = 1 ∧ iter 156 4702111649 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 522456850 ↔ P 4702111649 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 193, value 2. -/
theorem cell7_meet : iter 193 522456850 = iter 193 4702111649 := by
  decide +kernel
/-- Cell 8 at j = 3543: u = 419 + 3543*512 = 1814435, B = 1045114642, arrivals 130/138. -/
theorem cell8_arrivals :
    iter 130 1045114642 = 1 ∧ iter 138 9406031777 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1045114642 ↔ P 9406031777 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 137, value 2. -/
theorem cell8_meet : iter 137 1045114642 = iter 137 9406031777 := by
  decide +kernel
/-- Cell 9 at j = 3543: u = 675 + 3543*1024 = 3628707, B = 2090135314, arrivals 120/120. -/
theorem cell9_arrivals :
    iter 120 2090135314 = 1 ∧ iter 120 18811217825 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2090135314 ↔ P 18811217825 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 73, value 3692. -/
theorem cell9_meet : iter 73 2090135314 = iter 73 18811217825 := by
  decide +kernel
/-- Cell 10 at j = 3543: u = 163 + 3543*2048 = 7256227, B = 4179586834, arrivals 86/86. -/
theorem cell10_arrivals :
    iter 86 4179586834 = 1 ∧ iter 86 37616281505 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4179586834 ↔ P 37616281505 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 37, value 436358. -/
theorem cell10_meet : iter 37 4179586834 = iter 37 37616281505 := by
  decide +kernel
/-- Cell 11 at j = 3543: u = 1187 + 3543*4096 = 14513315, B = 8359669522, arrivals 198/171. -/
theorem cell11_arrivals :
    iter 198 8359669522 = 1 ∧ iter 171 75237025697 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8359669522 ↔ P 75237025697 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8359669522 ≠ iter k 75237025697 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3543: u = 7331 + 3543*8192 = 29031587, B = 16722194194, arrivals 123/96. -/
theorem cell12_arrivals :
    iter 123 16722194194 = 1 ∧ iter 96 150499747745 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16722194194 ↔ P 150499747745 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16722194194 ≠ iter k 150499747745 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3543: u = 3235 + 3543*16384 = 58051747, B = 33437806354, arrivals 162/200. -/
theorem cell13_arrivals :
    iter 162 33437806354 = 1 ∧ iter 200 300940257185 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33437806354 ↔ P 300940257185 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 199, value 2. -/
theorem cell13_meet : iter 199 33437806354 = iter 199 300940257185 := by
  decide +kernel
/-- Cell 14 at j = 3543: u = 11427 + 3543*32768 = 116108451, B = 66878467858, arrivals 163/171. -/
theorem cell14_arrivals :
    iter 163 66878467858 = 1 ∧ iter 171 601906210721 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66878467858 ↔ P 601906210721 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 170, value 2. -/
theorem cell14_meet : iter 170 66878467858 = iter 170 601906210721 := by
  decide +kernel
/-- Cell 16 at j = 3543: u = 27811 + 3543*131072 = 464415907, B = 267503562514, arrivals 108/184. -/
theorem cell16_arrivals :
    iter 108 267503562514 = 1 ∧ iter 184 2407532062625 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267503562514 ↔ P 2407532062625 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 183, value 2. -/
theorem cell16_meet : iter 183 267503562514 = iter 183 2407532062625 := by
  decide +kernel
/-- Cell 17 at j = 3543: u = 224419 + 3543*262144 = 929000611, B = 535104352018, arrivals 128/250. -/
theorem cell17_arrivals :
    iter 128 535104352018 = 1 ∧ iter 250 4815939168161 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 535104352018 ↔ P 4815939168161 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 249, value 2. -/
theorem cell17_meet : iter 249 535104352018 = iter 249 4815939168161 := by
  decide +kernel
/-- Cell 18 at j = 3543: u = 93347 + 3543*524288 = 1857645731, B = 1070003941138, arrivals 167/167. -/
theorem cell18_arrivals :
    iter 167 1070003941138 = 1 ∧ iter 167 9630035470241 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1070003941138 ↔ P 9630035470241 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 116, value 6743. -/
theorem cell18_meet : iter 116 1070003941138 = iter 116 9630035470241 := by
  decide +kernel
/-- Cell 28 at j = 3543: u = 409824419 + 3543*452984832 = 1605335084195, B = 924673008496402, arrivals 424/210. -/
theorem cell28_arrivals :
    iter 424 924673008496402 = 1 ∧ iter 210 8322057076467617 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 924673008496402 ↔ P 8322057076467617 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 423, value 2. -/
theorem cell28_meet : iter 423 924673008496402 = iter 423 8322057076467617 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3543: [1, 2, 4, 6, 11, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8163730 ≠ iter k 73473569 ∧
    iter k 16330258 ≠ iter k 146972321 ∧
    iter k 65315602 ≠ iter k 587840417 ∧
    iter k 261275410 ≠ iter k 2351478689 ∧
    iter k 8359669522 ≠ iter k 75237025697 ∧
    iter k 16722194194 ≠ iter k 150499747745 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ3543
