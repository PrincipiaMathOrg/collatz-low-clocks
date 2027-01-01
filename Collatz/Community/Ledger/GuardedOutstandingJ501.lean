set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 501.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 501, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 501 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 501.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ501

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










/-- Cell 0 at j = 501: u = 0 + 501*2 = 1002, B = 577234, arrivals 35/124. -/
theorem cell0_arrivals :
    iter 35 577234 = 1 ∧ iter 124 5195105 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 577234 ↔ P 5195105 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 577234 ≠ iter k 5195105 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 501: u = 1 + 501*4 = 2005, B = 1154962, arrivals 152/163. -/
theorem cell1_arrivals :
    iter 152 1154962 = 1 ∧ iter 163 10394657 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1154962 ↔ P 10394657 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1154962 ≠ iter k 10394657 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 501: u = 7 + 501*8 = 4015, B = 2312722, arrivals 88/91. -/
theorem cell2_arrivals :
    iter 88 2312722 = 1 ∧ iter 91 20814497 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2312722 ↔ P 20814497 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2312722 ≠ iter k 20814497 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 501: u = 11 + 501*16 = 8027, B = 4623634, arrivals 138/127. -/
theorem cell3_arrivals :
    iter 138 4623634 = 1 ∧ iter 127 41612705 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4623634 ↔ P 41612705 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4623634 ≠ iter k 41612705 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 501: u = 19 + 501*32 = 16051, B = 9245458, arrivals 123/212. -/
theorem cell4_arrivals :
    iter 123 9245458 = 1 ∧ iter 212 83209121 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9245458 ↔ P 83209121 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 9245458 ≠ iter k 83209121 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 501: u = 3 + 501*64 = 32067, B = 18470674, arrivals 140/140. -/
theorem cell5_arrivals :
    iter 140 18470674 = 1 ∧ iter 140 166236065 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18470674 ↔ P 166236065 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 2340335. -/
theorem cell5_meet : iter 22 18470674 = iter 22 166236065 := by
  decide +kernel
/-- Cell 6 at j = 501: u = 99 + 501*128 = 64227, B = 36994834, arrivals 92/92. -/
theorem cell6_arrivals :
    iter 92 36994834 = 1 ∧ iter 92 332953505 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36994834 ↔ P 332953505 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 50, value 9281. -/
theorem cell6_meet : iter 50 36994834 = iter 50 332953505 := by
  decide +kernel
/-- Cell 7 at j = 501: u = 35 + 501*256 = 128291, B = 73895698, arrivals 112/215. -/
theorem cell7_arrivals :
    iter 112 73895698 = 1 ∧ iter 215 665061281 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73895698 ↔ P 665061281 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 73895698 ≠ iter k 665061281 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 501: u = 419 + 501*512 = 256931, B = 147992338, arrivals 94/94. -/
theorem cell8_arrivals :
    iter 94 147992338 = 1 ∧ iter 94 1331931041 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147992338 ↔ P 1331931041 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 9375716. -/
theorem cell8_meet : iter 23 147992338 = iter 23 1331931041 := by
  decide +kernel
/-- Cell 9 at j = 501: u = 675 + 501*1024 = 513699, B = 295890706, arrivals 114/114. -/
theorem cell9_arrivals :
    iter 114 295890706 = 1 ∧ iter 114 2663016353 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295890706 ↔ P 2663016353 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 14059109. -/
theorem cell9_meet : iter 25 295890706 = iter 25 2663016353 := by
  decide +kernel
/-- Cell 10 at j = 501: u = 163 + 501*2048 = 1026211, B = 591097618, arrivals 126/245. -/
theorem cell10_arrivals :
    iter 126 591097618 = 1 ∧ iter 245 5319878561 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 591097618 ↔ P 5319878561 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 591097618 ≠ iter k 5319878561 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 501: u = 1187 + 501*4096 = 2053283, B = 1182691090, arrivals 173/257. -/
theorem cell11_arrivals :
    iter 173 1182691090 = 1 ∧ iter 257 10644219809 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1182691090 ↔ P 10644219809 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 256, value 2. -/
theorem cell11_meet : iter 256 1182691090 = iter 256 10644219809 := by
  decide +kernel
/-- Cell 12 at j = 501: u = 7331 + 501*8192 = 4111523, B = 2368237330, arrivals 98/174. -/
theorem cell12_arrivals :
    iter 98 2368237330 = 1 ∧ iter 174 21314135969 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2368237330 ↔ P 21314135969 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 173, value 2. -/
theorem cell12_meet : iter 173 2368237330 = iter 173 21314135969 := by
  decide +kernel
/-- Cell 13 at j = 501: u = 3235 + 501*16384 = 8211619, B = 4729892626, arrivals 183/156. -/
theorem cell13_arrivals :
    iter 183 4729892626 = 1 ∧ iter 156 42569033633 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4729892626 ↔ P 42569033633 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 4729892626 ≠ iter k 42569033633 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 501: u = 11427 + 501*32768 = 16428195, B = 9462640402, arrivals 84/222. -/
theorem cell14_arrivals :
    iter 84 9462640402 = 1 ∧ iter 222 85163763617 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9462640402 ↔ P 85163763617 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 221, value 2. -/
theorem cell14_meet : iter 221 9462640402 = iter 221 85163763617 := by
  decide +kernel
/-- Cell 16 at j = 501: u = 27811 + 501*131072 = 65694883, B = 37840252690, arrivals 135/135. -/
theorem cell16_arrivals :
    iter 135 37840252690 = 1 ∧ iter 135 340562274209 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37840252690 ↔ P 340562274209 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 51, value 175781. -/
theorem cell16_meet : iter 51 37840252690 = iter 51 340562274209 := by
  decide +kernel
/-- Cell 17 at j = 501: u = 224419 + 501*262144 = 131558563, B = 75777732370, arrivals 179/136. -/
theorem cell17_arrivals :
    iter 179 75777732370 = 1 ∧ iter 136 681999591329 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75777732370 ↔ P 681999591329 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 75777732370 ≠ iter k 681999591329 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 501: u = 93347 + 501*524288 = 262761635, B = 151350701842, arrivals 137/191. -/
theorem cell18_arrivals :
    iter 137 151350701842 = 1 ∧ iter 191 1362156316577 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151350701842 ↔ P 1362156316577 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 190, value 2. -/
theorem cell18_meet : iter 190 151350701842 = iter 190 1362156316577 := by
  decide +kernel
/-- Cell 28 at j = 501: u = 409824419 + 501*452984832 = 227355225251, B = 130956609744658, arrivals 204/204. -/
theorem cell28_arrivals :
    iter 204 130956609744658 = 1 ∧ iter 204 1178609487701921 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130956609744658 ↔ P 1178609487701921 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 76, value 780430403. -/
theorem cell28_meet : iter 76 130956609744658 = iter 76 1178609487701921 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 501: [0, 1, 2, 3, 4, 7, 10, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 577234 ≠ iter k 5195105 ∧
    iter k 1154962 ≠ iter k 10394657 ∧
    iter k 2312722 ≠ iter k 20814497 ∧
    iter k 4623634 ≠ iter k 41612705 ∧
    iter k 9245458 ≠ iter k 83209121 ∧
    iter k 73895698 ≠ iter k 665061281 ∧
    iter k 591097618 ≠ iter k 5319878561 ∧
    iter k 4729892626 ≠ iter k 42569033633 ∧
    iter k 75777732370 ≠ iter k 681999591329 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell10_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ501
