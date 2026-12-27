set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1695.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1695, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1695 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1695.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1695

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










/-- Cell 0 at j = 1695: u = 0 + 1695*2 = 3390, B = 1952722, arrivals 102/113. -/
theorem cell0_arrivals :
    iter 102 1952722 = 1 ∧ iter 113 17574497 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1952722 ↔ P 17574497 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1952722 ≠ iter k 17574497 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1695: u = 1 + 1695*4 = 6781, B = 3905938, arrivals 84/87. -/
theorem cell1_arrivals :
    iter 84 3905938 = 1 ∧ iter 87 35153441 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3905938 ↔ P 35153441 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3905938 ≠ iter k 35153441 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1695: u = 7 + 1695*8 = 13567, B = 7814674, arrivals 131/131. -/
theorem cell2_arrivals :
    iter 131 7814674 = 1 ∧ iter 131 70332065 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7814674 ↔ P 70332065 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 59, value 25121. -/
theorem cell2_meet : iter 59 7814674 = iter 59 70332065 := by
  decide +kernel
/-- Cell 3 at j = 1695: u = 11 + 1695*16 = 27131, B = 15627538, arrivals 132/208. -/
theorem cell3_arrivals :
    iter 132 15627538 = 1 ∧ iter 208 140647841 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15627538 ↔ P 140647841 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 207, value 2. -/
theorem cell3_meet : iter 207 15627538 = iter 207 140647841 := by
  decide +kernel
/-- Cell 4 at j = 1695: u = 19 + 1695*32 = 54259, B = 31253266, arrivals 87/152. -/
theorem cell4_arrivals :
    iter 87 31253266 = 1 ∧ iter 152 281279393 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31253266 ↔ P 281279393 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 31253266 ≠ iter k 281279393 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1695: u = 3 + 1695*64 = 108483, B = 62486290, arrivals 191/107. -/
theorem cell5_arrivals :
    iter 191 62486290 = 1 ∧ iter 107 562376609 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62486290 ↔ P 562376609 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 190, value 2. -/
theorem cell5_meet : iter 190 62486290 = iter 190 562376609 := by
  decide +kernel
/-- Cell 6 at j = 1695: u = 99 + 1695*128 = 217059, B = 125026066, arrivals 184/165. -/
theorem cell6_arrivals :
    iter 184 125026066 = 1 ∧ iter 165 1125234593 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125026066 ↔ P 1125234593 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 125026066 ≠ iter k 1125234593 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1695: u = 35 + 1695*256 = 433955, B = 249958162, arrivals 155/155. -/
theorem cell7_arrivals :
    iter 155 249958162 = 1 ∧ iter 155 2249623457 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249958162 ↔ P 2249623457 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 56304092. -/
theorem cell7_meet : iter 18 249958162 = iter 18 2249623457 := by
  decide +kernel
/-- Cell 8 at j = 1695: u = 419 + 1695*512 = 868259, B = 500117266, arrivals 205/205. -/
theorem cell8_arrivals :
    iter 205 500117266 = 1 ∧ iter 205 4501055393 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 500117266 ↔ P 4501055393 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 32, value 1670825. -/
theorem cell8_meet : iter 32 500117266 = iter 32 4501055393 := by
  decide +kernel
/-- Cell 9 at j = 1695: u = 675 + 1695*1024 = 1736355, B = 1000140562, arrivals 92/168. -/
theorem cell9_arrivals :
    iter 92 1000140562 = 1 ∧ iter 168 9001265057 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1000140562 ↔ P 9001265057 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 167, value 2. -/
theorem cell9_meet : iter 167 1000140562 = iter 167 9001265057 := by
  decide +kernel
/-- Cell 10 at j = 1695: u = 163 + 1695*2048 = 3471523, B = 1999597330, arrivals 112/112. -/
theorem cell10_arrivals :
    iter 112 1999597330 = 1 ∧ iter 112 17996375969 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1999597330 ↔ P 17996375969 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 85, value 629. -/
theorem cell10_meet : iter 85 1999597330 = iter 85 17996375969 := by
  decide +kernel
/-- Cell 11 at j = 1695: u = 1187 + 1695*4096 = 6943907, B = 3999690514, arrivals 113/97. -/
theorem cell11_arrivals :
    iter 113 3999690514 = 1 ∧ iter 97 35997214625 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3999690514 ↔ P 35997214625 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 112, value 2. -/
theorem cell11_meet : iter 112 3999690514 = iter 112 35997214625 := by
  decide +kernel
/-- Cell 12 at j = 1695: u = 7331 + 1695*8192 = 13892771, B = 8002236178, arrivals 141/217. -/
theorem cell12_arrivals :
    iter 141 8002236178 = 1 ∧ iter 217 72020125601 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8002236178 ↔ P 72020125601 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 216, value 2. -/
theorem cell12_meet : iter 216 8002236178 = iter 216 72020125601 := by
  decide +kernel
/-- Cell 13 at j = 1695: u = 3235 + 1695*16384 = 27774115, B = 15997890322, arrivals 153/256. -/
theorem cell13_arrivals :
    iter 153 15997890322 = 1 ∧ iter 256 143981012897 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15997890322 ↔ P 143981012897 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15997890322 ≠ iter k 143981012897 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1695: u = 11427 + 1695*32768 = 55553187, B = 31998635794, arrivals 146/154. -/
theorem cell14_arrivals :
    iter 146 31998635794 = 1 ∧ iter 154 287987722145 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31998635794 ↔ P 287987722145 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 153, value 2. -/
theorem cell14_meet : iter 153 31998635794 = iter 153 287987722145 := by
  decide +kernel
/-- Cell 16 at j = 1695: u = 27811 + 1695*131072 = 222194851, B = 127984234258, arrivals 145/156. -/
theorem cell16_arrivals :
    iter 145 127984234258 = 1 ∧ iter 156 1151858108321 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127984234258 ↔ P 1151858108321 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 127984234258 ≠ iter k 1151858108321 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1695: u = 224419 + 1695*262144 = 444558499, B = 256065695506, arrivals 203/184. -/
theorem cell17_arrivals :
    iter 203 256065695506 = 1 ∧ iter 184 2304591259553 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256065695506 ↔ P 2304591259553 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 256065695506 ≠ iter k 2304591259553 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1695: u = 93347 + 1695*524288 = 888761507, B = 511926628114, arrivals 150/150. -/
theorem cell18_arrivals :
    iter 150 511926628114 = 1 ∧ iter 150 4607339653025 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 511926628114 ↔ P 4607339653025 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 99, value 21476. -/
theorem cell18_meet : iter 99 511926628114 = iter 99 4607339653025 := by
  decide +kernel
/-- Cell 28 at j = 1695: u = 409824419 + 1695*452984832 = 768219114659, B = 442494210043666, arrivals 125/266. -/
theorem cell28_arrivals :
    iter 125 442494210043666 = 1 ∧ iter 266 3982447890392993 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 442494210043666 ↔ P 3982447890392993 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 442494210043666 ≠ iter k 3982447890392993 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1695: [0, 1, 4, 6, 13, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1952722 ≠ iter k 17574497 ∧
    iter k 3905938 ≠ iter k 35153441 ∧
    iter k 31253266 ≠ iter k 281279393 ∧
    iter k 125026066 ≠ iter k 1125234593 ∧
    iter k 15997890322 ≠ iter k 143981012897 ∧
    iter k 127984234258 ≠ iter k 1151858108321 ∧
    iter k 256065695506 ≠ iter k 2304591259553 ∧
    iter k 442494210043666 ≠ iter k 3982447890392993 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1695
