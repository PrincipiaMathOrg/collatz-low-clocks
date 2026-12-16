set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 51.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 51, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 51 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 51.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ51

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










/-- Cell 0 at j = 51: u = 0 + 51*2 = 102, B = 58834, arrivals 127/127. -/
theorem cell0_arrivals :
    iter 127 58834 = 1 ∧ iter 127 529505 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58834 ↔ P 529505 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 32, value 15923. -/
theorem cell0_meet : iter 32 58834 = iter 32 529505 := by
  decide +kernel
/-- Cell 1 at j = 51: u = 1 + 51*4 = 205, B = 118162, arrivals 52/71. -/
theorem cell1_arrivals :
    iter 52 118162 = 1 ∧ iter 71 1063457 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118162 ↔ P 1063457 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 118162 ≠ iter k 1063457 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 51: u = 7 + 51*8 = 415, B = 239122, arrivals 56/118. -/
theorem cell2_arrivals :
    iter 56 239122 = 1 ∧ iter 118 2152097 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239122 ↔ P 2152097 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 117, value 2. -/
theorem cell2_meet : iter 117 239122 = iter 117 2152097 := by
  decide +kernel
/-- Cell 3 at j = 51: u = 11 + 51*16 = 827, B = 476434, arrivals 119/92. -/
theorem cell3_arrivals :
    iter 119 476434 = 1 ∧ iter 92 4287905 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 476434 ↔ P 4287905 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 476434 ≠ iter k 4287905 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 51: u = 19 + 51*32 = 1651, B = 951058, arrivals 69/69. -/
theorem cell4_arrivals :
    iter 69 951058 = 1 ∧ iter 69 8559521 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 951058 ↔ P 8559521 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 58, value 227. -/
theorem cell4_meet : iter 58 951058 = iter 58 8559521 := by
  decide +kernel
/-- Cell 5 at j = 51: u = 3 + 51*64 = 3267, B = 1881874, arrivals 132/140. -/
theorem cell5_arrivals :
    iter 132 1881874 = 1 ∧ iter 140 16936865 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1881874 ↔ P 16936865 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 139, value 2. -/
theorem cell5_meet : iter 139 1881874 = iter 139 16936865 := by
  decide +kernel
/-- Cell 6 at j = 51: u = 99 + 51*128 = 6627, B = 3817234, arrivals 160/87. -/
theorem cell6_arrivals :
    iter 160 3817234 = 1 ∧ iter 87 34355105 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3817234 ↔ P 34355105 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 3817234 ≠ iter k 34355105 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 51: u = 35 + 51*256 = 13091, B = 7540498, arrivals 218/218. -/
theorem cell7_arrivals :
    iter 218 7540498 = 1 ∧ iter 218 67864481 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7540498 ↔ P 67864481 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 2547794. -/
theorem cell7_meet : iter 19 7540498 = iter 19 67864481 := by
  decide +kernel
/-- Cell 8 at j = 51: u = 419 + 51*512 = 26531, B = 15281938, arrivals 162/89. -/
theorem cell8_arrivals :
    iter 162 15281938 = 1 ∧ iter 89 137537441 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15281938 ↔ P 137537441 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 15281938 ≠ iter k 137537441 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 51: u = 675 + 51*1024 = 52899, B = 30469906, arrivals 74/98. -/
theorem cell9_arrivals :
    iter 74 30469906 = 1 ∧ iter 98 274229153 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30469906 ↔ P 274229153 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 97, value 2. -/
theorem cell9_meet : iter 97 30469906 = iter 97 274229153 := by
  decide +kernel
/-- Cell 10 at j = 51: u = 163 + 51*2048 = 104611, B = 60256018, arrivals 137/126. -/
theorem cell10_arrivals :
    iter 137 60256018 = 1 ∧ iter 126 542304161 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60256018 ↔ P 542304161 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 60256018 ≠ iter k 542304161 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 51: u = 1187 + 51*4096 = 210083, B = 121007890, arrivals 184/108. -/
theorem cell11_arrivals :
    iter 184 121007890 = 1 ∧ iter 108 1089071009 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121007890 ↔ P 1089071009 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 183, value 2. -/
theorem cell11_meet : iter 183 121007890 = iter 183 1089071009 := by
  decide +kernel
/-- Cell 12 at j = 51: u = 7331 + 51*8192 = 425123, B = 244870930, arrivals 66/185. -/
theorem cell12_arrivals :
    iter 66 244870930 = 1 ∧ iter 185 2203838369 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244870930 ↔ P 2203838369 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 244870930 ≠ iter k 2203838369 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 51: u = 3235 + 51*16384 = 838819, B = 483159826, arrivals 110/113. -/
theorem cell13_arrivals :
    iter 110 483159826 = 1 ∧ iter 113 4348438433 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 483159826 ↔ P 4348438433 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 483159826 ≠ iter k 4348438433 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 51: u = 11427 + 51*32768 = 1682595, B = 969174802, arrivals 163/168. -/
theorem cell14_arrivals :
    iter 163 969174802 = 1 ∧ iter 168 8722573217 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 969174802 ↔ P 8722573217 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 969174802 ≠ iter k 8722573217 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 51: u = 27811 + 51*131072 = 6712483, B = 3866390290, arrivals 235/170. -/
theorem cell16_arrivals :
    iter 235 3866390290 = 1 ∧ iter 170 34797512609 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3866390290 ↔ P 34797512609 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 3866390290 ≠ iter k 34797512609 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 51: u = 224419 + 51*262144 = 13593763, B = 7830007570, arrivals 106/106. -/
theorem cell17_arrivals :
    iter 106 7830007570 = 1 ∧ iter 106 70470068129 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7830007570 ↔ P 70470068129 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 62, value 1048727. -/
theorem cell17_meet : iter 62 7830007570 = iter 62 70470068129 := by
  decide +kernel
/-- Cell 18 at j = 51: u = 93347 + 51*524288 = 26832035, B = 15455252242, arrivals 145/126. -/
theorem cell18_arrivals :
    iter 145 15455252242 = 1 ∧ iter 126 139097270177 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15455252242 ↔ P 139097270177 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 15455252242 ≠ iter k 139097270177 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 51: u = 409824419 + 51*452984832 = 23512050851, B = 13542941290258, arrivals 169/169. -/
theorem cell28_arrivals :
    iter 169 13542941290258 = 1 ∧ iter 169 121886471612321 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13542941290258 ↔ P 121886471612321 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 123, value 668. -/
theorem cell28_meet : iter 123 13542941290258 = iter 123 121886471612321 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 51: [1, 3, 6, 8, 10, 12, 13, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 118162 ≠ iter k 1063457 ∧
    iter k 476434 ≠ iter k 4287905 ∧
    iter k 3817234 ≠ iter k 34355105 ∧
    iter k 15281938 ≠ iter k 137537441 ∧
    iter k 60256018 ≠ iter k 542304161 ∧
    iter k 244870930 ≠ iter k 2203838369 ∧
    iter k 483159826 ≠ iter k 4348438433 ∧
    iter k 969174802 ≠ iter k 8722573217 ∧
    iter k 3866390290 ≠ iter k 34797512609 ∧
    iter k 15455252242 ≠ iter k 139097270177 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ51
