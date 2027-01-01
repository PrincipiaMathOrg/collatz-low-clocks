set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3926.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3926, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3926 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3926.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3926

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










/-- Cell 0 at j = 3926: u = 0 + 3926*2 = 7852, B = 4522834, arrivals 92/92. -/
theorem cell0_arrivals :
    iter 92 4522834 = 1 ∧ iter 92 40705505 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4522834 ↔ P 40705505 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 37, value 1032689. -/
theorem cell0_meet : iter 37 4522834 = iter 37 40705505 := by
  decide +kernel
/-- Cell 1 at j = 3926: u = 1 + 3926*4 = 15705, B = 9046162, arrivals 147/120. -/
theorem cell1_arrivals :
    iter 147 9046162 = 1 ∧ iter 120 81415457 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9046162 ↔ P 81415457 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9046162 ≠ iter k 81415457 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3926: u = 7 + 3926*8 = 31415, B = 18095122, arrivals 121/167. -/
theorem cell2_arrivals :
    iter 121 18095122 = 1 ∧ iter 167 162856097 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18095122 ↔ P 162856097 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 166, value 2. -/
theorem cell2_meet : iter 166 18095122 = iter 166 162856097 := by
  decide +kernel
/-- Cell 3 at j = 3926: u = 11 + 3926*16 = 62827, B = 36188434, arrivals 168/149. -/
theorem cell3_arrivals :
    iter 168 36188434 = 1 ∧ iter 149 325695905 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36188434 ↔ P 325695905 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 36188434 ≠ iter k 325695905 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3926: u = 19 + 3926*32 = 125651, B = 72375058, arrivals 169/169. -/
theorem cell4_arrivals :
    iter 169 72375058 = 1 ∧ iter 169 651375521 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72375058 ↔ P 651375521 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 89, value 1037. -/
theorem cell4_meet : iter 89 72375058 = iter 89 651375521 := by
  decide +kernel
/-- Cell 5 at j = 3926: u = 3 + 3926*64 = 251267, B = 144729874, arrivals 97/113. -/
theorem cell5_arrivals :
    iter 97 144729874 = 1 ∧ iter 113 1302568865 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144729874 ↔ P 1302568865 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 112, value 2. -/
theorem cell5_meet : iter 112 144729874 = iter 112 1302568865 := by
  decide +kernel
/-- Cell 6 at j = 3926: u = 99 + 3926*128 = 502627, B = 289513234, arrivals 152/152. -/
theorem cell6_arrivals :
    iter 152 289513234 = 1 ∧ iter 152 2605619105 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289513234 ↔ P 2605619105 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 91, value 27983. -/
theorem cell6_meet : iter 91 289513234 = iter 91 2605619105 := by
  decide +kernel
/-- Cell 7 at j = 3926: u = 35 + 3926*256 = 1005091, B = 578932498, arrivals 99/118. -/
theorem cell7_arrivals :
    iter 99 578932498 = 1 ∧ iter 118 5210392481 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 578932498 ↔ P 5210392481 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 578932498 ≠ iter k 5210392481 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3926: u = 419 + 3926*512 = 2010531, B = 1158065938, arrivals 173/173. -/
theorem cell8_arrivals :
    iter 173 1158065938 = 1 ∧ iter 173 10422593441 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1158065938 ↔ P 10422593441 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 167, value 20. -/
theorem cell8_meet : iter 167 1158065938 = iter 167 10422593441 := by
  decide +kernel
/-- Cell 9 at j = 3926: u = 675 + 3926*1024 = 4020899, B = 2316037906, arrivals 155/155. -/
theorem cell9_arrivals :
    iter 155 2316037906 = 1 ∧ iter 155 20844341153 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2316037906 ↔ P 20844341153 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 100, value 35417. -/
theorem cell9_meet : iter 100 2316037906 = iter 100 20844341153 := by
  decide +kernel
/-- Cell 10 at j = 3926: u = 163 + 3926*2048 = 8040611, B = 4631392018, arrivals 129/118. -/
theorem cell10_arrivals :
    iter 129 4631392018 = 1 ∧ iter 118 41682528161 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4631392018 ↔ P 41682528161 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4631392018 ≠ iter k 41682528161 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3926: u = 1187 + 3926*4096 = 16082083, B = 9263279890, arrivals 260/260. -/
theorem cell11_arrivals :
    iter 260 9263279890 = 1 ∧ iter 260 83369519009 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9263279890 ↔ P 83369519009 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 34, value 7736843. -/
theorem cell11_meet : iter 34 9263279890 = iter 34 83369519009 := by
  decide +kernel
/-- Cell 12 at j = 3926: u = 7331 + 3926*8192 = 32169123, B = 18529414930, arrivals 158/123. -/
theorem cell12_arrivals :
    iter 158 18529414930 = 1 ∧ iter 123 166764734369 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18529414930 ↔ P 166764734369 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18529414930 ≠ iter k 166764734369 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3926: u = 3235 + 3926*16384 = 64326819, B = 37052247826, arrivals 170/170. -/
theorem cell13_arrivals :
    iter 170 37052247826 = 1 ∧ iter 170 333470230433 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37052247826 ↔ P 333470230433 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 34, value 278519777. -/
theorem cell13_meet : iter 34 37052247826 = iter 34 333470230433 := by
  decide +kernel
/-- Cell 14 at j = 3926: u = 11427 + 3926*32768 = 128658595, B = 74107350802, arrivals 122/225. -/
theorem cell14_arrivals :
    iter 122 74107350802 = 1 ∧ iter 225 666966157217 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74107350802 ↔ P 666966157217 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 74107350802 ≠ iter k 666966157217 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3926: u = 27811 + 3926*131072 = 514616483, B = 296419094290, arrivals 124/227. -/
theorem cell16_arrivals :
    iter 124 296419094290 = 1 ∧ iter 227 2667771848609 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296419094290 ↔ P 2667771848609 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 296419094290 ≠ iter k 2667771848609 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3926: u = 224419 + 3926*262144 = 1029401763, B = 592935415570, arrivals 182/304. -/
theorem cell17_arrivals :
    iter 182 592935415570 = 1 ∧ iter 304 5336418740129 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 592935415570 ↔ P 5336418740129 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 303, value 2. -/
theorem cell17_meet : iter 303 592935415570 = iter 303 5336418740129 := by
  decide +kernel
/-- Cell 18 at j = 3926: u = 93347 + 3926*524288 = 2058448035, B = 1185666068242, arrivals 183/175. -/
theorem cell18_arrivals :
    iter 183 1185666068242 = 1 ∧ iter 175 10670994614177 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1185666068242 ↔ P 10670994614177 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 182, value 2. -/
theorem cell18_meet : iter 182 1185666068242 = iter 182 10670994614177 := by
  decide +kernel
/-- Cell 28 at j = 3926: u = 409824419 + 3926*452984832 = 1778828274851, B = 1024605086314258, arrivals 245/337. -/
theorem cell28_arrivals :
    iter 245 1024605086314258 = 1 ∧ iter 337 9221445776828321 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1024605086314258 ↔ P 9221445776828321 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 336, value 2. -/
theorem cell28_meet : iter 336 1024605086314258 = iter 336 9221445776828321 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3926: [1, 3, 7, 10, 12, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9046162 ≠ iter k 81415457 ∧
    iter k 36188434 ≠ iter k 325695905 ∧
    iter k 578932498 ≠ iter k 5210392481 ∧
    iter k 4631392018 ≠ iter k 41682528161 ∧
    iter k 18529414930 ≠ iter k 166764734369 ∧
    iter k 74107350802 ≠ iter k 666966157217 ∧
    iter k 296419094290 ≠ iter k 2667771848609 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell7_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3926
