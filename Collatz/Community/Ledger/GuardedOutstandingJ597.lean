set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 597.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 597, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 597 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 597.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ597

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










/-- Cell 0 at j = 597: u = 0 + 597*2 = 1194, B = 687826, arrivals 129/110. -/
theorem cell0_arrivals :
    iter 129 687826 = 1 ∧ iter 110 6190433 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 687826 ↔ P 6190433 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 687826 ≠ iter k 6190433 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 597: u = 1 + 597*4 = 2389, B = 1376146, arrivals 130/168. -/
theorem cell1_arrivals :
    iter 130 1376146 = 1 ∧ iter 168 12385313 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1376146 ↔ P 12385313 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 167, value 2. -/
theorem cell1_meet : iter 167 1376146 = iter 167 12385313 := by
  decide +kernel
/-- Cell 2 at j = 597: u = 7 + 597*8 = 4783, B = 2755090, arrivals 112/112. -/
theorem cell2_arrivals :
    iter 112 2755090 = 1 ∧ iter 112 24795809 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2755090 ↔ P 24795809 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 94, value 101. -/
theorem cell2_meet : iter 94 2755090 = iter 94 24795809 := by
  decide +kernel
/-- Cell 3 at j = 597: u = 11 + 597*16 = 9563, B = 5508370, arrivals 78/75. -/
theorem cell3_arrivals :
    iter 78 5508370 = 1 ∧ iter 75 49575329 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5508370 ↔ P 49575329 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5508370 ≠ iter k 49575329 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 597: u = 19 + 597*32 = 19123, B = 11014930, arrivals 171/125. -/
theorem cell4_arrivals :
    iter 171 11014930 = 1 ∧ iter 125 99134369 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11014930 ↔ P 99134369 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 170, value 2. -/
theorem cell4_meet : iter 170 11014930 = iter 170 99134369 := by
  decide +kernel
/-- Cell 5 at j = 597: u = 3 + 597*64 = 38211, B = 22009618, arrivals 115/77. -/
theorem cell5_arrivals :
    iter 115 22009618 = 1 ∧ iter 77 198086561 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22009618 ↔ P 198086561 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 114, value 2. -/
theorem cell5_meet : iter 114 22009618 = iter 114 198086561 := by
  decide +kernel
/-- Cell 6 at j = 597: u = 99 + 597*128 = 76515, B = 44072722, arrivals 116/108. -/
theorem cell6_arrivals :
    iter 116 44072722 = 1 ∧ iter 108 396654497 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44072722 ↔ P 396654497 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 115, value 2. -/
theorem cell6_meet : iter 115 44072722 = iter 115 396654497 := by
  decide +kernel
/-- Cell 7 at j = 597: u = 35 + 597*256 = 152867, B = 88051474, arrivals 117/117. -/
theorem cell7_arrivals :
    iter 117 88051474 = 1 ∧ iter 117 792463265 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88051474 ↔ P 792463265 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 39, value 558461. -/
theorem cell7_meet : iter 39 88051474 = iter 39 792463265 := by
  decide +kernel
/-- Cell 8 at j = 597: u = 419 + 597*512 = 306083, B = 176303890, arrivals 137/137. -/
theorem cell8_arrivals :
    iter 137 176303890 = 1 ∧ iter 137 1586735009 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176303890 ↔ P 1586735009 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 71, value 47. -/
theorem cell8_meet : iter 71 176303890 = iter 71 1586735009 := by
  decide +kernel
/-- Cell 9 at j = 597: u = 675 + 597*1024 = 612003, B = 352513810, arrivals 84/84. -/
theorem cell9_arrivals :
    iter 84 352513810 = 1 ∧ iter 84 3172624289 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 352513810 ↔ P 3172624289 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 7444235. -/
theorem cell9_meet : iter 23 352513810 = iter 23 3172624289 := by
  decide +kernel
/-- Cell 10 at j = 597: u = 163 + 597*2048 = 1222819, B = 704343826, arrivals 120/120. -/
theorem cell10_arrivals :
    iter 120 704343826 = 1 ∧ iter 120 6339094433 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 704343826 ↔ P 6339094433 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 51, value 7155668. -/
theorem cell10_meet : iter 51 704343826 = iter 51 6339094433 := by
  decide +kernel
/-- Cell 11 at j = 597: u = 1187 + 597*4096 = 2446499, B = 1409183506, arrivals 167/167. -/
theorem cell11_arrivals :
    iter 167 1409183506 = 1 ∧ iter 167 12682651553 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1409183506 ↔ P 12682651553 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 33, value 21185516. -/
theorem cell11_meet : iter 33 1409183506 = iter 33 12682651553 := by
  decide +kernel
/-- Cell 12 at j = 597: u = 7331 + 597*8192 = 4897955, B = 2821222162, arrivals 87/149. -/
theorem cell12_arrivals :
    iter 87 2821222162 = 1 ∧ iter 149 25390999457 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2821222162 ↔ P 25390999457 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 148, value 2. -/
theorem cell12_meet : iter 148 2821222162 = iter 148 25390999457 := by
  decide +kernel
/-- Cell 13 at j = 597: u = 3235 + 597*16384 = 9784483, B = 5635862290, arrivals 123/226. -/
theorem cell13_arrivals :
    iter 123 5635862290 = 1 ∧ iter 226 50722760609 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5635862290 ↔ P 50722760609 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5635862290 ≠ iter k 50722760609 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 597: u = 11427 + 597*32768 = 19573923, B = 11274579730, arrivals 124/127. -/
theorem cell14_arrivals :
    iter 124 11274579730 = 1 ∧ iter 127 101471217569 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11274579730 ↔ P 101471217569 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 11274579730 ≠ iter k 101471217569 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 597: u = 27811 + 597*131072 = 78277795, B = 45088010002, arrivals 126/202. -/
theorem cell16_arrivals :
    iter 126 45088010002 = 1 ∧ iter 202 405792090017 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45088010002 ↔ P 405792090017 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 201, value 2. -/
theorem cell16_meet : iter 201 45088010002 = iter 201 405792090017 := by
  decide +kernel
/-- Cell 17 at j = 597: u = 224419 + 597*262144 = 156724387, B = 90273246994, arrivals 127/154. -/
theorem cell17_arrivals :
    iter 127 90273246994 = 1 ∧ iter 154 812459222945 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90273246994 ↔ P 812459222945 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 90273246994 ≠ iter k 812459222945 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 597: u = 93347 + 597*524288 = 313093283, B = 180341731090, arrivals 158/239. -/
theorem cell18_arrivals :
    iter 158 180341731090 = 1 ∧ iter 239 1623075579809 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180341731090 ↔ P 1623075579809 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 180341731090 ≠ iter k 1623075579809 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 597: u = 409824419 + 597*452984832 = 270841769123, B = 156004859014930, arrivals 136/160. -/
theorem cell28_arrivals :
    iter 136 156004859014930 = 1 ∧ iter 160 1404043731134369 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156004859014930 ↔ P 1404043731134369 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 159, value 2. -/
theorem cell28_meet : iter 159 156004859014930 = iter 159 1404043731134369 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 597: [0, 3, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 687826 ≠ iter k 6190433 ∧
    iter k 5508370 ≠ iter k 49575329 ∧
    iter k 5635862290 ≠ iter k 50722760609 ∧
    iter k 11274579730 ≠ iter k 101471217569 ∧
    iter k 90273246994 ≠ iter k 812459222945 ∧
    iter k 180341731090 ≠ iter k 1623075579809 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ597
