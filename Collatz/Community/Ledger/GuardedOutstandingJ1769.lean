set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1769.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1769, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1769 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1769.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1769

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










/-- Cell 0 at j = 1769: u = 0 + 1769*2 = 3538, B = 2037970, arrivals 148/129. -/
theorem cell0_arrivals :
    iter 148 2037970 = 1 ∧ iter 129 18341729 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2037970 ↔ P 18341729 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2037970 ≠ iter k 18341729 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1769: u = 1 + 1769*4 = 7077, B = 4076434, arrivals 92/95. -/
theorem cell1_arrivals :
    iter 92 4076434 = 1 ∧ iter 95 36687905 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4076434 ↔ P 36687905 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4076434 ≠ iter k 36687905 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1769: u = 7 + 1769*8 = 14159, B = 8155666, arrivals 169/131. -/
theorem cell2_arrivals :
    iter 169 8155666 = 1 ∧ iter 131 73400993 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8155666 ↔ P 73400993 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 168, value 2. -/
theorem cell2_meet : iter 168 8155666 = iter 168 73400993 := by
  decide +kernel
/-- Cell 3 at j = 1769: u = 11 + 1769*16 = 28315, B = 16309522, arrivals 159/132. -/
theorem cell3_arrivals :
    iter 159 16309522 = 1 ∧ iter 132 146785697 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16309522 ↔ P 146785697 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16309522 ≠ iter k 146785697 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1769: u = 19 + 1769*32 = 56627, B = 32617234, arrivals 98/98. -/
theorem cell4_arrivals :
    iter 98 32617234 = 1 ∧ iter 98 293555105 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32617234 ↔ P 293555105 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 27, value 3487034. -/
theorem cell4_meet : iter 27 32617234 = iter 27 293555105 := by
  decide +kernel
/-- Cell 5 at j = 1769: u = 3 + 1769*64 = 113219, B = 65214226, arrivals 191/191. -/
theorem cell5_arrivals :
    iter 191 65214226 = 1 ∧ iter 191 586928033 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65214226 ↔ P 586928033 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 26, value 41831417. -/
theorem cell5_meet : iter 26 65214226 = iter 26 586928033 := by
  decide +kernel
/-- Cell 6 at j = 1769: u = 99 + 1769*128 = 226531, B = 130481938, arrivals 135/154. -/
theorem cell6_arrivals :
    iter 135 130481938 = 1 ∧ iter 154 1174337441 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130481938 ↔ P 1174337441 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 130481938 ≠ iter k 1174337441 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1769: u = 35 + 1769*256 = 452899, B = 260869906, arrivals 155/155. -/
theorem cell7_arrivals :
    iter 155 260869906 = 1 ∧ iter 155 2347829153 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260869906 ↔ P 2347829153 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 39174671. -/
theorem cell7_meet : iter 17 260869906 = iter 17 2347829153 := by
  decide +kernel
/-- Cell 8 at j = 1769: u = 419 + 1769*512 = 906147, B = 521940754, arrivals 240/240. -/
theorem cell8_arrivals :
    iter 240 521940754 = 1 ∧ iter 240 4697466785 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 521940754 ↔ P 4697466785 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 29392319. -/
theorem cell8_meet : iter 20 521940754 = iter 20 4697466785 := by
  decide +kernel
/-- Cell 9 at j = 1769: u = 675 + 1769*1024 = 1812131, B = 1043787538, arrivals 157/157. -/
theorem cell9_arrivals :
    iter 157 1043787538 = 1 ∧ iter 157 9394087841 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1043787538 ↔ P 9394087841 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 29389673. -/
theorem cell9_meet : iter 21 1043787538 = iter 21 9394087841 := by
  decide +kernel
/-- Cell 10 at j = 1769: u = 163 + 1769*2048 = 3623075, B = 2086891282, arrivals 150/158. -/
theorem cell10_arrivals :
    iter 150 2086891282 = 1 ∧ iter 158 18782021537 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2086891282 ↔ P 18782021537 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 157, value 2. -/
theorem cell10_meet : iter 157 2086891282 = iter 157 18782021537 := by
  decide +kernel
/-- Cell 11 at j = 1769: u = 1187 + 1769*4096 = 7247011, B = 4174278418, arrivals 140/216. -/
theorem cell11_arrivals :
    iter 140 4174278418 = 1 ∧ iter 216 37568505761 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4174278418 ↔ P 37568505761 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 215, value 2. -/
theorem cell11_meet : iter 215 4174278418 = iter 215 37568505761 := by
  decide +kernel
/-- Cell 12 at j = 1769: u = 7331 + 1769*8192 = 14498979, B = 8351411986, arrivals 95/141. -/
theorem cell12_arrivals :
    iter 95 8351411986 = 1 ∧ iter 141 75162707873 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8351411986 ↔ P 75162707873 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 140, value 2. -/
theorem cell12_meet : iter 140 8351411986 = iter 140 75162707873 := by
  decide +kernel
/-- Cell 13 at j = 1769: u = 3235 + 1769*16384 = 28986531, B = 16696241938, arrivals 161/153. -/
theorem cell13_arrivals :
    iter 161 16696241938 = 1 ∧ iter 153 150266177441 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16696241938 ↔ P 150266177441 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 160, value 2. -/
theorem cell13_meet : iter 160 16696241938 = iter 160 150266177441 := by
  decide +kernel
/-- Cell 14 at j = 1769: u = 11427 + 1769*32768 = 57978019, B = 33395339026, arrivals 162/170. -/
theorem cell14_arrivals :
    iter 162 33395339026 = 1 ∧ iter 170 300558051233 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33395339026 ↔ P 300558051233 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 169, value 2. -/
theorem cell14_meet : iter 169 33395339026 = iter 169 300558051233 := by
  decide +kernel
/-- Cell 16 at j = 1769: u = 27811 + 1769*131072 = 231894179, B = 133571047186, arrivals 107/156. -/
theorem cell16_arrivals :
    iter 107 133571047186 = 1 ∧ iter 156 1202139424673 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133571047186 ↔ P 1202139424673 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 133571047186 ≠ iter k 1202139424673 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1769: u = 224419 + 1769*262144 = 463957155, B = 267239321362, arrivals 146/249. -/
theorem cell17_arrivals :
    iter 146 267239321362 = 1 ∧ iter 249 2405153892257 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267239321362 ↔ P 2405153892257 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 267239321362 ≠ iter k 2405153892257 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1769: u = 93347 + 1769*524288 = 927558819, B = 534273879826, arrivals 204/204. -/
theorem cell18_arrivals :
    iter 204 534273879826 = 1 ∧ iter 204 4808464918433 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 534273879826 ↔ P 4808464918433 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 101, value 50429. -/
theorem cell18_meet : iter 101 534273879826 = iter 101 4808464918433 := by
  decide +kernel
/-- Cell 28 at j = 1769: u = 409824419 + 1769*452984832 = 801739992227, B = 461802235522834, arrivals 247/247. -/
theorem cell28_arrivals :
    iter 247 461802235522834 = 1 ∧ iter 247 4156220119705505 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 461802235522834 ↔ P 4156220119705505 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 70, value 724830545. -/
theorem cell28_meet : iter 70 461802235522834 = iter 70 4156220119705505 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1769: [0, 1, 3, 6, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2037970 ≠ iter k 18341729 ∧
    iter k 4076434 ≠ iter k 36687905 ∧
    iter k 16309522 ≠ iter k 146785697 ∧
    iter k 130481938 ≠ iter k 1174337441 ∧
    iter k 133571047186 ≠ iter k 1202139424673 ∧
    iter k 267239321362 ≠ iter k 2405153892257 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1769
