set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1564.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1564, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1564 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1564.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1564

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










/-- Cell 0 at j = 1564: u = 0 + 1564*2 = 3128, B = 1801810, arrivals 151/97. -/
theorem cell0_arrivals :
    iter 151 1801810 = 1 ∧ iter 97 16216289 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1801810 ↔ P 16216289 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 150, value 2. -/
theorem cell0_meet : iter 150 1801810 = iter 150 16216289 := by
  decide +kernel
/-- Cell 1 at j = 1564: u = 1 + 1564*4 = 6257, B = 3604114, arrivals 63/152. -/
theorem cell1_arrivals :
    iter 63 3604114 = 1 ∧ iter 152 32437025 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3604114 ↔ P 32437025 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3604114 ≠ iter k 32437025 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1564: u = 7 + 1564*8 = 12519, B = 7211026, arrivals 118/126. -/
theorem cell2_arrivals :
    iter 118 7211026 = 1 ∧ iter 126 64899233 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7211026 ↔ P 64899233 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 125, value 2. -/
theorem cell2_meet : iter 125 7211026 = iter 125 64899233 := by
  decide +kernel
/-- Cell 3 at j = 1564: u = 11 + 1564*16 = 25035, B = 14420242, arrivals 127/100. -/
theorem cell3_arrivals :
    iter 127 14420242 = 1 ∧ iter 100 129782177 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14420242 ↔ P 129782177 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 14420242 ≠ iter k 129782177 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1564: u = 19 + 1564*32 = 50067, B = 28838674, arrivals 155/136. -/
theorem cell4_arrivals :
    iter 155 28838674 = 1 ∧ iter 136 259548065 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28838674 ↔ P 259548065 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 28838674 ≠ iter k 259548065 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1564: u = 3 + 1564*64 = 100099, B = 57657106, arrivals 137/99. -/
theorem cell5_arrivals :
    iter 137 57657106 = 1 ∧ iter 99 518913953 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57657106 ↔ P 518913953 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 136, value 2. -/
theorem cell5_meet : iter 136 57657106 = iter 136 518913953 := by
  decide +kernel
/-- Cell 6 at j = 1564: u = 99 + 1564*128 = 200291, B = 115367698, arrivals 157/157. -/
theorem cell6_arrivals :
    iter 157 115367698 = 1 ∧ iter 157 1038309281 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115367698 ↔ P 1038309281 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 31, value 2312570. -/
theorem cell6_meet : iter 31 115367698 = iter 31 1038309281 := by
  decide +kernel
/-- Cell 7 at j = 1564: u = 35 + 1564*256 = 400419, B = 230641426, arrivals 169/169. -/
theorem cell7_arrivals :
    iter 169 230641426 = 1 ∧ iter 169 2075772833 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230641426 ↔ P 2075772833 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 23090186. -/
theorem cell7_meet : iter 16 230641426 = iter 16 2075772833 := by
  decide +kernel
/-- Cell 8 at j = 1564: u = 419 + 1564*512 = 801187, B = 461483794, arrivals 154/70. -/
theorem cell8_arrivals :
    iter 154 461483794 = 1 ∧ iter 70 4153354145 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 461483794 ↔ P 4153354145 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 153, value 2. -/
theorem cell8_meet : iter 153 461483794 = iter 153 4153354145 := by
  decide +kernel
/-- Cell 9 at j = 1564: u = 675 + 1564*1024 = 1602211, B = 922873618, arrivals 106/106. -/
theorem cell9_arrivals :
    iter 106 922873618 = 1 ∧ iter 106 8305862561 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 922873618 ↔ P 8305862561 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 24665573. -/
theorem cell9_meet : iter 29 922873618 = iter 29 8305862561 := by
  decide +kernel
/-- Cell 10 at j = 1564: u = 163 + 1564*2048 = 3203235, B = 1845063442, arrivals 161/123. -/
theorem cell10_arrivals :
    iter 161 1845063442 = 1 ∧ iter 123 16605570977 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1845063442 ↔ P 16605570977 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 160, value 2. -/
theorem cell10_meet : iter 160 1845063442 = iter 160 16605570977 := by
  decide +kernel
/-- Cell 11 at j = 1564: u = 1187 + 1564*4096 = 6407331, B = 3690622738, arrivals 105/105. -/
theorem cell11_arrivals :
    iter 105 3690622738 = 1 ∧ iter 105 33215604641 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3690622738 ↔ P 33215604641 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 35, value 124839974. -/
theorem cell11_meet : iter 35 3690622738 = iter 35 33215604641 := by
  decide +kernel
/-- Cell 12 at j = 1564: u = 7331 + 1564*8192 = 12819619, B = 7384100626, arrivals 128/109. -/
theorem cell12_arrivals :
    iter 128 7384100626 = 1 ∧ iter 109 66456905633 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7384100626 ↔ P 66456905633 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7384100626 ≠ iter k 66456905633 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1564: u = 3235 + 1564*16384 = 25627811, B = 14761619218, arrivals 191/259. -/
theorem cell13_arrivals :
    iter 191 14761619218 = 1 ∧ iter 259 132854572961 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14761619218 ↔ P 132854572961 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 258, value 2. -/
theorem cell13_meet : iter 258 14761619218 = iter 258 132854572961 := by
  decide +kernel
/-- Cell 14 at j = 1564: u = 11427 + 1564*32768 = 51260579, B = 29526093586, arrivals 165/165. -/
theorem cell14_arrivals :
    iter 165 29526093586 = 1 ∧ iter 165 265734842273 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29526093586 ↔ P 265734842273 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 37, value 83229779. -/
theorem cell14_meet : iter 37 29526093586 = iter 37 265734842273 := by
  decide +kernel
/-- Cell 16 at j = 1564: u = 27811 + 1564*131072 = 205024419, B = 118094065426, arrivals 178/178. -/
theorem cell16_arrivals :
    iter 178 118094065426 = 1 ∧ iter 178 1062846588833 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118094065426 ↔ P 1062846588833 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 65, value 1977140. -/
theorem cell16_meet : iter 65 118094065426 = iter 65 1062846588833 := by
  decide +kernel
/-- Cell 17 at j = 1564: u = 224419 + 1564*262144 = 410217635, B = 236285357842, arrivals 168/271. -/
theorem cell17_arrivals :
    iter 168 236285357842 = 1 ∧ iter 271 2126568220577 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236285357842 ↔ P 2126568220577 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 236285357842 ≠ iter k 2126568220577 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1564: u = 93347 + 1564*524288 = 820079779, B = 472365952786, arrivals 131/131. -/
theorem cell18_arrivals :
    iter 131 472365952786 = 1 ∧ iter 131 4251293575073 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 472365952786 ↔ P 4251293575073 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 78, value 2111285. -/
theorem cell18_meet : iter 78 472365952786 = iter 78 4251293575073 := by
  decide +kernel
/-- Cell 28 at j = 1564: u = 409824419 + 1564*452984832 = 708878101667, B = 408313786560274, arrivals 315/193. -/
theorem cell28_arrivals :
    iter 315 408313786560274 = 1 ∧ iter 193 3674824079042465 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 408313786560274 ↔ P 3674824079042465 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 314, value 2. -/
theorem cell28_meet : iter 314 408313786560274 = iter 314 3674824079042465 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1564: [1, 3, 4, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3604114 ≠ iter k 32437025 ∧
    iter k 14420242 ≠ iter k 129782177 ∧
    iter k 28838674 ≠ iter k 259548065 ∧
    iter k 7384100626 ≠ iter k 66456905633 ∧
    iter k 236285357842 ≠ iter k 2126568220577 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1564
