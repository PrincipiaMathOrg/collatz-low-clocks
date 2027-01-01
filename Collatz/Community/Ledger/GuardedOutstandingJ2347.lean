set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2347.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2347, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2347 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2347.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2347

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










/-- Cell 0 at j = 2347: u = 0 + 2347*2 = 4694, B = 2703826, arrivals 123/234. -/
theorem cell0_arrivals :
    iter 123 2703826 = 1 ∧ iter 234 24334433 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2703826 ↔ P 24334433 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2703826 ≠ iter k 24334433 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2347: u = 1 + 2347*4 = 9389, B = 5408146, arrivals 189/78. -/
theorem cell1_arrivals :
    iter 189 5408146 = 1 ∧ iter 78 48673313 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5408146 ↔ P 48673313 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5408146 ≠ iter k 48673313 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2347: u = 7 + 2347*8 = 18783, B = 10819090, arrivals 152/152. -/
theorem cell2_arrivals :
    iter 152 10819090 = 1 ∧ iter 152 97371809 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10819090 ↔ P 97371809 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 26, value 257033. -/
theorem cell2_meet : iter 26 10819090 = iter 26 97371809 := by
  decide +kernel
/-- Cell 3 at j = 2347: u = 11 + 2347*16 = 37563, B = 21636370, arrivals 172/180. -/
theorem cell3_arrivals :
    iter 172 21636370 = 1 ∧ iter 180 194727329 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21636370 ↔ P 194727329 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 179, value 2. -/
theorem cell3_meet : iter 179 21636370 = iter 179 194727329 := by
  decide +kernel
/-- Cell 4 at j = 2347: u = 19 + 2347*32 = 75123, B = 43270930, arrivals 65/119. -/
theorem cell4_arrivals :
    iter 65 43270930 = 1 ∧ iter 119 389438369 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43270930 ↔ P 389438369 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 118, value 2. -/
theorem cell4_meet : iter 118 43270930 = iter 118 389438369 := by
  decide +kernel
/-- Cell 5 at j = 2347: u = 3 + 2347*64 = 150211, B = 86521618, arrivals 128/239. -/
theorem cell5_arrivals :
    iter 128 86521618 = 1 ∧ iter 239 778694561 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86521618 ↔ P 778694561 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 86521618 ≠ iter k 778694561 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2347: u = 99 + 2347*128 = 300515, B = 173096722, arrivals 151/183. -/
theorem cell6_arrivals :
    iter 151 173096722 = 1 ∧ iter 183 1557870497 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173096722 ↔ P 1557870497 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 182, value 2. -/
theorem cell6_meet : iter 182 173096722 = iter 182 1557870497 := by
  decide +kernel
/-- Cell 7 at j = 2347: u = 35 + 2347*256 = 600867, B = 346099474, arrivals 195/195. -/
theorem cell7_arrivals :
    iter 195 346099474 = 1 ∧ iter 195 3114895265 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 346099474 ↔ P 3114895265 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 175410704. -/
theorem cell7_meet : iter 20 346099474 = iter 20 3114895265 := by
  decide +kernel
/-- Cell 8 at j = 2347: u = 419 + 2347*512 = 1202083, B = 692399890, arrivals 85/185. -/
theorem cell8_arrivals :
    iter 85 692399890 = 1 ∧ iter 185 6231599009 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 692399890 ↔ P 6231599009 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 184, value 2. -/
theorem cell8_meet : iter 184 692399890 = iter 184 6231599009 := by
  decide +kernel
/-- Cell 9 at j = 2347: u = 675 + 2347*1024 = 2404003, B = 1384705810, arrivals 154/124. -/
theorem cell9_arrivals :
    iter 154 1384705810 = 1 ∧ iter 124 12462352289 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1384705810 ↔ P 12462352289 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 153, value 2. -/
theorem cell9_meet : iter 153 1384705810 = iter 153 12462352289 := by
  decide +kernel
/-- Cell 10 at j = 2347: u = 163 + 2347*2048 = 4806819, B = 2768727826, arrivals 71/106. -/
theorem cell10_arrivals :
    iter 71 2768727826 = 1 ∧ iter 106 24918550433 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2768727826 ↔ P 24918550433 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2768727826 ≠ iter k 24918550433 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2347: u = 1187 + 2347*4096 = 9614499, B = 5537951506, arrivals 142/142. -/
theorem cell11_arrivals :
    iter 142 5537951506 = 1 ∧ iter 142 49841563553 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5537951506 ↔ P 49841563553 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 45, value 4939319. -/
theorem cell11_meet : iter 45 5537951506 = iter 45 49841563553 := by
  decide +kernel
/-- Cell 12 at j = 2347: u = 7331 + 2347*8192 = 19233955, B = 11078758162, arrivals 143/227. -/
theorem cell12_arrivals :
    iter 143 11078758162 = 1 ∧ iter 227 99708823457 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11078758162 ↔ P 99708823457 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 226, value 2. -/
theorem cell12_meet : iter 226 11078758162 = iter 226 99708823457 := by
  decide +kernel
/-- Cell 13 at j = 2347: u = 3235 + 2347*16384 = 38456483, B = 22150934290, arrivals 155/155. -/
theorem cell13_arrivals :
    iter 155 22150934290 = 1 ∧ iter 155 199358408609 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22150934290 ↔ P 199358408609 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 62, value 8900462. -/
theorem cell13_meet : iter 62 22150934290 = iter 62 199358408609 := by
  decide +kernel
/-- Cell 14 at j = 2347: u = 11427 + 2347*32768 = 76917923, B = 44304723730, arrivals 202/202. -/
theorem cell14_arrivals :
    iter 202 44304723730 = 1 ∧ iter 202 398742513569 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44304723730 ↔ P 398742513569 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 50, value 33341231. -/
theorem cell14_meet : iter 50 44304723730 = iter 50 398742513569 := by
  decide +kernel
/-- Cell 16 at j = 2347: u = 27811 + 2347*131072 = 307653795, B = 177208586002, arrivals 223/166. -/
theorem cell16_arrivals :
    iter 223 177208586002 = 1 ∧ iter 166 1594877274017 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177208586002 ↔ P 1594877274017 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 177208586002 ≠ iter k 1594877274017 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2347: u = 224419 + 2347*262144 = 615476387, B = 354514398994, arrivals 148/178. -/
theorem cell17_arrivals :
    iter 148 354514398994 = 1 ∧ iter 178 3190629590945 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 354514398994 ↔ P 3190629590945 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 177, value 2. -/
theorem cell17_meet : iter 177 354514398994 = iter 177 3190629590945 := by
  decide +kernel
/-- Cell 18 at j = 2347: u = 93347 + 2347*524288 = 1230597283, B = 708824035090, arrivals 160/206. -/
theorem cell18_arrivals :
    iter 160 708824035090 = 1 ∧ iter 206 6379416315809 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 708824035090 ↔ P 6379416315809 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 205, value 2. -/
theorem cell18_meet : iter 205 708824035090 = iter 205 6379416315809 := by
  decide +kernel
/-- Cell 28 at j = 2347: u = 409824419 + 2347*452984832 = 1063565225123, B = 612613569670930, arrivals 265/265. -/
theorem cell28_arrivals :
    iter 265 612613569670930 = 1 ∧ iter 265 5513522127038369 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 612613569670930 ↔ P 5513522127038369 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 485681866526. -/
theorem cell28_meet : iter 42 612613569670930 = iter 42 5513522127038369 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2347: [0, 1, 5, 10, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2703826 ≠ iter k 24334433 ∧
    iter k 5408146 ≠ iter k 48673313 ∧
    iter k 86521618 ≠ iter k 778694561 ∧
    iter k 2768727826 ≠ iter k 24918550433 ∧
    iter k 177208586002 ≠ iter k 1594877274017 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell10_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2347
