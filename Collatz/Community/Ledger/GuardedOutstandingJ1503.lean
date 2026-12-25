set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1503.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1503, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1503 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1503.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1503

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










/-- Cell 0 at j = 1503: u = 0 + 1503*2 = 3006, B = 1731538, arrivals 151/70. -/
theorem cell0_arrivals :
    iter 151 1731538 = 1 ∧ iter 70 15583841 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1731538 ↔ P 15583841 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1731538 ≠ iter k 15583841 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1503: u = 1 + 1503*4 = 6013, B = 3463570, arrivals 79/87. -/
theorem cell1_arrivals :
    iter 79 3463570 = 1 ∧ iter 87 31172129 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3463570 ↔ P 31172129 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 86, value 2. -/
theorem cell1_meet : iter 86 3463570 = iter 86 31172129 := by
  decide +kernel
/-- Cell 2 at j = 1503: u = 7 + 1503*8 = 12031, B = 6929938, arrivals 88/88. -/
theorem cell2_arrivals :
    iter 88 6929938 = 1 ∧ iter 88 62369441 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6929938 ↔ P 62369441 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 23, value 439031. -/
theorem cell2_meet : iter 23 6929938 = iter 23 62369441 := by
  decide +kernel
/-- Cell 3 at j = 1503: u = 11 + 1503*16 = 24059, B = 13858066, arrivals 108/154. -/
theorem cell3_arrivals :
    iter 108 13858066 = 1 ∧ iter 154 124722593 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13858066 ↔ P 124722593 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 153, value 2. -/
theorem cell3_meet : iter 153 13858066 = iter 153 124722593 := by
  decide +kernel
/-- Cell 4 at j = 1503: u = 19 + 1503*32 = 48115, B = 27714322, arrivals 147/82. -/
theorem cell4_arrivals :
    iter 147 27714322 = 1 ∧ iter 82 249428897 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27714322 ↔ P 249428897 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 27714322 ≠ iter k 249428897 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1503: u = 3 + 1503*64 = 96195, B = 55408402, arrivals 75/156. -/
theorem cell5_arrivals :
    iter 75 55408402 = 1 ∧ iter 156 498675617 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55408402 ↔ P 498675617 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 55408402 ≠ iter k 498675617 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1503: u = 99 + 1503*128 = 192483, B = 110870290, arrivals 111/149. -/
theorem cell6_arrivals :
    iter 111 110870290 = 1 ∧ iter 149 997832609 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110870290 ↔ P 997832609 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 148, value 2. -/
theorem cell6_meet : iter 148 110870290 = iter 148 997832609 := by
  decide +kernel
/-- Cell 7 at j = 1503: u = 35 + 1503*256 = 384803, B = 221646610, arrivals 142/142. -/
theorem cell7_arrivals :
    iter 142 221646610 = 1 ∧ iter 142 1994819489 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221646610 ↔ P 1994819489 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 49926800. -/
theorem cell7_meet : iter 18 221646610 = iter 18 1994819489 := by
  decide +kernel
/-- Cell 8 at j = 1503: u = 419 + 1503*512 = 769955, B = 443494162, arrivals 113/113. -/
theorem cell8_arrivals :
    iter 113 443494162 = 1 ∧ iter 113 3991447457 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 443494162 ↔ P 3991447457 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 41, value 703208. -/
theorem cell8_meet : iter 41 443494162 = iter 41 3991447457 := by
  decide +kernel
/-- Cell 9 at j = 1503: u = 675 + 1503*1024 = 1539747, B = 886894354, arrivals 95/95. -/
theorem cell9_arrivals :
    iter 95 886894354 = 1 ∧ iter 95 7982049185 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 886894354 ↔ P 7982049185 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 7023395. -/
theorem cell9_meet : iter 26 886894354 = iter 26 7982049185 := by
  decide +kernel
/-- Cell 10 at j = 1503: u = 163 + 1503*2048 = 3078307, B = 1773104914, arrivals 96/145. -/
theorem cell10_arrivals :
    iter 96 1773104914 = 1 ∧ iter 145 15957944225 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1773104914 ↔ P 15957944225 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1773104914 ≠ iter k 15957944225 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1503: u = 1187 + 1503*4096 = 6157475, B = 3546705682, arrivals 219/146. -/
theorem cell11_arrivals :
    iter 219 3546705682 = 1 ∧ iter 146 31920351137 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3546705682 ↔ P 31920351137 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3546705682 ≠ iter k 31920351137 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1503: u = 7331 + 1503*8192 = 12319907, B = 7096266514, arrivals 117/163. -/
theorem cell12_arrivals :
    iter 117 7096266514 = 1 ∧ iter 163 63866398625 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7096266514 ↔ P 63866398625 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 162, value 2. -/
theorem cell12_meet : iter 162 7096266514 = iter 162 63866398625 := by
  decide +kernel
/-- Cell 13 at j = 1503: u = 3235 + 1503*16384 = 24628387, B = 14185950994, arrivals 132/121. -/
theorem cell13_arrivals :
    iter 132 14185950994 = 1 ∧ iter 121 127673558945 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14185950994 ↔ P 127673558945 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 14185950994 ≠ iter k 127673558945 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1503: u = 11427 + 1503*32768 = 49261731, B = 28374757138, arrivals 119/187. -/
theorem cell14_arrivals :
    iter 119 28374757138 = 1 ∧ iter 187 255372814241 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28374757138 ↔ P 255372814241 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 186, value 2. -/
theorem cell14_meet : iter 186 28374757138 = iter 186 255372814241 := by
  decide +kernel
/-- Cell 16 at j = 1503: u = 27811 + 1503*131072 = 197029027, B = 113488719634, arrivals 94/94. -/
theorem cell16_arrivals :
    iter 94 113488719634 = 1 ∧ iter 94 1021398476705 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113488719634 ↔ P 1021398476705 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 57, value 222410. -/
theorem cell16_meet : iter 57 113488719634 = iter 57 1021398476705 := by
  decide +kernel
/-- Cell 17 at j = 1503: u = 224419 + 1503*262144 = 394226851, B = 227074666258, arrivals 179/125. -/
theorem cell17_arrivals :
    iter 179 227074666258 = 1 ∧ iter 125 2043671996321 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227074666258 ↔ P 2043671996321 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 178, value 2. -/
theorem cell17_meet : iter 178 227074666258 = iter 178 2043671996321 := by
  decide +kernel
/-- Cell 18 at j = 1503: u = 93347 + 1503*524288 = 788098211, B = 453944569618, arrivals 104/226. -/
theorem cell18_arrivals :
    iter 104 453944569618 = 1 ∧ iter 226 4085501126561 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 453944569618 ↔ P 4085501126561 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 225, value 2. -/
theorem cell18_meet : iter 225 453944569618 = iter 225 4085501126561 := by
  decide +kernel
/-- Cell 28 at j = 1503: u = 409824419 + 1503*452984832 = 681246026915, B = 392397711503122, arrivals 231/258. -/
theorem cell28_arrivals :
    iter 231 392397711503122 = 1 ∧ iter 258 3531579403528097 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 392397711503122 ↔ P 3531579403528097 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 392397711503122 ≠ iter k 3531579403528097 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1503: [0, 4, 5, 10, 11, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1731538 ≠ iter k 15583841 ∧
    iter k 27714322 ≠ iter k 249428897 ∧
    iter k 55408402 ≠ iter k 498675617 ∧
    iter k 1773104914 ≠ iter k 15957944225 ∧
    iter k 3546705682 ≠ iter k 31920351137 ∧
    iter k 14185950994 ≠ iter k 127673558945 ∧
    iter k 392397711503122 ≠ iter k 3531579403528097 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1503
