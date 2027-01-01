set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 383.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 383, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 383 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 383.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ383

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










/-- Cell 0 at j = 383: u = 0 + 383*2 = 766, B = 441298, arrivals 103/95. -/
theorem cell0_arrivals :
    iter 103 441298 = 1 ∧ iter 95 3971681 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 441298 ↔ P 3971681 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 102, value 2. -/
theorem cell0_meet : iter 102 441298 = iter 102 3971681 := by
  decide +kernel
/-- Cell 1 at j = 383: u = 1 + 383*4 = 1533, B = 883090, arrivals 85/96. -/
theorem cell1_arrivals :
    iter 85 883090 = 1 ∧ iter 96 7947809 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 883090 ↔ P 7947809 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 883090 ≠ iter k 7947809 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 383: u = 7 + 383*8 = 3071, B = 1768978, arrivals 124/113. -/
theorem cell2_arrivals :
    iter 124 1768978 = 1 ∧ iter 113 15920801 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1768978 ↔ P 15920801 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1768978 ≠ iter k 15920801 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 383: u = 11 + 383*16 = 6139, B = 3536146, arrivals 87/152. -/
theorem cell3_arrivals :
    iter 87 3536146 = 1 ∧ iter 152 31825313 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3536146 ↔ P 31825313 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3536146 ≠ iter k 31825313 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 383: u = 19 + 383*32 = 12275, B = 7070482, arrivals 126/115. -/
theorem cell4_arrivals :
    iter 126 7070482 = 1 ∧ iter 115 63634337 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7070482 ↔ P 63634337 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 7070482 ≠ iter k 63634337 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 383: u = 3 + 383*64 = 24515, B = 14120722, arrivals 119/89. -/
theorem cell5_arrivals :
    iter 119 14120722 = 1 ∧ iter 89 127086497 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14120722 ↔ P 127086497 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 118, value 2. -/
theorem cell5_meet : iter 118 14120722 = iter 118 127086497 := by
  decide +kernel
/-- Cell 6 at j = 383: u = 99 + 383*128 = 49123, B = 28294930, arrivals 147/117. -/
theorem cell6_arrivals :
    iter 147 28294930 = 1 ∧ iter 117 254654369 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28294930 ↔ P 254654369 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 146, value 2. -/
theorem cell6_meet : iter 146 28294930 = iter 146 254654369 := by
  decide +kernel
/-- Cell 7 at j = 383: u = 35 + 383*256 = 98083, B = 56495890, arrivals 72/72. -/
theorem cell7_arrivals :
    iter 72 56495890 = 1 ∧ iter 72 508463009 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56495890 ↔ P 508463009 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 12725930. -/
theorem cell7_meet : iter 18 56495890 = iter 18 508463009 := by
  decide +kernel
/-- Cell 8 at j = 383: u = 419 + 383*512 = 196515, B = 113192722, arrivals 119/92. -/
theorem cell8_arrivals :
    iter 119 113192722 = 1 ∧ iter 92 1018734497 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113192722 ↔ P 1018734497 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 113192722 ≠ iter k 1018734497 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 383: u = 675 + 383*1024 = 392867, B = 226291474, arrivals 93/120. -/
theorem cell9_arrivals :
    iter 93 226291474 = 1 ∧ iter 120 2036623265 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226291474 ↔ P 2036623265 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 226291474 ≠ iter k 2036623265 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 383: u = 163 + 383*2048 = 784547, B = 451899154, arrivals 105/170. -/
theorem cell10_arrivals :
    iter 105 451899154 = 1 ∧ iter 170 4067092385 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 451899154 ↔ P 4067092385 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 451899154 ≠ iter k 4067092385 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 383: u = 1187 + 383*4096 = 1569955, B = 904294162, arrivals 95/95. -/
theorem cell11_arrivals :
    iter 95 904294162 = 1 ∧ iter 95 8138647457 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 904294162 ↔ P 8138647457 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 44, value 537698. -/
theorem cell11_meet : iter 44 904294162 = iter 44 8138647457 := by
  decide +kernel
/-- Cell 12 at j = 383: u = 7331 + 383*8192 = 3144867, B = 1811443474, arrivals 115/153. -/
theorem cell12_arrivals :
    iter 115 1811443474 = 1 ∧ iter 153 16302991265 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1811443474 ↔ P 16302991265 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 152, value 2. -/
theorem cell12_meet : iter 152 1811443474 = iter 152 16302991265 := by
  decide +kernel
/-- Cell 13 at j = 383: u = 3235 + 383*16384 = 6278307, B = 3616304914, arrivals 173/181. -/
theorem cell13_arrivals :
    iter 173 3616304914 = 1 ∧ iter 181 32546744225 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3616304914 ↔ P 32546744225 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 180, value 2. -/
theorem cell13_meet : iter 180 3616304914 = iter 180 32546744225 := by
  decide +kernel
/-- Cell 14 at j = 383: u = 11427 + 383*32768 = 12561571, B = 7235464978, arrivals 98/182. -/
theorem cell14_arrivals :
    iter 98 7235464978 = 1 ∧ iter 182 65119184801 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7235464978 ↔ P 65119184801 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 181, value 2. -/
theorem cell14_meet : iter 181 7235464978 = iter 181 65119184801 := by
  decide +kernel
/-- Cell 16 at j = 383: u = 27811 + 383*131072 = 50228387, B = 28931550994, arrivals 100/176. -/
theorem cell16_arrivals :
    iter 100 28931550994 = 1 ∧ iter 176 260383958945 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28931550994 ↔ P 260383958945 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 175, value 2. -/
theorem cell16_meet : iter 175 28931550994 = iter 175 260383958945 := by
  decide +kernel
/-- Cell 17 at j = 383: u = 224419 + 383*262144 = 100625571, B = 57960328978, arrivals 147/147. -/
theorem cell17_arrivals :
    iter 147 57960328978 = 1 ∧ iter 147 521642960801 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57960328978 ↔ P 521642960801 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 43, value 22975562. -/
theorem cell17_meet : iter 43 57960328978 = iter 43 521642960801 := by
  decide +kernel
/-- Cell 18 at j = 383: u = 93347 + 383*524288 = 200895651, B = 115715895058, arrivals 102/205. -/
theorem cell18_arrivals :
    iter 102 115715895058 = 1 ∧ iter 205 1041443055521 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115715895058 ↔ P 1041443055521 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 115715895058 ≠ iter k 1041443055521 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 383: u = 409824419 + 383*452984832 = 173903015075, B = 100168136683282, arrivals 186/302. -/
theorem cell28_arrivals :
    iter 186 100168136683282 = 1 ∧ iter 302 901513230149537 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100168136683282 ↔ P 901513230149537 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 301, value 2. -/
theorem cell28_meet : iter 301 100168136683282 = iter 301 901513230149537 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 383: [1, 2, 3, 4, 8, 9, 10, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 883090 ≠ iter k 7947809 ∧
    iter k 1768978 ≠ iter k 15920801 ∧
    iter k 3536146 ≠ iter k 31825313 ∧
    iter k 7070482 ≠ iter k 63634337 ∧
    iter k 113192722 ≠ iter k 1018734497 ∧
    iter k 226291474 ≠ iter k 2036623265 ∧
    iter k 451899154 ≠ iter k 4067092385 ∧
    iter k 115715895058 ≠ iter k 1041443055521 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ383
