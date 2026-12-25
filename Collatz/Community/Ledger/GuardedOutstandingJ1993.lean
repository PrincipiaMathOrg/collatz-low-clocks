set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1993.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1993, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1993 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1993.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1993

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










/-- Cell 0 at j = 1993: u = 0 + 1993*2 = 3986, B = 2296018, arrivals 145/126. -/
theorem cell0_arrivals :
    iter 145 2296018 = 1 ∧ iter 126 20664161 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2296018 ↔ P 20664161 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2296018 ≠ iter k 20664161 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1993: u = 1 + 1993*4 = 7973, B = 4592530, arrivals 108/81. -/
theorem cell1_arrivals :
    iter 108 4592530 = 1 ∧ iter 81 41332769 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4592530 ↔ P 41332769 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4592530 ≠ iter k 41332769 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1993: u = 7 + 1993*8 = 15951, B = 9187858, arrivals 120/120. -/
theorem cell2_arrivals :
    iter 120 9187858 = 1 ∧ iter 120 82690721 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9187858 ↔ P 82690721 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 57, value 1460. -/
theorem cell2_meet : iter 57 9187858 = iter 57 82690721 := by
  decide +kernel
/-- Cell 3 at j = 1993: u = 11 + 1993*16 = 31899, B = 18373906, arrivals 83/83. -/
theorem cell3_arrivals :
    iter 83 18373906 = 1 ∧ iter 83 165365153 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18373906 ↔ P 165365153 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 56, value 5834. -/
theorem cell3_meet : iter 56 18373906 = iter 56 165365153 := by
  decide +kernel
/-- Cell 4 at j = 1993: u = 19 + 1993*32 = 63795, B = 36746002, arrivals 149/84. -/
theorem cell4_arrivals :
    iter 149 36746002 = 1 ∧ iter 84 330714017 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36746002 ↔ P 330714017 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 36746002 ≠ iter k 330714017 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1993: u = 3 + 1993*64 = 127555, B = 73471762, arrivals 150/150. -/
theorem cell5_arrivals :
    iter 150 73471762 = 1 ∧ iter 150 661245857 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73471762 ↔ P 661245857 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 93, value 5327. -/
theorem cell5_meet : iter 93 73471762 = iter 93 661245857 := by
  decide +kernel
/-- Cell 6 at j = 1993: u = 99 + 1993*128 = 255203, B = 146997010, arrivals 97/97. -/
theorem cell6_arrivals :
    iter 97 146997010 = 1 ∧ iter 97 1322973089 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146997010 ↔ P 1322973089 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 24833756. -/
theorem cell6_meet : iter 20 146997010 = iter 20 1322973089 := by
  decide +kernel
/-- Cell 7 at j = 1993: u = 35 + 1993*256 = 510243, B = 293900050, arrivals 63/63. -/
theorem cell7_arrivals :
    iter 63 293900050 = 1 ∧ iter 63 2645100449 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293900050 ↔ P 2645100449 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 44134787. -/
theorem cell7_meet : iter 17 293900050 = iter 17 2645100449 := by
  decide +kernel
/-- Cell 8 at j = 1993: u = 419 + 1993*512 = 1020835, B = 588001042, arrivals 191/191. -/
theorem cell8_arrivals :
    iter 191 588001042 = 1 ∧ iter 191 5292009377 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 588001042 ↔ P 5292009377 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 33112406. -/
theorem cell8_meet : iter 20 588001042 = iter 20 5292009377 := by
  decide +kernel
/-- Cell 9 at j = 1993: u = 675 + 1993*1024 = 2041507, B = 1175908114, arrivals 89/89. -/
theorem cell9_arrivals :
    iter 89 1175908114 = 1 ∧ iter 89 10583173025 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1175908114 ↔ P 10583173025 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 33109760. -/
theorem cell9_meet : iter 21 1175908114 = iter 21 10583173025 := by
  decide +kernel
/-- Cell 10 at j = 1993: u = 163 + 1993*2048 = 4081827, B = 2351132434, arrivals 136/98. -/
theorem cell10_arrivals :
    iter 136 2351132434 = 1 ∧ iter 98 21160191905 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2351132434 ↔ P 21160191905 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 135, value 2. -/
theorem cell10_meet : iter 135 2351132434 = iter 135 21160191905 := by
  decide +kernel
/-- Cell 11 at j = 1993: u = 1187 + 1993*4096 = 8164515, B = 4702760722, arrivals 118/118. -/
theorem cell11_arrivals :
    iter 118 4702760722 = 1 ∧ iter 118 42324846497 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4702760722 ↔ P 42324846497 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 34, value 11783468. -/
theorem cell11_meet : iter 34 4702760722 = iter 34 42324846497 := by
  decide +kernel
/-- Cell 12 at j = 1993: u = 7331 + 1993*8192 = 16333987, B = 9408376594, arrivals 103/195. -/
theorem cell12_arrivals :
    iter 103 9408376594 = 1 ∧ iter 195 84675389345 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9408376594 ↔ P 84675389345 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 194, value 2. -/
theorem cell12_meet : iter 194 9408376594 = iter 194 84675389345 := by
  decide +kernel
/-- Cell 13 at j = 1993: u = 3235 + 1993*16384 = 32656547, B = 18810171154, arrivals 169/69. -/
theorem cell13_arrivals :
    iter 169 18810171154 = 1 ∧ iter 69 169291540385 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18810171154 ↔ P 169291540385 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 168, value 2. -/
theorem cell13_meet : iter 168 18810171154 = iter 168 169291540385 := by
  decide +kernel
/-- Cell 14 at j = 1993: u = 11427 + 1993*32768 = 65318051, B = 37623197458, arrivals 121/205. -/
theorem cell14_arrivals :
    iter 121 37623197458 = 1 ∧ iter 205 338608777121 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37623197458 ↔ P 338608777121 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 204, value 2. -/
theorem cell14_meet : iter 204 37623197458 = iter 204 338608777121 := by
  decide +kernel
/-- Cell 16 at j = 1993: u = 27811 + 1993*131072 = 261254307, B = 150482480914, arrivals 180/218. -/
theorem cell16_arrivals :
    iter 180 150482480914 = 1 ∧ iter 218 1354342328225 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150482480914 ↔ P 1354342328225 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 217, value 2. -/
theorem cell16_meet : iter 217 150482480914 = iter 217 1354342328225 := by
  decide +kernel
/-- Cell 17 at j = 1993: u = 224419 + 1993*262144 = 522677411, B = 301062188818, arrivals 292/227. -/
theorem cell17_arrivals :
    iter 292 301062188818 = 1 ∧ iter 227 2709559699361 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301062188818 ↔ P 2709559699361 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 301062188818 ≠ iter k 2709559699361 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1993: u = 93347 + 1993*524288 = 1044999331, B = 601919614738, arrivals 247/109. -/
theorem cell18_arrivals :
    iter 247 601919614738 = 1 ∧ iter 109 5417276532641 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 601919614738 ↔ P 5417276532641 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 246, value 2. -/
theorem cell18_meet : iter 246 601919614738 = iter 246 5417276532641 := by
  decide +kernel
/-- Cell 28 at j = 1993: u = 409824419 + 1993*452984832 = 903208594595, B = 520248150486802, arrivals 176/176. -/
theorem cell28_arrivals :
    iter 176 520248150486802 = 1 ∧ iter 176 4682233354381217 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 520248150486802 ↔ P 4682233354381217 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 366626032454. -/
theorem cell28_meet : iter 39 520248150486802 = iter 39 4682233354381217 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1993: [0, 1, 4, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2296018 ≠ iter k 20664161 ∧
    iter k 4592530 ≠ iter k 41332769 ∧
    iter k 36746002 ≠ iter k 330714017 ∧
    iter k 301062188818 ≠ iter k 2709559699361 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1993
