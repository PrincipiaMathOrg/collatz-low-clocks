set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4126.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4126, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4126 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4126.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4126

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










/-- Cell 0 at j = 4126: u = 0 + 4126*2 = 8252, B = 4753234, arrivals 84/84. -/
theorem cell0_arrivals :
    iter 84 4753234 = 1 ∧ iter 84 42779105 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4753234 ↔ P 42779105 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 62, value 17192. -/
theorem cell0_meet : iter 62 4753234 = iter 62 42779105 := by
  decide +kernel
/-- Cell 1 at j = 4126: u = 1 + 4126*4 = 16505, B = 9506962, arrivals 85/117. -/
theorem cell1_arrivals :
    iter 85 9506962 = 1 ∧ iter 117 85562657 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9506962 ↔ P 85562657 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 116, value 2. -/
theorem cell1_meet : iter 116 9506962 = iter 116 85562657 := by
  decide +kernel
/-- Cell 2 at j = 4126: u = 7 + 4126*8 = 33015, B = 19016722, arrivals 129/175. -/
theorem cell2_arrivals :
    iter 129 19016722 = 1 ∧ iter 175 171150497 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19016722 ↔ P 171150497 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 174, value 2. -/
theorem cell2_meet : iter 174 19016722 = iter 174 171150497 := by
  decide +kernel
/-- Cell 3 at j = 4126: u = 11 + 4126*16 = 66027, B = 38031634, arrivals 138/138. -/
theorem cell3_arrivals :
    iter 138 38031634 = 1 ∧ iter 138 342284705 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38031634 ↔ P 342284705 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 21, value 3212543. -/
theorem cell3_meet : iter 21 38031634 = iter 21 342284705 := by
  decide +kernel
/-- Cell 4 at j = 4126: u = 19 + 4126*32 = 132051, B = 76061458, arrivals 74/158. -/
theorem cell4_arrivals :
    iter 74 76061458 = 1 ∧ iter 158 684553121 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76061458 ↔ P 684553121 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 157, value 2. -/
theorem cell4_meet : iter 157 76061458 = iter 157 684553121 := by
  decide +kernel
/-- Cell 5 at j = 4126: u = 3 + 4126*64 = 264067, B = 152102674, arrivals 89/89. -/
theorem cell5_arrivals :
    iter 89 152102674 = 1 ∧ iter 89 1368924065 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152102674 ↔ P 1368924065 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 82, value 128. -/
theorem cell5_meet : iter 82 152102674 = iter 82 1368924065 := by
  decide +kernel
/-- Cell 6 at j = 4126: u = 99 + 4126*128 = 528227, B = 304258834, arrivals 106/76. -/
theorem cell6_arrivals :
    iter 106 304258834 = 1 ∧ iter 76 2738329505 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304258834 ↔ P 2738329505 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 105, value 2. -/
theorem cell6_meet : iter 105 304258834 = iter 105 2738329505 := by
  decide +kernel
/-- Cell 7 at j = 4126: u = 35 + 4126*256 = 1056291, B = 608423698, arrivals 107/107. -/
theorem cell7_arrivals :
    iter 107 608423698 = 1 ∧ iter 107 5475813281 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 608423698 ↔ P 5475813281 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 78, value 911. -/
theorem cell7_meet : iter 78 608423698 = iter 78 5475813281 := by
  decide +kernel
/-- Cell 8 at j = 4126: u = 419 + 4126*512 = 2112931, B = 1217048338, arrivals 124/124. -/
theorem cell8_arrivals :
    iter 124 1217048338 = 1 ∧ iter 124 10953435041 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1217048338 ↔ P 10953435041 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 137072540. -/
theorem cell8_meet : iter 19 1217048338 = iter 19 10953435041 := by
  decide +kernel
/-- Cell 9 at j = 4126: u = 675 + 4126*1024 = 4225699, B = 2434002706, arrivals 109/163. -/
theorem cell9_arrivals :
    iter 109 2434002706 = 1 ∧ iter 163 21906024353 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2434002706 ↔ P 21906024353 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 162, value 2. -/
theorem cell9_meet : iter 162 2434002706 = iter 162 21906024353 := by
  decide +kernel
/-- Cell 10 at j = 4126: u = 163 + 4126*2048 = 8450211, B = 4867321618, arrivals 94/94. -/
theorem cell10_arrivals :
    iter 94 4867321618 = 1 ∧ iter 94 43805894561 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4867321618 ↔ P 43805894561 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 64, value 488936. -/
theorem cell10_meet : iter 64 4867321618 = iter 64 43805894561 := by
  decide +kernel
/-- Cell 11 at j = 4126: u = 1187 + 4126*4096 = 16901283, B = 9735139090, arrivals 192/192. -/
theorem cell11_arrivals :
    iter 192 9735139090 = 1 ∧ iter 192 87616251809 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9735139090 ↔ P 87616251809 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 38, value 123488759. -/
theorem cell11_meet : iter 38 9735139090 = iter 38 87616251809 := by
  decide +kernel
/-- Cell 12 at j = 4126: u = 7331 + 4126*8192 = 33807523, B = 19473133330, arrivals 112/166. -/
theorem cell12_arrivals :
    iter 112 19473133330 = 1 ∧ iter 166 175258199969 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19473133330 ↔ P 175258199969 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 165, value 2. -/
theorem cell12_meet : iter 165 19473133330 = iter 165 175258199969 := by
  decide +kernel
/-- Cell 13 at j = 4126: u = 3235 + 4126*16384 = 67603619, B = 38939684626, arrivals 213/194. -/
theorem cell13_arrivals :
    iter 213 38939684626 = 1 ∧ iter 194 350457161633 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38939684626 ↔ P 350457161633 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38939684626 ≠ iter k 350457161633 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4126: u = 11427 + 4126*32768 = 135212195, B = 77882224402, arrivals 187/130. -/
theorem cell14_arrivals :
    iter 187 77882224402 = 1 ∧ iter 130 700940019617 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77882224402 ↔ P 700940019617 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 77882224402 ≠ iter k 700940019617 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4126: u = 27811 + 4126*131072 = 540830883, B = 311518588690, arrivals 189/189. -/
theorem cell16_arrivals :
    iter 189 311518588690 = 1 ∧ iter 189 2803667298209 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 311518588690 ↔ P 2803667298209 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 96, value 34850. -/
theorem cell16_meet : iter 96 311518588690 = iter 96 2803667298209 := by
  decide +kernel
/-- Cell 17 at j = 4126: u = 224419 + 4126*262144 = 1081830563, B = 623134404370, arrivals 171/209. -/
theorem cell17_arrivals :
    iter 171 623134404370 = 1 ∧ iter 209 5608209639329 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 623134404370 ↔ P 5608209639329 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 208, value 2. -/
theorem cell17_meet : iter 208 623134404370 = iter 208 5608209639329 := by
  decide +kernel
/-- Cell 18 at j = 4126: u = 93347 + 4126*524288 = 2163305635, B = 1246064045842, arrivals 199/237. -/
theorem cell18_arrivals :
    iter 199 1246064045842 = 1 ∧ iter 237 11214576412577 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1246064045842 ↔ P 11214576412577 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 236, value 2. -/
theorem cell18_meet : iter 236 1246064045842 = iter 236 11214576412577 := by
  decide +kernel
/-- Cell 28 at j = 4126: u = 409824419 + 4126*452984832 = 1869425241251, B = 1076788938960658, arrivals 272/272. -/
theorem cell28_arrivals :
    iter 272 1076788938960658 = 1 ∧ iter 272 9691100450645921 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1076788938960658 ↔ P 9691100450645921 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 81, value 16243229501. -/
theorem cell28_meet : iter 81 1076788938960658 = iter 81 9691100450645921 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 4126: [13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 38939684626 ≠ iter k 350457161633 ∧
    iter k 77882224402 ≠ iter k 700940019617 :=
  ⟨cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ4126
