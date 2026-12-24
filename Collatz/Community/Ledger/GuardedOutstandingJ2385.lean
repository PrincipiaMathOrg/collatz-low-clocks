set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2385.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2385, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2385 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2385.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2385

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










/-- Cell 0 at j = 2385: u = 0 + 2385*2 = 4770, B = 2747602, arrivals 131/112. -/
theorem cell0_arrivals :
    iter 131 2747602 = 1 ∧ iter 112 24728417 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2747602 ↔ P 24728417 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2747602 ≠ iter k 24728417 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2385: u = 1 + 2385*4 = 9541, B = 5495698, arrivals 75/132. -/
theorem cell1_arrivals :
    iter 75 5495698 = 1 ∧ iter 132 49461281 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5495698 ↔ P 49461281 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5495698 ≠ iter k 49461281 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2385: u = 7 + 2385*8 = 19087, B = 10994194, arrivals 114/171. -/
theorem cell2_arrivals :
    iter 114 10994194 = 1 ∧ iter 171 98947745 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10994194 ↔ P 98947745 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10994194 ≠ iter k 98947745 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2385: u = 11 + 2385*16 = 38171, B = 21986578, arrivals 145/199. -/
theorem cell3_arrivals :
    iter 145 21986578 = 1 ∧ iter 199 197879201 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21986578 ↔ P 197879201 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 198, value 2. -/
theorem cell3_meet : iter 198 21986578 = iter 198 197879201 := by
  decide +kernel
/-- Cell 4 at j = 2385: u = 19 + 2385*32 = 76339, B = 43971346, arrivals 135/154. -/
theorem cell4_arrivals :
    iter 135 43971346 = 1 ∧ iter 154 395742113 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43971346 ↔ P 395742113 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 43971346 ≠ iter k 395742113 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2385: u = 3 + 2385*64 = 152643, B = 87922450, arrivals 174/117. -/
theorem cell5_arrivals :
    iter 174 87922450 = 1 ∧ iter 117 791302049 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87922450 ↔ P 791302049 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 87922450 ≠ iter k 791302049 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2385: u = 99 + 2385*128 = 305379, B = 175898386, arrivals 118/118. -/
theorem cell6_arrivals :
    iter 118 175898386 = 1 ∧ iter 118 1583085473 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175898386 ↔ P 1583085473 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 22287278. -/
theorem cell6_meet : iter 22 175898386 = iter 22 1583085473 := by
  decide +kernel
/-- Cell 7 at j = 2385: u = 35 + 2385*256 = 610595, B = 351702802, arrivals 138/138. -/
theorem cell7_arrivals :
    iter 138 351702802 = 1 ∧ iter 138 3165325217 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 351702802 ↔ P 3165325217 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 52814990. -/
theorem cell7_meet : iter 17 351702802 = iter 17 3165325217 := by
  decide +kernel
/-- Cell 8 at j = 2385: u = 419 + 2385*512 = 1221539, B = 703606546, arrivals 120/120. -/
theorem cell8_arrivals :
    iter 120 703606546 = 1 ∧ iter 120 6332458913 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 703606546 ↔ P 6332458913 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 47, value 4235957. -/
theorem cell8_meet : iter 47 703606546 = iter 47 6332458913 := by
  decide +kernel
/-- Cell 9 at j = 2385: u = 675 + 2385*1024 = 2442915, B = 1407119122, arrivals 121/224. -/
theorem cell9_arrivals :
    iter 121 1407119122 = 1 ∧ iter 224 12664072097 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1407119122 ↔ P 12664072097 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1407119122 ≠ iter k 12664072097 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2385: u = 163 + 2385*2048 = 4884643, B = 2813554450, arrivals 152/152. -/
theorem cell10_arrivals :
    iter 152 2813554450 = 1 ∧ iter 152 25321990049 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2813554450 ↔ P 25321990049 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 36, value 15862007. -/
theorem cell10_meet : iter 36 2813554450 = iter 36 25321990049 := by
  decide +kernel
/-- Cell 11 at j = 2385: u = 1187 + 2385*4096 = 9770147, B = 5627604754, arrivals 107/107. -/
theorem cell11_arrivals :
    iter 107 5627604754 = 1 ∧ iter 107 50648442785 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5627604754 ↔ P 50648442785 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 31, value 112806416. -/
theorem cell11_meet : iter 31 5627604754 = iter 31 50648442785 := by
  decide +kernel
/-- Cell 12 at j = 2385: u = 7331 + 2385*8192 = 19545251, B = 11258064658, arrivals 181/284. -/
theorem cell12_arrivals :
    iter 181 11258064658 = 1 ∧ iter 284 101322581921 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11258064658 ↔ P 101322581921 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11258064658 ≠ iter k 101322581921 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2385: u = 3235 + 2385*16384 = 39079075, B = 22509547282, arrivals 125/228. -/
theorem cell13_arrivals :
    iter 125 22509547282 = 1 ∧ iter 228 202585925537 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22509547282 ↔ P 202585925537 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22509547282 ≠ iter k 202585925537 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2385: u = 11427 + 2385*32768 = 78163107, B = 45021949714, arrivals 156/175. -/
theorem cell14_arrivals :
    iter 156 45021949714 = 1 ∧ iter 175 405197547425 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45021949714 ↔ P 405197547425 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 45021949714 ≠ iter k 405197547425 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2385: u = 27811 + 2385*131072 = 312634531, B = 180077489938, arrivals 212/128. -/
theorem cell16_arrivals :
    iter 212 180077489938 = 1 ∧ iter 128 1620697409441 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180077489938 ↔ P 1620697409441 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 211, value 2. -/
theorem cell16_meet : iter 211 180077489938 = iter 211 1620697409441 := by
  decide +kernel
/-- Cell 17 at j = 2385: u = 224419 + 2385*262144 = 625437859, B = 360252206866, arrivals 186/186. -/
theorem cell17_arrivals :
    iter 186 360252206866 = 1 ∧ iter 186 3242269861793 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 360252206866 ↔ P 3242269861793 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 80, value 134183. -/
theorem cell17_meet : iter 80 360252206866 = iter 80 3242269861793 := by
  decide +kernel
/-- Cell 18 at j = 2385: u = 93347 + 2385*524288 = 1250520227, B = 720299650834, arrivals 130/130. -/
theorem cell18_arrivals :
    iter 130 720299650834 = 1 ∧ iter 130 6482696857505 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 720299650834 ↔ P 6482696857505 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 44, value 428291786. -/
theorem cell18_meet : iter 44 720299650834 = iter 44 6482696857505 := by
  decide +kernel
/-- Cell 28 at j = 2385: u = 409824419 + 2385*452984832 = 1080778648739, B = 622528501673746, arrivals 165/276. -/
theorem cell28_arrivals :
    iter 165 622528501673746 = 1 ∧ iter 276 5602756515063713 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 622528501673746 ↔ P 5602756515063713 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 622528501673746 ≠ iter k 5602756515063713 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 2385: [0, 1, 2, 4, 5, 9, 12, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2747602 ≠ iter k 24728417 ∧
    iter k 5495698 ≠ iter k 49461281 ∧
    iter k 10994194 ≠ iter k 98947745 ∧
    iter k 43971346 ≠ iter k 395742113 ∧
    iter k 87922450 ≠ iter k 791302049 ∧
    iter k 1407119122 ≠ iter k 12664072097 ∧
    iter k 11258064658 ≠ iter k 101322581921 ∧
    iter k 22509547282 ≠ iter k 202585925537 ∧
    iter k 45021949714 ≠ iter k 405197547425 ∧
    iter k 622528501673746 ≠ iter k 5602756515063713 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2385
