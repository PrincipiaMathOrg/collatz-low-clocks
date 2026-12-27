set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3281.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3281, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3281 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3281.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3281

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










/-- Cell 0 at j = 3281: u = 0 + 3281*2 = 6562, B = 3779794, arrivals 57/217. -/
theorem cell0_arrivals :
    iter 57 3779794 = 1 ∧ iter 217 34018145 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3779794 ↔ P 34018145 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 216, value 2. -/
theorem cell0_meet : iter 216 3779794 = iter 216 34018145 := by
  decide +kernel
/-- Cell 1 at j = 3281: u = 1 + 3281*4 = 13125, B = 7560082, arrivals 161/104. -/
theorem cell1_arrivals :
    iter 161 7560082 = 1 ∧ iter 104 68040737 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7560082 ↔ P 68040737 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7560082 ≠ iter k 68040737 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3281: u = 7 + 3281*8 = 26255, B = 15122962, arrivals 97/97. -/
theorem cell2_arrivals :
    iter 97 15122962 = 1 ∧ iter 97 136106657 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15122962 ↔ P 136106657 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 29, value 1212572. -/
theorem cell2_meet : iter 29 15122962 = iter 29 136106657 := by
  decide +kernel
/-- Cell 3 at j = 3281: u = 11 + 3281*16 = 52507, B = 30244114, arrivals 182/109. -/
theorem cell3_arrivals :
    iter 182 30244114 = 1 ∧ iter 109 272197025 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30244114 ↔ P 272197025 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30244114 ≠ iter k 272197025 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3281: u = 19 + 3281*32 = 105011, B = 60486418, arrivals 118/137. -/
theorem cell4_arrivals :
    iter 118 60486418 = 1 ∧ iter 137 544377761 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60486418 ↔ P 544377761 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 60486418 ≠ iter k 544377761 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3281: u = 3 + 3281*64 = 209987, B = 120952594, arrivals 81/138. -/
theorem cell5_arrivals :
    iter 81 120952594 = 1 ∧ iter 138 1088573345 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120952594 ↔ P 1088573345 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 120952594 ≠ iter k 1088573345 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3281: u = 99 + 3281*128 = 420067, B = 241958674, arrivals 185/185. -/
theorem cell6_arrivals :
    iter 185 241958674 = 1 ∧ iter 185 2177628065 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241958674 ↔ P 2177628065 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 84, value 36956. -/
theorem cell6_meet : iter 84 241958674 = iter 84 2177628065 := by
  decide +kernel
/-- Cell 7 at j = 3281: u = 35 + 3281*256 = 839971, B = 483823378, arrivals 167/167. -/
theorem cell7_arrivals :
    iter 167 483823378 = 1 ∧ iter 167 4354410401 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 483823378 ↔ P 4354410401 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 72655454. -/
theorem cell7_meet : iter 17 483823378 = iter 17 4354410401 := by
  decide +kernel
/-- Cell 8 at j = 3281: u = 419 + 3281*512 = 1680291, B = 967847698, arrivals 163/179. -/
theorem cell8_arrivals :
    iter 163 967847698 = 1 ∧ iter 179 8710629281 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 967847698 ↔ P 8710629281 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 178, value 2. -/
theorem cell8_meet : iter 178 967847698 = iter 178 8710629281 := by
  decide +kernel
/-- Cell 9 at j = 3281: u = 675 + 3281*1024 = 3360419, B = 1935601426, arrivals 169/188. -/
theorem cell9_arrivals :
    iter 169 1935601426 = 1 ∧ iter 188 17420412833 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1935601426 ↔ P 17420412833 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1935601426 ≠ iter k 17420412833 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3281: u = 163 + 3281*2048 = 6719651, B = 3870519058, arrivals 105/165. -/
theorem cell10_arrivals :
    iter 105 3870519058 = 1 ∧ iter 165 34834671521 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3870519058 ↔ P 34834671521 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 164, value 2. -/
theorem cell10_meet : iter 164 3870519058 = iter 164 34834671521 := by
  decide +kernel
/-- Cell 11 at j = 3281: u = 1187 + 3281*4096 = 13440163, B = 7741533970, arrivals 117/190. -/
theorem cell11_arrivals :
    iter 117 7741533970 = 1 ∧ iter 190 69673805729 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7741533970 ↔ P 69673805729 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7741533970 ≠ iter k 69673805729 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3281: u = 7331 + 3281*8192 = 26885283, B = 15485923090, arrivals 145/183. -/
theorem cell12_arrivals :
    iter 145 15485923090 = 1 ∧ iter 183 139373307809 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15485923090 ↔ P 139373307809 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 182, value 2. -/
theorem cell12_meet : iter 182 15485923090 = iter 182 139373307809 := by
  decide +kernel
/-- Cell 13 at j = 3281: u = 3235 + 3281*16384 = 53759139, B = 30965264146, arrivals 168/116. -/
theorem cell13_arrivals :
    iter 168 30965264146 = 1 ∧ iter 116 278687377313 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30965264146 ↔ P 278687377313 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 167, value 2. -/
theorem cell13_meet : iter 167 30965264146 = iter 167 278687377313 := by
  decide +kernel
/-- Cell 14 at j = 3281: u = 11427 + 3281*32768 = 107523235, B = 61933383442, arrivals 296/185. -/
theorem cell14_arrivals :
    iter 296 61933383442 = 1 ∧ iter 185 557400450977 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61933383442 ↔ P 557400450977 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 61933383442 ≠ iter k 557400450977 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3281: u = 27811 + 3281*131072 = 430075043, B = 247723224850, arrivals 119/176. -/
theorem cell16_arrivals :
    iter 119 247723224850 = 1 ∧ iter 176 2229509023649 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247723224850 ↔ P 2229509023649 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 247723224850 ≠ iter k 2229509023649 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3281: u = 224419 + 3281*262144 = 860318883, B = 495543676690, arrivals 177/188. -/
theorem cell17_arrivals :
    iter 177 495543676690 = 1 ∧ iter 188 4459893090209 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 495543676690 ↔ P 4459893090209 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 495543676690 ≠ iter k 4459893090209 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3281: u = 93347 + 3281*524288 = 1720282275, B = 990882590482, arrivals 159/159. -/
theorem cell18_arrivals :
    iter 159 990882590482 = 1 ∧ iter 159 8917943314337 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 990882590482 ↔ P 8917943314337 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 53, value 10356698. -/
theorem cell18_meet : iter 53 990882590482 = iter 53 8917943314337 := by
  decide +kernel
/-- Cell 28 at j = 3281: u = 409824419 + 3281*452984832 = 1486653058211, B = 856312161529618, arrivals 194/194. -/
theorem cell28_arrivals :
    iter 194 856312161529618 = 1 ∧ iter 194 7706809453766561 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 856312161529618 ↔ P 7706809453766561 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 58, value 7551704477. -/
theorem cell28_meet : iter 58 856312161529618 = iter 58 7706809453766561 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3281: [1, 3, 4, 5, 9, 11, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7560082 ≠ iter k 68040737 ∧
    iter k 30244114 ≠ iter k 272197025 ∧
    iter k 60486418 ≠ iter k 544377761 ∧
    iter k 120952594 ≠ iter k 1088573345 ∧
    iter k 1935601426 ≠ iter k 17420412833 ∧
    iter k 7741533970 ≠ iter k 69673805729 ∧
    iter k 61933383442 ≠ iter k 557400450977 ∧
    iter k 247723224850 ≠ iter k 2229509023649 ∧
    iter k 495543676690 ≠ iter k 4459893090209 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3281
