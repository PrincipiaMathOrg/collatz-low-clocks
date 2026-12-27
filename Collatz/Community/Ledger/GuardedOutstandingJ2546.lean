set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2546.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2546, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2546 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2546.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2546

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










/-- Cell 0 at j = 2546: u = 0 + 2546*2 = 5092, B = 2933074, arrivals 128/131. -/
theorem cell0_arrivals :
    iter 128 2933074 = 1 ∧ iter 131 26397665 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2933074 ↔ P 26397665 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2933074 ≠ iter k 26397665 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2546: u = 1 + 2546*4 = 10185, B = 5866642, arrivals 148/178. -/
theorem cell1_arrivals :
    iter 148 5866642 = 1 ∧ iter 178 52799777 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5866642 ↔ P 52799777 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 177, value 2. -/
theorem cell1_meet : iter 177 5866642 = iter 177 52799777 := by
  decide +kernel
/-- Cell 2 at j = 2546: u = 7 + 2546*8 = 20375, B = 11736082, arrivals 65/160. -/
theorem cell2_arrivals :
    iter 65 11736082 = 1 ∧ iter 160 105624737 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11736082 ↔ P 105624737 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11736082 ≠ iter k 105624737 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2546: u = 11 + 2546*16 = 40747, B = 23470354, arrivals 69/69. -/
theorem cell3_arrivals :
    iter 69 23470354 = 1 ∧ iter 69 211233185 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23470354 ↔ P 211233185 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 23, value 4460732. -/
theorem cell3_meet : iter 23 23470354 = iter 23 211233185 := by
  decide +kernel
/-- Cell 4 at j = 2546: u = 19 + 2546*32 = 81491, B = 46938898, arrivals 132/132. -/
theorem cell4_arrivals :
    iter 132 46938898 = 1 ∧ iter 132 422450081 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46938898 ↔ P 422450081 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 44, value 27911. -/
theorem cell4_meet : iter 44 46938898 = iter 44 422450081 := by
  decide +kernel
/-- Cell 5 at j = 2546: u = 3 + 2546*64 = 162947, B = 93857554, arrivals 209/133. -/
theorem cell5_arrivals :
    iter 209 93857554 = 1 ∧ iter 133 844717985 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93857554 ↔ P 844717985 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 208, value 2. -/
theorem cell5_meet : iter 208 93857554 = iter 208 844717985 := by
  decide +kernel
/-- Cell 6 at j = 2546: u = 99 + 2546*128 = 325987, B = 187768594, arrivals 134/134. -/
theorem cell6_arrivals :
    iter 134 187768594 = 1 ∧ iter 134 1689917345 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187768594 ↔ P 1689917345 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 39, value 1190909. -/
theorem cell6_meet : iter 39 187768594 = iter 39 1689917345 := by
  decide +kernel
/-- Cell 7 at j = 2546: u = 35 + 2546*256 = 651811, B = 375443218, arrivals 192/165. -/
theorem cell7_arrivals :
    iter 192 375443218 = 1 ∧ iter 165 3378988961 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 375443218 ↔ P 3378988961 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 375443218 ≠ iter k 3378988961 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2546: u = 419 + 2546*512 = 1303971, B = 751087378, arrivals 93/93. -/
theorem cell8_arrivals :
    iter 93 751087378 = 1 ∧ iter 93 6759786401 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 751087378 ↔ P 6759786401 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 126889112. -/
theorem cell8_meet : iter 20 751087378 = iter 20 6759786401 := by
  decide +kernel
/-- Cell 9 at j = 2546: u = 675 + 2546*1024 = 2607779, B = 1502080786, arrivals 140/137. -/
theorem cell9_arrivals :
    iter 140 1502080786 = 1 ∧ iter 137 13518727073 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1502080786 ↔ P 13518727073 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1502080786 ≠ iter k 13518727073 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2546: u = 163 + 2546*2048 = 5214371, B = 3003477778, arrivals 141/252. -/
theorem cell10_arrivals :
    iter 141 3003477778 = 1 ∧ iter 252 27031300001 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3003477778 ↔ P 27031300001 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3003477778 ≠ iter k 27031300001 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2546: u = 1187 + 2546*4096 = 10429603, B = 6007451410, arrivals 77/158. -/
theorem cell11_arrivals :
    iter 77 6007451410 = 1 ∧ iter 158 54067062689 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6007451410 ↔ P 54067062689 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6007451410 ≠ iter k 54067062689 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2546: u = 7331 + 2546*8192 = 20864163, B = 12017757970, arrivals 78/197. -/
theorem cell12_arrivals :
    iter 78 12017757970 = 1 ∧ iter 197 108159821729 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12017757970 ↔ P 108159821729 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12017757970 ≠ iter k 108159821729 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2546: u = 3235 + 2546*16384 = 41716899, B = 24028933906, arrivals 95/190. -/
theorem cell13_arrivals :
    iter 95 24028933906 = 1 ∧ iter 190 216260405153 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24028933906 ↔ P 216260405153 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24028933906 ≠ iter k 216260405153 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2546: u = 11427 + 2546*32768 = 83438755, B = 48060722962, arrivals 80/210. -/
theorem cell14_arrivals :
    iter 80 48060722962 = 1 ∧ iter 210 432546506657 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48060722962 ↔ P 432546506657 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 209, value 2. -/
theorem cell14_meet : iter 209 48060722962 = iter 209 432546506657 := by
  decide +kernel
/-- Cell 16 at j = 2546: u = 27811 + 2546*131072 = 333737123, B = 192232582930, arrivals 163/182. -/
theorem cell16_arrivals :
    iter 163 192232582930 = 1 ∧ iter 182 1730093246369 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192232582930 ↔ P 1730093246369 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 192232582930 ≠ iter k 1730093246369 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2546: u = 224419 + 2546*262144 = 667643043, B = 384562392850, arrivals 148/145. -/
theorem cell17_arrivals :
    iter 148 384562392850 = 1 ∧ iter 145 3461061535649 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 384562392850 ↔ P 3461061535649 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 384562392850 ≠ iter k 3461061535649 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2546: u = 93347 + 2546*524288 = 1334930595, B = 768920022802, arrivals 119/165. -/
theorem cell18_arrivals :
    iter 119 768920022802 = 1 ∧ iter 165 6920280205217 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 768920022802 ↔ P 6920280205217 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 164, value 2. -/
theorem cell18_meet : iter 164 768920022802 = iter 164 6920280205217 := by
  decide +kernel
/-- Cell 28 at j = 2546: u = 409824419 + 2546*452984832 = 1153709206691, B = 664536503054098, arrivals 208/208. -/
theorem cell28_arrivals :
    iter 208 664536503054098 = 1 ∧ iter 208 5980828527486881 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 664536503054098 ↔ P 5980828527486881 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 47, value 16463953847. -/
theorem cell28_meet : iter 47 664536503054098 = iter 47 5980828527486881 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 2546: [0, 2, 7, 9, 10, 11, 12, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2933074 ≠ iter k 26397665 ∧
    iter k 11736082 ≠ iter k 105624737 ∧
    iter k 375443218 ≠ iter k 3378988961 ∧
    iter k 1502080786 ≠ iter k 13518727073 ∧
    iter k 3003477778 ≠ iter k 27031300001 ∧
    iter k 6007451410 ≠ iter k 54067062689 ∧
    iter k 12017757970 ≠ iter k 108159821729 ∧
    iter k 24028933906 ≠ iter k 216260405153 ∧
    iter k 192232582930 ≠ iter k 1730093246369 ∧
    iter k 384562392850 ≠ iter k 3461061535649 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2546
