set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2713.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2713, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2713 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2713.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2713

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










/-- Cell 0 at j = 2713: u = 0 + 2713*2 = 5426, B = 3125458, arrivals 147/147. -/
theorem cell0_arrivals :
    iter 147 3125458 = 1 ∧ iter 147 28129121 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3125458 ↔ P 28129121 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 31, value 62651. -/
theorem cell0_meet : iter 31 3125458 = iter 31 28129121 := by
  decide +kernel
/-- Cell 1 at j = 2713: u = 1 + 2713*4 = 10853, B = 6251410, arrivals 56/148. -/
theorem cell1_arrivals :
    iter 56 6251410 = 1 ∧ iter 148 56262689 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6251410 ↔ P 56262689 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 147, value 2. -/
theorem cell1_meet : iter 147 6251410 = iter 147 56262689 := by
  decide +kernel
/-- Cell 2 at j = 2713: u = 7 + 2713*8 = 21711, B = 12505618, arrivals 92/176. -/
theorem cell2_arrivals :
    iter 92 12505618 = 1 ∧ iter 176 112550561 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12505618 ↔ P 112550561 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 175, value 2. -/
theorem cell2_meet : iter 175 12505618 = iter 175 112550561 := by
  decide +kernel
/-- Cell 3 at j = 2713: u = 11 + 2713*16 = 43419, B = 25009426, arrivals 77/107. -/
theorem cell3_arrivals :
    iter 77 25009426 = 1 ∧ iter 107 225084833 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25009426 ↔ P 225084833 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 106, value 2. -/
theorem cell3_meet : iter 106 25009426 = iter 106 225084833 := by
  decide +kernel
/-- Cell 4 at j = 2713: u = 19 + 2713*32 = 86835, B = 50017042, arrivals 124/235. -/
theorem cell4_arrivals :
    iter 124 50017042 = 1 ∧ iter 235 450153377 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50017042 ↔ P 450153377 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 50017042 ≠ iter k 450153377 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2713: u = 3 + 2713*64 = 173635, B = 100013842, arrivals 95/152. -/
theorem cell5_arrivals :
    iter 95 100013842 = 1 ∧ iter 152 900124577 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100013842 ↔ P 900124577 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 100013842 ≠ iter k 900124577 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2713: u = 99 + 2713*128 = 347363, B = 200081170, arrivals 199/80. -/
theorem cell6_arrivals :
    iter 199 200081170 = 1 ∧ iter 80 1800730529 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200081170 ↔ P 1800730529 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 200081170 ≠ iter k 1800730529 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2713: u = 35 + 2713*256 = 694563, B = 400068370, arrivals 127/127. -/
theorem cell7_arrivals :
    iter 127 400068370 = 1 ∧ iter 127 3600615329 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 400068370 ↔ P 3600615329 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 60078017. -/
theorem cell7_meet : iter 17 400068370 = iter 17 3600615329 := by
  decide +kernel
/-- Cell 8 at j = 2713: u = 419 + 2713*512 = 1389475, B = 800337682, arrivals 201/82. -/
theorem cell8_arrivals :
    iter 201 800337682 = 1 ∧ iter 82 7203039137 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 800337682 ↔ P 7203039137 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 800337682 ≠ iter k 7203039137 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2713: u = 675 + 2713*1024 = 2778787, B = 1600581394, arrivals 145/83. -/
theorem cell9_arrivals :
    iter 145 1600581394 = 1 ∧ iter 83 14405232545 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1600581394 ↔ P 14405232545 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 144, value 2. -/
theorem cell9_meet : iter 144 1600581394 = iter 144 14405232545 := by
  decide +kernel
/-- Cell 10 at j = 2713: u = 163 + 2713*2048 = 5556387, B = 3200478994, arrivals 111/211. -/
theorem cell10_arrivals :
    iter 111 3200478994 = 1 ∧ iter 211 28804310945 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3200478994 ↔ P 28804310945 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 210, value 2. -/
theorem cell10_meet : iter 210 3200478994 = iter 210 28804310945 := by
  decide +kernel
/-- Cell 11 at j = 2713: u = 1187 + 2713*4096 = 11113635, B = 6401453842, arrivals 231/231. -/
theorem cell11_arrivals :
    iter 231 6401453842 = 1 ∧ iter 231 57613084577 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6401453842 ↔ P 57613084577 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 152081030. -/
theorem cell11_meet : iter 26 6401453842 = iter 26 57613084577 := by
  decide +kernel
/-- Cell 12 at j = 2713: u = 7331 + 2713*8192 = 22232227, B = 12805762834, arrivals 132/224. -/
theorem cell12_arrivals :
    iter 132 12805762834 = 1 ∧ iter 224 115251865505 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12805762834 ↔ P 115251865505 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 223, value 2. -/
theorem cell12_meet : iter 223 12805762834 = iter 223 115251865505 := by
  decide +kernel
/-- Cell 13 at j = 2713: u = 3235 + 2713*16384 = 44453027, B = 25604943634, arrivals 133/179. -/
theorem cell13_arrivals :
    iter 133 25604943634 = 1 ∧ iter 179 230444492705 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25604943634 ↔ P 230444492705 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 178, value 2. -/
theorem cell13_meet : iter 178 25604943634 = iter 178 230444492705 := by
  decide +kernel
/-- Cell 14 at j = 2713: u = 11427 + 2713*32768 = 88911011, B = 51212742418, arrivals 188/188. -/
theorem cell14_arrivals :
    iter 188 51212742418 = 1 ∧ iter 188 460914681761 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51212742418 ↔ P 460914681761 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 170, value 101. -/
theorem cell14_meet : iter 170 51212742418 = iter 170 460914681761 := by
  decide +kernel
/-- Cell 16 at j = 2713: u = 27811 + 2713*131072 = 355626147, B = 204840660754, arrivals 209/163. -/
theorem cell16_arrivals :
    iter 209 204840660754 = 1 ∧ iter 163 1843565946785 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204840660754 ↔ P 1843565946785 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 208, value 2. -/
theorem cell16_meet : iter 208 204840660754 = iter 208 1843565946785 := by
  decide +kernel
/-- Cell 17 at j = 2713: u = 224419 + 2713*262144 = 711421091, B = 409778548498, arrivals 137/210. -/
theorem cell17_arrivals :
    iter 137 409778548498 = 1 ∧ iter 210 3688006936481 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 409778548498 ↔ P 3688006936481 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 409778548498 ≠ iter k 3688006936481 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2713: u = 93347 + 2713*524288 = 1422486691, B = 819352334098, arrivals 276/192. -/
theorem cell18_arrivals :
    iter 276 819352334098 = 1 ∧ iter 192 7374171006881 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 819352334098 ↔ P 7374171006881 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 275, value 2. -/
theorem cell18_meet : iter 275 819352334098 = iter 275 7374171006881 := by
  decide +kernel
/-- Cell 28 at j = 2713: u = 409824419 + 2713*452984832 = 1229357673635, B = 708110020013842, arrivals 235/235. -/
theorem cell28_arrivals :
    iter 235 708110020013842 = 1 ∧ iter 235 6372990180124577 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 708110020013842 ↔ P 6372990180124577 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 147856260053. -/
theorem cell28_meet : iter 36 708110020013842 = iter 36 6372990180124577 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2713: [4, 5, 6, 8, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 50017042 ≠ iter k 450153377 ∧
    iter k 100013842 ≠ iter k 900124577 ∧
    iter k 200081170 ≠ iter k 1800730529 ∧
    iter k 800337682 ≠ iter k 7203039137 ∧
    iter k 409778548498 ≠ iter k 3688006936481 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2713
