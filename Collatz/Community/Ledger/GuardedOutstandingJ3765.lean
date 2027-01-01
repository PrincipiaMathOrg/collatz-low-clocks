set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3765.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3765, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3765 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3765.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3765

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










/-- Cell 0 at j = 3765: u = 0 + 3765*2 = 7530, B = 4337362, arrivals 138/138. -/
theorem cell0_arrivals :
    iter 138 4337362 = 1 ∧ iter 138 39036257 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4337362 ↔ P 39036257 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 72, value 47. -/
theorem cell0_meet : iter 72 4337362 = iter 72 39036257 := by
  decide +kernel
/-- Cell 1 at j = 3765: u = 1 + 3765*4 = 15061, B = 8675218, arrivals 120/120. -/
theorem cell1_arrivals :
    iter 120 8675218 = 1 ∧ iter 120 78076961 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8675218 ↔ P 78076961 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 62, value 282350. -/
theorem cell1_meet : iter 62 8675218 = iter 62 78076961 := by
  decide +kernel
/-- Cell 2 at j = 3765: u = 7 + 3765*8 = 30127, B = 17353234, arrivals 178/102. -/
theorem cell2_arrivals :
    iter 178 17353234 = 1 ∧ iter 102 156179105 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17353234 ↔ P 156179105 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 177, value 2. -/
theorem cell2_meet : iter 177 17353234 = iter 177 156179105 := by
  decide +kernel
/-- Cell 3 at j = 3765: u = 11 + 3765*16 = 60251, B = 34704658, arrivals 160/114. -/
theorem cell3_arrivals :
    iter 160 34704658 = 1 ∧ iter 114 312341921 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34704658 ↔ P 312341921 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 159, value 2. -/
theorem cell3_meet : iter 159 34704658 = iter 159 312341921 := by
  decide +kernel
/-- Cell 4 at j = 3765: u = 19 + 3765*32 = 120499, B = 69407506, arrivals 161/207. -/
theorem cell4_arrivals :
    iter 161 69407506 = 1 ∧ iter 207 624667553 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69407506 ↔ P 624667553 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 206, value 2. -/
theorem cell4_meet : iter 206 69407506 = iter 206 624667553 := by
  decide +kernel
/-- Cell 5 at j = 3765: u = 3 + 3765*64 = 240963, B = 138794770, arrivals 143/227. -/
theorem cell5_arrivals :
    iter 143 138794770 = 1 ∧ iter 227 1249152929 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138794770 ↔ P 1249152929 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 226, value 2. -/
theorem cell5_meet : iter 226 138794770 = iter 226 1249152929 := by
  decide +kernel
/-- Cell 6 at j = 3765: u = 99 + 3765*128 = 482019, B = 277643026, arrivals 171/144. -/
theorem cell6_arrivals :
    iter 171 277643026 = 1 ∧ iter 144 2498787233 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277643026 ↔ P 2498787233 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 277643026 ≠ iter k 2498787233 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3765: u = 35 + 3765*256 = 963875, B = 555192082, arrivals 145/164. -/
theorem cell7_arrivals :
    iter 145 555192082 = 1 ∧ iter 164 4996728737 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 555192082 ↔ P 4996728737 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 555192082 ≠ iter k 4996728737 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3765: u = 419 + 3765*512 = 1928099, B = 1110585106, arrivals 192/146. -/
theorem cell8_arrivals :
    iter 192 1110585106 = 1 ∧ iter 146 9995265953 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1110585106 ↔ P 9995265953 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 191, value 2. -/
theorem cell8_meet : iter 191 1110585106 = iter 191 9995265953 := by
  decide +kernel
/-- Cell 9 at j = 3765: u = 675 + 3765*1024 = 3856035, B = 2221076242, arrivals 174/174. -/
theorem cell9_arrivals :
    iter 174 2221076242 = 1 ∧ iter 174 19989686177 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2221076242 ↔ P 19989686177 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 70355594. -/
theorem cell9_meet : iter 24 2221076242 = iter 24 19989686177 := by
  decide +kernel
/-- Cell 10 at j = 3765: u = 163 + 3765*2048 = 7710883, B = 4441468690, arrivals 148/194. -/
theorem cell10_arrivals :
    iter 148 4441468690 = 1 ∧ iter 194 39973218209 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4441468690 ↔ P 39973218209 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 193, value 2. -/
theorem cell10_meet : iter 193 4441468690 = iter 193 39973218209 := by
  decide +kernel
/-- Cell 11 at j = 3765: u = 1187 + 3765*4096 = 15422627, B = 8883433234, arrivals 260/252. -/
theorem cell11_arrivals :
    iter 260 8883433234 = 1 ∧ iter 252 79950899105 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8883433234 ↔ P 79950899105 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 259, value 2. -/
theorem cell11_meet : iter 259 8883433234 = iter 259 79950899105 := by
  decide +kernel
/-- Cell 12 at j = 3765: u = 7331 + 3765*8192 = 30850211, B = 17769721618, arrivals 177/188. -/
theorem cell12_arrivals :
    iter 177 17769721618 = 1 ∧ iter 188 159927494561 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17769721618 ↔ P 159927494561 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17769721618 ≠ iter k 159927494561 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3765: u = 3235 + 3765*16384 = 61688995, B = 35532861202, arrivals 151/116. -/
theorem cell13_arrivals :
    iter 151 35532861202 = 1 ∧ iter 116 319795750817 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35532861202 ↔ P 319795750817 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 35532861202 ≠ iter k 319795750817 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3765: u = 11427 + 3765*32768 = 123382947, B = 71068577554, arrivals 171/255. -/
theorem cell14_arrivals :
    iter 171 71068577554 = 1 ∧ iter 255 639617197985 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71068577554 ↔ P 639617197985 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 254, value 2. -/
theorem cell14_meet : iter 254 71068577554 = iter 254 639617197985 := by
  decide +kernel
/-- Cell 16 at j = 3765: u = 27811 + 3765*131072 = 493513891, B = 284264001298, arrivals 116/154. -/
theorem cell16_arrivals :
    iter 116 284264001298 = 1 ∧ iter 154 2558376011681 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284264001298 ↔ P 2558376011681 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 153, value 2. -/
theorem cell16_meet : iter 153 284264001298 = iter 153 2558376011681 := by
  decide +kernel
/-- Cell 17 at j = 3765: u = 224419 + 3765*262144 = 987196579, B = 568625229586, arrivals 136/201. -/
theorem cell17_arrivals :
    iter 136 568625229586 = 1 ∧ iter 201 5117627066273 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 568625229586 ↔ P 5117627066273 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 568625229586 ≠ iter k 5117627066273 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3765: u = 93347 + 3765*524288 = 1974037667, B = 1137045696274, arrivals 137/121. -/
theorem cell18_arrivals :
    iter 137 1137045696274 = 1 ∧ iter 121 10233411266465 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1137045696274 ↔ P 10233411266465 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 136, value 2. -/
theorem cell18_meet : iter 136 1137045696274 = iter 136 10233411266465 := by
  decide +kernel
/-- Cell 28 at j = 3765: u = 409824419 + 3765*452984832 = 1705897716899, B = 982597084933906, arrivals 310/310. -/
theorem cell28_arrivals :
    iter 310 982597084933906 = 1 ∧ iter 310 8843373764405153 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 982597084933906 ↔ P 8843373764405153 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 76938854492. -/
theorem cell28_meet : iter 39 982597084933906 = iter 39 8843373764405153 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3765: [6, 7, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 277643026 ≠ iter k 2498787233 ∧
    iter k 555192082 ≠ iter k 4996728737 ∧
    iter k 17769721618 ≠ iter k 159927494561 ∧
    iter k 35532861202 ≠ iter k 319795750817 ∧
    iter k 568625229586 ≠ iter k 5117627066273 :=
  ⟨cell6_never_meet k, cell7_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3765
