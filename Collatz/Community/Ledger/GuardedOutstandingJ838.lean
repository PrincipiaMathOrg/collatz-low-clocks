set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 838.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 838, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 838 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 838.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ838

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










/-- Cell 0 at j = 838: u = 0 + 838*2 = 1676, B = 965458, arrivals 74/74. -/
theorem cell0_arrivals :
    iter 74 965458 = 1 ∧ iter 74 8689121 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 965458 ↔ P 8689121 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 32, value 9677. -/
theorem cell0_meet : iter 32 965458 = iter 32 8689121 := by
  decide +kernel
/-- Cell 1 at j = 838: u = 1 + 838*4 = 3353, B = 1931410, arrivals 121/140. -/
theorem cell1_arrivals :
    iter 121 1931410 = 1 ∧ iter 140 17382689 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1931410 ↔ P 17382689 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1931410 ≠ iter k 17382689 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 838: u = 7 + 838*8 = 6711, B = 3865618, arrivals 141/122. -/
theorem cell2_arrivals :
    iter 141 3865618 = 1 ∧ iter 122 34790561 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3865618 ↔ P 34790561 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3865618 ≠ iter k 34790561 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 838: u = 11 + 838*16 = 13419, B = 7729426, arrivals 142/199. -/
theorem cell3_arrivals :
    iter 142 7729426 = 1 ∧ iter 199 69564833 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7729426 ↔ P 69564833 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 7729426 ≠ iter k 69564833 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 838: u = 19 + 838*32 = 26835, B = 15457042, arrivals 59/143. -/
theorem cell4_arrivals :
    iter 59 15457042 = 1 ∧ iter 143 139113377 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15457042 ↔ P 139113377 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 142, value 2. -/
theorem cell4_meet : iter 142 15457042 = iter 142 139113377 := by
  decide +kernel
/-- Cell 5 at j = 838: u = 3 + 838*64 = 53635, B = 30893842, arrivals 163/163. -/
theorem cell5_arrivals :
    iter 163 30893842 = 1 ∧ iter 163 278044577 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30893842 ↔ P 278044577 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 37, value 87086. -/
theorem cell5_meet : iter 37 30893842 = iter 37 278044577 := by
  decide +kernel
/-- Cell 6 at j = 838: u = 99 + 838*128 = 107363, B = 61841170, arrivals 126/107. -/
theorem cell6_arrivals :
    iter 126 61841170 = 1 ∧ iter 107 556570529 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61841170 ↔ P 556570529 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 61841170 ≠ iter k 556570529 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 838: u = 35 + 838*256 = 214563, B = 123588370, arrivals 57/146. -/
theorem cell7_arrivals :
    iter 57 123588370 = 1 ∧ iter 146 1112295329 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123588370 ↔ P 1112295329 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 123588370 ≠ iter k 1112295329 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 838: u = 419 + 838*512 = 429475, B = 247377682, arrivals 128/147. -/
theorem cell8_arrivals :
    iter 128 247377682 = 1 ∧ iter 147 2226399137 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247377682 ↔ P 2226399137 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 247377682 ≠ iter k 2226399137 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 838: u = 675 + 838*1024 = 858787, B = 494661394, arrivals 148/148. -/
theorem cell9_arrivals :
    iter 148 494661394 = 1 ∧ iter 148 4451952545 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 494661394 ↔ P 4451952545 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 46, value 1985357. -/
theorem cell9_meet : iter 46 494661394 = iter 46 4451952545 := by
  decide +kernel
/-- Cell 10 at j = 838: u = 163 + 838*2048 = 1716387, B = 988638994, arrivals 84/168. -/
theorem cell10_arrivals :
    iter 84 988638994 = 1 ∧ iter 168 8897750945 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 988638994 ↔ P 8897750945 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 167, value 2. -/
theorem cell10_meet : iter 167 988638994 = iter 167 8897750945 := by
  decide +kernel
/-- Cell 11 at j = 838: u = 1187 + 838*4096 = 3433635, B = 1977773842, arrivals 131/215. -/
theorem cell11_arrivals :
    iter 131 1977773842 = 1 ∧ iter 215 17799964577 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1977773842 ↔ P 17799964577 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 214, value 2. -/
theorem cell11_meet : iter 214 1977773842 = iter 214 17799964577 := by
  decide +kernel
/-- Cell 12 at j = 838: u = 7331 + 838*8192 = 6872227, B = 3958402834, arrivals 151/235. -/
theorem cell12_arrivals :
    iter 151 3958402834 = 1 ∧ iter 235 35625625505 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3958402834 ↔ P 35625625505 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 234, value 2. -/
theorem cell12_meet : iter 234 3958402834 = iter 234 35625625505 := by
  decide +kernel
/-- Cell 13 at j = 838: u = 3235 + 838*16384 = 13733027, B = 7910223634, arrivals 133/160. -/
theorem cell13_arrivals :
    iter 133 7910223634 = 1 ∧ iter 160 71192012705 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7910223634 ↔ P 71192012705 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7910223634 ≠ iter k 71192012705 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 838: u = 11427 + 838*32768 = 27471011, B = 15823302418, arrivals 153/134. -/
theorem cell14_arrivals :
    iter 153 15823302418 = 1 ∧ iter 134 142409721761 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15823302418 ↔ P 142409721761 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 15823302418 ≠ iter k 142409721761 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 838: u = 27811 + 838*131072 = 109866147, B = 63282900754, arrivals 136/136. -/
theorem cell16_arrivals :
    iter 136 63282900754 = 1 ∧ iter 136 569546106785 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63282900754 ↔ P 569546106785 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 67, value 7151537. -/
theorem cell16_meet : iter 67 63282900754 = iter 67 569546106785 := by
  decide +kernel
/-- Cell 17 at j = 838: u = 224419 + 838*262144 = 219901091, B = 126663028498, arrivals 156/137. -/
theorem cell17_arrivals :
    iter 156 126663028498 = 1 ∧ iter 137 1139967256481 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126663028498 ↔ P 1139967256481 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 126663028498 ≠ iter k 1139967256481 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 838: u = 93347 + 838*524288 = 439446691, B = 253121294098, arrivals 165/152. -/
theorem cell18_arrivals :
    iter 165 253121294098 = 1 ∧ iter 152 2278091646881 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253121294098 ↔ P 2278091646881 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 253121294098 ≠ iter k 2278091646881 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 838: u = 409824419 + 838*452984832 = 380011113635, B = 218886401453842, arrivals 143/192. -/
theorem cell28_arrivals :
    iter 143 218886401453842 = 1 ∧ iter 192 1969977613084577 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218886401453842 ↔ P 1969977613084577 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 218886401453842 ≠ iter k 1969977613084577 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 838: [1, 2, 3, 6, 7, 8, 13, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1931410 ≠ iter k 17382689 ∧
    iter k 3865618 ≠ iter k 34790561 ∧
    iter k 7729426 ≠ iter k 69564833 ∧
    iter k 61841170 ≠ iter k 556570529 ∧
    iter k 123588370 ≠ iter k 1112295329 ∧
    iter k 247377682 ≠ iter k 2226399137 ∧
    iter k 7910223634 ≠ iter k 71192012705 ∧
    iter k 15823302418 ≠ iter k 142409721761 ∧
    iter k 126663028498 ≠ iter k 1139967256481 ∧
    iter k 253121294098 ≠ iter k 2278091646881 ∧
    iter k 218886401453842 ≠ iter k 1969977613084577 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ838
