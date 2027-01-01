set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3656.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3656, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3656 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3656.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3656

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










/-- Cell 0 at j = 3656: u = 0 + 3656*2 = 7312, B = 4211794, arrivals 103/195. -/
theorem cell0_arrivals :
    iter 103 4211794 = 1 ∧ iter 195 37906145 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4211794 ↔ P 37906145 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 194, value 2. -/
theorem cell0_meet : iter 194 4211794 = iter 194 37906145 := by
  decide +kernel
/-- Cell 1 at j = 3656: u = 1 + 3656*4 = 14625, B = 8424082, arrivals 112/204. -/
theorem cell1_arrivals :
    iter 112 8424082 = 1 ∧ iter 204 75816737 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8424082 ↔ P 75816737 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 203, value 2. -/
theorem cell1_meet : iter 203 8424082 = iter 203 75816737 := by
  decide +kernel
/-- Cell 2 at j = 3656: u = 7 + 3656*8 = 29255, B = 16850962, arrivals 105/140. -/
theorem cell2_arrivals :
    iter 105 16850962 = 1 ∧ iter 140 151658657 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16850962 ↔ P 151658657 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16850962 ≠ iter k 151658657 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3656: u = 11 + 3656*16 = 58507, B = 33700114, arrivals 133/133. -/
theorem cell3_arrivals :
    iter 133 33700114 = 1 ∧ iter 133 303301025 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33700114 ↔ P 303301025 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 36, value 189992. -/
theorem cell3_meet : iter 36 33700114 = iter 36 303301025 := by
  decide +kernel
/-- Cell 4 at j = 3656: u = 19 + 3656*32 = 117011, B = 67398418, arrivals 107/180. -/
theorem cell4_arrivals :
    iter 107 67398418 = 1 ∧ iter 180 606585761 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67398418 ↔ P 606585761 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 67398418 ≠ iter k 606585761 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3656: u = 3 + 3656*64 = 233987, B = 134776594, arrivals 108/143. -/
theorem cell5_arrivals :
    iter 108 134776594 = 1 ∧ iter 143 1212989345 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134776594 ↔ P 1212989345 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 134776594 ≠ iter k 1212989345 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3656: u = 99 + 3656*128 = 468067, B = 269606674, arrivals 201/193. -/
theorem cell6_arrivals :
    iter 201 269606674 = 1 ∧ iter 193 2426460065 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269606674 ↔ P 2426460065 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 200, value 2. -/
theorem cell6_meet : iter 200 269606674 = iter 200 2426460065 := by
  decide +kernel
/-- Cell 7 at j = 3656: u = 35 + 3656*256 = 935971, B = 539119378, arrivals 110/110. -/
theorem cell7_arrivals :
    iter 110 539119378 = 1 ∧ iter 110 4852074401 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 539119378 ↔ P 4852074401 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 53972813. -/
theorem cell7_meet : iter 16 539119378 = iter 16 4852074401 := by
  decide +kernel
/-- Cell 8 at j = 3656: u = 419 + 3656*512 = 1872291, B = 1078439698, arrivals 95/95. -/
theorem cell8_arrivals :
    iter 95 1078439698 = 1 ∧ iter 95 9705957281 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1078439698 ↔ P 9705957281 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 80974307. -/
theorem cell8_meet : iter 18 1078439698 = iter 18 9705957281 := by
  decide +kernel
/-- Cell 9 at j = 3656: u = 675 + 3656*1024 = 3744419, B = 2156785426, arrivals 185/196. -/
theorem cell9_arrivals :
    iter 185 2156785426 = 1 ∧ iter 196 19411068833 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2156785426 ↔ P 19411068833 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2156785426 ≠ iter k 19411068833 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3656: u = 163 + 3656*2048 = 7487651, B = 4312887058, arrivals 205/167. -/
theorem cell10_arrivals :
    iter 205 4312887058 = 1 ∧ iter 167 38815983521 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4312887058 ↔ P 38815983521 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 204, value 2. -/
theorem cell10_meet : iter 204 4312887058 = iter 204 38815983521 := by
  decide +kernel
/-- Cell 11 at j = 3656: u = 1187 + 3656*4096 = 14976163, B = 8626269970, arrivals 168/103. -/
theorem cell11_arrivals :
    iter 168 8626269970 = 1 ∧ iter 103 77636429729 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8626269970 ↔ P 77636429729 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8626269970 ≠ iter k 77636429729 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3656: u = 7331 + 3656*8192 = 29957283, B = 17255395090, arrivals 188/199. -/
theorem cell12_arrivals :
    iter 188 17255395090 = 1 ∧ iter 199 155298555809 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17255395090 ↔ P 155298555809 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17255395090 ≠ iter k 155298555809 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3656: u = 3235 + 3656*16384 = 59903139, B = 34504208146, arrivals 189/200. -/
theorem cell13_arrivals :
    iter 189 34504208146 = 1 ∧ iter 200 310537873313 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34504208146 ↔ P 310537873313 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 34504208146 ≠ iter k 310537873313 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3656: u = 11427 + 3656*32768 = 119811235, B = 69011271442, arrivals 171/171. -/
theorem cell14_arrivals :
    iter 171 69011271442 = 1 ∧ iter 171 621101442977 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69011271442 ↔ P 621101442977 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 29, value 204939875. -/
theorem cell14_meet : iter 29 69011271442 = iter 29 621101442977 := by
  decide +kernel
/-- Cell 16 at j = 3656: u = 27811 + 3656*131072 = 479227043, B = 276034776850, arrivals 219/192. -/
theorem cell16_arrivals :
    iter 219 276034776850 = 1 ∧ iter 192 2484312991649 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276034776850 ↔ P 2484312991649 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 276034776850 ≠ iter k 2484312991649 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3656: u = 224419 + 3656*262144 = 958622883, B = 552166780690, arrivals 104/174. -/
theorem cell17_arrivals :
    iter 104 552166780690 = 1 ∧ iter 174 4969501026209 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 552166780690 ↔ P 4969501026209 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 173, value 2. -/
theorem cell17_meet : iter 173 552166780690 = iter 173 4969501026209 := by
  decide +kernel
/-- Cell 18 at j = 3656: u = 93347 + 3656*524288 = 1916890275, B = 1104128798482, arrivals 194/194. -/
theorem cell18_arrivals :
    iter 194 1104128798482 = 1 ∧ iter 194 9937159186337 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1104128798482 ↔ P 9937159186337 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 94, value 18299. -/
theorem cell18_meet : iter 94 1104128798482 = iter 94 9937159186337 := by
  decide +kernel
/-- Cell 28 at j = 3656: u = 409824419 + 3656*452984832 = 1656522370211, B = 954156885241618, arrivals 199/199. -/
theorem cell28_arrivals :
    iter 199 954156885241618 = 1 ∧ iter 199 8587411967174561 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 954156885241618 ↔ P 8587411967174561 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 298847773442. -/
theorem cell28_meet : iter 37 954156885241618 = iter 37 8587411967174561 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3656: [2, 4, 5, 9, 11, 12, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16850962 ≠ iter k 151658657 ∧
    iter k 67398418 ≠ iter k 606585761 ∧
    iter k 134776594 ≠ iter k 1212989345 ∧
    iter k 2156785426 ≠ iter k 19411068833 ∧
    iter k 8626269970 ≠ iter k 77636429729 ∧
    iter k 17255395090 ≠ iter k 155298555809 ∧
    iter k 34504208146 ≠ iter k 310537873313 ∧
    iter k 276034776850 ≠ iter k 2484312991649 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3656
