set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1325.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1325, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1325 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1325.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1325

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










/-- Cell 0 at j = 1325: u = 0 + 1325*2 = 2650, B = 1526482, arrivals 73/165. -/
theorem cell0_arrivals :
    iter 73 1526482 = 1 ∧ iter 165 13738337 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1526482 ↔ P 13738337 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 164, value 2. -/
theorem cell0_meet : iter 164 1526482 = iter 164 13738337 := by
  decide +kernel
/-- Cell 1 at j = 1325: u = 1 + 1325*4 = 5301, B = 3053458, arrivals 63/128. -/
theorem cell1_arrivals :
    iter 63 3053458 = 1 ∧ iter 128 27481121 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3053458 ↔ P 27481121 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3053458 ≠ iter k 27481121 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1325: u = 7 + 1325*8 = 10607, B = 6109714, arrivals 129/148. -/
theorem cell2_arrivals :
    iter 129 6109714 = 1 ∧ iter 148 54987425 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6109714 ↔ P 54987425 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6109714 ≠ iter k 54987425 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1325: u = 11 + 1325*16 = 21211, B = 12217618, arrivals 149/92. -/
theorem cell3_arrivals :
    iter 149 12217618 = 1 ∧ iter 92 109958561 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12217618 ↔ P 109958561 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12217618 ≠ iter k 109958561 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1325: u = 19 + 1325*32 = 42419, B = 24433426, arrivals 150/112. -/
theorem cell4_arrivals :
    iter 150 24433426 = 1 ∧ iter 112 219900833 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24433426 ↔ P 219900833 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 149, value 2. -/
theorem cell4_meet : iter 149 24433426 = iter 149 219900833 := by
  decide +kernel
/-- Cell 5 at j = 1325: u = 3 + 1325*64 = 84803, B = 48846610, arrivals 162/170. -/
theorem cell5_arrivals :
    iter 162 48846610 = 1 ∧ iter 170 439619489 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48846610 ↔ P 439619489 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 169, value 2. -/
theorem cell5_meet : iter 169 48846610 = iter 169 439619489 := by
  decide +kernel
/-- Cell 6 at j = 1325: u = 99 + 1325*128 = 169699, B = 97746706, arrivals 133/217. -/
theorem cell6_arrivals :
    iter 133 97746706 = 1 ∧ iter 217 879720353 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97746706 ↔ P 879720353 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 216, value 2. -/
theorem cell6_meet : iter 216 97746706 = iter 216 879720353 := by
  decide +kernel
/-- Cell 7 at j = 1325: u = 35 + 1325*256 = 339235, B = 195399442, arrivals 96/96. -/
theorem cell7_arrivals :
    iter 96 195399442 = 1 ∧ iter 96 1758594977 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195399442 ↔ P 1758594977 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 38, value 275402. -/
theorem cell7_meet : iter 38 195399442 = iter 38 1758594977 := by
  decide +kernel
/-- Cell 8 at j = 1325: u = 419 + 1325*512 = 678819, B = 390999826, arrivals 97/135. -/
theorem cell8_arrivals :
    iter 97 390999826 = 1 ∧ iter 135 3518998433 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 390999826 ↔ P 3518998433 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 134, value 2. -/
theorem cell8_meet : iter 134 390999826 = iter 134 3518998433 := by
  decide +kernel
/-- Cell 9 at j = 1325: u = 675 + 1325*1024 = 1357475, B = 781905682, arrivals 117/117. -/
theorem cell9_arrivals :
    iter 117 781905682 = 1 ∧ iter 117 7037151137 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 781905682 ↔ P 7037151137 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 2321993. -/
theorem cell9_meet : iter 29 781905682 = iter 29 7037151137 := by
  decide +kernel
/-- Cell 10 at j = 1325: u = 163 + 1325*2048 = 2713763, B = 1563127570, arrivals 175/183. -/
theorem cell10_arrivals :
    iter 175 1563127570 = 1 ∧ iter 183 14068148129 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1563127570 ↔ P 14068148129 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 182, value 2. -/
theorem cell10_meet : iter 182 1563127570 = iter 182 14068148129 := by
  decide +kernel
/-- Cell 11 at j = 1325: u = 1187 + 1325*4096 = 5428387, B = 3126750994, arrivals 176/176. -/
theorem cell11_arrivals :
    iter 176 3126750994 = 1 ∧ iter 176 28140758945 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3126750994 ↔ P 28140758945 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 44, value 16732559. -/
theorem cell11_meet : iter 44 3126750994 = iter 44 28140758945 := by
  decide +kernel
/-- Cell 12 at j = 1325: u = 7331 + 1325*8192 = 10861731, B = 6256357138, arrivals 158/185. -/
theorem cell12_arrivals :
    iter 158 6256357138 = 1 ∧ iter 185 56307214241 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6256357138 ↔ P 56307214241 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6256357138 ≠ iter k 56307214241 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1325: u = 3235 + 1325*16384 = 21712035, B = 12506132242, arrivals 140/159. -/
theorem cell13_arrivals :
    iter 140 12506132242 = 1 ∧ iter 159 112555190177 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12506132242 ↔ P 112555190177 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 12506132242 ≠ iter k 112555190177 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1325: u = 11427 + 1325*32768 = 43429027, B = 25015119634, arrivals 217/217. -/
theorem cell14_arrivals :
    iter 217 25015119634 = 1 ∧ iter 217 225136076705 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25015119634 ↔ P 225136076705 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 96, value 226667. -/
theorem cell14_meet : iter 96 25015119634 = iter 96 225136076705 := by
  decide +kernel
/-- Cell 16 at j = 1325: u = 27811 + 1325*131072 = 173698211, B = 100050169618, arrivals 181/181. -/
theorem cell16_arrivals :
    iter 181 100050169618 = 1 ∧ iter 181 900451526561 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100050169618 ↔ P 900451526561 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 40, value 105760100. -/
theorem cell16_meet : iter 40 100050169618 = iter 40 900451526561 := by
  decide +kernel
/-- Cell 17 at j = 1325: u = 224419 + 1325*262144 = 347565219, B = 200197566226, arrivals 163/125. -/
theorem cell17_arrivals :
    iter 163 200197566226 = 1 ∧ iter 125 1801778096033 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200197566226 ↔ P 1801778096033 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 162, value 2. -/
theorem cell17_meet : iter 162 200197566226 = iter 162 1801778096033 := by
  decide +kernel
/-- Cell 18 at j = 1325: u = 93347 + 1325*524288 = 694774947, B = 400190369554, arrivals 248/202. -/
theorem cell18_arrivals :
    iter 248 400190369554 = 1 ∧ iter 202 3601713325985 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 400190369554 ↔ P 3601713325985 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 247, value 2. -/
theorem cell18_meet : iter 247 400190369554 = iter 247 3601713325985 := by
  decide +kernel
/-- Cell 28 at j = 1325: u = 409824419 + 1325*452984832 = 600614726819, B = 345954082647826, arrivals 150/253. -/
theorem cell28_arrivals :
    iter 150 345954082647826 = 1 ∧ iter 253 3113586743830433 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 345954082647826 ↔ P 3113586743830433 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 345954082647826 ≠ iter k 3113586743830433 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1325: [1, 2, 3, 12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3053458 ≠ iter k 27481121 ∧
    iter k 6109714 ≠ iter k 54987425 ∧
    iter k 12217618 ≠ iter k 109958561 ∧
    iter k 6256357138 ≠ iter k 56307214241 ∧
    iter k 12506132242 ≠ iter k 112555190177 ∧
    iter k 345954082647826 ≠ iter k 3113586743830433 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1325
