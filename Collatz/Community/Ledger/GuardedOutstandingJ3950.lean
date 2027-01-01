set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3950.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3950, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3950 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3950.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3950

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










/-- Cell 0 at j = 3950: u = 0 + 3950*2 = 7900, B = 4550482, arrivals 230/230. -/
theorem cell0_arrivals :
    iter 230 4550482 = 1 ∧ iter 230 40954337 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4550482 ↔ P 40954337 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 23, value 864857. -/
theorem cell0_meet : iter 23 4550482 = iter 23 40954337 := by
  decide +kernel
/-- Cell 1 at j = 3950: u = 1 + 3950*4 = 15801, B = 9101458, arrivals 58/82. -/
theorem cell1_arrivals :
    iter 58 9101458 = 1 ∧ iter 82 81913121 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9101458 ↔ P 81913121 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 81, value 2. -/
theorem cell1_meet : iter 81 9101458 = iter 81 81913121 := by
  decide +kernel
/-- Cell 2 at j = 3950: u = 7 + 3950*8 = 31607, B = 18205714, arrivals 75/143. -/
theorem cell2_arrivals :
    iter 75 18205714 = 1 ∧ iter 143 163851425 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18205714 ↔ P 163851425 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 142, value 2. -/
theorem cell2_meet : iter 142 18205714 = iter 142 163851425 := by
  decide +kernel
/-- Cell 3 at j = 3950: u = 11 + 3950*16 = 63211, B = 36409618, arrivals 141/92. -/
theorem cell3_arrivals :
    iter 141 36409618 = 1 ∧ iter 92 327686561 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36409618 ↔ P 327686561 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 36409618 ≠ iter k 327686561 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3950: u = 19 + 3950*32 = 126419, B = 72817426, arrivals 188/188. -/
theorem cell4_arrivals :
    iter 188 72817426 = 1 ∧ iter 188 655356833 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72817426 ↔ P 655356833 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 31, value 13136762. -/
theorem cell4_meet : iter 31 72817426 = iter 31 655356833 := by
  decide +kernel
/-- Cell 5 at j = 3950: u = 3 + 3950*64 = 252803, B = 145614610, arrivals 170/94. -/
theorem cell5_arrivals :
    iter 170 145614610 = 1 ∧ iter 94 1310531489 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145614610 ↔ P 1310531489 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 169, value 2. -/
theorem cell5_meet : iter 169 145614610 = iter 169 1310531489 := by
  decide +kernel
/-- Cell 6 at j = 3950: u = 99 + 3950*128 = 505699, B = 291282706, arrivals 98/144. -/
theorem cell6_arrivals :
    iter 98 291282706 = 1 ∧ iter 144 2621544353 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291282706 ↔ P 2621544353 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 143, value 2. -/
theorem cell6_meet : iter 143 291282706 = iter 143 2621544353 := by
  decide +kernel
/-- Cell 7 at j = 3950: u = 35 + 3950*256 = 1011235, B = 582471442, arrivals 145/145. -/
theorem cell7_arrivals :
    iter 145 582471442 = 1 ∧ iter 145 5242242977 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 582471442 ↔ P 5242242977 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 90, value 155. -/
theorem cell7_meet : iter 90 582471442 = iter 90 5242242977 := by
  decide +kernel
/-- Cell 8 at j = 3950: u = 419 + 3950*512 = 2022819, B = 1165143826, arrivals 97/97. -/
theorem cell8_arrivals :
    iter 97 1165143826 = 1 ∧ iter 97 10486294433 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1165143826 ↔ P 10486294433 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 131226689. -/
theorem cell8_meet : iter 19 1165143826 = iter 19 10486294433 := by
  decide +kernel
/-- Cell 9 at j = 3950: u = 675 + 3950*1024 = 4045475, B = 2330193682, arrivals 98/147. -/
theorem cell9_arrivals :
    iter 98 2330193682 = 1 ∧ iter 147 20971743137 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2330193682 ↔ P 20971743137 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2330193682 ≠ iter k 20971743137 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3950: u = 163 + 3950*2048 = 8089763, B = 4659703570, arrivals 148/167. -/
theorem cell10_arrivals :
    iter 148 4659703570 = 1 ∧ iter 167 41937332129 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4659703570 ↔ P 41937332129 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4659703570 ≠ iter k 41937332129 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3950: u = 1187 + 3950*4096 = 16180387, B = 9319902994, arrivals 241/152. -/
theorem cell11_arrivals :
    iter 241 9319902994 = 1 ∧ iter 152 83879126945 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9319902994 ↔ P 83879126945 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9319902994 ≠ iter k 83879126945 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3950: u = 7331 + 3950*8192 = 32365731, B = 18642661138, arrivals 85/169. -/
theorem cell12_arrivals :
    iter 85 18642661138 = 1 ∧ iter 169 167783950241 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18642661138 ↔ P 167783950241 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 168, value 2. -/
theorem cell12_meet : iter 168 18642661138 = iter 168 167783950241 := by
  decide +kernel
/-- Cell 13 at j = 3950: u = 3235 + 3950*16384 = 64720035, B = 37278740242, arrivals 178/243. -/
theorem cell13_arrivals :
    iter 178 37278740242 = 1 ∧ iter 243 335508662177 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37278740242 ↔ P 335508662177 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 37278740242 ≠ iter k 335508662177 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3950: u = 11427 + 3950*32768 = 129445027, B = 74560335634, arrivals 239/347. -/
theorem cell14_arrivals :
    iter 239 74560335634 = 1 ∧ iter 347 671043020705 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74560335634 ↔ P 671043020705 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 346, value 2. -/
theorem cell14_meet : iter 346 74560335634 = iter 346 671043020705 := by
  decide +kernel
/-- Cell 16 at j = 3950: u = 27811 + 3950*131072 = 517762211, B = 298231033618, arrivals 162/162. -/
theorem cell16_arrivals :
    iter 162 298231033618 = 1 ∧ iter 162 2684079302561 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298231033618 ↔ P 2684079302561 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 59, value 11835272. -/
theorem cell16_meet : iter 59 298231033618 = iter 59 2684079302561 := by
  decide +kernel
/-- Cell 17 at j = 3950: u = 224419 + 3950*262144 = 1035693219, B = 596559294226, arrivals 117/174. -/
theorem cell17_arrivals :
    iter 117 596559294226 = 1 ∧ iter 174 5369033648033 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 596559294226 ↔ P 5369033648033 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 596559294226 ≠ iter k 5369033648033 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3950: u = 93347 + 3950*524288 = 2071030947, B = 1192913825554, arrivals 183/175. -/
theorem cell18_arrivals :
    iter 183 1192913825554 = 1 ∧ iter 175 10736224429985 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1192913825554 ↔ P 10736224429985 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 182, value 2. -/
theorem cell18_meet : iter 182 1192913825554 = iter 182 10736224429985 := by
  decide +kernel
/-- Cell 28 at j = 3950: u = 409824419 + 3950*452984832 = 1789699910819, B = 1030867148631826, arrivals 402/234. -/
theorem cell28_arrivals :
    iter 402 1030867148631826 = 1 ∧ iter 234 9277804337686433 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1030867148631826 ↔ P 9277804337686433 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 401, value 2. -/
theorem cell28_meet : iter 401 1030867148631826 = iter 401 9277804337686433 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3950: [3, 9, 10, 11, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 36409618 ≠ iter k 327686561 ∧
    iter k 2330193682 ≠ iter k 20971743137 ∧
    iter k 4659703570 ≠ iter k 41937332129 ∧
    iter k 9319902994 ≠ iter k 83879126945 ∧
    iter k 37278740242 ≠ iter k 335508662177 ∧
    iter k 596559294226 ≠ iter k 5369033648033 :=
  ⟨cell3_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3950
