set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 615.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 615, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 615 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 615.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ615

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










/-- Cell 0 at j = 615: u = 0 + 615*2 = 1230, B = 708562, arrivals 99/91. -/
theorem cell0_arrivals :
    iter 99 708562 = 1 ∧ iter 91 6377057 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 708562 ↔ P 6377057 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 98, value 2. -/
theorem cell0_meet : iter 98 708562 = iter 98 6377057 := by
  decide +kernel
/-- Cell 1 at j = 615: u = 1 + 615*4 = 2461, B = 1417618, arrivals 38/73. -/
theorem cell1_arrivals :
    iter 38 1417618 = 1 ∧ iter 73 12758561 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1417618 ↔ P 12758561 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1417618 ≠ iter k 12758561 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 615: u = 7 + 615*8 = 4927, B = 2838034, arrivals 131/158. -/
theorem cell2_arrivals :
    iter 131 2838034 = 1 ∧ iter 158 25542305 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2838034 ↔ P 25542305 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2838034 ≠ iter k 25542305 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 615: u = 11 + 615*16 = 9851, B = 5674258, arrivals 113/205. -/
theorem cell3_arrivals :
    iter 113 5674258 = 1 ∧ iter 205 51068321 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5674258 ↔ P 51068321 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 204, value 2. -/
theorem cell3_meet : iter 204 5674258 = iter 204 51068321 := by
  decide +kernel
/-- Cell 4 at j = 615: u = 19 + 615*32 = 19699, B = 11346706, arrivals 133/106. -/
theorem cell4_arrivals :
    iter 133 11346706 = 1 ∧ iter 106 102120353 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11346706 ↔ P 102120353 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 11346706 ≠ iter k 102120353 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 615: u = 3 + 615*64 = 39363, B = 22673170, arrivals 107/107. -/
theorem cell5_arrivals :
    iter 107 22673170 = 1 ∧ iter 107 204058529 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22673170 ↔ P 204058529 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 68, value 11531. -/
theorem cell5_meet : iter 68 22673170 = iter 68 204058529 := by
  decide +kernel
/-- Cell 6 at j = 615: u = 99 + 615*128 = 78819, B = 45399826, arrivals 105/89. -/
theorem cell6_arrivals :
    iter 105 45399826 = 1 ∧ iter 89 408598433 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45399826 ↔ P 408598433 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 104, value 2. -/
theorem cell6_meet : iter 104 45399826 = iter 104 408598433 := by
  decide +kernel
/-- Cell 7 at j = 615: u = 35 + 615*256 = 157475, B = 90705682, arrivals 98/174. -/
theorem cell7_arrivals :
    iter 98 90705682 = 1 ∧ iter 174 816351137 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90705682 ↔ P 816351137 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 173, value 2. -/
theorem cell7_meet : iter 173 90705682 = iter 173 816351137 := by
  decide +kernel
/-- Cell 8 at j = 615: u = 419 + 615*512 = 315299, B = 181612306, arrivals 137/137. -/
theorem cell8_arrivals :
    iter 137 181612306 = 1 ∧ iter 137 1634510753 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181612306 ↔ P 1634510753 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 131, value 20. -/
theorem cell8_meet : iter 131 181612306 = iter 131 1634510753 := by
  decide +kernel
/-- Cell 9 at j = 615: u = 675 + 615*1024 = 630435, B = 363130642, arrivals 138/184. -/
theorem cell9_arrivals :
    iter 138 363130642 = 1 ∧ iter 184 3268175777 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 363130642 ↔ P 3268175777 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 183, value 2. -/
theorem cell9_meet : iter 183 363130642 = iter 183 3268175777 := by
  decide +kernel
/-- Cell 10 at j = 615: u = 163 + 615*2048 = 1259683, B = 725577490, arrivals 139/109. -/
theorem cell10_arrivals :
    iter 139 725577490 = 1 ∧ iter 109 6530197409 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 725577490 ↔ P 6530197409 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 138, value 2. -/
theorem cell10_meet : iter 138 725577490 = iter 138 6530197409 := by
  decide +kernel
/-- Cell 11 at j = 615: u = 1187 + 615*4096 = 2520227, B = 1451650834, arrivals 167/113. -/
theorem cell11_arrivals :
    iter 167 1451650834 = 1 ∧ iter 113 13064857505 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1451650834 ↔ P 13064857505 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 166, value 2. -/
theorem cell11_meet : iter 166 1451650834 = iter 166 13064857505 := by
  decide +kernel
/-- Cell 12 at j = 615: u = 7331 + 615*8192 = 5045411, B = 2906156818, arrivals 168/168. -/
theorem cell12_arrivals :
    iter 168 2906156818 = 1 ∧ iter 168 26155411361 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2906156818 ↔ P 26155411361 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 93, value 290. -/
theorem cell12_meet : iter 93 2906156818 = iter 93 26155411361 := by
  decide +kernel
/-- Cell 13 at j = 615: u = 3235 + 615*16384 = 10079395, B = 5805731602, arrivals 115/112. -/
theorem cell13_arrivals :
    iter 115 5805731602 = 1 ∧ iter 112 52251584417 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5805731602 ↔ P 52251584417 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5805731602 ≠ iter k 52251584417 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 615: u = 11427 + 615*32768 = 20163747, B = 11614318354, arrivals 227/151. -/
theorem cell14_arrivals :
    iter 227 11614318354 = 1 ∧ iter 151 104528865185 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11614318354 ↔ P 104528865185 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 226, value 2. -/
theorem cell14_meet : iter 226 11614318354 = iter 226 104528865185 := by
  decide +kernel
/-- Cell 16 at j = 615: u = 27811 + 615*131072 = 80637091, B = 46446964498, arrivals 164/172. -/
theorem cell16_arrivals :
    iter 164 46446964498 = 1 ∧ iter 172 418022680481 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46446964498 ↔ P 418022680481 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 171, value 2. -/
theorem cell16_meet : iter 171 46446964498 = iter 171 418022680481 := by
  decide +kernel
/-- Cell 17 at j = 615: u = 224419 + 615*262144 = 161442979, B = 92991155986, arrivals 146/238. -/
theorem cell17_arrivals :
    iter 146 92991155986 = 1 ∧ iter 238 836920403873 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92991155986 ↔ P 836920403873 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 237, value 2. -/
theorem cell17_meet : iter 237 92991155986 = iter 237 836920403873 := by
  decide +kernel
/-- Cell 18 at j = 615: u = 93347 + 615*524288 = 322530467, B = 185777549074, arrivals 174/147. -/
theorem cell18_arrivals :
    iter 174 185777549074 = 1 ∧ iter 147 1671997941665 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185777549074 ↔ P 1671997941665 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 185777549074 ≠ iter k 1671997941665 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 615: u = 409824419 + 615*452984832 = 278995496099, B = 160701405753106, arrivals 217/217. -/
theorem cell28_arrivals :
    iter 217 160701405753106 = 1 ∧ iter 217 1446312651777953 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160701405753106 ↔ P 1446312651777953 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 55, value 3779212241. -/
theorem cell28_meet : iter 55 160701405753106 = iter 55 1446312651777953 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 615: [1, 2, 4, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1417618 ≠ iter k 12758561 ∧
    iter k 2838034 ≠ iter k 25542305 ∧
    iter k 11346706 ≠ iter k 102120353 ∧
    iter k 5805731602 ≠ iter k 52251584417 ∧
    iter k 185777549074 ≠ iter k 1671997941665 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ615
