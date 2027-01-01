set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 930.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 930, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 930 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 930.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ930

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










/-- Cell 0 at j = 930: u = 0 + 930*2 = 1860, B = 1071442, arrivals 98/82. -/
theorem cell0_arrivals :
    iter 98 1071442 = 1 ∧ iter 82 9642977 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1071442 ↔ P 9642977 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 97, value 2. -/
theorem cell0_meet : iter 97 1071442 = iter 97 9642977 := by
  decide +kernel
/-- Cell 1 at j = 930: u = 1 + 930*4 = 3721, B = 2143378, arrivals 175/53. -/
theorem cell1_arrivals :
    iter 175 2143378 = 1 ∧ iter 53 19290401 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2143378 ↔ P 19290401 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 174, value 2. -/
theorem cell1_meet : iter 174 2143378 = iter 174 19290401 := by
  decide +kernel
/-- Cell 2 at j = 930: u = 7 + 930*8 = 7447, B = 4289554, arrivals 100/138. -/
theorem cell2_arrivals :
    iter 100 4289554 = 1 ∧ iter 138 38605985 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4289554 ↔ P 38605985 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 137, value 2. -/
theorem cell2_meet : iter 137 4289554 = iter 137 38605985 := by
  decide +kernel
/-- Cell 3 at j = 930: u = 11 + 930*16 = 14891, B = 8577298, arrivals 101/101. -/
theorem cell3_arrivals :
    iter 101 8577298 = 1 ∧ iter 101 77195681 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8577298 ↔ P 77195681 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 56, value 24509. -/
theorem cell3_meet : iter 56 8577298 = iter 56 77195681 := by
  decide +kernel
/-- Cell 4 at j = 930: u = 19 + 930*32 = 29779, B = 17152786, arrivals 178/102. -/
theorem cell4_arrivals :
    iter 178 17152786 = 1 ∧ iter 102 154375073 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17152786 ↔ P 154375073 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 177, value 2. -/
theorem cell4_meet : iter 177 17152786 = iter 177 154375073 := by
  decide +kernel
/-- Cell 5 at j = 930: u = 3 + 930*64 = 59523, B = 34285330, arrivals 95/95. -/
theorem cell5_arrivals :
    iter 95 34285330 = 1 ∧ iter 95 308567969 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34285330 ↔ P 308567969 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 38, value 1304714. -/
theorem cell5_meet : iter 38 34285330 = iter 38 308567969 := by
  decide +kernel
/-- Cell 6 at j = 930: u = 99 + 930*128 = 119139, B = 68624146, arrivals 161/142. -/
theorem cell6_arrivals :
    iter 161 68624146 = 1 ∧ iter 142 617617313 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68624146 ↔ P 617617313 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 68624146 ≠ iter k 617617313 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 930: u = 35 + 930*256 = 238115, B = 137154322, arrivals 143/105. -/
theorem cell7_arrivals :
    iter 143 137154322 = 1 ∧ iter 105 1234388897 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137154322 ↔ P 1234388897 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 142, value 2. -/
theorem cell7_meet : iter 142 137154322 = iter 142 1234388897 := by
  decide +kernel
/-- Cell 8 at j = 930: u = 419 + 930*512 = 476579, B = 274509586, arrivals 163/163. -/
theorem cell8_arrivals :
    iter 163 274509586 = 1 ∧ iter 163 2470586273 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274509586 ↔ P 2470586273 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 60, value 49025. -/
theorem cell8_meet : iter 60 274509586 = iter 60 2470586273 := by
  decide +kernel
/-- Cell 9 at j = 930: u = 675 + 930*1024 = 952995, B = 548925202, arrivals 126/107. -/
theorem cell9_arrivals :
    iter 126 548925202 = 1 ∧ iter 107 4940326817 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 548925202 ↔ P 4940326817 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 548925202 ≠ iter k 4940326817 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 930: u = 163 + 930*2048 = 1904803, B = 1097166610, arrivals 108/176. -/
theorem cell10_arrivals :
    iter 108 1097166610 = 1 ∧ iter 176 9874499489 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1097166610 ↔ P 9874499489 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 175, value 2. -/
theorem cell10_meet : iter 175 1097166610 = iter 175 9874499489 := by
  decide +kernel
/-- Cell 11 at j = 930: u = 1187 + 930*4096 = 3810467, B = 2194829074, arrivals 101/77. -/
theorem cell11_arrivals :
    iter 101 2194829074 = 1 ∧ iter 77 19753461665 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2194829074 ↔ P 19753461665 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 100, value 2. -/
theorem cell11_meet : iter 100 2194829074 = iter 100 19753461665 := by
  decide +kernel
/-- Cell 12 at j = 930: u = 7331 + 930*8192 = 7625891, B = 4392513298, arrivals 148/110. -/
theorem cell12_arrivals :
    iter 148 4392513298 = 1 ∧ iter 110 39532619681 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4392513298 ↔ P 39532619681 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 147, value 2. -/
theorem cell12_meet : iter 147 4392513298 = iter 147 39532619681 := by
  decide +kernel
/-- Cell 13 at j = 930: u = 3235 + 930*16384 = 15240355, B = 8778444562, arrivals 149/149. -/
theorem cell13_arrivals :
    iter 149 8778444562 = 1 ∧ iter 149 79006001057 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8778444562 ↔ P 79006001057 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 34, value 65987102. -/
theorem cell13_meet : iter 34 8778444562 = iter 34 79006001057 := by
  decide +kernel
/-- Cell 14 at j = 930: u = 11427 + 930*32768 = 30485667, B = 17559744274, arrivals 169/188. -/
theorem cell14_arrivals :
    iter 169 17559744274 = 1 ∧ iter 188 158037698465 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17559744274 ↔ P 158037698465 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 17559744274 ≠ iter k 158037698465 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 930: u = 27811 + 930*131072 = 121924771, B = 70228668178, arrivals 114/114. -/
theorem cell16_arrivals :
    iter 114 70228668178 = 1 ∧ iter 114 632058013601 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70228668178 ↔ P 632058013601 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 65, value 391925. -/
theorem cell16_meet : iter 65 70228668178 = iter 65 632058013601 := by
  decide +kernel
/-- Cell 17 at j = 930: u = 224419 + 930*262144 = 244018339, B = 140554563346, arrivals 115/153. -/
theorem cell17_arrivals :
    iter 115 140554563346 = 1 ∧ iter 153 1264991070113 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140554563346 ↔ P 1264991070113 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 152, value 2. -/
theorem cell17_meet : iter 152 140554563346 = iter 152 1264991070113 := by
  decide +kernel
/-- Cell 18 at j = 930: u = 93347 + 930*524288 = 487681187, B = 280904363794, arrivals 211/203. -/
theorem cell18_arrivals :
    iter 211 280904363794 = 1 ∧ iter 203 2528139274145 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280904363794 ↔ P 2528139274145 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 210, value 2. -/
theorem cell18_meet : iter 210 280904363794 = iter 210 2528139274145 := by
  decide +kernel
/-- Cell 28 at j = 930: u = 409824419 + 930*452984832 = 421685718179, B = 242890973671186, arrivals 178/270. -/
theorem cell28_arrivals :
    iter 178 242890973671186 = 1 ∧ iter 270 2186018763040673 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242890973671186 ↔ P 2186018763040673 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 269, value 2. -/
theorem cell28_meet : iter 269 242890973671186 = iter 269 2186018763040673 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 930: [6, 9, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 68624146 ≠ iter k 617617313 ∧
    iter k 548925202 ≠ iter k 4940326817 ∧
    iter k 17559744274 ≠ iter k 158037698465 :=
  ⟨cell6_never_meet k, cell9_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ930
