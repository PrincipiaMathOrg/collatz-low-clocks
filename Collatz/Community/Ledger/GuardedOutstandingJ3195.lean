set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3195.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3195, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3195 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3195.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3195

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










/-- Cell 0 at j = 3195: u = 0 + 3195*2 = 6390, B = 3680722, arrivals 95/152. -/
theorem cell0_arrivals :
    iter 95 3680722 = 1 ∧ iter 152 33126497 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3680722 ↔ P 33126497 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3680722 ≠ iter k 33126497 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3195: u = 1 + 3195*4 = 12781, B = 7361938, arrivals 107/80. -/
theorem cell1_arrivals :
    iter 107 7361938 = 1 ∧ iter 80 66257441 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7361938 ↔ P 66257441 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7361938 ≠ iter k 66257441 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3195: u = 7 + 3195*8 = 25567, B = 14726674, arrivals 97/97. -/
theorem cell2_arrivals :
    iter 97 14726674 = 1 ∧ iter 97 132540065 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14726674 ↔ P 132540065 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 50, value 33248. -/
theorem cell2_meet : iter 50 14726674 = iter 50 132540065 := by
  decide +kernel
/-- Cell 3 at j = 3195: u = 11 + 3195*16 = 51131, B = 29451538, arrivals 201/147. -/
theorem cell3_arrivals :
    iter 201 29451538 = 1 ∧ iter 147 265063841 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29451538 ↔ P 265063841 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 200, value 2. -/
theorem cell3_meet : iter 200 29451538 = iter 200 265063841 := by
  decide +kernel
/-- Cell 4 at j = 3195: u = 19 + 3195*32 = 102259, B = 58901266, arrivals 110/137. -/
theorem cell4_arrivals :
    iter 110 58901266 = 1 ∧ iter 137 530111393 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58901266 ↔ P 530111393 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 58901266 ≠ iter k 530111393 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3195: u = 3 + 3195*64 = 204483, B = 117782290, arrivals 149/149. -/
theorem cell5_arrivals :
    iter 149 117782290 = 1 ∧ iter 149 1060040609 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117782290 ↔ P 1060040609 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 34, value 2656091. -/
theorem cell5_meet : iter 34 117782290 = iter 34 1060040609 := by
  decide +kernel
/-- Cell 6 at j = 3195: u = 99 + 3195*128 = 409059, B = 235618066, arrivals 223/204. -/
theorem cell6_arrivals :
    iter 223 235618066 = 1 ∧ iter 204 2120562593 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235618066 ↔ P 2120562593 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 235618066 ≠ iter k 2120562593 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3195: u = 35 + 3195*256 = 817955, B = 471142162, arrivals 102/102. -/
theorem cell7_arrivals :
    iter 102 471142162 = 1 ∧ iter 102 4240279457 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 471142162 ↔ P 4240279457 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 21, value 358177565. -/
theorem cell7_meet : iter 21 471142162 = iter 21 4240279457 := by
  decide +kernel
/-- Cell 8 at j = 3195: u = 419 + 3195*512 = 1636259, B = 942485266, arrivals 103/271. -/
theorem cell8_arrivals :
    iter 103 942485266 = 1 ∧ iter 271 8482367393 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 942485266 ↔ P 8482367393 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 270, value 2. -/
theorem cell8_meet : iter 270 942485266 = iter 270 8482367393 := by
  decide +kernel
/-- Cell 9 at j = 3195: u = 675 + 3195*1024 = 3272355, B = 1884876562, arrivals 188/104. -/
theorem cell9_arrivals :
    iter 188 1884876562 = 1 ∧ iter 104 16963889057 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1884876562 ↔ P 16963889057 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 187, value 2. -/
theorem cell9_meet : iter 187 1884876562 = iter 187 16963889057 := by
  decide +kernel
/-- Cell 10 at j = 3195: u = 163 + 3195*2048 = 6543523, B = 3769069330, arrivals 116/89. -/
theorem cell10_arrivals :
    iter 116 3769069330 = 1 ∧ iter 89 33921623969 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3769069330 ↔ P 33921623969 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3769069330 ≠ iter k 33921623969 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3195: u = 1187 + 3195*4096 = 13087907, B = 7538634514, arrivals 209/266. -/
theorem cell11_arrivals :
    iter 209 7538634514 = 1 ∧ iter 266 67847710625 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7538634514 ↔ P 67847710625 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7538634514 ≠ iter k 67847710625 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3195: u = 7331 + 3195*8192 = 26180771, B = 15080124178, arrivals 156/156. -/
theorem cell12_arrivals :
    iter 156 15080124178 = 1 ∧ iter 156 135721117601 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15080124178 ↔ P 135721117601 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 42, value 35866703. -/
theorem cell12_meet : iter 42 15080124178 = iter 42 135721117601 := by
  decide +kernel
/-- Cell 13 at j = 3195: u = 3235 + 3195*16384 = 52350115, B = 30153666322, arrivals 184/184. -/
theorem cell13_arrivals :
    iter 184 30153666322 = 1 ∧ iter 184 271382996897 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30153666322 ↔ P 271382996897 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 58, value 21539621. -/
theorem cell13_meet : iter 58 30153666322 = iter 58 271382996897 := by
  decide +kernel
/-- Cell 14 at j = 3195: u = 11427 + 3195*32768 = 104705187, B = 60310187794, arrivals 158/231. -/
theorem cell14_arrivals :
    iter 158 60310187794 = 1 ∧ iter 231 542791690145 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60310187794 ↔ P 542791690145 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 60310187794 ≠ iter k 542791690145 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3195: u = 27811 + 3195*131072 = 418802851, B = 241230442258, arrivals 187/187. -/
theorem cell16_arrivals :
    iter 187 241230442258 = 1 ∧ iter 187 2171073980321 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241230442258 ↔ P 2171073980321 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 477581276. -/
theorem cell16_meet : iter 28 241230442258 = iter 28 2171073980321 := by
  decide +kernel
/-- Cell 17 at j = 3195: u = 224419 + 3195*262144 = 837774499, B = 482558111506, arrivals 161/234. -/
theorem cell17_arrivals :
    iter 161 482558111506 = 1 ∧ iter 234 4343023003553 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 482558111506 ↔ P 4343023003553 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 482558111506 ≠ iter k 4343023003553 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3195: u = 93347 + 3195*524288 = 1675193507, B = 964911460114, arrivals 273/162. -/
theorem cell18_arrivals :
    iter 273 964911460114 = 1 ∧ iter 162 8684203141025 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 964911460114 ↔ P 8684203141025 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 964911460114 ≠ iter k 8684203141025 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3195: u = 409824419 + 3195*452984832 = 1447696362659, B = 833873104891666, arrivals 202/297. -/
theorem cell28_arrivals :
    iter 202 833873104891666 = 1 ∧ iter 297 7504857944024993 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 833873104891666 ↔ P 7504857944024993 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 833873104891666 ≠ iter k 7504857944024993 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 3195: [0, 1, 4, 6, 10, 11, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3680722 ≠ iter k 33126497 ∧
    iter k 7361938 ≠ iter k 66257441 ∧
    iter k 58901266 ≠ iter k 530111393 ∧
    iter k 235618066 ≠ iter k 2120562593 ∧
    iter k 3769069330 ≠ iter k 33921623969 ∧
    iter k 7538634514 ≠ iter k 67847710625 ∧
    iter k 60310187794 ≠ iter k 542791690145 ∧
    iter k 482558111506 ≠ iter k 4343023003553 ∧
    iter k 964911460114 ≠ iter k 8684203141025 ∧
    iter k 833873104891666 ≠ iter k 7504857944024993 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3195
