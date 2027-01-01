set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4171.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4171, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4171 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4171.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4171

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










/-- Cell 0 at j = 4171: u = 0 + 4171*2 = 8342, B = 4805074, arrivals 81/97. -/
theorem cell0_arrivals :
    iter 81 4805074 = 1 ∧ iter 97 43245665 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4805074 ↔ P 43245665 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 96, value 2. -/
theorem cell0_meet : iter 96 4805074 = iter 96 43245665 := by
  decide +kernel
/-- Cell 1 at j = 4171: u = 1 + 4171*4 = 16685, B = 9610642, arrivals 82/155. -/
theorem cell1_arrivals :
    iter 82 9610642 = 1 ∧ iter 155 86495777 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9610642 ↔ P 86495777 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9610642 ≠ iter k 86495777 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4171: u = 7 + 4171*8 = 33375, B = 19224082, arrivals 248/118. -/
theorem cell2_arrivals :
    iter 248 19224082 = 1 ∧ iter 118 173016737 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19224082 ↔ P 173016737 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 247, value 2. -/
theorem cell2_meet : iter 247 19224082 = iter 247 173016737 := by
  decide +kernel
/-- Cell 3 at j = 4171: u = 11 + 4171*16 = 66747, B = 38446354, arrivals 157/157. -/
theorem cell3_arrivals :
    iter 157 38446354 = 1 ∧ iter 157 346017185 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38446354 ↔ P 346017185 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 91, value 47. -/
theorem cell3_meet : iter 91 38446354 = iter 91 346017185 := by
  decide +kernel
/-- Cell 4 at j = 4171: u = 19 + 4171*32 = 133491, B = 76890898, arrivals 158/169. -/
theorem cell4_arrivals :
    iter 158 76890898 = 1 ∧ iter 169 692018081 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76890898 ↔ P 692018081 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 76890898 ≠ iter k 692018081 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4171: u = 3 + 4171*64 = 266947, B = 153761554, arrivals 159/105. -/
theorem cell5_arrivals :
    iter 159 153761554 = 1 ∧ iter 105 1383853985 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153761554 ↔ P 1383853985 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 158, value 2. -/
theorem cell5_meet : iter 158 153761554 = iter 158 1383853985 := by
  decide +kernel
/-- Cell 6 at j = 4171: u = 99 + 4171*128 = 533987, B = 307576594, arrivals 141/106. -/
theorem cell6_arrivals :
    iter 141 307576594 = 1 ∧ iter 106 2768189345 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307576594 ↔ P 2768189345 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 307576594 ≠ iter k 2768189345 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4171: u = 35 + 4171*256 = 1067811, B = 615059218, arrivals 161/161. -/
theorem cell7_arrivals :
    iter 161 615059218 = 1 ∧ iter 161 5535532961 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 615059218 ↔ P 5535532961 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 47, value 137144. -/
theorem cell7_meet : iter 47 615059218 = iter 47 5535532961 := by
  decide +kernel
/-- Cell 8 at j = 4171: u = 419 + 4171*512 = 2135971, B = 1230319378, arrivals 89/173. -/
theorem cell8_arrivals :
    iter 89 1230319378 = 1 ∧ iter 173 11072874401 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1230319378 ↔ P 11072874401 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 172, value 2. -/
theorem cell8_meet : iter 172 1230319378 = iter 172 11072874401 := by
  decide +kernel
/-- Cell 9 at j = 4171: u = 675 + 4171*1024 = 4271779, B = 2460544786, arrivals 163/163. -/
theorem cell9_arrivals :
    iter 163 2460544786 = 1 ∧ iter 163 22144903073 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2460544786 ↔ P 22144903073 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 97, value 47. -/
theorem cell9_meet : iter 97 2460544786 = iter 97 22144903073 := by
  decide +kernel
/-- Cell 10 at j = 4171: u = 163 + 4171*2048 = 8542371, B = 4920405778, arrivals 145/259. -/
theorem cell10_arrivals :
    iter 145 4920405778 = 1 ∧ iter 259 44283652001 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4920405778 ↔ P 44283652001 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 258, value 2. -/
theorem cell10_meet : iter 258 4920405778 = iter 258 44283652001 := by
  decide +kernel
/-- Cell 11 at j = 4171: u = 1187 + 4171*4096 = 17085603, B = 9841307410, arrivals 165/165. -/
theorem cell11_arrivals :
    iter 165 9841307410 = 1 ∧ iter 165 88571766689 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9841307410 ↔ P 88571766689 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 67, value 10009406. -/
theorem cell11_meet : iter 67 9841307410 = iter 67 88571766689 := by
  decide +kernel
/-- Cell 12 at j = 4171: u = 7331 + 4171*8192 = 34176163, B = 19685469970, arrivals 177/128. -/
theorem cell12_arrivals :
    iter 177 19685469970 = 1 ∧ iter 128 177169229729 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19685469970 ↔ P 177169229729 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19685469970 ≠ iter k 177169229729 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4171: u = 3235 + 4171*16384 = 68340899, B = 39364357906, arrivals 167/270. -/
theorem cell13_arrivals :
    iter 167 39364357906 = 1 ∧ iter 270 354279221153 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39364357906 ↔ P 354279221153 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 39364357906 ≠ iter k 354279221153 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4171: u = 11427 + 4171*32768 = 136686755, B = 78731570962, arrivals 195/149. -/
theorem cell14_arrivals :
    iter 195 78731570962 = 1 ∧ iter 149 708584138657 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78731570962 ↔ P 708584138657 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 194, value 2. -/
theorem cell14_meet : iter 194 78731570962 = iter 194 708584138657 := by
  decide +kernel
/-- Cell 16 at j = 4171: u = 27811 + 4171*131072 = 546729123, B = 314915974930, arrivals 113/113. -/
theorem cell16_arrivals :
    iter 113 314915974930 = 1 ∧ iter 113 2834243774369 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314915974930 ↔ P 2834243774369 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 50, value 975260. -/
theorem cell16_meet : iter 50 314915974930 = iter 50 2834243774369 := by
  decide +kernel
/-- Cell 17 at j = 4171: u = 224419 + 4171*262144 = 1093627043, B = 629929176850, arrivals 182/339. -/
theorem cell17_arrivals :
    iter 182 629929176850 = 1 ∧ iter 339 5669362591649 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 629929176850 ↔ P 5669362591649 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 629929176850 ≠ iter k 5669362591649 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4171: u = 93347 + 4171*524288 = 2186898595, B = 1259653590802, arrivals 191/275. -/
theorem cell18_arrivals :
    iter 191 1259653590802 = 1 ∧ iter 275 11336882317217 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1259653590802 ↔ P 11336882317217 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 274, value 2. -/
theorem cell18_meet : iter 274 1259653590802 = iter 274 11336882317217 := by
  decide +kernel
/-- Cell 28 at j = 4171: u = 409824419 + 4171*452984832 = 1889809558691, B = 1088530305806098, arrivals 188/261. -/
theorem cell28_arrivals :
    iter 188 1088530305806098 = 1 ∧ iter 261 9796772752254881 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1088530305806098 ↔ P 9796772752254881 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1088530305806098 ≠ iter k 9796772752254881 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 4171: [1, 4, 6, 12, 13, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9610642 ≠ iter k 86495777 ∧
    iter k 76890898 ≠ iter k 692018081 ∧
    iter k 307576594 ≠ iter k 2768189345 ∧
    iter k 19685469970 ≠ iter k 177169229729 ∧
    iter k 39364357906 ≠ iter k 354279221153 ∧
    iter k 629929176850 ≠ iter k 5669362591649 ∧
    iter k 1088530305806098 ≠ iter k 9796772752254881 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4171
