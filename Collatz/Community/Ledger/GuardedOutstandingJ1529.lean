set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1529.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1529, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1529 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1529.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1529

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










/-- Cell 0 at j = 1529: u = 0 + 1529*2 = 3058, B = 1761490, arrivals 143/143. -/
theorem cell0_arrivals :
    iter 143 1761490 = 1 ∧ iter 143 15853409 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1761490 ↔ P 15853409 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 45, value 14141. -/
theorem cell0_meet : iter 45 1761490 = iter 45 15853409 := by
  decide +kernel
/-- Cell 1 at j = 1529: u = 1 + 1529*4 = 6117, B = 3523474, arrivals 106/125. -/
theorem cell1_arrivals :
    iter 106 3523474 = 1 ∧ iter 125 31711265 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3523474 ↔ P 31711265 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3523474 ≠ iter k 31711265 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1529: u = 7 + 1529*8 = 12239, B = 7049746, arrivals 88/183. -/
theorem cell2_arrivals :
    iter 88 7049746 = 1 ∧ iter 183 63447713 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7049746 ↔ P 63447713 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7049746 ≠ iter k 63447713 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1529: u = 11 + 1529*16 = 24475, B = 14097682, arrivals 146/119. -/
theorem cell3_arrivals :
    iter 146 14097682 = 1 ∧ iter 119 126879137 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14097682 ↔ P 126879137 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 14097682 ≠ iter k 126879137 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1529: u = 19 + 1529*32 = 48947, B = 28193554, arrivals 71/117. -/
theorem cell4_arrivals :
    iter 71 28193554 = 1 ∧ iter 117 253741985 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28193554 ↔ P 253741985 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 116, value 2. -/
theorem cell4_meet : iter 116 28193554 = iter 116 253741985 := by
  decide +kernel
/-- Cell 5 at j = 1529: u = 3 + 1529*64 = 97859, B = 56366866, arrivals 175/137. -/
theorem cell5_arrivals :
    iter 175 56366866 = 1 ∧ iter 137 507301793 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56366866 ↔ P 507301793 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 174, value 2. -/
theorem cell5_meet : iter 174 56366866 = iter 174 507301793 := by
  decide +kernel
/-- Cell 6 at j = 1529: u = 99 + 1529*128 = 195811, B = 112787218, arrivals 195/195. -/
theorem cell6_arrivals :
    iter 195 112787218 = 1 ∧ iter 195 1015084961 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112787218 ↔ P 1015084961 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 12702890. -/
theorem cell6_meet : iter 19 112787218 = iter 19 1015084961 := by
  decide +kernel
/-- Cell 7 at j = 1529: u = 35 + 1529*256 = 391459, B = 225480466, arrivals 139/139. -/
theorem cell7_arrivals :
    iter 139 225480466 = 1 ∧ iter 139 2029324193 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225480466 ↔ P 2029324193 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 33860261. -/
theorem cell7_meet : iter 17 225480466 = iter 17 2029324193 := by
  decide +kernel
/-- Cell 8 at j = 1529: u = 419 + 1529*512 = 783267, B = 451161874, arrivals 121/197. -/
theorem cell8_arrivals :
    iter 121 451161874 = 1 ∧ iter 197 4060456865 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 451161874 ↔ P 4060456865 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 196, value 2. -/
theorem cell8_meet : iter 196 451161874 = iter 196 4060456865 := by
  decide +kernel
/-- Cell 9 at j = 1529: u = 675 + 1529*1024 = 1566371, B = 902229778, arrivals 79/79. -/
theorem cell9_arrivals :
    iter 79 902229778 = 1 ∧ iter 79 8120068001 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 902229778 ↔ P 8120068001 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 31, value 2009486. -/
theorem cell9_meet : iter 31 902229778 = iter 31 8120068001 := by
  decide +kernel
/-- Cell 10 at j = 1529: u = 163 + 1529*2048 = 3131555, B = 1803775762, arrivals 142/218. -/
theorem cell10_arrivals :
    iter 142 1803775762 = 1 ∧ iter 218 16233981857 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1803775762 ↔ P 16233981857 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 217, value 2. -/
theorem cell10_meet : iter 217 1803775762 = iter 217 16233981857 := by
  decide +kernel
/-- Cell 11 at j = 1529: u = 1187 + 1529*4096 = 6263971, B = 3608047378, arrivals 200/200. -/
theorem cell11_arrivals :
    iter 200 3608047378 = 1 ∧ iter 200 32472426401 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3608047378 ↔ P 32472426401 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 57144890. -/
theorem cell11_meet : iter 25 3608047378 = iter 25 32472426401 := by
  decide +kernel
/-- Cell 12 at j = 1529: u = 7331 + 1529*8192 = 12532899, B = 7218949906, arrivals 155/201. -/
theorem cell12_arrivals :
    iter 155 7218949906 = 1 ∧ iter 201 64970549153 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7218949906 ↔ P 64970549153 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 200, value 2. -/
theorem cell12_meet : iter 200 7218949906 = iter 200 64970549153 := by
  decide +kernel
/-- Cell 13 at j = 1529: u = 3235 + 1529*16384 = 25054371, B = 14431317778, arrivals 126/202. -/
theorem cell13_arrivals :
    iter 126 14431317778 = 1 ∧ iter 202 129881860001 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14431317778 ↔ P 129881860001 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 201, value 2. -/
theorem cell13_meet : iter 201 14431317778 = iter 201 129881860001 := by
  decide +kernel
/-- Cell 14 at j = 1529: u = 11427 + 1529*32768 = 50113699, B = 28865490706, arrivals 203/203. -/
theorem cell14_arrivals :
    iter 203 28865490706 = 1 ∧ iter 203 259789416353 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28865490706 ↔ P 259789416353 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 81, value 1306298. -/
theorem cell14_meet : iter 81 28865490706 = iter 81 259789416353 := by
  decide +kernel
/-- Cell 16 at j = 1529: u = 27811 + 1529*131072 = 200436899, B = 115451653906, arrivals 243/129. -/
theorem cell16_arrivals :
    iter 243 115451653906 = 1 ∧ iter 129 1039064885153 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115451653906 ↔ P 1039064885153 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 242, value 2. -/
theorem cell16_meet : iter 242 115451653906 = iter 242 1039064885153 := by
  decide +kernel
/-- Cell 17 at j = 1529: u = 224419 + 1529*262144 = 401042595, B = 231000534802, arrivals 206/244. -/
theorem cell17_arrivals :
    iter 206 231000534802 = 1 ∧ iter 244 2079004813217 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231000534802 ↔ P 2079004813217 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 243, value 2. -/
theorem cell17_meet : iter 243 231000534802 = iter 243 2079004813217 := by
  decide +kernel
/-- Cell 18 at j = 1529: u = 93347 + 1529*524288 = 801729699, B = 461796306706, arrivals 291/188. -/
theorem cell18_arrivals :
    iter 291 461796306706 = 1 ∧ iter 188 4156166760353 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 461796306706 ↔ P 4156166760353 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 461796306706 ≠ iter k 4156166760353 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1529: u = 409824419 + 1529*452984832 = 693023632547, B = 399181612347154, arrivals 231/231. -/
theorem cell28_arrivals :
    iter 231 399181612347154 = 1 ∧ iter 231 3592634511124385 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 399181612347154 ↔ P 3592634511124385 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 17581798541. -/
theorem cell28_meet : iter 43 399181612347154 = iter 43 3592634511124385 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1529: [1, 2, 3, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3523474 ≠ iter k 31711265 ∧
    iter k 7049746 ≠ iter k 63447713 ∧
    iter k 14097682 ≠ iter k 126879137 ∧
    iter k 461796306706 ≠ iter k 4156166760353 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1529
