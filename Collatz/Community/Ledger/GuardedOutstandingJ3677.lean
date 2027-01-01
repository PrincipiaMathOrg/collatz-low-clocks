set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3677.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3677, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3677 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3677.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3677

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










/-- Cell 0 at j = 3677: u = 0 + 3677*2 = 7354, B = 4235986, arrivals 73/176. -/
theorem cell0_arrivals :
    iter 73 4235986 = 1 ∧ iter 176 38123873 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4235986 ↔ P 38123873 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4235986 ≠ iter k 38123873 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3677: u = 1 + 3677*4 = 14709, B = 8472466, arrivals 131/131. -/
theorem cell1_arrivals :
    iter 131 8472466 = 1 ∧ iter 131 76252193 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8472466 ↔ P 76252193 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 30, value 113222. -/
theorem cell1_meet : iter 30 8472466 = iter 30 76252193 := by
  decide +kernel
/-- Cell 2 at j = 3677: u = 7 + 3677*8 = 29423, B = 16947730, arrivals 59/105. -/
theorem cell2_arrivals :
    iter 59 16947730 = 1 ∧ iter 105 152529569 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16947730 ↔ P 152529569 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 104, value 2. -/
theorem cell2_meet : iter 104 16947730 = iter 104 152529569 := by
  decide +kernel
/-- Cell 3 at j = 3677: u = 11 + 3677*16 = 58843, B = 33893650, arrivals 160/133. -/
theorem cell3_arrivals :
    iter 160 33893650 = 1 ∧ iter 133 305042849 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33893650 ↔ P 305042849 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33893650 ≠ iter k 305042849 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3677: u = 19 + 3677*32 = 117683, B = 67785490, arrivals 107/153. -/
theorem cell4_arrivals :
    iter 107 67785490 = 1 ∧ iter 153 610069409 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67785490 ↔ P 610069409 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 152, value 2. -/
theorem cell4_meet : iter 152 67785490 = iter 152 610069409 := by
  decide +kernel
/-- Cell 5 at j = 3677: u = 3 + 3677*64 = 235331, B = 135550738, arrivals 227/227. -/
theorem cell5_arrivals :
    iter 227 135550738 = 1 ∧ iter 227 1219956641 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135550738 ↔ P 1219956641 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 30, value 48908531. -/
theorem cell5_meet : iter 30 135550738 = iter 30 1219956641 := by
  decide +kernel
/-- Cell 6 at j = 3677: u = 99 + 3677*128 = 470755, B = 271154962, arrivals 163/125. -/
theorem cell6_arrivals :
    iter 163 271154962 = 1 ∧ iter 125 2440394657 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271154962 ↔ P 2440394657 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 162, value 2. -/
theorem cell6_meet : iter 162 271154962 = iter 162 2440394657 := by
  decide +kernel
/-- Cell 7 at j = 3677: u = 35 + 3677*256 = 941347, B = 542215954, arrivals 137/229. -/
theorem cell7_arrivals :
    iter 137 542215954 = 1 ∧ iter 229 4879943585 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 542215954 ↔ P 4879943585 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 228, value 2. -/
theorem cell7_meet : iter 228 542215954 = iter 228 4879943585 := by
  decide +kernel
/-- Cell 8 at j = 3677: u = 419 + 3677*512 = 1883043, B = 1084632850, arrivals 184/184. -/
theorem cell8_arrivals :
    iter 184 1084632850 = 1 ∧ iter 184 9761695649 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1084632850 ↔ P 9761695649 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 31, value 7247225. -/
theorem cell8_meet : iter 31 1084632850 = iter 31 9761695649 := by
  decide +kernel
/-- Cell 9 at j = 3677: u = 675 + 3677*1024 = 3765923, B = 2169171730, arrivals 166/158. -/
theorem cell9_arrivals :
    iter 166 2169171730 = 1 ∧ iter 158 19522545569 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2169171730 ↔ P 19522545569 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 165, value 2. -/
theorem cell9_meet : iter 165 2169171730 = iter 165 19522545569 := by
  decide +kernel
/-- Cell 10 at j = 3677: u = 163 + 3677*2048 = 7530659, B = 4337659666, arrivals 186/129. -/
theorem cell10_arrivals :
    iter 186 4337659666 = 1 ∧ iter 129 39038936993 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4337659666 ↔ P 39038936993 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4337659666 ≠ iter k 39038936993 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3677: u = 1187 + 3677*4096 = 15062179, B = 8675815186, arrivals 187/187. -/
theorem cell11_arrivals :
    iter 187 8675815186 = 1 ∧ iter 187 78082336673 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8675815186 ↔ P 78082336673 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 34, value 195646925. -/
theorem cell11_meet : iter 34 8675815186 = iter 34 78082336673 := by
  decide +kernel
/-- Cell 12 at j = 3677: u = 7331 + 3677*8192 = 30129315, B = 17354485522, arrivals 188/234. -/
theorem cell12_arrivals :
    iter 188 17354485522 = 1 ∧ iter 234 156190369697 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17354485522 ↔ P 156190369697 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 233, value 2. -/
theorem cell12_meet : iter 233 17354485522 = iter 233 156190369697 := by
  decide +kernel
/-- Cell 13 at j = 3677: u = 3235 + 3677*16384 = 60247203, B = 34702389010, arrivals 170/189. -/
theorem cell13_arrivals :
    iter 170 34702389010 = 1 ∧ iter 189 312321501089 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34702389010 ↔ P 312321501089 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 34702389010 ≠ iter k 312321501089 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3677: u = 11427 + 3677*32768 = 120499363, B = 69407633170, arrivals 209/171. -/
theorem cell14_arrivals :
    iter 209 69407633170 = 1 ∧ iter 171 624668698529 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69407633170 ↔ P 624668698529 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 208, value 2. -/
theorem cell14_meet : iter 208 69407633170 = iter 208 624668698529 := by
  decide +kernel
/-- Cell 16 at j = 3677: u = 27811 + 3677*131072 = 481979555, B = 277620223762, arrivals 192/238. -/
theorem cell16_arrivals :
    iter 192 277620223762 = 1 ∧ iter 238 2498582013857 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277620223762 ↔ P 2498582013857 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 237, value 2. -/
theorem cell16_meet : iter 237 277620223762 = iter 237 2498582013857 := by
  decide +kernel
/-- Cell 17 at j = 3677: u = 224419 + 3677*262144 = 964127907, B = 555337674514, arrivals 139/231. -/
theorem cell17_arrivals :
    iter 139 555337674514 = 1 ∧ iter 231 4998039070625 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 555337674514 ↔ P 4998039070625 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 230, value 2. -/
theorem cell17_meet : iter 230 555337674514 = iter 230 4998039070625 := by
  decide +kernel
/-- Cell 18 at j = 3677: u = 93347 + 3677*524288 = 1927900323, B = 1110470586130, arrivals 175/251. -/
theorem cell18_arrivals :
    iter 175 1110470586130 = 1 ∧ iter 251 9994235275169 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1110470586130 ↔ P 9994235275169 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 250, value 2. -/
theorem cell18_meet : iter 250 1110470586130 = iter 250 9994235275169 := by
  decide +kernel
/-- Cell 28 at j = 3677: u = 409824419 + 3677*452984832 = 1666035051683, B = 959636189769490, arrivals 321/180. -/
theorem cell28_arrivals :
    iter 321 959636189769490 = 1 ∧ iter 180 8636725707925409 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 959636189769490 ↔ P 8636725707925409 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 959636189769490 ≠ iter k 8636725707925409 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 3677: [0, 3, 10, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4235986 ≠ iter k 38123873 ∧
    iter k 33893650 ≠ iter k 305042849 ∧
    iter k 4337659666 ≠ iter k 39038936993 ∧
    iter k 34702389010 ≠ iter k 312321501089 ∧
    iter k 959636189769490 ≠ iter k 8636725707925409 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell10_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3677
