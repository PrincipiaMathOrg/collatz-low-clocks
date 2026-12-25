set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1647.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1647, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1647 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1647.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1647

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










/-- Cell 0 at j = 1647: u = 0 + 1647*2 = 3294, B = 1897426, arrivals 86/86. -/
theorem cell0_arrivals :
    iter 86 1897426 = 1 ∧ iter 86 17076833 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1897426 ↔ P 17076833 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 80, value 20. -/
theorem cell0_meet : iter 80 1897426 = iter 80 17076833 := by
  decide +kernel
/-- Cell 1 at j = 1647: u = 1 + 1647*4 = 6589, B = 3795346, arrivals 114/160. -/
theorem cell1_arrivals :
    iter 114 3795346 = 1 ∧ iter 160 34158113 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3795346 ↔ P 34158113 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 159, value 2. -/
theorem cell1_meet : iter 159 3795346 = iter 159 34158113 := by
  decide +kernel
/-- Cell 2 at j = 1647: u = 7 + 1647*8 = 13183, B = 7593490, arrivals 161/142. -/
theorem cell2_arrivals :
    iter 161 7593490 = 1 ∧ iter 142 68341409 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7593490 ↔ P 68341409 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7593490 ≠ iter k 68341409 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1647: u = 11 + 1647*16 = 26363, B = 15185170, arrivals 162/73. -/
theorem cell3_arrivals :
    iter 162 15185170 = 1 ∧ iter 73 136666529 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15185170 ↔ P 136666529 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 15185170 ≠ iter k 136666529 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1647: u = 19 + 1647*32 = 52723, B = 30368530, arrivals 182/125. -/
theorem cell4_arrivals :
    iter 182 30368530 = 1 ∧ iter 125 273316769 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30368530 ↔ P 273316769 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 30368530 ≠ iter k 273316769 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1647: u = 3 + 1647*64 = 105411, B = 60716818, arrivals 183/107. -/
theorem cell5_arrivals :
    iter 183 60716818 = 1 ∧ iter 107 546451361 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60716818 ↔ P 546451361 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 182, value 2. -/
theorem cell5_meet : iter 182 60716818 = iter 182 546451361 := by
  decide +kernel
/-- Cell 6 at j = 1647: u = 99 + 1647*128 = 210915, B = 121487122, arrivals 111/165. -/
theorem cell6_arrivals :
    iter 111 121487122 = 1 ∧ iter 165 1093384097 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121487122 ↔ P 1093384097 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 164, value 2. -/
theorem cell6_meet : iter 164 121487122 = iter 164 1093384097 := by
  decide +kernel
/-- Cell 7 at j = 1647: u = 35 + 1647*256 = 421667, B = 242880274, arrivals 185/185. -/
theorem cell7_arrivals :
    iter 185 242880274 = 1 ∧ iter 185 2185922465 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242880274 ↔ P 2185922465 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 54709769. -/
theorem cell7_meet : iter 18 242880274 = iter 18 2185922465 := by
  decide +kernel
/-- Cell 8 at j = 1647: u = 419 + 1647*512 = 843683, B = 485961490, arrivals 167/148. -/
theorem cell8_arrivals :
    iter 167 485961490 = 1 ∧ iter 148 4373653409 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 485961490 ↔ P 4373653409 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 485961490 ≠ iter k 4373653409 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1647: u = 675 + 1647*1024 = 1687203, B = 971829010, arrivals 168/130. -/
theorem cell9_arrivals :
    iter 168 971829010 = 1 ∧ iter 130 8746461089 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 971829010 ↔ P 8746461089 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 167, value 2. -/
theorem cell9_meet : iter 167 971829010 = iter 167 8746461089 := by
  decide +kernel
/-- Cell 10 at j = 1647: u = 163 + 1647*2048 = 3373219, B = 1942974226, arrivals 96/150. -/
theorem cell10_arrivals :
    iter 96 1942974226 = 1 ∧ iter 150 17486768033 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1942974226 ↔ P 17486768033 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 149, value 2. -/
theorem cell10_meet : iter 149 1942974226 = iter 149 17486768033 := by
  decide +kernel
/-- Cell 11 at j = 1647: u = 1187 + 1647*4096 = 6747299, B = 3886444306, arrivals 170/151. -/
theorem cell11_arrivals :
    iter 170 3886444306 = 1 ∧ iter 151 34977998753 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3886444306 ↔ P 34977998753 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3886444306 ≠ iter k 34977998753 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1647: u = 7331 + 1647*8192 = 13499555, B = 7775743762, arrivals 171/114. -/
theorem cell12_arrivals :
    iter 171 7775743762 = 1 ∧ iter 114 69981693857 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7775743762 ↔ P 69981693857 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7775743762 ≠ iter k 69981693857 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1647: u = 3235 + 1647*16384 = 26987683, B = 15544905490, arrivals 199/199. -/
theorem cell13_arrivals :
    iter 199 15544905490 = 1 ∧ iter 199 139904149409 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15544905490 ↔ P 139904149409 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 35, value 19475039. -/
theorem cell13_meet : iter 35 15544905490 = iter 35 139904149409 := by
  decide +kernel
/-- Cell 14 at j = 1647: u = 11427 + 1647*32768 = 53980323, B = 31092666130, arrivals 84/238. -/
theorem cell14_arrivals :
    iter 84 31092666130 = 1 ∧ iter 238 279833995169 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31092666130 ↔ P 279833995169 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 237, value 2. -/
theorem cell14_meet : iter 237 31092666130 = iter 237 279833995169 := by
  decide +kernel
/-- Cell 16 at j = 1647: u = 27811 + 1647*131072 = 215903395, B = 124360355602, arrivals 137/259. -/
theorem cell16_arrivals :
    iter 137 124360355602 = 1 ∧ iter 259 1119243200417 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124360355602 ↔ P 1119243200417 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 258, value 2. -/
theorem cell16_meet : iter 258 124360355602 = iter 258 1119243200417 := by
  decide +kernel
/-- Cell 17 at j = 1647: u = 224419 + 1647*262144 = 431975587, B = 248817938194, arrivals 176/176. -/
theorem cell17_arrivals :
    iter 176 248817938194 = 1 ∧ iter 176 2239361443745 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248817938194 ↔ P 2239361443745 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 38, value 116896952. -/
theorem cell17_meet : iter 38 248817938194 = iter 38 2239361443745 := by
  decide +kernel
/-- Cell 18 at j = 1647: u = 93347 + 1647*524288 = 863595683, B = 497431113490, arrivals 196/196. -/
theorem cell18_arrivals :
    iter 196 497431113490 = 1 ∧ iter 196 4476880021409 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 497431113490 ↔ P 4476880021409 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 54, value 23396159. -/
theorem cell18_meet : iter 54 497431113490 = iter 54 4476880021409 := by
  decide +kernel
/-- Cell 28 at j = 1647: u = 409824419 + 1647*452984832 = 746475842723, B = 429970085408530, arrivals 177/177. -/
theorem cell28_arrivals :
    iter 177 429970085408530 = 1 ∧ iter 177 3869730768676769 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 429970085408530 ↔ P 3869730768676769 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 127, value 107129. -/
theorem cell28_meet : iter 127 429970085408530 = iter 127 3869730768676769 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1647: [2, 3, 4, 8, 11, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7593490 ≠ iter k 68341409 ∧
    iter k 15185170 ≠ iter k 136666529 ∧
    iter k 30368530 ≠ iter k 273316769 ∧
    iter k 485961490 ≠ iter k 4373653409 ∧
    iter k 3886444306 ≠ iter k 34977998753 ∧
    iter k 7775743762 ≠ iter k 69981693857 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ1647
