set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2229.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2229, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2229 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2229.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2229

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










/-- Cell 0 at j = 2229: u = 0 + 2229*2 = 4458, B = 2567890, arrivals 53/169. -/
theorem cell0_arrivals :
    iter 53 2567890 = 1 ∧ iter 169 23111009 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2567890 ↔ P 23111009 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 168, value 2. -/
theorem cell0_meet : iter 168 2567890 = iter 168 23111009 := by
  decide +kernel
/-- Cell 1 at j = 2229: u = 1 + 2229*4 = 8917, B = 5136274, arrivals 70/54. -/
theorem cell1_arrivals :
    iter 70 5136274 = 1 ∧ iter 54 46226465 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5136274 ↔ P 46226465 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 69, value 2. -/
theorem cell1_meet : iter 69 5136274 = iter 69 46226465 := by
  decide +kernel
/-- Cell 2 at j = 2229: u = 7 + 2229*8 = 17839, B = 10275346, arrivals 182/155. -/
theorem cell2_arrivals :
    iter 182 10275346 = 1 ∧ iter 155 92478113 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10275346 ↔ P 92478113 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10275346 ≠ iter k 92478113 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2229: u = 11 + 2229*16 = 35675, B = 20548882, arrivals 137/107. -/
theorem cell3_arrivals :
    iter 137 20548882 = 1 ∧ iter 107 184939937 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20548882 ↔ P 184939937 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 136, value 2. -/
theorem cell3_meet : iter 136 20548882 = iter 136 184939937 := by
  decide +kernel
/-- Cell 4 at j = 2229: u = 19 + 2229*32 = 71347, B = 41095954, arrivals 146/157. -/
theorem cell4_arrivals :
    iter 146 41095954 = 1 ∧ iter 157 369863585 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41095954 ↔ P 369863585 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 41095954 ≠ iter k 369863585 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2229: u = 3 + 2229*64 = 142659, B = 82171666, arrivals 112/112. -/
theorem cell5_arrivals :
    iter 112 82171666 = 1 ∧ iter 112 739544993 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82171666 ↔ P 739544993 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 61, value 594317. -/
theorem cell5_meet : iter 61 82171666 = iter 61 739544993 := by
  decide +kernel
/-- Cell 6 at j = 2229: u = 99 + 2229*128 = 285411, B = 164396818, arrivals 167/186. -/
theorem cell6_arrivals :
    iter 167 164396818 = 1 ∧ iter 186 1479571361 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164396818 ↔ P 1479571361 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 164396818 ≠ iter k 1479571361 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2229: u = 35 + 2229*256 = 570659, B = 328699666, arrivals 187/176. -/
theorem cell7_arrivals :
    iter 187 328699666 = 1 ∧ iter 176 2958296993 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 328699666 ↔ P 2958296993 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 328699666 ≠ iter k 2958296993 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2229: u = 419 + 2229*512 = 1141667, B = 657600274, arrivals 215/215. -/
theorem cell8_arrivals :
    iter 215 657600274 = 1 ∧ iter 215 5918402465 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 657600274 ↔ P 5918402465 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 93736703. -/
theorem cell8_meet : iter 25 657600274 = iter 25 5918402465 := by
  decide +kernel
/-- Cell 9 at j = 2229: u = 675 + 2229*1024 = 2283171, B = 1315106578, arrivals 189/189. -/
theorem cell9_arrivals :
    iter 189 1315106578 = 1 ∧ iter 189 11835959201 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1315106578 ↔ P 11835959201 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 41657780. -/
theorem cell9_meet : iter 24 1315106578 = iter 24 11835959201 := by
  decide +kernel
/-- Cell 10 at j = 2229: u = 163 + 2229*2048 = 4565155, B = 2629529362, arrivals 163/117. -/
theorem cell10_arrivals :
    iter 163 2629529362 = 1 ∧ iter 117 23665764257 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2629529362 ↔ P 23665764257 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 162, value 2. -/
theorem cell10_meet : iter 162 2629529362 = iter 162 23665764257 := by
  decide +kernel
/-- Cell 11 at j = 2229: u = 1187 + 2229*4096 = 9131171, B = 5259554578, arrivals 237/172. -/
theorem cell11_arrivals :
    iter 237 5259554578 = 1 ∧ iter 172 47335991201 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5259554578 ↔ P 47335991201 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5259554578 ≠ iter k 47335991201 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2229: u = 7331 + 2229*8192 = 18267299, B = 10521964306, arrivals 162/165. -/
theorem cell12_arrivals :
    iter 162 10521964306 = 1 ∧ iter 165 94697678753 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10521964306 ↔ P 94697678753 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10521964306 ≠ iter k 94697678753 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2229: u = 3235 + 2229*16384 = 36523171, B = 21037346578, arrivals 82/250. -/
theorem cell13_arrivals :
    iter 82 21037346578 = 1 ∧ iter 250 189336119201 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21037346578 ↔ P 189336119201 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 249, value 2. -/
theorem cell13_meet : iter 249 21037346578 = iter 249 189336119201 := by
  decide +kernel
/-- Cell 14 at j = 2229: u = 11427 + 2229*32768 = 73051299, B = 42077548306, arrivals 118/118. -/
theorem cell14_arrivals :
    iter 118 42077548306 = 1 ∧ iter 118 378697934753 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42077548306 ↔ P 378697934753 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 39, value 88957883. -/
theorem cell14_meet : iter 39 42077548306 = iter 39 378697934753 := by
  decide +kernel
/-- Cell 16 at j = 2229: u = 27811 + 2229*131072 = 292187299, B = 168299884306, arrivals 123/185. -/
theorem cell16_arrivals :
    iter 123 168299884306 = 1 ∧ iter 185 1514698958753 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168299884306 ↔ P 1514698958753 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 184, value 2. -/
theorem cell16_meet : iter 184 168299884306 = iter 184 1514698958753 := by
  decide +kernel
/-- Cell 17 at j = 2229: u = 224419 + 2229*262144 = 584543395, B = 336696995602, arrivals 159/262. -/
theorem cell17_arrivals :
    iter 159 336696995602 = 1 ∧ iter 262 3030272960417 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 336696995602 ↔ P 3030272960417 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 336696995602 ≠ iter k 3030272960417 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2229: u = 93347 + 2229*524288 = 1168731299, B = 673189228306, arrivals 125/160. -/
theorem cell18_arrivals :
    iter 125 673189228306 = 1 ∧ iter 160 6058703054753 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 673189228306 ↔ P 6058703054753 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 673189228306 ≠ iter k 6058703054753 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2229: u = 409824419 + 2229*452984832 = 1010113014947, B = 581825096609554, arrivals 160/160. -/
theorem cell28_arrivals :
    iter 160 581825096609554 = 1 ∧ iter 160 5236425869485985 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 581825096609554 ↔ P 5236425869485985 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 45557794883. -/
theorem cell28_meet : iter 39 581825096609554 = iter 39 5236425869485985 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2229: [2, 4, 6, 7, 11, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10275346 ≠ iter k 92478113 ∧
    iter k 41095954 ≠ iter k 369863585 ∧
    iter k 164396818 ≠ iter k 1479571361 ∧
    iter k 328699666 ≠ iter k 2958296993 ∧
    iter k 5259554578 ≠ iter k 47335991201 ∧
    iter k 10521964306 ≠ iter k 94697678753 ∧
    iter k 336696995602 ≠ iter k 3030272960417 ∧
    iter k 673189228306 ≠ iter k 6058703054753 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2229
