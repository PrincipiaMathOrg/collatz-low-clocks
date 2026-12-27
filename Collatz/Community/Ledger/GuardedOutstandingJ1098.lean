set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1098.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1098, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1098 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1098.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1098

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










/-- Cell 0 at j = 1098: u = 0 + 1098*2 = 2196, B = 1264978, arrivals 87/87. -/
theorem cell0_arrivals :
    iter 87 1264978 = 1 ∧ iter 87 11384801 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1264978 ↔ P 11384801 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 81, value 20. -/
theorem cell0_meet : iter 81 1264978 = iter 81 11384801 := by
  decide +kernel
/-- Cell 1 at j = 1098: u = 1 + 1098*4 = 4393, B = 2530450, arrivals 72/72. -/
theorem cell1_arrivals :
    iter 72 2530450 = 1 ∧ iter 72 22774049 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2530450 ↔ P 22774049 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 46, value 3386. -/
theorem cell1_meet : iter 46 2530450 = iter 46 22774049 := by
  decide +kernel
/-- Cell 2 at j = 1098: u = 7 + 1098*8 = 8791, B = 5063698, arrivals 89/124. -/
theorem cell2_arrivals :
    iter 89 5063698 = 1 ∧ iter 124 45573281 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5063698 ↔ P 45573281 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5063698 ≠ iter k 45573281 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1098: u = 11 + 1098*16 = 17579, B = 10125586, arrivals 144/163. -/
theorem cell3_arrivals :
    iter 144 10125586 = 1 ∧ iter 163 91130273 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10125586 ↔ P 91130273 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10125586 ≠ iter k 91130273 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1098: u = 19 + 1098*32 = 35155, B = 20249362, arrivals 91/164. -/
theorem cell4_arrivals :
    iter 91 20249362 = 1 ∧ iter 164 182244257 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20249362 ↔ P 182244257 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 20249362 ≠ iter k 182244257 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1098: u = 3 + 1098*64 = 70275, B = 40478482, arrivals 146/92. -/
theorem cell5_arrivals :
    iter 146 40478482 = 1 ∧ iter 92 364306337 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40478482 ↔ P 364306337 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 145, value 2. -/
theorem cell5_meet : iter 145 40478482 = iter 145 364306337 := by
  decide +kernel
/-- Cell 6 at j = 1098: u = 99 + 1098*128 = 140643, B = 81010450, arrivals 128/166. -/
theorem cell6_arrivals :
    iter 128 81010450 = 1 ∧ iter 166 729094049 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81010450 ↔ P 729094049 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 165, value 2. -/
theorem cell6_meet : iter 165 81010450 = iter 165 729094049 := by
  decide +kernel
/-- Cell 7 at j = 1098: u = 35 + 1098*256 = 281123, B = 161926930, arrivals 148/78. -/
theorem cell7_arrivals :
    iter 148 161926930 = 1 ∧ iter 78 1457342369 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161926930 ↔ P 1457342369 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 147, value 2. -/
theorem cell7_meet : iter 147 161926930 = iter 147 1457342369 := by
  decide +kernel
/-- Cell 8 at j = 1098: u = 419 + 1098*512 = 562595, B = 324054802, arrivals 168/84. -/
theorem cell8_arrivals :
    iter 168 324054802 = 1 ∧ iter 84 2916493217 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 324054802 ↔ P 2916493217 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 167, value 2. -/
theorem cell8_meet : iter 167 324054802 = iter 167 2916493217 := by
  decide +kernel
/-- Cell 9 at j = 1098: u = 675 + 1098*1024 = 1125027, B = 648015634, arrivals 180/150. -/
theorem cell9_arrivals :
    iter 180 648015634 = 1 ∧ iter 150 5832140705 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 648015634 ↔ P 5832140705 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 179, value 2. -/
theorem cell9_meet : iter 179 648015634 = iter 179 5832140705 := by
  decide +kernel
/-- Cell 10 at j = 1098: u = 163 + 1098*2048 = 2248867, B = 1295347474, arrivals 181/189. -/
theorem cell10_arrivals :
    iter 181 1295347474 = 1 ∧ iter 189 11658127265 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1295347474 ↔ P 11658127265 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 188, value 2. -/
theorem cell10_meet : iter 188 1295347474 = iter 188 11658127265 := by
  decide +kernel
/-- Cell 11 at j = 1098: u = 1187 + 1098*4096 = 4498595, B = 2591190802, arrivals 152/152. -/
theorem cell11_arrivals :
    iter 152 2591190802 = 1 ∧ iter 152 23320717217 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2591190802 ↔ P 23320717217 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 81, value 39089. -/
theorem cell11_meet : iter 81 2591190802 = iter 81 23320717217 := by
  decide +kernel
/-- Cell 12 at j = 1098: u = 7331 + 1098*8192 = 9002147, B = 5185236754, arrivals 88/256. -/
theorem cell12_arrivals :
    iter 88 5185236754 = 1 ∧ iter 256 46667130785 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5185236754 ↔ P 46667130785 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 255, value 2. -/
theorem cell12_meet : iter 255 5185236754 = iter 255 46667130785 := by
  decide +kernel
/-- Cell 13 at j = 1098: u = 3235 + 1098*16384 = 17992867, B = 10363891474, arrivals 116/173. -/
theorem cell13_arrivals :
    iter 116 10363891474 = 1 ∧ iter 173 93275023265 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10363891474 ↔ P 93275023265 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 10363891474 ≠ iter k 93275023265 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1098: u = 11427 + 1098*32768 = 35990691, B = 20730638098, arrivals 185/185. -/
theorem cell14_arrivals :
    iter 185 20730638098 = 1 ∧ iter 185 186575742881 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20730638098 ↔ P 186575742881 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 85, value 128234396. -/
theorem cell14_meet : iter 85 20730638098 = iter 85 186575742881 := by
  decide +kernel
/-- Cell 16 at j = 1098: u = 27811 + 1098*131072 = 143944867, B = 82912243474, arrivals 176/176. -/
theorem cell16_arrivals :
    iter 176 82912243474 = 1 ∧ iter 176 746210191265 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82912243474 ↔ P 746210191265 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 92, value 16490. -/
theorem cell16_meet : iter 92 82912243474 = iter 92 746210191265 := by
  decide +kernel
/-- Cell 17 at j = 1098: u = 224419 + 1098*262144 = 288058531, B = 165921713938, arrivals 93/123. -/
theorem cell17_arrivals :
    iter 93 165921713938 = 1 ∧ iter 123 1493295425441 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165921713938 ↔ P 1493295425441 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 122, value 2. -/
theorem cell17_meet : iter 122 165921713938 = iter 122 1493295425441 := by
  decide +kernel
/-- Cell 18 at j = 1098: u = 93347 + 1098*524288 = 575761571, B = 331638664978, arrivals 197/121. -/
theorem cell18_arrivals :
    iter 197 331638664978 = 1 ∧ iter 121 2984747984801 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 331638664978 ↔ P 2984747984801 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 196, value 2. -/
theorem cell18_meet : iter 196 331638664978 = iter 196 2984747984801 := by
  decide +kernel
/-- Cell 28 at j = 1098: u = 409824419 + 1098*452984832 = 497787169955, B = 286725409894162, arrivals 164/194. -/
theorem cell28_arrivals :
    iter 164 286725409894162 = 1 ∧ iter 194 2580528689047457 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286725409894162 ↔ P 2580528689047457 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 193, value 2. -/
theorem cell28_meet : iter 193 286725409894162 = iter 193 2580528689047457 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1098: [2, 3, 4, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5063698 ≠ iter k 45573281 ∧
    iter k 10125586 ≠ iter k 91130273 ∧
    iter k 20249362 ≠ iter k 182244257 ∧
    iter k 10363891474 ≠ iter k 93275023265 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1098
