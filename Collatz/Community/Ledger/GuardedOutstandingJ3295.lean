set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3295.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3295, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3295 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3295.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3295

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










/-- Cell 0 at j = 3295: u = 0 + 3295*2 = 6590, B = 3795922, arrivals 160/122. -/
theorem cell0_arrivals :
    iter 160 3795922 = 1 ∧ iter 122 34163297 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3795922 ↔ P 34163297 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 159, value 2. -/
theorem cell0_meet : iter 159 3795922 = iter 159 34163297 := by
  decide +kernel
/-- Cell 1 at j = 3295: u = 1 + 3295*4 = 13181, B = 7592338, arrivals 88/161. -/
theorem cell1_arrivals :
    iter 88 7592338 = 1 ∧ iter 161 68331041 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7592338 ↔ P 68331041 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7592338 ≠ iter k 68331041 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3295: u = 7 + 3295*8 = 26367, B = 15187474, arrivals 105/108. -/
theorem cell2_arrivals :
    iter 105 15187474 = 1 ∧ iter 108 136687265 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15187474 ↔ P 136687265 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15187474 ≠ iter k 136687265 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3295: u = 11 + 3295*16 = 52731, B = 30373138, arrivals 163/163. -/
theorem cell3_arrivals :
    iter 163 30373138 = 1 ∧ iter 163 273358241 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30373138 ↔ P 273358241 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 75, value 3260. -/
theorem cell3_meet : iter 75 30373138 = iter 75 273358241 := by
  decide +kernel
/-- Cell 4 at j = 3295: u = 19 + 3295*32 = 105459, B = 60744466, arrivals 164/164. -/
theorem cell4_arrivals :
    iter 164 60744466 = 1 ∧ iter 164 546700193 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60744466 ↔ P 546700193 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 76, value 3260. -/
theorem cell4_meet : iter 76 60744466 = iter 76 546700193 := by
  decide +kernel
/-- Cell 5 at j = 3295: u = 3 + 3295*64 = 210883, B = 121468690, arrivals 146/146. -/
theorem cell5_arrivals :
    iter 146 121468690 = 1 ∧ iter 146 1093218209 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121468690 ↔ P 1093218209 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 136, value 11. -/
theorem cell5_meet : iter 136 121468690 = iter 136 1093218209 := by
  decide +kernel
/-- Cell 6 at j = 3295: u = 99 + 3295*128 = 421859, B = 242990866, arrivals 177/177. -/
theorem cell6_arrivals :
    iter 177 242990866 = 1 ∧ iter 177 2186917793 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242990866 ↔ P 2186917793 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 11545598. -/
theorem cell6_meet : iter 25 242990866 = iter 25 2186917793 := by
  decide +kernel
/-- Cell 7 at j = 3295: u = 35 + 3295*256 = 843555, B = 485887762, arrivals 167/167. -/
theorem cell7_arrivals :
    iter 167 485887762 = 1 ∧ iter 167 4372989857 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 485887762 ↔ P 4372989857 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 109448192. -/
theorem cell7_meet : iter 18 485887762 = iter 18 4372989857 := by
  decide +kernel
/-- Cell 8 at j = 3295: u = 419 + 3295*512 = 1687459, B = 971976466, arrivals 168/168. -/
theorem cell8_arrivals :
    iter 168 971976466 = 1 ∧ iter 168 8747788193 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 971976466 ↔ P 8747788193 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 51, value 13547. -/
theorem cell8_meet : iter 51 971976466 = iter 51 8747788193 := by
  decide +kernel
/-- Cell 9 at j = 3295: u = 675 + 3295*1024 = 3374755, B = 1943858962, arrivals 150/150. -/
theorem cell9_arrivals :
    iter 150 1943858962 = 1 ∧ iter 150 17494730657 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1943858962 ↔ P 17494730657 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 40, value 6164390. -/
theorem cell9_meet : iter 40 1943858962 = iter 40 17494730657 := by
  decide +kernel
/-- Cell 10 at j = 3295: u = 163 + 3295*2048 = 6748323, B = 3887034130, arrivals 151/132. -/
theorem cell10_arrivals :
    iter 151 3887034130 = 1 ∧ iter 132 34983307169 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3887034130 ↔ P 34983307169 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3887034130 ≠ iter k 34983307169 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3295: u = 1187 + 3295*4096 = 13497507, B = 7774564114, arrivals 114/166. -/
theorem cell11_arrivals :
    iter 114 7774564114 = 1 ∧ iter 166 69971077025 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7774564114 ↔ P 69971077025 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 165, value 2. -/
theorem cell11_meet : iter 165 7774564114 = iter 165 69971077025 := by
  decide +kernel
/-- Cell 12 at j = 3295: u = 7331 + 3295*8192 = 26999971, B = 15551983378, arrivals 115/167. -/
theorem cell12_arrivals :
    iter 115 15551983378 = 1 ∧ iter 167 139967850401 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15551983378 ↔ P 139967850401 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 166, value 2. -/
theorem cell12_meet : iter 166 15551983378 = iter 166 139967850401 := by
  decide +kernel
/-- Cell 13 at j = 3295: u = 3235 + 3295*16384 = 53988515, B = 31097384722, arrivals 116/135. -/
theorem cell13_arrivals :
    iter 116 31097384722 = 1 ∧ iter 135 279876462497 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31097384722 ↔ P 279876462497 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 31097384722 ≠ iter k 279876462497 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3295: u = 11427 + 3295*32768 = 107981987, B = 62197624594, arrivals 266/174. -/
theorem cell14_arrivals :
    iter 266 62197624594 = 1 ∧ iter 174 559778621345 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62197624594 ↔ P 559778621345 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 265, value 2. -/
theorem cell14_meet : iter 265 62197624594 = iter 265 559778621345 := by
  decide +kernel
/-- Cell 16 at j = 3295: u = 27811 + 3295*131072 = 431910051, B = 248780189458, arrivals 171/171. -/
theorem cell16_arrivals :
    iter 171 248780189458 = 1 ∧ iter 171 2239021705121 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248780189458 ↔ P 2239021705121 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 56, value 2925281. -/
theorem cell16_meet : iter 56 248780189458 = iter 56 2239021705121 := by
  decide +kernel
/-- Cell 17 at j = 3295: u = 224419 + 3295*262144 = 863988899, B = 497657605906, arrivals 88/172. -/
theorem cell17_arrivals :
    iter 88 497657605906 = 1 ∧ iter 172 4478918453153 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 497657605906 ↔ P 4478918453153 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 171, value 2. -/
theorem cell17_meet : iter 171 497657605906 = iter 171 4478918453153 := by
  decide +kernel
/-- Cell 18 at j = 3295: u = 93347 + 3295*524288 = 1727622307, B = 995110448914, arrivals 121/189. -/
theorem cell18_arrivals :
    iter 121 995110448914 = 1 ∧ iter 189 8955994040225 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 995110448914 ↔ P 8955994040225 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 188, value 2. -/
theorem cell18_meet : iter 188 995110448914 = iter 188 8955994040225 := by
  decide +kernel
/-- Cell 28 at j = 3295: u = 409824419 + 3295*452984832 = 1492994845859, B = 859965031214866, arrivals 178/178. -/
theorem cell28_arrivals :
    iter 178 859965031214866 = 1 ∧ iter 178 7739685280933793 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 859965031214866 ↔ P 7739685280933793 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 70, value 36443913788. -/
theorem cell28_meet : iter 70 859965031214866 = iter 70 7739685280933793 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3295: [1, 2, 10, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7592338 ≠ iter k 68331041 ∧
    iter k 15187474 ≠ iter k 136687265 ∧
    iter k 3887034130 ≠ iter k 34983307169 ∧
    iter k 31097384722 ≠ iter k 279876462497 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell10_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ3295
