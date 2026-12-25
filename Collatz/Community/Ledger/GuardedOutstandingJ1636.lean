set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1636.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1636, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1636 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1636.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1636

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










/-- Cell 0 at j = 1636: u = 0 + 1636*2 = 3272, B = 1884754, arrivals 75/102. -/
theorem cell0_arrivals :
    iter 75 1884754 = 1 ∧ iter 102 16962785 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1884754 ↔ P 16962785 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1884754 ≠ iter k 16962785 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1636: u = 1 + 1636*4 = 6545, B = 3770002, arrivals 87/125. -/
theorem cell1_arrivals :
    iter 87 3770002 = 1 ∧ iter 125 33930017 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3770002 ↔ P 33930017 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 124, value 2. -/
theorem cell1_meet : iter 124 3770002 = iter 124 33930017 := by
  decide +kernel
/-- Cell 2 at j = 1636: u = 7 + 1636*8 = 13095, B = 7542802, arrivals 80/153. -/
theorem cell2_arrivals :
    iter 80 7542802 = 1 ∧ iter 153 67885217 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7542802 ↔ P 67885217 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7542802 ≠ iter k 67885217 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1636: u = 11 + 1636*16 = 26187, B = 15083794, arrivals 81/181. -/
theorem cell3_arrivals :
    iter 81 15083794 = 1 ∧ iter 181 135754145 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15083794 ↔ P 135754145 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 180, value 2. -/
theorem cell3_meet : iter 180 15083794 = iter 180 135754145 := by
  decide +kernel
/-- Cell 4 at j = 1636: u = 19 + 1636*32 = 52371, B = 30165778, arrivals 82/79. -/
theorem cell4_arrivals :
    iter 82 30165778 = 1 ∧ iter 79 271492001 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30165778 ↔ P 271492001 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 30165778 ≠ iter k 271492001 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1636: u = 3 + 1636*64 = 104707, B = 60311314, arrivals 164/80. -/
theorem cell5_arrivals :
    iter 164 60311314 = 1 ∧ iter 80 542801825 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60311314 ↔ P 542801825 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 163, value 2. -/
theorem cell5_meet : iter 163 60311314 = iter 163 542801825 := by
  decide +kernel
/-- Cell 6 at j = 1636: u = 99 + 1636*128 = 209507, B = 120676114, arrivals 84/84. -/
theorem cell6_arrivals :
    iter 84 120676114 = 1 ∧ iter 84 1086085025 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120676114 ↔ P 1086085025 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 44, value 215264. -/
theorem cell6_meet : iter 44 120676114 = iter 44 1086085025 := by
  decide +kernel
/-- Cell 7 at j = 1636: u = 35 + 1636*256 = 418851, B = 241258258, arrivals 193/193. -/
theorem cell7_arrivals :
    iter 193 241258258 = 1 ∧ iter 193 2171324321 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241258258 ↔ P 2171324321 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 24153068. -/
theorem cell7_meet : iter 16 241258258 = iter 16 2171324321 := by
  decide +kernel
/-- Cell 8 at j = 1636: u = 419 + 1636*512 = 838051, B = 482717458, arrivals 194/194. -/
theorem cell8_arrivals :
    iter 194 482717458 = 1 ∧ iter 194 4344457121 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 482717458 ↔ P 4344457121 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 27, value 17202071. -/
theorem cell8_meet : iter 27 482717458 = iter 27 4344457121 := by
  decide +kernel
/-- Cell 9 at j = 1636: u = 675 + 1636*1024 = 1675939, B = 965340946, arrivals 187/98. -/
theorem cell9_arrivals :
    iter 187 965340946 = 1 ∧ iter 98 8688068513 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 965340946 ↔ P 8688068513 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 965340946 ≠ iter k 8688068513 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1636: u = 163 + 1636*2048 = 3350691, B = 1929998098, arrivals 169/188. -/
theorem cell10_arrivals :
    iter 169 1929998098 = 1 ∧ iter 188 17369982881 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1929998098 ↔ P 17369982881 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1929998098 ≠ iter k 17369982881 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1636: u = 1187 + 1636*4096 = 6702243, B = 3860492050, arrivals 86/135. -/
theorem cell11_arrivals :
    iter 86 3860492050 = 1 ∧ iter 135 34744428449 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3860492050 ↔ P 34744428449 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3860492050 ≠ iter k 34744428449 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1636: u = 7331 + 1636*8192 = 13409443, B = 7723839250, arrivals 152/152. -/
theorem cell12_arrivals :
    iter 152 7723839250 = 1 ∧ iter 152 69514553249 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7723839250 ↔ P 69514553249 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 104, value 7382. -/
theorem cell12_meet : iter 104 7723839250 = iter 104 69514553249 := by
  decide +kernel
/-- Cell 13 at j = 1636: u = 3235 + 1636*16384 = 26807459, B = 15441096466, arrivals 137/210. -/
theorem cell13_arrivals :
    iter 137 15441096466 = 1 ∧ iter 210 138969868193 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15441096466 ↔ P 138969868193 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15441096466 ≠ iter k 138969868193 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1636: u = 11427 + 1636*32768 = 53619875, B = 30885048082, arrivals 192/192. -/
theorem cell14_arrivals :
    iter 192 30885048082 = 1 ∧ iter 192 277965432737 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30885048082 ↔ P 277965432737 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 179, value 29. -/
theorem cell14_meet : iter 179 30885048082 = iter 179 277965432737 := by
  decide +kernel
/-- Cell 16 at j = 1636: u = 27811 + 1636*131072 = 214461603, B = 123529883410, arrivals 202/202. -/
theorem cell16_arrivals :
    iter 202 123529883410 = 1 ∧ iter 202 1111768950689 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123529883410 ↔ P 1111768950689 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 153, value 43193. -/
theorem cell16_meet : iter 153 123529883410 = iter 153 1111768950689 := by
  decide +kernel
/-- Cell 17 at j = 1636: u = 224419 + 1636*262144 = 429092003, B = 247156993810, arrivals 157/130. -/
theorem cell17_arrivals :
    iter 157 247156993810 = 1 ∧ iter 130 2224412944289 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247156993810 ↔ P 2224412944289 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 247156993810 ≠ iter k 2224412944289 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1636: u = 93347 + 1636*524288 = 857828515, B = 494109224722, arrivals 139/139. -/
theorem cell18_arrivals :
    iter 139 494109224722 = 1 ∧ iter 139 4446983022497 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 494109224722 ↔ P 4446983022497 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 39, value 348205574. -/
theorem cell18_meet : iter 39 494109224722 = iter 39 4446983022497 := by
  decide +kernel
/-- Cell 28 at j = 1636: u = 409824419 + 1636*452984832 = 741493009571, B = 427099973512978, arrivals 182/174. -/
theorem cell28_arrivals :
    iter 182 427099973512978 = 1 ∧ iter 174 3843899761616801 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 427099973512978 ↔ P 3843899761616801 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 181, value 2. -/
theorem cell28_meet : iter 181 427099973512978 = iter 181 3843899761616801 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1636: [0, 2, 4, 9, 10, 11, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1884754 ≠ iter k 16962785 ∧
    iter k 7542802 ≠ iter k 67885217 ∧
    iter k 30165778 ≠ iter k 271492001 ∧
    iter k 965340946 ≠ iter k 8688068513 ∧
    iter k 1929998098 ≠ iter k 17369982881 ∧
    iter k 3860492050 ≠ iter k 34744428449 ∧
    iter k 15441096466 ≠ iter k 138969868193 ∧
    iter k 247156993810 ≠ iter k 2224412944289 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1636
