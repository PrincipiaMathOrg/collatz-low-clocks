set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1246.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1246, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1246 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1246.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1246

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










/-- Cell 0 at j = 1246: u = 0 + 1246*2 = 2492, B = 1435474, arrivals 138/138. -/
theorem cell0_arrivals :
    iter 138 1435474 = 1 ∧ iter 138 12919265 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1435474 ↔ P 12919265 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 19, value 485021. -/
theorem cell0_meet : iter 19 1435474 = iter 19 12919265 := by
  decide +kernel
/-- Cell 1 at j = 1246: u = 1 + 1246*4 = 4985, B = 2871442, arrivals 120/139. -/
theorem cell1_arrivals :
    iter 120 2871442 = 1 ∧ iter 139 25842977 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2871442 ↔ P 25842977 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2871442 ≠ iter k 25842977 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1246: u = 7 + 1246*8 = 9975, B = 5745682, arrivals 83/170. -/
theorem cell2_arrivals :
    iter 83 5745682 = 1 ∧ iter 170 51711137 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5745682 ↔ P 51711137 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5745682 ≠ iter k 51711137 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1246: u = 11 + 1246*16 = 19947, B = 11489554, arrivals 76/152. -/
theorem cell3_arrivals :
    iter 76 11489554 = 1 ∧ iter 152 103405985 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11489554 ↔ P 103405985 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 151, value 2. -/
theorem cell3_meet : iter 151 11489554 = iter 151 103405985 := by
  decide +kernel
/-- Cell 4 at j = 1246: u = 19 + 1246*32 = 39891, B = 22977298, arrivals 85/85. -/
theorem cell4_arrivals :
    iter 85 22977298 = 1 ∧ iter 85 206795681 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22977298 ↔ P 206795681 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 31, value 460586. -/
theorem cell4_meet : iter 31 22977298 = iter 31 206795681 := by
  decide +kernel
/-- Cell 5 at j = 1246: u = 3 + 1246*64 = 79747, B = 45934354, arrivals 162/143. -/
theorem cell5_arrivals :
    iter 162 45934354 = 1 ∧ iter 143 413409185 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45934354 ↔ P 413409185 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 45934354 ≠ iter k 413409185 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1246: u = 99 + 1246*128 = 159587, B = 91922194, arrivals 90/139. -/
theorem cell6_arrivals :
    iter 90 91922194 = 1 ∧ iter 139 827299745 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91922194 ↔ P 827299745 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 91922194 ≠ iter k 827299745 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1246: u = 35 + 1246*256 = 319011, B = 183750418, arrivals 140/99. -/
theorem cell7_arrivals :
    iter 140 183750418 = 1 ∧ iter 99 1653753761 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183750418 ↔ P 1653753761 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 183750418 ≠ iter k 1653753761 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1246: u = 419 + 1246*512 = 638371, B = 367701778, arrivals 127/127. -/
theorem cell8_arrivals :
    iter 127 367701778 = 1 ∧ iter 127 3309316001 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 367701778 ↔ P 3309316001 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 41413160. -/
theorem cell8_meet : iter 19 367701778 = iter 19 3309316001 := by
  decide +kernel
/-- Cell 9 at j = 1246: u = 675 + 1246*1024 = 1276579, B = 735309586, arrivals 128/120. -/
theorem cell9_arrivals :
    iter 128 735309586 = 1 ∧ iter 120 6617786273 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 735309586 ↔ P 6617786273 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 127, value 2. -/
theorem cell9_meet : iter 127 735309586 = iter 127 6617786273 := by
  decide +kernel
/-- Cell 10 at j = 1246: u = 163 + 1246*2048 = 2551971, B = 1469935378, arrivals 167/143. -/
theorem cell10_arrivals :
    iter 167 1469935378 = 1 ∧ iter 143 13229418401 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1469935378 ↔ P 13229418401 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 166, value 2. -/
theorem cell10_meet : iter 166 1469935378 = iter 166 13229418401 := by
  decide +kernel
/-- Cell 11 at j = 1246: u = 1187 + 1246*4096 = 5104803, B = 2940366610, arrivals 214/130. -/
theorem cell11_arrivals :
    iter 214 2940366610 = 1 ∧ iter 130 26463299489 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2940366610 ↔ P 26463299489 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 213, value 2. -/
theorem cell11_meet : iter 213 2940366610 = iter 213 26463299489 := by
  decide +kernel
/-- Cell 12 at j = 1246: u = 7331 + 1246*8192 = 10214563, B = 5883588370, arrivals 96/169. -/
theorem cell12_arrivals :
    iter 96 5883588370 = 1 ∧ iter 169 52952295329 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5883588370 ↔ P 52952295329 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5883588370 ≠ iter k 52952295329 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1246: u = 3235 + 1246*16384 = 20417699, B = 11760594706, arrivals 208/273. -/
theorem cell13_arrivals :
    iter 208 11760594706 = 1 ∧ iter 273 105845352353 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11760594706 ↔ P 105845352353 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 11760594706 ≠ iter k 105845352353 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1246: u = 11427 + 1246*32768 = 40840355, B = 23524044562, arrivals 171/209. -/
theorem cell14_arrivals :
    iter 171 23524044562 = 1 ∧ iter 209 211716401057 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23524044562 ↔ P 211716401057 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 208, value 2. -/
theorem cell14_meet : iter 208 23524044562 = iter 208 211716401057 := by
  decide +kernel
/-- Cell 16 at j = 1246: u = 27811 + 1246*131072 = 163343523, B = 94085869330, arrivals 295/295. -/
theorem cell16_arrivals :
    iter 295 94085869330 = 1 ∧ iter 295 846772823969 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94085869330 ↔ P 846772823969 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 46, value 125873255. -/
theorem cell16_meet : iter 46 94085869330 = iter 46 846772823969 := by
  decide +kernel
/-- Cell 17 at j = 1246: u = 224419 + 1246*262144 = 326855843, B = 188268965650, arrivals 136/128. -/
theorem cell17_arrivals :
    iter 136 188268965650 = 1 ∧ iter 128 1694420690849 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188268965650 ↔ P 1694420690849 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 135, value 2. -/
theorem cell17_meet : iter 135 188268965650 = iter 135 1694420690849 := by
  decide +kernel
/-- Cell 18 at j = 1246: u = 93347 + 1246*524288 = 653356195, B = 376333168402, arrivals 213/183. -/
theorem cell18_arrivals :
    iter 213 376333168402 = 1 ∧ iter 183 3386998515617 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 376333168402 ↔ P 3386998515617 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 212, value 2. -/
theorem cell18_meet : iter 212 376333168402 = iter 212 3386998515617 := by
  decide +kernel
/-- Cell 28 at j = 1246: u = 409824419 + 1246*452984832 = 564828925091, B = 325341460852498, arrivals 264/264. -/
theorem cell28_arrivals :
    iter 264 325341460852498 = 1 ∧ iter 264 2928073147672481 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 325341460852498 ↔ P 2928073147672481 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 160, value 888392. -/
theorem cell28_meet : iter 160 325341460852498 = iter 160 2928073147672481 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1246: [1, 2, 5, 6, 7, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2871442 ≠ iter k 25842977 ∧
    iter k 5745682 ≠ iter k 51711137 ∧
    iter k 45934354 ≠ iter k 413409185 ∧
    iter k 91922194 ≠ iter k 827299745 ∧
    iter k 183750418 ≠ iter k 1653753761 ∧
    iter k 5883588370 ≠ iter k 52952295329 ∧
    iter k 11760594706 ≠ iter k 105845352353 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1246
