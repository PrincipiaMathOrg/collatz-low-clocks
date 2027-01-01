set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2342.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2342, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2342 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2342.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2342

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










/-- Cell 0 at j = 2342: u = 0 + 2342*2 = 4684, B = 2698066, arrivals 85/85. -/
theorem cell0_arrivals :
    iter 85 2698066 = 1 ∧ iter 85 24282593 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2698066 ↔ P 24282593 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 45, value 7220. -/
theorem cell0_meet : iter 45 2698066 = iter 45 24282593 := by
  decide +kernel
/-- Cell 1 at j = 2342: u = 1 + 2342*4 = 9369, B = 5396626, arrivals 94/151. -/
theorem cell1_arrivals :
    iter 94 5396626 = 1 ∧ iter 151 48569633 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5396626 ↔ P 48569633 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5396626 ≠ iter k 48569633 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2342: u = 7 + 2342*8 = 18743, B = 10796050, arrivals 95/263. -/
theorem cell2_arrivals :
    iter 95 10796050 = 1 ∧ iter 263 97164449 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10796050 ↔ P 97164449 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 262, value 2. -/
theorem cell2_meet : iter 262 10796050 = iter 262 97164449 := by
  decide +kernel
/-- Cell 3 at j = 2342: u = 11 + 2342*16 = 37483, B = 21590290, arrivals 107/164. -/
theorem cell3_arrivals :
    iter 107 21590290 = 1 ∧ iter 164 194312609 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21590290 ↔ P 194312609 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 21590290 ≠ iter k 194312609 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2342: u = 19 + 2342*32 = 74963, B = 43178770, arrivals 146/165. -/
theorem cell4_arrivals :
    iter 146 43178770 = 1 ∧ iter 165 388608929 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43178770 ↔ P 388608929 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 43178770 ≠ iter k 388608929 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2342: u = 3 + 2342*64 = 149891, B = 86337298, arrivals 90/90. -/
theorem cell5_arrivals :
    iter 90 86337298 = 1 ∧ iter 90 777035681 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86337298 ↔ P 777035681 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 7292936. -/
theorem cell5_meet : iter 21 86337298 = iter 21 777035681 := by
  decide +kernel
/-- Cell 6 at j = 2342: u = 99 + 2342*128 = 299875, B = 172728082, arrivals 305/167. -/
theorem cell6_arrivals :
    iter 305 172728082 = 1 ∧ iter 167 1554552737 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172728082 ↔ P 1554552737 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 304, value 2. -/
theorem cell6_meet : iter 304 172728082 = iter 304 1554552737 := by
  decide +kernel
/-- Cell 7 at j = 2342: u = 35 + 2342*256 = 599587, B = 345362194, arrivals 138/100. -/
theorem cell7_arrivals :
    iter 138 345362194 = 1 ∧ iter 100 3108259745 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 345362194 ↔ P 3108259745 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 137, value 2. -/
theorem cell7_meet : iter 137 345362194 = iter 137 3108259745 := by
  decide +kernel
/-- Cell 8 at j = 2342: u = 419 + 2342*512 = 1199523, B = 690925330, arrivals 142/150. -/
theorem cell8_arrivals :
    iter 142 690925330 = 1 ∧ iter 150 6218327969 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 690925330 ↔ P 6218327969 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 149, value 2. -/
theorem cell8_meet : iter 149 690925330 = iter 149 6218327969 := by
  decide +kernel
/-- Cell 9 at j = 2342: u = 675 + 2342*1024 = 2398883, B = 1381756690, arrivals 94/151. -/
theorem cell9_arrivals :
    iter 94 1381756690 = 1 ∧ iter 151 12435810209 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1381756690 ↔ P 12435810209 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1381756690 ≠ iter k 12435810209 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2342: u = 163 + 2342*2048 = 4796579, B = 2762829586, arrivals 95/103. -/
theorem cell10_arrivals :
    iter 95 2762829586 = 1 ∧ iter 103 24865466273 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2762829586 ↔ P 24865466273 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 102, value 2. -/
theorem cell10_meet : iter 102 2762829586 = iter 102 24865466273 := by
  decide +kernel
/-- Cell 11 at j = 2342: u = 1187 + 2342*4096 = 9594019, B = 5526155026, arrivals 156/156. -/
theorem cell11_arrivals :
    iter 156 5526155026 = 1 ∧ iter 156 49735395233 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5526155026 ↔ P 49735395233 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 76, value 296399. -/
theorem cell11_meet : iter 76 5526155026 = iter 76 49735395233 := by
  decide +kernel
/-- Cell 12 at j = 2342: u = 7331 + 2342*8192 = 19192995, B = 11055165202, arrivals 124/173. -/
theorem cell12_arrivals :
    iter 124 11055165202 = 1 ∧ iter 173 99496486817 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11055165202 ↔ P 99496486817 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11055165202 ≠ iter k 99496486817 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2342: u = 3235 + 2342*16384 = 38374563, B = 22103748370, arrivals 174/163. -/
theorem cell13_arrivals :
    iter 174 22103748370 = 1 ∧ iter 163 198933735329 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22103748370 ↔ P 198933735329 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22103748370 ≠ iter k 198933735329 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2342: u = 11427 + 2342*32768 = 76754083, B = 44210351890, arrivals 107/343. -/
theorem cell14_arrivals :
    iter 107 44210351890 = 1 ∧ iter 343 397893167009 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44210351890 ↔ P 397893167009 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 342, value 2. -/
theorem cell14_meet : iter 342 44210351890 = iter 342 397893167009 := by
  decide +kernel
/-- Cell 16 at j = 2342: u = 27811 + 2342*131072 = 306998435, B = 176831098642, arrivals 166/177. -/
theorem cell16_arrivals :
    iter 166 176831098642 = 1 ∧ iter 177 1591479887777 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176831098642 ↔ P 1591479887777 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 176831098642 ≠ iter k 1591479887777 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2342: u = 224419 + 2342*262144 = 614165667, B = 353759424274, arrivals 129/232. -/
theorem cell17_arrivals :
    iter 129 353759424274 = 1 ∧ iter 232 3183834818465 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 353759424274 ↔ P 3183834818465 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 353759424274 ≠ iter k 3183834818465 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2342: u = 93347 + 2342*524288 = 1227975843, B = 707314085650, arrivals 179/179. -/
theorem cell18_arrivals :
    iter 179 707314085650 = 1 ∧ iter 179 6365826770849 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 707314085650 ↔ P 6365826770849 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 127, value 14276. -/
theorem cell18_meet : iter 127 707314085650 = iter 127 6365826770849 := by
  decide +kernel
/-- Cell 28 at j = 2342: u = 409824419 + 2342*452984832 = 1061300300963, B = 611308973354770, arrivals 284/322. -/
theorem cell28_arrivals :
    iter 284 611308973354770 = 1 ∧ iter 322 5501780760192929 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 611308973354770 ↔ P 5501780760192929 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 321, value 2. -/
theorem cell28_meet : iter 321 611308973354770 = iter 321 5501780760192929 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2342: [1, 3, 4, 9, 12, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5396626 ≠ iter k 48569633 ∧
    iter k 21590290 ≠ iter k 194312609 ∧
    iter k 43178770 ≠ iter k 388608929 ∧
    iter k 1381756690 ≠ iter k 12435810209 ∧
    iter k 11055165202 ≠ iter k 99496486817 ∧
    iter k 22103748370 ≠ iter k 198933735329 ∧
    iter k 176831098642 ≠ iter k 1591479887777 ∧
    iter k 353759424274 ≠ iter k 3183834818465 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2342
