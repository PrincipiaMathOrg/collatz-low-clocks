set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3714.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3714, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3714 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3714.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3714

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










/-- Cell 0 at j = 3714: u = 0 + 3714*2 = 7428, B = 4278610, arrivals 130/130. -/
theorem cell0_arrivals :
    iter 130 4278610 = 1 ∧ iter 130 38507489 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4278610 ↔ P 38507489 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 34, value 289460. -/
theorem cell0_meet : iter 34 4278610 = iter 34 38507489 := by
  decide +kernel
/-- Cell 1 at j = 3714: u = 1 + 3714*4 = 14857, B = 8557714, arrivals 120/120. -/
theorem cell1_arrivals :
    iter 120 8557714 = 1 ∧ iter 120 77019425 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8557714 ↔ P 77019425 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 20, value 481916. -/
theorem cell1_meet : iter 20 8557714 = iter 20 77019425 := by
  decide +kernel
/-- Cell 2 at j = 3714: u = 7 + 3714*8 = 29719, B = 17118226, arrivals 70/178. -/
theorem cell2_arrivals :
    iter 70 17118226 = 1 ∧ iter 178 154064033 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17118226 ↔ P 154064033 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 177, value 2. -/
theorem cell2_meet : iter 177 17118226 = iter 177 154064033 := by
  decide +kernel
/-- Cell 3 at j = 3714: u = 11 + 3714*16 = 59435, B = 34234642, arrivals 87/71. -/
theorem cell3_arrivals :
    iter 87 34234642 = 1 ∧ iter 71 308111777 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34234642 ↔ P 308111777 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 86, value 2. -/
theorem cell3_meet : iter 86 34234642 = iter 86 308111777 := by
  decide +kernel
/-- Cell 4 at j = 3714: u = 19 + 3714*32 = 118867, B = 68467474, arrivals 115/180. -/
theorem cell4_arrivals :
    iter 115 68467474 = 1 ∧ iter 180 616207265 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68467474 ↔ P 616207265 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 68467474 ≠ iter k 616207265 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3714: u = 3 + 3714*64 = 237699, B = 136914706, arrivals 162/124. -/
theorem cell5_arrivals :
    iter 162 136914706 = 1 ∧ iter 124 1232232353 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136914706 ↔ P 1232232353 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 161, value 2. -/
theorem cell5_meet : iter 161 136914706 = iter 161 1232232353 := by
  decide +kernel
/-- Cell 6 at j = 3714: u = 99 + 3714*128 = 475491, B = 273882898, arrivals 163/182. -/
theorem cell6_arrivals :
    iter 163 273882898 = 1 ∧ iter 182 2464946081 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273882898 ↔ P 2464946081 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 273882898 ≠ iter k 2464946081 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3714: u = 35 + 3714*256 = 950819, B = 547671826, arrivals 164/91. -/
theorem cell7_arrivals :
    iter 164 547671826 = 1 ∧ iter 91 4929046433 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 547671826 ↔ P 4929046433 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 547671826 ≠ iter k 4929046433 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3714: u = 419 + 3714*512 = 1901987, B = 1095544594, arrivals 146/76. -/
theorem cell8_arrivals :
    iter 146 1095544594 = 1 ∧ iter 76 9859901345 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1095544594 ↔ P 9859901345 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 145, value 2. -/
theorem cell8_meet : iter 145 1095544594 = iter 145 9859901345 := by
  decide +kernel
/-- Cell 9 at j = 3714: u = 675 + 3714*1024 = 3803811, B = 2190995218, arrivals 166/185. -/
theorem cell9_arrivals :
    iter 166 2190995218 = 1 ∧ iter 185 19718956961 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2190995218 ↔ P 19718956961 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2190995218 ≠ iter k 19718956961 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3714: u = 163 + 3714*2048 = 7606435, B = 4381306642, arrivals 110/167. -/
theorem cell10_arrivals :
    iter 110 4381306642 = 1 ∧ iter 167 39431759777 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4381306642 ↔ P 39431759777 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4381306642 ≠ iter k 39431759777 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3714: u = 1187 + 3714*4096 = 15213731, B = 8763109138, arrivals 214/252. -/
theorem cell11_arrivals :
    iter 214 8763109138 = 1 ∧ iter 252 78867982241 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8763109138 ↔ P 78867982241 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 251, value 2. -/
theorem cell11_meet : iter 251 8763109138 = iter 251 78867982241 := by
  decide +kernel
/-- Cell 12 at j = 3714: u = 7331 + 3714*8192 = 30432419, B = 17529073426, arrivals 188/188. -/
theorem cell12_arrivals :
    iter 188 17529073426 = 1 ∧ iter 188 157761660833 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17529073426 ↔ P 157761660833 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 119, value 125. -/
theorem cell12_meet : iter 119 17529073426 = iter 119 157761660833 := by
  decide +kernel
/-- Cell 13 at j = 3714: u = 3235 + 3714*16384 = 60853411, B = 35051564818, arrivals 170/216. -/
theorem cell13_arrivals :
    iter 170 35051564818 = 1 ∧ iter 216 315464083361 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35051564818 ↔ P 315464083361 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 215, value 2. -/
theorem cell13_meet : iter 215 35051564818 = iter 215 315464083361 := by
  decide +kernel
/-- Cell 14 at j = 3714: u = 11427 + 3714*32768 = 121711779, B = 70105984786, arrivals 144/114. -/
theorem cell14_arrivals :
    iter 144 70105984786 = 1 ∧ iter 114 630953863073 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70105984786 ↔ P 630953863073 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 143, value 2. -/
theorem cell14_meet : iter 143 70105984786 = iter 143 630953863073 := by
  decide +kernel
/-- Cell 16 at j = 3714: u = 27811 + 3714*131072 = 486829219, B = 280413630226, arrivals 173/173. -/
theorem cell16_arrivals :
    iter 173 280413630226 = 1 ∧ iter 173 2523722672033 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280413630226 ↔ P 2523722672033 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 416366291. -/
theorem cell16_meet : iter 30 280413630226 = iter 30 2523722672033 := by
  decide +kernel
/-- Cell 17 at j = 3714: u = 224419 + 3714*262144 = 973827235, B = 560924487442, arrivals 277/277. -/
theorem cell17_arrivals :
    iter 277 560924487442 = 1 ∧ iter 277 5048320386977 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 560924487442 ↔ P 5048320386977 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 186, value 983. -/
theorem cell17_meet : iter 186 560924487442 = iter 186 5048320386977 := by
  decide +kernel
/-- Cell 18 at j = 3714: u = 93347 + 3714*524288 = 1947298979, B = 1121644211986, arrivals 267/267. -/
theorem cell18_arrivals :
    iter 267 1121644211986 = 1 ∧ iter 267 10094797907873 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1121644211986 ↔ P 10094797907873 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 225, value 1010. -/
theorem cell18_meet : iter 225 1121644211986 = iter 225 10094797907873 := by
  decide +kernel
/-- Cell 28 at j = 3714: u = 409824419 + 3714*452984832 = 1682795490467, B = 969290202509074, arrivals 226/283. -/
theorem cell28_arrivals :
    iter 226 969290202509074 = 1 ∧ iter 283 8723611822581665 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 969290202509074 ↔ P 8723611822581665 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 969290202509074 ≠ iter k 8723611822581665 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3714: [4, 6, 7, 9, 10, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 68467474 ≠ iter k 616207265 ∧
    iter k 273882898 ≠ iter k 2464946081 ∧
    iter k 547671826 ≠ iter k 4929046433 ∧
    iter k 2190995218 ≠ iter k 19718956961 ∧
    iter k 4381306642 ≠ iter k 39431759777 ∧
    iter k 969290202509074 ≠ iter k 8723611822581665 :=
  ⟨cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3714
