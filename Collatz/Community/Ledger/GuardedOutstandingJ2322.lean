set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2322.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2322, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2322 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2322.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2322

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










/-- Cell 0 at j = 2322: u = 0 + 2322*2 = 4644, B = 2675026, arrivals 150/80. -/
theorem cell0_arrivals :
    iter 150 2675026 = 1 ∧ iter 80 24075233 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2675026 ↔ P 24075233 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 149, value 2. -/
theorem cell0_meet : iter 149 2675026 = iter 149 24075233 := by
  decide +kernel
/-- Cell 1 at j = 2322: u = 1 + 2322*4 = 9289, B = 5350546, arrivals 97/162. -/
theorem cell1_arrivals :
    iter 97 5350546 = 1 ∧ iter 162 48154913 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5350546 ↔ P 48154913 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5350546 ≠ iter k 48154913 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2322: u = 7 + 2322*8 = 18583, B = 10703890, arrivals 106/98. -/
theorem cell2_arrivals :
    iter 106 10703890 = 1 ∧ iter 98 96335009 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10703890 ↔ P 96335009 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 105, value 2. -/
theorem cell2_meet : iter 105 10703890 = iter 105 96335009 := by
  decide +kernel
/-- Cell 3 at j = 2322: u = 11 + 2322*16 = 37163, B = 21405970, arrivals 99/115. -/
theorem cell3_arrivals :
    iter 99 21405970 = 1 ∧ iter 115 192653729 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21405970 ↔ P 192653729 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 114, value 2. -/
theorem cell3_meet : iter 114 21405970 = iter 114 192653729 := by
  decide +kernel
/-- Cell 4 at j = 2322: u = 19 + 2322*32 = 74323, B = 42810130, arrivals 97/100. -/
theorem cell4_arrivals :
    iter 97 42810130 = 1 ∧ iter 100 385291169 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42810130 ↔ P 385291169 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 42810130 ≠ iter k 385291169 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2322: u = 3 + 2322*64 = 148611, B = 85600018, arrivals 101/212. -/
theorem cell5_arrivals :
    iter 101 85600018 = 1 ∧ iter 212 770400161 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85600018 ↔ P 770400161 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 85600018 ≠ iter k 770400161 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2322: u = 99 + 2322*128 = 297315, B = 171253522, arrivals 118/156. -/
theorem cell6_arrivals :
    iter 118 171253522 = 1 ∧ iter 156 1541281697 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171253522 ↔ P 1541281697 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 155, value 2. -/
theorem cell6_meet : iter 155 171253522 = iter 155 1541281697 := by
  decide +kernel
/-- Cell 7 at j = 2322: u = 35 + 2322*256 = 594467, B = 342413074, arrivals 157/157. -/
theorem cell7_arrivals :
    iter 157 342413074 = 1 ∧ iter 157 3081717665 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 342413074 ↔ P 3081717665 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 69, value 261197. -/
theorem cell7_meet : iter 69 342413074 = iter 69 3081717665 := by
  decide +kernel
/-- Cell 8 at j = 2322: u = 419 + 2322*512 = 1189283, B = 685027090, arrivals 177/177. -/
theorem cell8_arrivals :
    iter 177 685027090 = 1 ∧ iter 177 6165243809 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 685027090 ↔ P 6165243809 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 115728851. -/
theorem cell8_meet : iter 20 685027090 = iter 20 6165243809 := by
  decide +kernel
/-- Cell 9 at j = 2322: u = 675 + 2322*1024 = 2378403, B = 1369960210, arrivals 197/197. -/
theorem cell9_arrivals :
    iter 197 1369960210 = 1 ∧ iter 197 12329641889 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1369960210 ↔ P 12329641889 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 100, value 6986. -/
theorem cell9_meet : iter 100 1369960210 = iter 100 12329641889 := by
  decide +kernel
/-- Cell 10 at j = 2322: u = 163 + 2322*2048 = 4755619, B = 2739236626, arrivals 90/190. -/
theorem cell10_arrivals :
    iter 90 2739236626 = 1 ∧ iter 190 24653129633 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2739236626 ↔ P 24653129633 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 189, value 2. -/
theorem cell10_meet : iter 189 2739236626 = iter 189 24653129633 := by
  decide +kernel
/-- Cell 11 at j = 2322: u = 1187 + 2322*4096 = 9512099, B = 5478969106, arrivals 191/161. -/
theorem cell11_arrivals :
    iter 191 5478969106 = 1 ∧ iter 161 49310721953 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5478969106 ↔ P 49310721953 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 190, value 2. -/
theorem cell11_meet : iter 190 5478969106 = iter 190 49310721953 := by
  decide +kernel
/-- Cell 12 at j = 2322: u = 7331 + 2322*8192 = 19029155, B = 10960793362, arrivals 181/162. -/
theorem cell12_arrivals :
    iter 181 10960793362 = 1 ∧ iter 162 98647140257 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10960793362 ↔ P 98647140257 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10960793362 ≠ iter k 98647140257 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2322: u = 3235 + 2322*16384 = 38046883, B = 21915004690, arrivals 117/190. -/
theorem cell13_arrivals :
    iter 117 21915004690 = 1 ∧ iter 190 197235042209 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21915004690 ↔ P 197235042209 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 21915004690 ≠ iter k 197235042209 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2322: u = 11427 + 2322*32768 = 76098723, B = 43832864530, arrivals 221/267. -/
theorem cell14_arrivals :
    iter 221 43832864530 = 1 ∧ iter 267 394495780769 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43832864530 ↔ P 394495780769 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 266, value 2. -/
theorem cell14_meet : iter 266 43832864530 = iter 266 394495780769 := by
  decide +kernel
/-- Cell 16 at j = 2322: u = 27811 + 2322*131072 = 304376995, B = 175321149202, arrivals 120/120. -/
theorem cell16_arrivals :
    iter 120 175321149202 = 1 ∧ iter 120 1577890342817 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175321149202 ↔ P 1577890342817 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 658939880. -/
theorem cell16_meet : iter 35 175321149202 = iter 35 1577890342817 := by
  decide +kernel
/-- Cell 17 at j = 2322: u = 224419 + 2322*262144 = 608922787, B = 350739525394, arrivals 205/205. -/
theorem cell17_arrivals :
    iter 205 350739525394 = 1 ∧ iter 205 3156655728545 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 350739525394 ↔ P 3156655728545 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 101, value 11036. -/
theorem cell17_meet : iter 101 350739525394 = iter 101 3156655728545 := by
  decide +kernel
/-- Cell 18 at j = 2322: u = 93347 + 2322*524288 = 1217490083, B = 701274287890, arrivals 206/187. -/
theorem cell18_arrivals :
    iter 206 701274287890 = 1 ∧ iter 187 6311468591009 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 701274287890 ↔ P 6311468591009 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 701274287890 ≠ iter k 6311468591009 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2322: u = 409824419 + 2322*452984832 = 1052240604323, B = 606090588090130, arrivals 173/211. -/
theorem cell28_arrivals :
    iter 173 606090588090130 = 1 ∧ iter 211 5454815292811169 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 606090588090130 ↔ P 5454815292811169 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 210, value 2. -/
theorem cell28_meet : iter 210 606090588090130 = iter 210 5454815292811169 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2322: [1, 4, 5, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5350546 ≠ iter k 48154913 ∧
    iter k 42810130 ≠ iter k 385291169 ∧
    iter k 85600018 ≠ iter k 770400161 ∧
    iter k 10960793362 ≠ iter k 98647140257 ∧
    iter k 21915004690 ≠ iter k 197235042209 ∧
    iter k 701274287890 ≠ iter k 6311468591009 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2322
