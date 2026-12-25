set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 339.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 339, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 339 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 339.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ339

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










/-- Cell 0 at j = 339: u = 0 + 339*2 = 678, B = 390610, arrivals 68/171. -/
theorem cell0_arrivals :
    iter 68 390610 = 1 ∧ iter 171 3515489 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 390610 ↔ P 3515489 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 390610 ≠ iter k 3515489 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 339: u = 1 + 339*4 = 1357, B = 781714, arrivals 72/72. -/
theorem cell1_arrivals :
    iter 72 781714 = 1 ∧ iter 72 7035425 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 781714 ↔ P 7035425 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 55, value 497. -/
theorem cell1_meet : iter 55 781714 = iter 55 7035425 := by
  decide +kernel
/-- Cell 2 at j = 339: u = 7 + 339*8 = 2719, B = 1566226, arrivals 108/146. -/
theorem cell2_arrivals :
    iter 108 1566226 = 1 ∧ iter 146 14096033 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1566226 ↔ P 14096033 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 145, value 2. -/
theorem cell2_meet : iter 145 1566226 = iter 145 14096033 := by
  decide +kernel
/-- Cell 3 at j = 339: u = 11 + 339*16 = 5435, B = 3130642, arrivals 136/174. -/
theorem cell3_arrivals :
    iter 136 3130642 = 1 ∧ iter 174 28175777 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3130642 ↔ P 28175777 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 173, value 2. -/
theorem cell3_meet : iter 173 3130642 = iter 173 28175777 := by
  decide +kernel
/-- Cell 4 at j = 339: u = 19 + 339*32 = 10867, B = 6259474, arrivals 72/194. -/
theorem cell4_arrivals :
    iter 72 6259474 = 1 ∧ iter 194 56335265 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6259474 ↔ P 56335265 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 193, value 2. -/
theorem cell4_meet : iter 193 6259474 = iter 193 56335265 := by
  decide +kernel
/-- Cell 5 at j = 339: u = 3 + 339*64 = 21699, B = 12498706, arrivals 138/130. -/
theorem cell5_arrivals :
    iter 138 12498706 = 1 ∧ iter 130 112488353 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12498706 ↔ P 112488353 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 137, value 2. -/
theorem cell5_meet : iter 137 12498706 = iter 137 112488353 := by
  decide +kernel
/-- Cell 6 at j = 339: u = 99 + 339*128 = 43491, B = 25050898, arrivals 120/120. -/
theorem cell6_arrivals :
    iter 120 25050898 = 1 ∧ iter 120 225458081 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25050898 ↔ P 225458081 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 27, value 892712. -/
theorem cell6_meet : iter 27 25050898 = iter 27 225458081 := by
  decide +kernel
/-- Cell 7 at j = 339: u = 35 + 339*256 = 86819, B = 50007826, arrivals 151/151. -/
theorem cell7_arrivals :
    iter 151 50007826 = 1 ∧ iter 151 450070433 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50007826 ↔ P 450070433 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 16896701. -/
theorem cell7_meet : iter 19 50007826 = iter 19 450070433 := by
  decide +kernel
/-- Cell 8 at j = 339: u = 419 + 339*512 = 173987, B = 100216594, arrivals 114/198. -/
theorem cell8_arrivals :
    iter 114 100216594 = 1 ∧ iter 198 901949345 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100216594 ↔ P 901949345 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 197, value 2. -/
theorem cell8_meet : iter 197 100216594 = iter 197 901949345 := by
  decide +kernel
/-- Cell 9 at j = 339: u = 675 + 339*1024 = 347811, B = 200339218, arrivals 142/207. -/
theorem cell9_arrivals :
    iter 142 200339218 = 1 ∧ iter 207 1803052961 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200339218 ↔ P 1803052961 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 200339218 ≠ iter k 1803052961 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 339: u = 163 + 339*2048 = 694435, B = 399994642, arrivals 97/97. -/
theorem cell10_arrivals :
    iter 97 399994642 = 1 ∧ iter 97 3599951777 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 399994642 ↔ P 3599951777 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 52, value 8363. -/
theorem cell10_meet : iter 52 399994642 = iter 52 3599951777 := by
  decide +kernel
/-- Cell 11 at j = 339: u = 1187 + 339*4096 = 1389731, B = 800485138, arrivals 144/144. -/
theorem cell11_arrivals :
    iter 144 800485138 = 1 ∧ iter 144 7204366241 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 800485138 ↔ P 7204366241 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 120, value 692. -/
theorem cell11_meet : iter 120 800485138 = iter 120 7204366241 := by
  decide +kernel
/-- Cell 12 at j = 339: u = 7331 + 339*8192 = 2784419, B = 1603825426, arrivals 202/183. -/
theorem cell12_arrivals :
    iter 202 1603825426 = 1 ∧ iter 183 14434428833 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1603825426 ↔ P 14434428833 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1603825426 ≠ iter k 14434428833 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 339: u = 3235 + 339*16384 = 5557411, B = 3201068818, arrivals 114/114. -/
theorem cell13_arrivals :
    iter 114 3201068818 = 1 ∧ iter 114 28809619361 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3201068818 ↔ P 28809619361 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 54, value 36585830. -/
theorem cell13_meet : iter 54 3201068818 = iter 54 28809619361 := by
  decide +kernel
/-- Cell 14 at j = 339: u = 11427 + 339*32768 = 11119779, B = 6404992786, arrivals 147/158. -/
theorem cell14_arrivals :
    iter 147 6404992786 = 1 ∧ iter 158 57644935073 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6404992786 ↔ P 57644935073 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 6404992786 ≠ iter k 57644935073 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 339: u = 27811 + 339*131072 = 44461219, B = 25609662226, arrivals 160/160. -/
theorem cell16_arrivals :
    iter 160 25609662226 = 1 ∧ iter 160 230486960033 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25609662226 ↔ P 230486960033 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 114077909. -/
theorem cell16_meet : iter 30 25609662226 = iter 30 230486960033 := by
  decide +kernel
/-- Cell 17 at j = 339: u = 224419 + 339*262144 = 89091235, B = 51316551442, arrivals 188/150. -/
theorem cell17_arrivals :
    iter 188 51316551442 = 1 ∧ iter 150 461848962977 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51316551442 ↔ P 461848962977 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 187, value 2. -/
theorem cell17_meet : iter 187 51316551442 = iter 187 461848962977 := by
  decide +kernel
/-- Cell 18 at j = 339: u = 93347 + 339*524288 = 177826979, B = 102428339986, arrivals 119/227. -/
theorem cell18_arrivals :
    iter 119 102428339986 = 1 ∧ iter 227 921855059873 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102428339986 ↔ P 921855059873 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 226, value 2. -/
theorem cell18_meet : iter 226 102428339986 = iter 226 921855059873 := by
  decide +kernel
/-- Cell 28 at j = 339: u = 409824419 + 339*452984832 = 153971682467, B = 88687689101074, arrivals 205/297. -/
theorem cell28_arrivals :
    iter 205 88687689101074 = 1 ∧ iter 297 798189201909665 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88687689101074 ↔ P 798189201909665 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 296, value 2. -/
theorem cell28_meet : iter 296 88687689101074 = iter 296 798189201909665 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 339: [0, 9, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 390610 ≠ iter k 3515489 ∧
    iter k 200339218 ≠ iter k 1803052961 ∧
    iter k 1603825426 ≠ iter k 14434428833 ∧
    iter k 6404992786 ≠ iter k 57644935073 :=
  ⟨cell0_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ339
