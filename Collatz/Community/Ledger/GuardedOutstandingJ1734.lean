set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1734.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1734, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1734 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1734.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1734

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










/-- Cell 0 at j = 1734: u = 0 + 1734*2 = 3468, B = 1997650, arrivals 148/140. -/
theorem cell0_arrivals :
    iter 148 1997650 = 1 ∧ iter 140 17978849 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1997650 ↔ P 17978849 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 147, value 2. -/
theorem cell0_meet : iter 147 1997650 = iter 147 17978849 := by
  decide +kernel
/-- Cell 1 at j = 1734: u = 1 + 1734*4 = 6937, B = 3995794, arrivals 57/57. -/
theorem cell1_arrivals :
    iter 57 3995794 = 1 ∧ iter 57 35962145 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3995794 ↔ P 35962145 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 25, value 569576. -/
theorem cell1_meet : iter 25 3995794 = iter 25 35962145 := by
  decide +kernel
/-- Cell 2 at j = 1734: u = 7 + 1734*8 = 13879, B = 7994386, arrivals 142/115. -/
theorem cell2_arrivals :
    iter 142 7994386 = 1 ∧ iter 115 71949473 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7994386 ↔ P 71949473 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7994386 ≠ iter k 71949473 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1734: u = 11 + 1734*16 = 27755, B = 15986962, arrivals 143/97. -/
theorem cell3_arrivals :
    iter 143 15986962 = 1 ∧ iter 97 143882657 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15986962 ↔ P 143882657 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 142, value 2. -/
theorem cell3_meet : iter 142 15986962 = iter 142 143882657 := by
  decide +kernel
/-- Cell 4 at j = 1734: u = 19 + 1734*32 = 55507, B = 31972114, arrivals 133/125. -/
theorem cell4_arrivals :
    iter 133 31972114 = 1 ∧ iter 125 287749025 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31972114 ↔ P 287749025 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 132, value 2. -/
theorem cell4_meet : iter 132 31972114 = iter 132 287749025 := by
  decide +kernel
/-- Cell 5 at j = 1734: u = 3 + 1734*64 = 110979, B = 63923986, arrivals 107/107. -/
theorem cell5_arrivals :
    iter 107 63923986 = 1 ∧ iter 107 575315873 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63923986 ↔ P 575315873 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 30, value 7688216. -/
theorem cell5_meet : iter 30 63923986 = iter 30 575315873 := by
  decide +kernel
/-- Cell 6 at j = 1734: u = 99 + 1734*128 = 222051, B = 127901458, arrivals 100/154. -/
theorem cell6_arrivals :
    iter 100 127901458 = 1 ∧ iter 154 1151113121 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127901458 ↔ P 1151113121 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 153, value 2. -/
theorem cell6_meet : iter 153 127901458 = iter 153 1151113121 := by
  decide +kernel
/-- Cell 7 at j = 1734: u = 35 + 1734*256 = 443939, B = 255708946, arrivals 193/174. -/
theorem cell7_arrivals :
    iter 193 255708946 = 1 ∧ iter 174 2301380513 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255708946 ↔ P 2301380513 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 255708946 ≠ iter k 2301380513 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1734: u = 419 + 1734*512 = 888227, B = 511618834, arrivals 121/102. -/
theorem cell8_arrivals :
    iter 121 511618834 = 1 ∧ iter 102 4604569505 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 511618834 ↔ P 4604569505 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 511618834 ≠ iter k 4604569505 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1734: u = 675 + 1734*1024 = 1776291, B = 1023143698, arrivals 195/195. -/
theorem cell9_arrivals :
    iter 195 1023143698 = 1 ∧ iter 195 9208293281 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1023143698 ↔ P 9208293281 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 83, value 312545. -/
theorem cell9_meet : iter 83 1023143698 = iter 83 9208293281 := by
  decide +kernel
/-- Cell 10 at j = 1734: u = 163 + 1734*2048 = 3551395, B = 2045603602, arrivals 158/120. -/
theorem cell10_arrivals :
    iter 158 2045603602 = 1 ∧ iter 120 18410432417 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2045603602 ↔ P 18410432417 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 157, value 2. -/
theorem cell10_meet : iter 157 2045603602 = iter 157 18410432417 := by
  decide +kernel
/-- Cell 11 at j = 1734: u = 1187 + 1734*4096 = 7103651, B = 4091703058, arrivals 178/159. -/
theorem cell11_arrivals :
    iter 178 4091703058 = 1 ∧ iter 159 36825327521 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4091703058 ↔ P 36825327521 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4091703058 ≠ iter k 36825327521 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1734: u = 7331 + 1734*8192 = 14212259, B = 8186261266, arrivals 152/160. -/
theorem cell12_arrivals :
    iter 152 8186261266 = 1 ∧ iter 160 73676351393 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8186261266 ↔ P 73676351393 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 159, value 2. -/
theorem cell12_meet : iter 159 8186261266 = iter 159 73676351393 := by
  decide +kernel
/-- Cell 13 at j = 1734: u = 3235 + 1734*16384 = 28413091, B = 16365940498, arrivals 115/164. -/
theorem cell13_arrivals :
    iter 115 16365940498 = 1 ∧ iter 164 147293464481 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16365940498 ↔ P 147293464481 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 16365940498 ≠ iter k 147293464481 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1734: u = 11427 + 1734*32768 = 56831139, B = 32734736146, arrivals 265/176. -/
theorem cell14_arrivals :
    iter 265 32734736146 = 1 ∧ iter 176 294612625313 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32734736146 ↔ P 294612625313 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 32734736146 ≠ iter k 294612625313 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1734: u = 27811 + 1734*131072 = 227306659, B = 130928635666, arrivals 156/202. -/
theorem cell16_arrivals :
    iter 156 130928635666 = 1 ∧ iter 202 1178357720993 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130928635666 ↔ P 1178357720993 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 201, value 2. -/
theorem cell16_meet : iter 201 130928635666 = iter 201 1178357720993 := by
  decide +kernel
/-- Cell 17 at j = 1734: u = 224419 + 1734*262144 = 454782115, B = 261954498322, arrivals 130/130. -/
theorem cell17_arrivals :
    iter 130 261954498322 = 1 ∧ iter 130 2357590484897 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261954498322 ↔ P 2357590484897 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 92, value 5789. -/
theorem cell17_meet : iter 92 261954498322 = iter 92 2357590484897 := by
  decide +kernel
/-- Cell 18 at j = 1734: u = 93347 + 1734*524288 = 909208739, B = 523704233746, arrivals 204/196. -/
theorem cell18_arrivals :
    iter 204 523704233746 = 1 ∧ iter 196 4713338103713 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 523704233746 ↔ P 4713338103713 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 203, value 2. -/
theorem cell18_meet : iter 203 523704233746 = iter 203 4713338103713 := by
  decide +kernel
/-- Cell 28 at j = 1734: u = 409824419 + 1734*452984832 = 785885523107, B = 452670061309714, arrivals 274/228. -/
theorem cell28_arrivals :
    iter 274 452670061309714 = 1 ∧ iter 228 4074030551787425 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 452670061309714 ↔ P 4074030551787425 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 273, value 2. -/
theorem cell28_meet : iter 273 452670061309714 = iter 273 4074030551787425 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1734: [2, 7, 8, 11, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7994386 ≠ iter k 71949473 ∧
    iter k 255708946 ≠ iter k 2301380513 ∧
    iter k 511618834 ≠ iter k 4604569505 ∧
    iter k 4091703058 ≠ iter k 36825327521 ∧
    iter k 16365940498 ≠ iter k 147293464481 ∧
    iter k 32734736146 ≠ iter k 294612625313 :=
  ⟨cell2_never_meet k, cell7_never_meet k, cell8_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1734
