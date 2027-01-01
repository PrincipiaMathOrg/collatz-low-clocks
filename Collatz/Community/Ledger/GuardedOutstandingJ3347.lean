set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3347.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3347, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3347 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3347.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3347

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










/-- Cell 0 at j = 3347: u = 0 + 3347*2 = 6694, B = 3855826, arrivals 122/84. -/
theorem cell0_arrivals :
    iter 122 3855826 = 1 ∧ iter 84 34702433 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3855826 ↔ P 34702433 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 121, value 2. -/
theorem cell0_meet : iter 121 3855826 = iter 121 34702433 := by
  decide +kernel
/-- Cell 1 at j = 3347: u = 1 + 3347*4 = 13389, B = 7712146, arrivals 150/161. -/
theorem cell1_arrivals :
    iter 150 7712146 = 1 ∧ iter 161 69409313 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7712146 ↔ P 69409313 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7712146 ≠ iter k 69409313 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3347: u = 7 + 3347*8 = 26783, B = 15427090, arrivals 116/170. -/
theorem cell2_arrivals :
    iter 116 15427090 = 1 ∧ iter 170 138843809 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15427090 ↔ P 138843809 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 169, value 2. -/
theorem cell2_meet : iter 169 15427090 = iter 169 138843809 := by
  decide +kernel
/-- Cell 3 at j = 3347: u = 11 + 3347*16 = 53563, B = 30852370, arrivals 125/182. -/
theorem cell3_arrivals :
    iter 125 30852370 = 1 ∧ iter 182 277671329 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30852370 ↔ P 277671329 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30852370 ≠ iter k 277671329 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3347: u = 19 + 3347*32 = 107123, B = 61702930, arrivals 56/172. -/
theorem cell4_arrivals :
    iter 56 61702930 = 1 ∧ iter 172 555326369 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61702930 ↔ P 555326369 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 171, value 2. -/
theorem cell4_meet : iter 171 61702930 = iter 171 555326369 := by
  decide +kernel
/-- Cell 5 at j = 3347: u = 3 + 3347*64 = 214211, B = 123385618, arrivals 165/165. -/
theorem cell5_arrivals :
    iter 165 123385618 = 1 ∧ iter 165 1110470561 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123385618 ↔ P 1110470561 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 96, value 125. -/
theorem cell5_meet : iter 96 123385618 = iter 96 1110470561 := by
  decide +kernel
/-- Cell 6 at j = 3347: u = 99 + 3347*128 = 428515, B = 246824722, arrivals 158/128. -/
theorem cell6_arrivals :
    iter 158 246824722 = 1 ∧ iter 128 2221422497 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246824722 ↔ P 2221422497 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 157, value 2. -/
theorem cell6_meet : iter 157 246824722 = iter 157 2221422497 := by
  decide +kernel
/-- Cell 7 at j = 3347: u = 35 + 3347*256 = 856867, B = 493555474, arrivals 194/194. -/
theorem cell7_arrivals :
    iter 194 493555474 = 1 ∧ iter 194 4441999265 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 493555474 ↔ P 4441999265 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 166763063. -/
theorem cell7_meet : iter 19 493555474 = iter 19 4441999265 := by
  decide +kernel
/-- Cell 8 at j = 3347: u = 419 + 3347*512 = 1714083, B = 987311890, arrivals 187/157. -/
theorem cell8_arrivals :
    iter 187 987311890 = 1 ∧ iter 157 8885807009 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 987311890 ↔ P 8885807009 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 186, value 2. -/
theorem cell8_meet : iter 186 987311890 = iter 186 8885807009 := by
  decide +kernel
/-- Cell 9 at j = 3347: u = 675 + 3347*1024 = 3428003, B = 1974529810, arrivals 66/188. -/
theorem cell9_arrivals :
    iter 66 1974529810 = 1 ∧ iter 188 17770768289 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1974529810 ↔ P 17770768289 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 187, value 2. -/
theorem cell9_meet : iter 187 1974529810 = iter 187 17770768289 := by
  decide +kernel
/-- Cell 10 at j = 3347: u = 163 + 3347*2048 = 6854819, B = 3948375826, arrivals 132/151. -/
theorem cell10_arrivals :
    iter 132 3948375826 = 1 ∧ iter 151 35535382433 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3948375826 ↔ P 35535382433 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3948375826 ≠ iter k 35535382433 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3347: u = 1187 + 3347*4096 = 13710499, B = 7897247506, arrivals 171/171. -/
theorem cell11_arrivals :
    iter 171 7897247506 = 1 ∧ iter 171 71075227553 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7897247506 ↔ P 71075227553 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 88, value 25130. -/
theorem cell11_meet : iter 88 7897247506 = iter 88 71075227553 := by
  decide +kernel
/-- Cell 12 at j = 3347: u = 7331 + 3347*8192 = 27425955, B = 15797350162, arrivals 115/180. -/
theorem cell12_arrivals :
    iter 115 15797350162 = 1 ∧ iter 180 142176151457 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15797350162 ↔ P 142176151457 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15797350162 ≠ iter k 142176151457 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3347: u = 3235 + 3347*16384 = 54840483, B = 31588118290, arrivals 135/219. -/
theorem cell13_arrivals :
    iter 135 31588118290 = 1 ∧ iter 219 284293064609 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31588118290 ↔ P 284293064609 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 218, value 2. -/
theorem cell13_meet : iter 218 31588118290 = iter 218 284293064609 := by
  decide +kernel
/-- Cell 14 at j = 3347: u = 11427 + 3347*32768 = 109685923, B = 63179091730, arrivals 182/182. -/
theorem cell14_arrivals :
    iter 182 63179091730 = 1 ∧ iter 182 568611825569 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63179091730 ↔ P 568611825569 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 139, value 2045. -/
theorem cell14_meet : iter 139 63179091730 = iter 139 568611825569 := by
  decide +kernel
/-- Cell 16 at j = 3347: u = 27811 + 3347*131072 = 438725795, B = 252706058002, arrivals 176/176. -/
theorem cell16_arrivals :
    iter 176 252706058002 = 1 ∧ iter 176 2274354522017 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252706058002 ↔ P 2274354522017 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 107, value 125. -/
theorem cell16_meet : iter 107 252706058002 = iter 107 2274354522017 := by
  decide +kernel
/-- Cell 17 at j = 3347: u = 224419 + 3347*262144 = 877620387, B = 505509342994, arrivals 196/169. -/
theorem cell17_arrivals :
    iter 196 505509342994 = 1 ∧ iter 169 4549584086945 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 505509342994 ↔ P 4549584086945 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 505509342994 ≠ iter k 4549584086945 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3347: u = 93347 + 3347*524288 = 1754885283, B = 1010813923090, arrivals 178/186. -/
theorem cell18_arrivals :
    iter 178 1010813923090 = 1 ∧ iter 186 9097325307809 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1010813923090 ↔ P 9097325307809 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 185, value 2. -/
theorem cell18_meet : iter 185 1010813923090 = iter 185 9097325307809 := by
  decide +kernel
/-- Cell 28 at j = 3347: u = 409824419 + 3347*452984832 = 1516550057123, B = 873532832902930, arrivals 175/191. -/
theorem cell28_arrivals :
    iter 175 873532832902930 = 1 ∧ iter 191 7861795496126369 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 873532832902930 ↔ P 7861795496126369 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 190, value 2. -/
theorem cell28_meet : iter 190 873532832902930 = iter 190 7861795496126369 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3347: [1, 3, 10, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7712146 ≠ iter k 69409313 ∧
    iter k 30852370 ≠ iter k 277671329 ∧
    iter k 3948375826 ≠ iter k 35535382433 ∧
    iter k 15797350162 ≠ iter k 142176151457 ∧
    iter k 505509342994 ≠ iter k 4549584086945 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3347
