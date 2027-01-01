set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3969.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3969, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3969 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3969.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3969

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










/-- Cell 0 at j = 3969: u = 0 + 3969*2 = 7938, B = 4572370, arrivals 89/165. -/
theorem cell0_arrivals :
    iter 89 4572370 = 1 ∧ iter 165 41151329 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4572370 ↔ P 41151329 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 164, value 2. -/
theorem cell0_meet : iter 164 4572370 = iter 164 41151329 := by
  decide +kernel
/-- Cell 1 at j = 3969: u = 1 + 3969*4 = 15877, B = 9145234, arrivals 58/120. -/
theorem cell1_arrivals :
    iter 58 9145234 = 1 ∧ iter 120 82307105 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9145234 ↔ P 82307105 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 119, value 2. -/
theorem cell1_meet : iter 119 9145234 = iter 119 82307105 := by
  decide +kernel
/-- Cell 2 at j = 3969: u = 7 + 3969*8 = 31759, B = 18293266, arrivals 148/59. -/
theorem cell2_arrivals :
    iter 148 18293266 = 1 ∧ iter 59 164639393 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18293266 ↔ P 164639393 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18293266 ≠ iter k 164639393 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3969: u = 11 + 3969*16 = 63515, B = 36584722, arrivals 130/122. -/
theorem cell3_arrivals :
    iter 130 36584722 = 1 ∧ iter 122 329262497 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36584722 ↔ P 329262497 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 129, value 2. -/
theorem cell3_meet : iter 129 36584722 = iter 129 329262497 := by
  decide +kernel
/-- Cell 4 at j = 3969: u = 19 + 3969*32 = 127027, B = 73167634, arrivals 169/131. -/
theorem cell4_arrivals :
    iter 169 73167634 = 1 ∧ iter 131 658508705 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73167634 ↔ P 658508705 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 168, value 2. -/
theorem cell4_meet : iter 168 73167634 = iter 168 658508705 := by
  decide +kernel
/-- Cell 5 at j = 3969: u = 3 + 3969*64 = 254019, B = 146315026, arrivals 94/151. -/
theorem cell5_arrivals :
    iter 94 146315026 = 1 ∧ iter 151 1316835233 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146315026 ↔ P 1316835233 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 146315026 ≠ iter k 1316835233 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3969: u = 99 + 3969*128 = 508131, B = 292683538, arrivals 95/171. -/
theorem cell6_arrivals :
    iter 95 292683538 = 1 ∧ iter 171 2634151841 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292683538 ↔ P 2634151841 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 170, value 2. -/
theorem cell6_meet : iter 170 292683538 = iter 170 2634151841 := by
  decide +kernel
/-- Cell 7 at j = 3969: u = 35 + 3969*256 = 1016099, B = 585273106, arrivals 237/237. -/
theorem cell7_arrivals :
    iter 237 585273106 = 1 ∧ iter 237 5267457953 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 585273106 ↔ P 5267457953 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 87890096. -/
theorem cell7_meet : iter 17 585273106 = iter 17 5267457953 := by
  decide +kernel
/-- Cell 8 at j = 3969: u = 419 + 3969*512 = 2032547, B = 1170747154, arrivals 100/100. -/
theorem cell8_arrivals :
    iter 100 1170747154 = 1 ∧ iter 100 10536724385 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1170747154 ↔ P 10536724385 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 500647493. -/
theorem cell8_meet : iter 25 1170747154 = iter 25 10536724385 := by
  decide +kernel
/-- Cell 9 at j = 3969: u = 675 + 3969*1024 = 4064931, B = 2341400338, arrivals 239/239. -/
theorem cell9_arrivals :
    iter 239 2341400338 = 1 ∧ iter 239 21072603041 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2341400338 ↔ P 21072603041 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 30, value 31289213. -/
theorem cell9_meet : iter 30 2341400338 = iter 30 21072603041 := by
  decide +kernel
/-- Cell 10 at j = 3969: u = 163 + 3969*2048 = 8128675, B = 4682116882, arrivals 129/183. -/
theorem cell10_arrivals :
    iter 129 4682116882 = 1 ∧ iter 183 42139051937 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4682116882 ↔ P 42139051937 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 182, value 2. -/
theorem cell10_meet : iter 182 4682116882 = iter 182 42139051937 := by
  decide +kernel
/-- Cell 11 at j = 3969: u = 1187 + 3969*4096 = 16258211, B = 9364729618, arrivals 138/157. -/
theorem cell11_arrivals :
    iter 138 9364729618 = 1 ∧ iter 157 84282566561 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9364729618 ↔ P 84282566561 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9364729618 ≠ iter k 84282566561 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3969: u = 7331 + 3969*8192 = 32521379, B = 18732314386, arrivals 196/185. -/
theorem cell12_arrivals :
    iter 196 18732314386 = 1 ∧ iter 185 168590829473 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18732314386 ↔ P 168590829473 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18732314386 ≠ iter k 168590829473 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3969: u = 3235 + 3969*16384 = 65031331, B = 37458046738, arrivals 186/197. -/
theorem cell13_arrivals :
    iter 186 37458046738 = 1 ∧ iter 197 337122420641 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37458046738 ↔ P 337122420641 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 37458046738 ≠ iter k 337122420641 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3969: u = 11427 + 3969*32768 = 130067619, B = 74918948626, arrivals 168/171. -/
theorem cell14_arrivals :
    iter 168 74918948626 = 1 ∧ iter 171 674270537633 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74918948626 ↔ P 674270537633 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 74918948626 ≠ iter k 674270537633 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3969: u = 27811 + 3969*131072 = 520252579, B = 299665485586, arrivals 189/200. -/
theorem cell16_arrivals :
    iter 189 299665485586 = 1 ∧ iter 200 2696989370273 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299665485586 ↔ P 2696989370273 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 299665485586 ≠ iter k 2696989370273 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3969: u = 224419 + 3969*262144 = 1040673955, B = 599428198162, arrivals 171/171. -/
theorem cell17_arrivals :
    iter 171 599428198162 = 1 ∧ iter 171 5394853783457 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 599428198162 ↔ P 5394853783457 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 56, value 21145115. -/
theorem cell17_meet : iter 56 599428198162 = iter 56 5394853783457 := by
  decide +kernel
/-- Cell 18 at j = 3969: u = 93347 + 3969*524288 = 2080992419, B = 1198651633426, arrivals 202/248. -/
theorem cell18_arrivals :
    iter 202 1198651633426 = 1 ∧ iter 248 10787864700833 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1198651633426 ↔ P 10787864700833 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 247, value 2. -/
theorem cell18_meet : iter 247 1198651633426 = iter 247 10787864700833 := by
  decide +kernel
/-- Cell 28 at j = 3969: u = 409824419 + 3969*452984832 = 1798306622627, B = 1035824614633234, arrivals 245/245. -/
theorem cell28_arrivals :
    iter 245 1035824614633234 = 1 ∧ iter 245 9322421531699105 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1035824614633234 ↔ P 9322421531699105 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 58, value 3044933741. -/
theorem cell28_meet : iter 58 1035824614633234 = iter 58 9322421531699105 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3969: [2, 5, 11, 12, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18293266 ≠ iter k 164639393 ∧
    iter k 146315026 ≠ iter k 1316835233 ∧
    iter k 9364729618 ≠ iter k 84282566561 ∧
    iter k 18732314386 ≠ iter k 168590829473 ∧
    iter k 37458046738 ≠ iter k 337122420641 ∧
    iter k 74918948626 ≠ iter k 674270537633 ∧
    iter k 299665485586 ≠ iter k 2696989370273 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3969
