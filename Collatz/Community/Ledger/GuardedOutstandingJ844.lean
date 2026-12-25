set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 844.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 844, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 844 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 844.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ844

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










/-- Cell 0 at j = 844: u = 0 + 844*2 = 1688, B = 972370, arrivals 120/115. -/
theorem cell0_arrivals :
    iter 120 972370 = 1 ∧ iter 115 8751329 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 972370 ↔ P 8751329 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 972370 ≠ iter k 8751329 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 844: u = 1 + 844*4 = 3377, B = 1945234, arrivals 121/113. -/
theorem cell1_arrivals :
    iter 121 1945234 = 1 ∧ iter 113 17507105 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1945234 ↔ P 17507105 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 120, value 2. -/
theorem cell1_meet : iter 120 1945234 = iter 120 17507105 := by
  decide +kernel
/-- Cell 2 at j = 844: u = 7 + 844*8 = 6759, B = 3893266, arrivals 133/141. -/
theorem cell2_arrivals :
    iter 133 3893266 = 1 ∧ iter 141 35039393 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3893266 ↔ P 35039393 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 140, value 2. -/
theorem cell2_meet : iter 140 3893266 = iter 140 35039393 := by
  decide +kernel
/-- Cell 3 at j = 844: u = 11 + 844*16 = 13515, B = 7784722, arrivals 142/153. -/
theorem cell3_arrivals :
    iter 142 7784722 = 1 ∧ iter 153 70062497 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7784722 ↔ P 70062497 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 7784722 ≠ iter k 70062497 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 844: u = 19 + 844*32 = 27027, B = 15567634, arrivals 116/116. -/
theorem cell4_arrivals :
    iter 116 15567634 = 1 ∧ iter 116 140108705 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15567634 ↔ P 140108705 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 46, value 20828. -/
theorem cell4_meet : iter 46 15567634 = iter 46 140108705 := by
  decide +kernel
/-- Cell 5 at j = 844: u = 3 + 844*64 = 54019, B = 31115026, arrivals 155/120. -/
theorem cell5_arrivals :
    iter 155 31115026 = 1 ∧ iter 120 280035233 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31115026 ↔ P 280035233 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 31115026 ≠ iter k 280035233 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 844: u = 99 + 844*128 = 108131, B = 62283538, arrivals 210/164. -/
theorem cell6_arrivals :
    iter 210 62283538 = 1 ∧ iter 164 560551841 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62283538 ↔ P 560551841 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 209, value 2. -/
theorem cell6_meet : iter 209 62283538 = iter 209 560551841 := by
  decide +kernel
/-- Cell 7 at j = 844: u = 35 + 844*256 = 216099, B = 124473106, arrivals 165/165. -/
theorem cell7_arrivals :
    iter 165 124473106 = 1 ∧ iter 165 1120257953 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124473106 ↔ P 1120257953 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 12461366. -/
theorem cell7_meet : iter 16 124473106 = iter 16 1120257953 := by
  decide +kernel
/-- Cell 8 at j = 844: u = 419 + 844*512 = 432547, B = 249147154, arrivals 123/82. -/
theorem cell8_arrivals :
    iter 123 249147154 = 1 ∧ iter 82 2242324385 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249147154 ↔ P 2242324385 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 249147154 ≠ iter k 2242324385 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 844: u = 675 + 844*1024 = 864931, B = 498200338, arrivals 213/148. -/
theorem cell9_arrivals :
    iter 213 498200338 = 1 ∧ iter 148 4483803041 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 498200338 ↔ P 4483803041 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 498200338 ≠ iter k 4483803041 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 844: u = 163 + 844*2048 = 1728675, B = 995716882, arrivals 187/141. -/
theorem cell10_arrivals :
    iter 187 995716882 = 1 ∧ iter 141 8961451937 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 995716882 ↔ P 8961451937 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 186, value 2. -/
theorem cell10_meet : iter 186 995716882 = iter 186 8961451937 := by
  decide +kernel
/-- Cell 11 at j = 844: u = 1187 + 844*4096 = 3458211, B = 1991929618, arrivals 169/169. -/
theorem cell11_arrivals :
    iter 169 1991929618 = 1 ∧ iter 169 17927366561 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1991929618 ↔ P 17927366561 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 46, value 296102. -/
theorem cell11_meet : iter 46 1991929618 = iter 46 17927366561 := by
  decide +kernel
/-- Cell 12 at j = 844: u = 7331 + 844*8192 = 6921379, B = 3986714386, arrivals 151/127. -/
theorem cell12_arrivals :
    iter 151 3986714386 = 1 ∧ iter 127 35880429473 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3986714386 ↔ P 35880429473 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 150, value 2. -/
theorem cell12_meet : iter 150 3986714386 = iter 150 35880429473 := by
  decide +kernel
/-- Cell 13 at j = 844: u = 3235 + 844*16384 = 13831331, B = 7966846738, arrivals 171/128. -/
theorem cell13_arrivals :
    iter 171 7966846738 = 1 ∧ iter 128 71701620641 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7966846738 ↔ P 71701620641 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7966846738 ≠ iter k 71701620641 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 844: u = 11427 + 844*32768 = 27667619, B = 15936548626, arrivals 245/218. -/
theorem cell14_arrivals :
    iter 245 15936548626 = 1 ∧ iter 218 143428937633 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15936548626 ↔ P 143428937633 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 15936548626 ≠ iter k 143428937633 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 844: u = 27811 + 844*131072 = 110652579, B = 63735885586, arrivals 166/131. -/
theorem cell16_arrivals :
    iter 166 63735885586 = 1 ∧ iter 131 573622970273 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63735885586 ↔ P 573622970273 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 63735885586 ≠ iter k 573622970273 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 844: u = 224419 + 844*262144 = 221473955, B = 127568998162, arrivals 129/148. -/
theorem cell17_arrivals :
    iter 129 127568998162 = 1 ∧ iter 148 1148120983457 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127568998162 ↔ P 1148120983457 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 127568998162 ≠ iter k 1148120983457 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 844: u = 93347 + 844*524288 = 442592419, B = 254933233426, arrivals 165/165. -/
theorem cell18_arrivals :
    iter 165 254933233426 = 1 ∧ iter 165 2294399100833 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254933233426 ↔ P 2294399100833 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 83, value 77874149. -/
theorem cell18_meet : iter 83 254933233426 = iter 83 2294399100833 := by
  decide +kernel
/-- Cell 28 at j = 844: u = 409824419 + 844*452984832 = 382729022627, B = 220451917033234, arrivals 227/238. -/
theorem cell28_arrivals :
    iter 227 220451917033234 = 1 ∧ iter 238 1984067253299105 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220451917033234 ↔ P 1984067253299105 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 220451917033234 ≠ iter k 1984067253299105 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 844: [0, 3, 5, 8, 9, 13, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 972370 ≠ iter k 8751329 ∧
    iter k 7784722 ≠ iter k 70062497 ∧
    iter k 31115026 ≠ iter k 280035233 ∧
    iter k 249147154 ≠ iter k 2242324385 ∧
    iter k 498200338 ≠ iter k 4483803041 ∧
    iter k 7966846738 ≠ iter k 71701620641 ∧
    iter k 15936548626 ≠ iter k 143428937633 ∧
    iter k 63735885586 ≠ iter k 573622970273 ∧
    iter k 127568998162 ≠ iter k 1148120983457 ∧
    iter k 220451917033234 ≠ iter k 1984067253299105 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ844
