set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1683.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1683, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1683 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1683.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1683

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










/-- Cell 0 at j = 1683: u = 0 + 1683*2 = 3366, B = 1938898, arrivals 102/102. -/
theorem cell0_arrivals :
    iter 102 1938898 = 1 ∧ iter 102 17450081 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1938898 ↔ P 17450081 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 65, value 2630. -/
theorem cell0_meet : iter 65 1938898 = iter 65 17450081 := by
  decide +kernel
/-- Cell 1 at j = 1683: u = 1 + 1683*4 = 6733, B = 3878290, arrivals 114/114. -/
theorem cell1_arrivals :
    iter 114 3878290 = 1 ∧ iter 114 34904609 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3878290 ↔ P 34904609 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 28, value 69104. -/
theorem cell1_meet : iter 28 3878290 = iter 28 34904609 := by
  decide +kernel
/-- Cell 2 at j = 1683: u = 7 + 1683*8 = 13471, B = 7759378, arrivals 180/207. -/
theorem cell2_arrivals :
    iter 180 7759378 = 1 ∧ iter 207 69834401 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7759378 ↔ P 69834401 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7759378 ≠ iter k 69834401 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1683: u = 11 + 1683*16 = 26939, B = 15516946, arrivals 135/135. -/
theorem cell3_arrivals :
    iter 135 15516946 = 1 ∧ iter 135 139652513 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15516946 ↔ P 139652513 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 30, value 1866242. -/
theorem cell3_meet : iter 30 15516946 = iter 30 139652513 := by
  decide +kernel
/-- Cell 4 at j = 1683: u = 19 + 1683*32 = 53875, B = 31032082, arrivals 136/106. -/
theorem cell4_arrivals :
    iter 136 31032082 = 1 ∧ iter 106 279288737 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31032082 ↔ P 279288737 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 135, value 2. -/
theorem cell4_meet : iter 135 31032082 = iter 135 279288737 := by
  decide +kernel
/-- Cell 5 at j = 1683: u = 3 + 1683*64 = 107715, B = 62043922, arrivals 156/126. -/
theorem cell5_arrivals :
    iter 156 62043922 = 1 ∧ iter 126 558395297 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62043922 ↔ P 558395297 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 155, value 2. -/
theorem cell5_meet : iter 155 62043922 = iter 155 558395297 := by
  decide +kernel
/-- Cell 6 at j = 1683: u = 99 + 1683*128 = 215523, B = 124141330, arrivals 73/192. -/
theorem cell6_arrivals :
    iter 73 124141330 = 1 ∧ iter 192 1117271969 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124141330 ↔ P 1117271969 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 124141330 ≠ iter k 1117271969 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1683: u = 35 + 1683*256 = 430883, B = 248188690, arrivals 185/185. -/
theorem cell7_arrivals :
    iter 185 248188690 = 1 ∧ iter 185 2233698209 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248188690 ↔ P 2233698209 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 83858267. -/
theorem cell7_meet : iter 19 248188690 = iter 19 2233698209 := by
  decide +kernel
/-- Cell 8 at j = 1683: u = 419 + 1683*512 = 862115, B = 496578322, arrivals 194/186. -/
theorem cell8_arrivals :
    iter 194 496578322 = 1 ∧ iter 186 4469204897 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 496578322 ↔ P 4469204897 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 193, value 2. -/
theorem cell8_meet : iter 193 496578322 = iter 193 4469204897 := by
  decide +kernel
/-- Cell 9 at j = 1683: u = 675 + 1683*1024 = 1724067, B = 993062674, arrivals 141/111. -/
theorem cell9_arrivals :
    iter 141 993062674 = 1 ∧ iter 111 8937564065 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 993062674 ↔ P 8937564065 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 140, value 2. -/
theorem cell9_meet : iter 140 993062674 = iter 140 8937564065 := by
  decide +kernel
/-- Cell 10 at j = 1683: u = 163 + 1683*2048 = 3446947, B = 1985441554, arrivals 272/188. -/
theorem cell10_arrivals :
    iter 272 1985441554 = 1 ∧ iter 188 17868973985 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1985441554 ↔ P 17868973985 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 271, value 2. -/
theorem cell10_meet : iter 271 1985441554 = iter 271 17868973985 := by
  decide +kernel
/-- Cell 11 at j = 1683: u = 1187 + 1683*4096 = 6894755, B = 3971378962, arrivals 235/235. -/
theorem cell11_arrivals :
    iter 235 3971378962 = 1 ∧ iter 235 35742410657 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3971378962 ↔ P 35742410657 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 34, value 3316961. -/
theorem cell11_meet : iter 34 3971378962 = iter 34 35742410657 := by
  decide +kernel
/-- Cell 12 at j = 1683: u = 7331 + 1683*8192 = 13794467, B = 7945613074, arrivals 190/160. -/
theorem cell12_arrivals :
    iter 190 7945613074 = 1 ∧ iter 160 71510517665 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7945613074 ↔ P 71510517665 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 189, value 2. -/
theorem cell12_meet : iter 189 7945613074 = iter 189 71510517665 := by
  decide +kernel
/-- Cell 13 at j = 1683: u = 3235 + 1683*16384 = 27577507, B = 15884644114, arrivals 145/283. -/
theorem cell13_arrivals :
    iter 145 15884644114 = 1 ∧ iter 283 142961797025 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15884644114 ↔ P 142961797025 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 282, value 2. -/
theorem cell13_meet : iter 282 15884644114 = iter 282 142961797025 := by
  decide +kernel
/-- Cell 14 at j = 1683: u = 11427 + 1683*32768 = 55159971, B = 31772143378, arrivals 219/116. -/
theorem cell14_arrivals :
    iter 219 31772143378 = 1 ∧ iter 116 285949290401 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31772143378 ↔ P 285949290401 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 31772143378 ≠ iter k 285949290401 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1683: u = 27811 + 1683*131072 = 220621987, B = 127078264594, arrivals 175/148. -/
theorem cell16_arrivals :
    iter 175 127078264594 = 1 ∧ iter 148 1143704381345 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127078264594 ↔ P 1143704381345 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 127078264594 ≠ iter k 1143704381345 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1683: u = 224419 + 1683*262144 = 441412771, B = 254253756178, arrivals 130/222. -/
theorem cell17_arrivals :
    iter 130 254253756178 = 1 ∧ iter 222 2288283805601 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254253756178 ↔ P 2288283805601 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 221, value 2. -/
theorem cell17_meet : iter 221 254253756178 = iter 221 2288283805601 := by
  decide +kernel
/-- Cell 18 at j = 1683: u = 93347 + 1683*524288 = 882470051, B = 508302749458, arrivals 93/169. -/
theorem cell18_arrivals :
    iter 93 508302749458 = 1 ∧ iter 169 4574724745121 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 508302749458 ↔ P 4574724745121 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 168, value 2. -/
theorem cell18_meet : iter 168 508302749458 = iter 168 4574724745121 := by
  decide +kernel
/-- Cell 28 at j = 1683: u = 409824419 + 1683*452984832 = 762783296675, B = 439363178884882, arrivals 255/331. -/
theorem cell28_arrivals :
    iter 255 439363178884882 = 1 ∧ iter 331 3954268609963937 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 439363178884882 ↔ P 3954268609963937 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 330, value 2. -/
theorem cell28_meet : iter 330 439363178884882 = iter 330 3954268609963937 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1683: [2, 6, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7759378 ≠ iter k 69834401 ∧
    iter k 124141330 ≠ iter k 1117271969 ∧
    iter k 31772143378 ≠ iter k 285949290401 ∧
    iter k 127078264594 ≠ iter k 1143704381345 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1683
