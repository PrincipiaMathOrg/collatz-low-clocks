set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1156.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1156, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1156 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1156.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1156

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










/-- Cell 0 at j = 1156: u = 0 + 1156*2 = 2312, B = 1331794, arrivals 122/103. -/
theorem cell0_arrivals :
    iter 122 1331794 = 1 ∧ iter 103 11986145 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1331794 ↔ P 11986145 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1331794 ≠ iter k 11986145 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1156: u = 1 + 1156*4 = 4625, B = 2664082, arrivals 96/96. -/
theorem cell1_arrivals :
    iter 96 2664082 = 1 ∧ iter 96 23976737 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2664082 ↔ P 23976737 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 90, value 20. -/
theorem cell1_meet : iter 90 2664082 = iter 90 23976737 := by
  decide +kernel
/-- Cell 2 at j = 1156: u = 7 + 1156*8 = 9255, B = 5330962, arrivals 97/97. -/
theorem cell2_arrivals :
    iter 97 5330962 = 1 ∧ iter 97 47978657 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5330962 ↔ P 47978657 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 52, value 335. -/
theorem cell2_meet : iter 52 5330962 = iter 52 47978657 := by
  decide +kernel
/-- Cell 3 at j = 1156: u = 11 + 1156*16 = 18507, B = 10660114, arrivals 171/98. -/
theorem cell3_arrivals :
    iter 171 10660114 = 1 ∧ iter 98 95941025 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10660114 ↔ P 95941025 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10660114 ≠ iter k 95941025 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1156: u = 19 + 1156*32 = 37011, B = 21318418, arrivals 83/99. -/
theorem cell4_arrivals :
    iter 83 21318418 = 1 ∧ iter 99 191865761 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21318418 ↔ P 191865761 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 98, value 2. -/
theorem cell4_meet : iter 98 21318418 = iter 98 191865761 := by
  decide +kernel
/-- Cell 5 at j = 1156: u = 3 + 1156*64 = 73987, B = 42616594, arrivals 168/146. -/
theorem cell5_arrivals :
    iter 168 42616594 = 1 ∧ iter 146 383549345 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42616594 ↔ P 383549345 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 167, value 2. -/
theorem cell5_meet : iter 167 42616594 = iter 167 383549345 := by
  decide +kernel
/-- Cell 6 at j = 1156: u = 99 + 1156*128 = 148067, B = 85286674, arrivals 101/147. -/
theorem cell6_arrivals :
    iter 101 85286674 = 1 ∧ iter 147 767580065 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85286674 ↔ P 767580065 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 146, value 2. -/
theorem cell6_meet : iter 146 85286674 = iter 146 767580065 := by
  decide +kernel
/-- Cell 7 at j = 1156: u = 35 + 1156*256 = 295971, B = 170479378, arrivals 148/148. -/
theorem cell7_arrivals :
    iter 148 170479378 = 1 ∧ iter 148 1534314401 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170479378 ↔ P 1534314401 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 17067188. -/
theorem cell7_meet : iter 16 170479378 = iter 16 1534314401 := by
  decide +kernel
/-- Cell 8 at j = 1156: u = 419 + 1156*512 = 592291, B = 341159698, arrivals 195/195. -/
theorem cell8_arrivals :
    iter 195 341159698 = 1 ∧ iter 195 3070437281 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 341159698 ↔ P 3070437281 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 57, value 4386602. -/
theorem cell8_meet : iter 57 341159698 = iter 57 3070437281 := by
  decide +kernel
/-- Cell 9 at j = 1156: u = 675 + 1156*1024 = 1184419, B = 682225426, arrivals 150/150. -/
theorem cell9_arrivals :
    iter 150 682225426 = 1 ∧ iter 150 6140028833 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 682225426 ↔ P 6140028833 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 45, value 5476313. -/
theorem cell9_meet : iter 45 682225426 = iter 45 6140028833 := by
  decide +kernel
/-- Cell 10 at j = 1156: u = 163 + 1156*2048 = 2367651, B = 1363767058, arrivals 151/159. -/
theorem cell10_arrivals :
    iter 151 1363767058 = 1 ∧ iter 159 12273903521 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1363767058 ↔ P 12273903521 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 158, value 2. -/
theorem cell10_meet : iter 158 1363767058 = iter 158 12273903521 := by
  decide +kernel
/-- Cell 11 at j = 1156: u = 1187 + 1156*4096 = 4736163, B = 2728029970, arrivals 106/106. -/
theorem cell11_arrivals :
    iter 106 2728029970 = 1 ∧ iter 106 24552269729 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2728029970 ↔ P 24552269729 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 40, value 8651162. -/
theorem cell11_meet : iter 40 2728029970 = iter 40 24552269729 := by
  decide +kernel
/-- Cell 12 at j = 1156: u = 7331 + 1156*8192 = 9477283, B = 5458915090, arrivals 107/161. -/
theorem cell12_arrivals :
    iter 107 5458915090 = 1 ∧ iter 161 49130235809 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5458915090 ↔ P 49130235809 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 160, value 2. -/
theorem cell12_meet : iter 160 5458915090 = iter 160 49130235809 := by
  decide +kernel
/-- Cell 13 at j = 1156: u = 3235 + 1156*16384 = 18943139, B = 10911248146, arrivals 265/154. -/
theorem cell13_arrivals :
    iter 265 10911248146 = 1 ∧ iter 154 98201233313 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10911248146 ↔ P 98201233313 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 10911248146 ≠ iter k 98201233313 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1156: u = 11427 + 1156*32768 = 37891235, B = 21825351442, arrivals 155/193. -/
theorem cell14_arrivals :
    iter 155 21825351442 = 1 ∧ iter 193 196428162977 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21825351442 ↔ P 196428162977 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 192, value 2. -/
theorem cell14_meet : iter 192 21825351442 = iter 192 196428162977 := by
  decide +kernel
/-- Cell 16 at j = 1156: u = 27811 + 1156*131072 = 151547043, B = 87291096850, arrivals 111/111. -/
theorem cell16_arrivals :
    iter 111 87291096850 = 1 ∧ iter 111 785619871649 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87291096850 ↔ P 785619871649 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 36, value 492121901. -/
theorem cell16_meet : iter 36 87291096850 = iter 36 785619871649 := by
  decide +kernel
/-- Cell 17 at j = 1156: u = 224419 + 1156*262144 = 303262883, B = 174679420690, arrivals 112/212. -/
theorem cell17_arrivals :
    iter 112 174679420690 = 1 ∧ iter 212 1572114786209 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174679420690 ↔ P 1572114786209 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 211, value 2. -/
theorem cell17_meet : iter 211 174679420690 = iter 211 1572114786209 := by
  decide +kernel
/-- Cell 18 at j = 1156: u = 93347 + 1156*524288 = 606170275, B = 349154078482, arrivals 167/159. -/
theorem cell18_arrivals :
    iter 167 349154078482 = 1 ∧ iter 159 3142386706337 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 349154078482 ↔ P 3142386706337 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 166, value 2. -/
theorem cell18_meet : iter 166 349154078482 = iter 166 3142386706337 := by
  decide +kernel
/-- Cell 28 at j = 1156: u = 409824419 + 1156*452984832 = 524060290211, B = 301858727161618, arrivals 186/186. -/
theorem cell28_arrivals :
    iter 186 301858727161618 = 1 ∧ iter 186 2716728544454561 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301858727161618 ↔ P 2716728544454561 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 114, value 845147. -/
theorem cell28_meet : iter 114 301858727161618 = iter 114 2716728544454561 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 1156: [0, 3, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1331794 ≠ iter k 11986145 ∧
    iter k 10660114 ≠ iter k 95941025 ∧
    iter k 10911248146 ≠ iter k 98201233313 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1156
