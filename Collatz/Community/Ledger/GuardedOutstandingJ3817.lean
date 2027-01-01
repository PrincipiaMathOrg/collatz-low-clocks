set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3817.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3817, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3817 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3817.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3817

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










/-- Cell 0 at j = 3817: u = 0 + 3817*2 = 7634, B = 4397266, arrivals 138/138. -/
theorem cell0_arrivals :
    iter 138 4397266 = 1 ∧ iter 138 39575393 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4397266 ↔ P 39575393 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 63, value 884. -/
theorem cell0_meet : iter 63 4397266 = iter 63 39575393 := by
  decide +kernel
/-- Cell 1 at j = 3817: u = 1 + 3817*4 = 15269, B = 8795026, arrivals 139/158. -/
theorem cell1_arrivals :
    iter 139 8795026 = 1 ∧ iter 158 79155233 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8795026 ↔ P 79155233 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8795026 ≠ iter k 79155233 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3817: u = 7 + 3817*8 = 30543, B = 17592850, arrivals 132/159. -/
theorem cell2_arrivals :
    iter 132 17592850 = 1 ∧ iter 159 158335649 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17592850 ↔ P 158335649 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17592850 ≠ iter k 158335649 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3817: u = 11 + 3817*16 = 61083, B = 35183890, arrivals 160/133. -/
theorem cell3_arrivals :
    iter 160 35183890 = 1 ∧ iter 133 316655009 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35183890 ↔ P 316655009 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 35183890 ≠ iter k 316655009 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3817: u = 19 + 3817*32 = 122163, B = 70365970, arrivals 131/131. -/
theorem cell4_arrivals :
    iter 131 70365970 = 1 ∧ iter 131 633293729 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70365970 ↔ P 633293729 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 31, value 1410500. -/
theorem cell4_meet : iter 31 70365970 = iter 31 633293729 := by
  decide +kernel
/-- Cell 5 at j = 3817: u = 3 + 3817*64 = 244291, B = 140711698, arrivals 105/105. -/
theorem cell5_arrivals :
    iter 105 140711698 = 1 ∧ iter 105 1266405281 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140711698 ↔ P 1266405281 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 25, value 60172652. -/
theorem cell5_meet : iter 25 140711698 = iter 25 1266405281 := by
  decide +kernel
/-- Cell 6 at j = 3817: u = 99 + 3817*128 = 488675, B = 281476882, arrivals 125/87. -/
theorem cell6_arrivals :
    iter 125 281476882 = 1 ∧ iter 87 2533291937 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281476882 ↔ P 2533291937 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 124, value 2. -/
theorem cell6_meet : iter 124 281476882 = iter 124 2533291937 := by
  decide +kernel
/-- Cell 7 at j = 3817: u = 35 + 3817*256 = 977187, B = 562859794, arrivals 153/153. -/
theorem cell7_arrivals :
    iter 153 562859794 = 1 ∧ iter 153 5065738145 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 562859794 ↔ P 5065738145 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 84524303. -/
theorem cell7_meet : iter 17 562859794 = iter 17 5065738145 := by
  decide +kernel
/-- Cell 8 at j = 3817: u = 419 + 3817*512 = 1954723, B = 1125920530, arrivals 154/154. -/
theorem cell8_arrivals :
    iter 154 1125920530 = 1 ∧ iter 154 10133284769 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1125920530 ↔ P 10133284769 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 63404543. -/
theorem cell8_meet : iter 20 1125920530 = iter 20 10133284769 := by
  decide +kernel
/-- Cell 9 at j = 3817: u = 675 + 3817*1024 = 3909283, B = 2251747090, arrivals 193/193. -/
theorem cell9_arrivals :
    iter 193 2251747090 = 1 ∧ iter 193 20265723809 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2251747090 ↔ P 20265723809 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 63401897. -/
theorem cell9_meet : iter 21 2251747090 = iter 21 20265723809 := by
  decide +kernel
/-- Cell 10 at j = 3817: u = 163 + 3817*2048 = 7817379, B = 4502810386, arrivals 110/251. -/
theorem cell10_arrivals :
    iter 110 4502810386 = 1 ∧ iter 251 40525293473 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4502810386 ↔ P 40525293473 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4502810386 ≠ iter k 40525293473 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3817: u = 1187 + 3817*4096 = 15635619, B = 9006116626, arrivals 157/149. -/
theorem cell11_arrivals :
    iter 157 9006116626 = 1 ∧ iter 149 81055049633 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9006116626 ↔ P 81055049633 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 156, value 2. -/
theorem cell11_meet : iter 156 9006116626 = iter 156 81055049633 := by
  decide +kernel
/-- Cell 12 at j = 3817: u = 7331 + 3817*8192 = 31276195, B = 18015088402, arrivals 158/215. -/
theorem cell12_arrivals :
    iter 158 18015088402 = 1 ∧ iter 215 162135795617 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18015088402 ↔ P 162135795617 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18015088402 ≠ iter k 162135795617 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3817: u = 3235 + 3817*16384 = 62540963, B = 36023594770, arrivals 94/216. -/
theorem cell13_arrivals :
    iter 94 36023594770 = 1 ∧ iter 216 324212352929 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36023594770 ↔ P 324212352929 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 215, value 2. -/
theorem cell13_meet : iter 215 36023594770 = iter 215 324212352929 := by
  decide +kernel
/-- Cell 14 at j = 3817: u = 11427 + 3817*32768 = 125086883, B = 72050044690, arrivals 217/198. -/
theorem cell14_arrivals :
    iter 217 72050044690 = 1 ∧ iter 198 648450402209 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72050044690 ↔ P 648450402209 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 72050044690 ≠ iter k 648450402209 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3817: u = 27811 + 3817*131072 = 500329635, B = 288189869842, arrivals 219/162. -/
theorem cell16_arrivals :
    iter 219 288189869842 = 1 ∧ iter 162 2593708828577 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288189869842 ↔ P 2593708828577 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 288189869842 ≠ iter k 2593708828577 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3817: u = 224419 + 3817*262144 = 1000828067, B = 576476966674, arrivals 98/163. -/
theorem cell17_arrivals :
    iter 98 576476966674 = 1 ∧ iter 163 5188292700065 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 576476966674 ↔ P 5188292700065 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 576476966674 ≠ iter k 5188292700065 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3817: u = 93347 + 3817*524288 = 2001300643, B = 1152749170450, arrivals 183/305. -/
theorem cell18_arrivals :
    iter 183 1152749170450 = 1 ∧ iter 305 10374742534049 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1152749170450 ↔ P 10374742534049 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 304, value 2. -/
theorem cell18_meet : iter 304 1152749170450 = iter 304 10374742534049 := by
  decide +kernel
/-- Cell 28 at j = 3817: u = 409824419 + 3817*452984832 = 1729452928163, B = 996164886621970, arrivals 169/207. -/
theorem cell28_arrivals :
    iter 169 996164886621970 = 1 ∧ iter 207 8965483979597729 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 996164886621970 ↔ P 8965483979597729 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 206, value 2. -/
theorem cell28_meet : iter 206 996164886621970 = iter 206 8965483979597729 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3817: [1, 2, 3, 10, 12, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8795026 ≠ iter k 79155233 ∧
    iter k 17592850 ≠ iter k 158335649 ∧
    iter k 35183890 ≠ iter k 316655009 ∧
    iter k 4502810386 ≠ iter k 40525293473 ∧
    iter k 18015088402 ≠ iter k 162135795617 ∧
    iter k 72050044690 ≠ iter k 648450402209 ∧
    iter k 288189869842 ≠ iter k 2593708828577 ∧
    iter k 576476966674 ≠ iter k 5188292700065 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3817
