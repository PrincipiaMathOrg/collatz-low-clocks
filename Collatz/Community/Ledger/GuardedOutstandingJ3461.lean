set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3461.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3461, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3461 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3461.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3461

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










/-- Cell 0 at j = 3461: u = 0 + 3461*2 = 6922, B = 3987154, arrivals 141/141. -/
theorem cell0_arrivals :
    iter 141 3987154 = 1 ∧ iter 141 35884385 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3987154 ↔ P 35884385 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 81, value 182. -/
theorem cell0_meet : iter 81 3987154 = iter 81 35884385 := by
  decide +kernel
/-- Cell 1 at j = 3461: u = 1 + 3461*4 = 13845, B = 7974802, arrivals 115/96. -/
theorem cell1_arrivals :
    iter 115 7974802 = 1 ∧ iter 96 71773217 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7974802 ↔ P 71773217 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7974802 ≠ iter k 71773217 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3461: u = 7 + 3461*8 = 27695, B = 15952402, arrivals 151/170. -/
theorem cell2_arrivals :
    iter 151 15952402 = 1 ∧ iter 170 143571617 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15952402 ↔ P 143571617 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15952402 ≠ iter k 143571617 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3461: u = 11 + 3461*16 = 55387, B = 31902994, arrivals 152/106. -/
theorem cell3_arrivals :
    iter 152 31902994 = 1 ∧ iter 106 287126945 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31902994 ↔ P 287126945 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 151, value 2. -/
theorem cell3_meet : iter 151 31902994 = iter 151 287126945 := by
  decide +kernel
/-- Cell 4 at j = 3461: u = 19 + 3461*32 = 110771, B = 63804178, arrivals 107/83. -/
theorem cell4_arrivals :
    iter 107 63804178 = 1 ∧ iter 83 574237601 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63804178 ↔ P 574237601 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 106, value 2. -/
theorem cell4_meet : iter 106 63804178 = iter 106 574237601 := by
  decide +kernel
/-- Cell 5 at j = 3461: u = 3 + 3461*64 = 221507, B = 127588114, arrivals 108/257. -/
theorem cell5_arrivals :
    iter 108 127588114 = 1 ∧ iter 257 1148293025 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127588114 ↔ P 1148293025 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 127588114 ≠ iter k 1148293025 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3461: u = 99 + 3461*128 = 443107, B = 255229714, arrivals 174/147. -/
theorem cell6_arrivals :
    iter 174 255229714 = 1 ∧ iter 147 2297067425 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255229714 ↔ P 2297067425 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 255229714 ≠ iter k 2297067425 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3461: u = 35 + 3461*256 = 886051, B = 510365458, arrivals 121/121. -/
theorem cell7_arrivals :
    iter 121 510365458 = 1 ∧ iter 121 4593289121 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 510365458 ↔ P 4593289121 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 38, value 6473909. -/
theorem cell7_meet : iter 38 510365458 = iter 38 4593289121 := by
  decide +kernel
/-- Cell 8 at j = 3461: u = 419 + 3461*512 = 1772451, B = 1020931858, arrivals 111/111. -/
theorem cell8_arrivals :
    iter 111 1020931858 = 1 ∧ iter 111 9188386721 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1020931858 ↔ P 9188386721 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 29, value 9095456. -/
theorem cell8_meet : iter 29 1020931858 = iter 29 9188386721 := by
  decide +kernel
/-- Cell 9 at j = 3461: u = 675 + 3461*1024 = 3544739, B = 2041769746, arrivals 158/112. -/
theorem cell9_arrivals :
    iter 158 2041769746 = 1 ∧ iter 112 18375927713 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2041769746 ↔ P 18375927713 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 157, value 2. -/
theorem cell9_meet : iter 157 2041769746 = iter 157 18375927713 := by
  decide +kernel
/-- Cell 10 at j = 3461: u = 163 + 3461*2048 = 7088291, B = 4082855698, arrivals 151/235. -/
theorem cell10_arrivals :
    iter 151 4082855698 = 1 ∧ iter 235 36745701281 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4082855698 ↔ P 36745701281 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 234, value 2. -/
theorem cell10_meet : iter 234 4082855698 = iter 234 36745701281 := by
  decide +kernel
/-- Cell 11 at j = 3461: u = 1187 + 3461*4096 = 14177443, B = 8166207250, arrivals 347/125. -/
theorem cell11_arrivals :
    iter 347 8166207250 = 1 ∧ iter 125 73495865249 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8166207250 ↔ P 73495865249 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 346, value 2. -/
theorem cell11_meet : iter 346 8166207250 = iter 346 73495865249 := by
  decide +kernel
/-- Cell 12 at j = 3461: u = 7331 + 3461*8192 = 28359843, B = 16335269650, arrivals 180/175. -/
theorem cell12_arrivals :
    iter 180 16335269650 = 1 ∧ iter 175 147017426849 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16335269650 ↔ P 147017426849 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16335269650 ≠ iter k 147017426849 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3461: u = 3235 + 3461*16384 = 56708259, B = 32663957266, arrivals 176/238. -/
theorem cell13_arrivals :
    iter 176 32663957266 = 1 ∧ iter 238 293975615393 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32663957266 ↔ P 293975615393 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 237, value 2. -/
theorem cell13_meet : iter 237 32663957266 = iter 237 293975615393 := by
  decide +kernel
/-- Cell 14 at j = 3461: u = 11427 + 3461*32768 = 113421475, B = 65330769682, arrivals 177/177. -/
theorem cell14_arrivals :
    iter 177 65330769682 = 1 ∧ iter 177 587976927137 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65330769682 ↔ P 587976927137 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 36, value 122771981. -/
theorem cell14_meet : iter 36 65330769682 = iter 36 587976927137 := by
  decide +kernel
/-- Cell 16 at j = 3461: u = 27811 + 3461*131072 = 453668003, B = 261312769810, arrivals 176/176. -/
theorem cell16_arrivals :
    iter 176 261312769810 = 1 ∧ iter 176 2351814928289 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261312769810 ↔ P 2351814928289 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 58, value 6913451. -/
theorem cell16_meet : iter 58 261312769810 = iter 58 2351814928289 := by
  decide +kernel
/-- Cell 17 at j = 3461: u = 224419 + 3461*262144 = 907504803, B = 522722766610, arrivals 120/180. -/
theorem cell17_arrivals :
    iter 120 522722766610 = 1 ∧ iter 180 4704504899489 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 522722766610 ↔ P 4704504899489 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 179, value 2. -/
theorem cell17_meet : iter 179 522722766610 = iter 179 4704504899489 := by
  decide +kernel
/-- Cell 18 at j = 3461: u = 93347 + 3461*524288 = 1814654115, B = 1045240770322, arrivals 132/129. -/
theorem cell18_arrivals :
    iter 132 1045240770322 = 1 ∧ iter 129 9407166932897 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1045240770322 ↔ P 9407166932897 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1045240770322 ≠ iter k 9407166932897 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3461: u = 409824419 + 3461*452984832 = 1568190327971, B = 903277628911378, arrivals 229/229. -/
theorem cell28_arrivals :
    iter 229 903277628911378 = 1 ∧ iter 229 8129498660202401 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 903277628911378 ↔ P 8129498660202401 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 55, value 2360262746. -/
theorem cell28_meet : iter 55 903277628911378 = iter 55 8129498660202401 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3461: [1, 2, 5, 6, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7974802 ≠ iter k 71773217 ∧
    iter k 15952402 ≠ iter k 143571617 ∧
    iter k 127588114 ≠ iter k 1148293025 ∧
    iter k 255229714 ≠ iter k 2297067425 ∧
    iter k 16335269650 ≠ iter k 147017426849 ∧
    iter k 1045240770322 ≠ iter k 9407166932897 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3461
