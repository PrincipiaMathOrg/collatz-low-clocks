set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2182.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2182, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2182 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2182.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2182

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










/-- Cell 0 at j = 2182: u = 0 + 2182*2 = 4364, B = 2513746, arrivals 80/218. -/
theorem cell0_arrivals :
    iter 80 2513746 = 1 ∧ iter 218 22623713 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2513746 ↔ P 22623713 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 217, value 2. -/
theorem cell0_meet : iter 217 2513746 = iter 217 22623713 := by
  decide +kernel
/-- Cell 1 at j = 2182: u = 1 + 2182*4 = 8729, B = 5027986, arrivals 116/89. -/
theorem cell1_arrivals :
    iter 116 5027986 = 1 ∧ iter 89 45251873 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5027986 ↔ P 45251873 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5027986 ≠ iter k 45251873 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2182: u = 7 + 2182*8 = 17463, B = 10058770, arrivals 136/117. -/
theorem cell2_arrivals :
    iter 136 10058770 = 1 ∧ iter 117 90528929 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10058770 ↔ P 90528929 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10058770 ≠ iter k 90528929 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2182: u = 11 + 2182*16 = 34923, B = 20115730, arrivals 156/221. -/
theorem cell3_arrivals :
    iter 156 20115730 = 1 ∧ iter 221 181041569 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20115730 ↔ P 181041569 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20115730 ≠ iter k 181041569 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2182: u = 19 + 2182*32 = 69843, B = 40229650, arrivals 157/157. -/
theorem cell4_arrivals :
    iter 157 40229650 = 1 ∧ iter 157 362066849 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40229650 ↔ P 362066849 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 46, value 53822. -/
theorem cell4_meet : iter 46 40229650 = iter 46 362066849 := by
  decide +kernel
/-- Cell 5 at j = 2182: u = 3 + 2182*64 = 139651, B = 80439058, arrivals 112/82. -/
theorem cell5_arrivals :
    iter 112 80439058 = 1 ∧ iter 82 723951521 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80439058 ↔ P 723951521 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 111, value 2. -/
theorem cell5_meet : iter 111 80439058 = iter 111 723951521 := by
  decide +kernel
/-- Cell 6 at j = 2182: u = 99 + 2182*128 = 279395, B = 160931602, arrivals 113/167. -/
theorem cell6_arrivals :
    iter 113 160931602 = 1 ∧ iter 167 1448384417 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160931602 ↔ P 1448384417 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 166, value 2. -/
theorem cell6_meet : iter 166 160931602 = iter 166 1448384417 := by
  decide +kernel
/-- Cell 7 at j = 2182: u = 35 + 2182*256 = 558627, B = 321769234, arrivals 87/141. -/
theorem cell7_arrivals :
    iter 87 321769234 = 1 ∧ iter 141 2895923105 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 321769234 ↔ P 2895923105 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 140, value 2. -/
theorem cell7_meet : iter 140 321769234 = iter 140 2895923105 := by
  decide +kernel
/-- Cell 8 at j = 2182: u = 419 + 2182*512 = 1117603, B = 643739410, arrivals 142/142. -/
theorem cell8_arrivals :
    iter 142 643739410 = 1 ∧ iter 142 5793654689 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 643739410 ↔ P 5793654689 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 51, value 80741. -/
theorem cell8_meet : iter 51 643739410 = iter 51 5793654689 := by
  decide +kernel
/-- Cell 9 at j = 2182: u = 675 + 2182*1024 = 2235043, B = 1287384850, arrivals 151/246. -/
theorem cell9_arrivals :
    iter 151 1287384850 = 1 ∧ iter 246 11586463649 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1287384850 ↔ P 11586463649 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1287384850 ≠ iter k 11586463649 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2182: u = 163 + 2182*2048 = 4468899, B = 2574085906, arrivals 163/163. -/
theorem cell10_arrivals :
    iter 163 2574085906 = 1 ∧ iter 163 23166773153 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2574085906 ↔ P 23166773153 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 47, value 5165633. -/
theorem cell10_meet : iter 47 2574085906 = iter 47 23166773153 := by
  decide +kernel
/-- Cell 11 at j = 2182: u = 1187 + 2182*4096 = 8938659, B = 5148667666, arrivals 164/102. -/
theorem cell11_arrivals :
    iter 164 5148667666 = 1 ∧ iter 102 46338008993 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5148667666 ↔ P 46338008993 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 163, value 2. -/
theorem cell11_meet : iter 163 5148667666 = iter 163 46338008993 := by
  decide +kernel
/-- Cell 12 at j = 2182: u = 7331 + 2182*8192 = 17882275, B = 10300190482, arrivals 146/127. -/
theorem cell12_arrivals :
    iter 146 10300190482 = 1 ∧ iter 127 92701714337 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10300190482 ↔ P 92701714337 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10300190482 ≠ iter k 92701714337 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2182: u = 3235 + 2182*16384 = 35753123, B = 20593798930, arrivals 212/277. -/
theorem cell13_arrivals :
    iter 212 20593798930 = 1 ∧ iter 277 185344190369 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20593798930 ↔ P 185344190369 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 20593798930 ≠ iter k 185344190369 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2182: u = 11427 + 2182*32768 = 71511203, B = 41190453010, arrivals 194/175. -/
theorem cell14_arrivals :
    iter 194 41190453010 = 1 ∧ iter 175 370714077089 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41190453010 ↔ P 370714077089 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 41190453010 ≠ iter k 370714077089 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2182: u = 27811 + 2182*131072 = 286026915, B = 164751503122, arrivals 196/93. -/
theorem cell16_arrivals :
    iter 196 164751503122 = 1 ∧ iter 93 1482763528097 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164751503122 ↔ P 1482763528097 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 164751503122 ≠ iter k 1482763528097 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2182: u = 224419 + 2182*262144 = 572222627, B = 329600233234, arrivals 121/132. -/
theorem cell17_arrivals :
    iter 121 329600233234 = 1 ∧ iter 132 2966402099105 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 329600233234 ↔ P 2966402099105 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 329600233234 ≠ iter k 2966402099105 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2182: u = 93347 + 2182*524288 = 1144089763, B = 658995703570, arrivals 217/206. -/
theorem cell18_arrivals :
    iter 217 658995703570 = 1 ∧ iter 206 5930961332129 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 658995703570 ↔ P 5930961332129 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 658995703570 ≠ iter k 5930961332129 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2182: u = 409824419 + 2182*452984832 = 988822727843, B = 569561891237650, arrivals 165/165. -/
theorem cell28_arrivals :
    iter 165 569561891237650 = 1 ∧ iter 165 5126057021138849 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 569561891237650 ↔ P 5126057021138849 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 83, value 79553441. -/
theorem cell28_meet : iter 83 569561891237650 = iter 83 5126057021138849 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 2182: [1, 2, 3, 9, 12, 13, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5027986 ≠ iter k 45251873 ∧
    iter k 10058770 ≠ iter k 90528929 ∧
    iter k 20115730 ≠ iter k 181041569 ∧
    iter k 1287384850 ≠ iter k 11586463649 ∧
    iter k 10300190482 ≠ iter k 92701714337 ∧
    iter k 20593798930 ≠ iter k 185344190369 ∧
    iter k 41190453010 ≠ iter k 370714077089 ∧
    iter k 164751503122 ≠ iter k 1482763528097 ∧
    iter k 329600233234 ≠ iter k 2966402099105 ∧
    iter k 658995703570 ≠ iter k 5930961332129 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2182
