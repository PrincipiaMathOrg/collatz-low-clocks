set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1506.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1506, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1506 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1506.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1506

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










/-- Cell 0 at j = 1506: u = 0 + 1506*2 = 3012, B = 1734994, arrivals 189/246. -/
theorem cell0_arrivals :
    iter 189 1734994 = 1 ∧ iter 246 15614945 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1734994 ↔ P 15614945 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1734994 ≠ iter k 15614945 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1506: u = 1 + 1506*4 = 6025, B = 3470482, arrivals 125/125. -/
theorem cell1_arrivals :
    iter 125 3470482 = 1 ∧ iter 125 31234337 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3470482 ↔ P 31234337 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 38, value 1631. -/
theorem cell1_meet : iter 38 3470482 = iter 38 31234337 := by
  decide +kernel
/-- Cell 2 at j = 1506: u = 7 + 1506*8 = 12055, B = 6943762, arrivals 164/107. -/
theorem cell2_arrivals :
    iter 164 6943762 = 1 ∧ iter 107 62493857 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6943762 ↔ P 62493857 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6943762 ≠ iter k 62493857 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1506: u = 11 + 1506*16 = 24107, B = 13885714, arrivals 138/108. -/
theorem cell3_arrivals :
    iter 138 13885714 = 1 ∧ iter 108 124971425 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13885714 ↔ P 124971425 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 137, value 2. -/
theorem cell3_meet : iter 137 13885714 = iter 137 124971425 := by
  decide +kernel
/-- Cell 4 at j = 1506: u = 19 + 1506*32 = 48211, B = 27769618, arrivals 139/166. -/
theorem cell4_arrivals :
    iter 139 27769618 = 1 ∧ iter 166 249926561 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27769618 ↔ P 249926561 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 27769618 ≠ iter k 249926561 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1506: u = 3 + 1506*64 = 96387, B = 55518994, arrivals 94/110. -/
theorem cell5_arrivals :
    iter 94 55518994 = 1 ∧ iter 110 499670945 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55518994 ↔ P 499670945 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 109, value 2. -/
theorem cell5_meet : iter 109 55518994 = iter 109 499670945 := by
  decide +kernel
/-- Cell 6 at j = 1506: u = 99 + 1506*128 = 192867, B = 111091474, arrivals 149/122. -/
theorem cell6_arrivals :
    iter 149 111091474 = 1 ∧ iter 122 999823265 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111091474 ↔ P 999823265 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 111091474 ≠ iter k 999823265 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1506: u = 35 + 1506*256 = 385571, B = 222088978, arrivals 96/180. -/
theorem cell7_arrivals :
    iter 96 222088978 = 1 ∧ iter 180 1998800801 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222088978 ↔ P 1998800801 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 179, value 2. -/
theorem cell7_meet : iter 179 222088978 = iter 179 1998800801 := by
  decide +kernel
/-- Cell 8 at j = 1506: u = 419 + 1506*512 = 771491, B = 444378898, arrivals 159/113. -/
theorem cell8_arrivals :
    iter 159 444378898 = 1 ∧ iter 113 3999410081 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 444378898 ↔ P 3999410081 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 158, value 2. -/
theorem cell8_meet : iter 158 444378898 = iter 158 3999410081 := by
  decide +kernel
/-- Cell 9 at j = 1506: u = 675 + 1506*1024 = 1542819, B = 888663826, arrivals 98/98. -/
theorem cell9_arrivals :
    iter 98 888663826 = 1 ∧ iter 98 7997974433 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 888663826 ↔ P 7997974433 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 39, value 16908851. -/
theorem cell9_meet : iter 39 888663826 = iter 39 7997974433 := by
  decide +kernel
/-- Cell 10 at j = 1506: u = 163 + 1506*2048 = 3084451, B = 1776643858, arrivals 115/161. -/
theorem cell10_arrivals :
    iter 115 1776643858 = 1 ∧ iter 161 15989794721 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1776643858 ↔ P 15989794721 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 160, value 2. -/
theorem cell10_meet : iter 160 1776643858 = iter 160 15989794721 := by
  decide +kernel
/-- Cell 11 at j = 1506: u = 1187 + 1506*4096 = 6169763, B = 3553783570, arrivals 100/219. -/
theorem cell11_arrivals :
    iter 100 3553783570 = 1 ∧ iter 219 31984052129 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3553783570 ↔ P 31984052129 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3553783570 ≠ iter k 31984052129 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1506: u = 7331 + 1506*8192 = 12344483, B = 7110422290, arrivals 174/147. -/
theorem cell12_arrivals :
    iter 174 7110422290 = 1 ∧ iter 147 63993800609 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7110422290 ↔ P 63993800609 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7110422290 ≠ iter k 63993800609 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1506: u = 3235 + 1506*16384 = 24677539, B = 14214262546, arrivals 175/132. -/
theorem cell13_arrivals :
    iter 175 14214262546 = 1 ∧ iter 132 127928362913 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14214262546 ↔ P 127928362913 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 14214262546 ≠ iter k 127928362913 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1506: u = 11427 + 1506*32768 = 49360035, B = 28431380242, arrivals 176/176. -/
theorem cell14_arrivals :
    iter 176 28431380242 = 1 ∧ iter 176 255882422177 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28431380242 ↔ P 255882422177 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 93, value 2828. -/
theorem cell14_meet : iter 93 28431380242 = iter 93 255882422177 := by
  decide +kernel
/-- Cell 16 at j = 1506: u = 27811 + 1506*131072 = 197422243, B = 113715212050, arrivals 159/159. -/
theorem cell16_arrivals :
    iter 159 113715212050 = 1 ∧ iter 159 1023436908449 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113715212050 ↔ P 1023436908449 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 253271468. -/
theorem cell16_meet : iter 31 113715212050 = iter 31 1023436908449 := by
  decide +kernel
/-- Cell 17 at j = 1506: u = 224419 + 1506*262144 = 395013283, B = 227527651090, arrivals 168/152. -/
theorem cell17_arrivals :
    iter 168 227527651090 = 1 ∧ iter 152 2047748859809 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227527651090 ↔ P 2047748859809 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 167, value 2. -/
theorem cell17_meet : iter 167 227527651090 = iter 167 2047748859809 := by
  decide +kernel
/-- Cell 18 at j = 1506: u = 93347 + 1506*524288 = 789671075, B = 454850539282, arrivals 169/234. -/
theorem cell18_arrivals :
    iter 169 454850539282 = 1 ∧ iter 234 4093654853537 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 454850539282 ↔ P 4093654853537 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 454850539282 ≠ iter k 4093654853537 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1506: u = 409824419 + 1506*452984832 = 682604981411, B = 393180469292818, arrivals 242/250. -/
theorem cell28_arrivals :
    iter 242 393180469292818 = 1 ∧ iter 250 3538624223635361 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 393180469292818 ↔ P 3538624223635361 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 249, value 2. -/
theorem cell28_meet : iter 249 393180469292818 = iter 249 3538624223635361 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1506: [0, 2, 4, 6, 11, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1734994 ≠ iter k 15614945 ∧
    iter k 6943762 ≠ iter k 62493857 ∧
    iter k 27769618 ≠ iter k 249926561 ∧
    iter k 111091474 ≠ iter k 999823265 ∧
    iter k 3553783570 ≠ iter k 31984052129 ∧
    iter k 7110422290 ≠ iter k 63993800609 ∧
    iter k 14214262546 ≠ iter k 127928362913 ∧
    iter k 454850539282 ≠ iter k 4093654853537 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1506
