set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 351.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 351, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 351 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 351.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ351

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










/-- Cell 0 at j = 351: u = 0 + 351*2 = 702, B = 404434, arrivals 133/76. -/
theorem cell0_arrivals :
    iter 133 404434 = 1 ∧ iter 76 3639905 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 404434 ↔ P 3639905 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 404434 ≠ iter k 3639905 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 351: u = 1 + 351*4 = 1405, B = 809362, arrivals 69/69. -/
theorem cell1_arrivals :
    iter 69 809362 = 1 ∧ iter 69 7284257 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 809362 ↔ P 7284257 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 37, value 254. -/
theorem cell1_meet : iter 37 809362 = iter 37 7284257 := by
  decide +kernel
/-- Cell 2 at j = 351: u = 7 + 351*8 = 2815, B = 1621522, arrivals 154/78. -/
theorem cell2_arrivals :
    iter 154 1621522 = 1 ∧ iter 78 14593697 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1621522 ↔ P 14593697 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 153, value 2. -/
theorem cell2_meet : iter 153 1621522 = iter 153 14593697 := by
  decide +kernel
/-- Cell 3 at j = 351: u = 11 + 351*16 = 5627, B = 3241234, arrivals 47/63. -/
theorem cell3_arrivals :
    iter 47 3241234 = 1 ∧ iter 63 29171105 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3241234 ↔ P 29171105 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 62, value 2. -/
theorem cell3_meet : iter 62 3241234 = iter 62 29171105 := by
  decide +kernel
/-- Cell 4 at j = 351: u = 19 + 351*32 = 11251, B = 6480658, arrivals 48/91. -/
theorem cell4_arrivals :
    iter 48 6480658 = 1 ∧ iter 91 58325921 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6480658 ↔ P 58325921 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 6480658 ≠ iter k 58325921 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 351: u = 3 + 351*64 = 22467, B = 12941074, arrivals 84/138. -/
theorem cell5_arrivals :
    iter 84 12941074 = 1 ∧ iter 138 116469665 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12941074 ↔ P 116469665 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 137, value 2. -/
theorem cell5_meet : iter 137 12941074 = iter 137 116469665 := by
  decide +kernel
/-- Cell 6 at j = 351: u = 99 + 351*128 = 45027, B = 25935634, arrivals 66/66. -/
theorem cell6_arrivals :
    iter 66 25935634 = 1 ∧ iter 66 233420705 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25935634 ↔ P 233420705 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 44, value 5141. -/
theorem cell6_meet : iter 44 25935634 = iter 44 233420705 := by
  decide +kernel
/-- Cell 7 at j = 351: u = 35 + 351*256 = 89891, B = 51777298, arrivals 83/83. -/
theorem cell7_arrivals :
    iter 83 51777298 = 1 ∧ iter 83 465995681 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51777298 ↔ P 465995681 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 11663048. -/
theorem cell7_meet : iter 18 51777298 = iter 18 465995681 := by
  decide +kernel
/-- Cell 8 at j = 351: u = 419 + 351*512 = 180131, B = 103755538, arrivals 68/68. -/
theorem cell8_arrivals :
    iter 68 103755538 = 1 ∧ iter 68 933799841 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103755538 ↔ P 933799841 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 34, value 259976. -/
theorem cell8_meet : iter 34 103755538 = iter 34 933799841 := by
  decide +kernel
/-- Cell 9 at j = 351: u = 675 + 351*1024 = 360099, B = 207417106, arrivals 85/153. -/
theorem cell9_arrivals :
    iter 85 207417106 = 1 ∧ iter 153 1866753953 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207417106 ↔ P 1866753953 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 152, value 2. -/
theorem cell9_meet : iter 152 207417106 = iter 152 1866753953 := by
  decide +kernel
/-- Cell 10 at j = 351: u = 163 + 351*2048 = 719011, B = 414150418, arrivals 162/138. -/
theorem cell10_arrivals :
    iter 162 414150418 = 1 ∧ iter 138 3727353761 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 414150418 ↔ P 3727353761 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 161, value 2. -/
theorem cell10_meet : iter 161 414150418 = iter 161 3727353761 := by
  decide +kernel
/-- Cell 11 at j = 351: u = 1187 + 351*4096 = 1438883, B = 828796690, arrivals 136/139. -/
theorem cell11_arrivals :
    iter 136 828796690 = 1 ∧ iter 139 7459170209 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 828796690 ↔ P 7459170209 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 828796690 ≠ iter k 7459170209 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 351: u = 7331 + 351*8192 = 2882723, B = 1660448530, arrivals 88/194. -/
theorem cell12_arrivals :
    iter 88 1660448530 = 1 ∧ iter 194 14944036769 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1660448530 ↔ P 14944036769 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 193, value 2. -/
theorem cell12_meet : iter 193 1660448530 = iter 193 14944036769 := by
  decide +kernel
/-- Cell 13 at j = 351: u = 3235 + 351*16384 = 5754019, B = 3314315026, arrivals 184/165. -/
theorem cell13_arrivals :
    iter 184 3314315026 = 1 ∧ iter 165 29828835233 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3314315026 ↔ P 29828835233 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 3314315026 ≠ iter k 29828835233 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 351: u = 11427 + 351*32768 = 11512995, B = 6631485202, arrivals 185/128. -/
theorem cell14_arrivals :
    iter 185 6631485202 = 1 ∧ iter 128 59683366817 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6631485202 ↔ P 59683366817 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 6631485202 ≠ iter k 59683366817 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 351: u = 27811 + 351*131072 = 46034083, B = 26515631890, arrivals 214/206. -/
theorem cell16_arrivals :
    iter 214 26515631890 = 1 ∧ iter 206 238640687009 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26515631890 ↔ P 238640687009 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 213, value 2. -/
theorem cell16_meet : iter 213 26515631890 = iter 213 238640687009 := by
  decide +kernel
/-- Cell 17 at j = 351: u = 224419 + 351*262144 = 92236963, B = 53128490770, arrivals 112/131. -/
theorem cell17_arrivals :
    iter 112 53128490770 = 1 ∧ iter 131 478156416929 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53128490770 ↔ P 478156416929 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 53128490770 ≠ iter k 478156416929 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 351: u = 93347 + 351*524288 = 184118435, B = 106052218642, arrivals 189/124. -/
theorem cell18_arrivals :
    iter 189 106052218642 = 1 ∧ iter 124 954469967777 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106052218642 ↔ P 954469967777 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 106052218642 ≠ iter k 954469967777 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 351: u = 409824419 + 351*452984832 = 159407500451, B = 91818720259858, arrivals 140/205. -/
theorem cell28_arrivals :
    iter 140 91818720259858 = 1 ∧ iter 205 826368482338721 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91818720259858 ↔ P 826368482338721 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 91818720259858 ≠ iter k 826368482338721 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 351: [0, 4, 11, 13, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 404434 ≠ iter k 3639905 ∧
    iter k 6480658 ≠ iter k 58325921 ∧
    iter k 828796690 ≠ iter k 7459170209 ∧
    iter k 3314315026 ≠ iter k 29828835233 ∧
    iter k 6631485202 ≠ iter k 59683366817 ∧
    iter k 53128490770 ≠ iter k 478156416929 ∧
    iter k 106052218642 ≠ iter k 954469967777 ∧
    iter k 91818720259858 ≠ iter k 826368482338721 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ351
