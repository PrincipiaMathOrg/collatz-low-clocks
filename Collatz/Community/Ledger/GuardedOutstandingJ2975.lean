set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2975.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2975, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2975 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2975.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2975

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










/-- Cell 0 at j = 2975: u = 0 + 2975*2 = 5950, B = 3427282, arrivals 247/106. -/
theorem cell0_arrivals :
    iter 247 3427282 = 1 ∧ iter 106 30845537 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3427282 ↔ P 30845537 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3427282 ≠ iter k 30845537 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2975: u = 1 + 2975*4 = 11901, B = 6855058, arrivals 118/153. -/
theorem cell1_arrivals :
    iter 118 6855058 = 1 ∧ iter 153 61695521 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6855058 ↔ P 61695521 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6855058 ≠ iter k 61695521 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2975: u = 7 + 2975*8 = 23807, B = 13712914, arrivals 157/154. -/
theorem cell2_arrivals :
    iter 157 13712914 = 1 ∧ iter 154 123416225 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13712914 ↔ P 123416225 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13712914 ≠ iter k 123416225 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2975: u = 11 + 2975*16 = 47611, B = 27424018, arrivals 185/147. -/
theorem cell3_arrivals :
    iter 185 27424018 = 1 ∧ iter 147 246816161 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27424018 ↔ P 246816161 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 184, value 2. -/
theorem cell3_meet : iter 184 27424018 = iter 184 246816161 := by
  decide +kernel
/-- Cell 4 at j = 2975: u = 19 + 2975*32 = 95219, B = 54846226, arrivals 64/167. -/
theorem cell4_arrivals :
    iter 64 54846226 = 1 ∧ iter 167 493616033 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54846226 ↔ P 493616033 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 54846226 ≠ iter k 493616033 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2975: u = 3 + 2975*64 = 190403, B = 109672210, arrivals 252/252. -/
theorem cell5_arrivals :
    iter 252 109672210 = 1 ∧ iter 252 987049889 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109672210 ↔ P 987049889 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 48, value 990398. -/
theorem cell5_meet : iter 48 109672210 = iter 48 987049889 := by
  decide +kernel
/-- Cell 6 at j = 2975: u = 99 + 2975*128 = 380899, B = 219397906, arrivals 169/66. -/
theorem cell6_arrivals :
    iter 169 219397906 = 1 ∧ iter 66 1974581153 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219397906 ↔ P 1974581153 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 219397906 ≠ iter k 1974581153 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2975: u = 35 + 2975*256 = 761635, B = 438701842, arrivals 170/170. -/
theorem cell7_arrivals :
    iter 170 438701842 = 1 ∧ iter 170 3948316577 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 438701842 ↔ P 3948316577 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 98819372. -/
theorem cell7_meet : iter 18 438701842 = iter 18 3948316577 := by
  decide +kernel
/-- Cell 8 at j = 2975: u = 419 + 2975*512 = 1523619, B = 877604626, arrivals 95/133. -/
theorem cell8_arrivals :
    iter 95 877604626 = 1 ∧ iter 133 7898441633 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 877604626 ↔ P 7898441633 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 132, value 2. -/
theorem cell8_meet : iter 132 877604626 = iter 132 7898441633 := by
  decide +kernel
/-- Cell 9 at j = 2975: u = 675 + 2975*1024 = 3047075, B = 1755115282, arrivals 153/161. -/
theorem cell9_arrivals :
    iter 153 1755115282 = 1 ∧ iter 161 15796037537 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1755115282 ↔ P 15796037537 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 160, value 2. -/
theorem cell9_meet : iter 160 1755115282 = iter 160 15796037537 := by
  decide +kernel
/-- Cell 10 at j = 2975: u = 163 + 2975*2048 = 6092963, B = 3509546770, arrivals 173/173. -/
theorem cell10_arrivals :
    iter 173 3509546770 = 1 ∧ iter 173 31585920929 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3509546770 ↔ P 31585920929 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 167, value 20. -/
theorem cell10_meet : iter 167 3509546770 = iter 167 31585920929 := by
  decide +kernel
/-- Cell 11 at j = 2975: u = 1187 + 2975*4096 = 12186787, B = 7019589394, arrivals 136/193. -/
theorem cell11_arrivals :
    iter 136 7019589394 = 1 ∧ iter 193 63176304545 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7019589394 ↔ P 63176304545 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7019589394 ≠ iter k 63176304545 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2975: u = 7331 + 2975*8192 = 24378531, B = 14042033938, arrivals 118/167. -/
theorem cell12_arrivals :
    iter 118 14042033938 = 1 ∧ iter 167 126378305441 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14042033938 ↔ P 126378305441 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14042033938 ≠ iter k 126378305441 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2975: u = 3235 + 2975*16384 = 48745635, B = 28077485842, arrivals 176/138. -/
theorem cell13_arrivals :
    iter 176 28077485842 = 1 ∧ iter 138 252697372577 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28077485842 ↔ P 252697372577 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 175, value 2. -/
theorem cell13_meet : iter 175 28077485842 = iter 175 252697372577 := by
  decide +kernel
/-- Cell 14 at j = 2975: u = 11427 + 2975*32768 = 97496227, B = 56157826834, arrivals 185/280. -/
theorem cell14_arrivals :
    iter 185 56157826834 = 1 ∧ iter 280 505420441505 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56157826834 ↔ P 505420441505 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 56157826834 ≠ iter k 505420441505 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2975: u = 27811 + 2975*131072 = 389967011, B = 224620998418, arrivals 160/263. -/
theorem cell16_arrivals :
    iter 160 224620998418 = 1 ∧ iter 263 2021588985761 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224620998418 ↔ P 2021588985761 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 224620998418 ≠ iter k 2021588985761 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2975: u = 224419 + 2975*262144 = 780102819, B = 449339223826, arrivals 188/199. -/
theorem cell17_arrivals :
    iter 188 449339223826 = 1 ∧ iter 199 4044053014433 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 449339223826 ↔ P 4044053014433 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 449339223826 ≠ iter k 4044053014433 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2975: u = 93347 + 2975*524288 = 1559850147, B = 898473684754, arrivals 181/254. -/
theorem cell18_arrivals :
    iter 181 898473684754 = 1 ∧ iter 254 8086263162785 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 898473684754 ↔ P 8086263162785 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 898473684754 ≠ iter k 8086263162785 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2975: u = 409824419 + 2975*452984832 = 1348039699619, B = 776470866980626, arrivals 205/205. -/
theorem cell28_arrivals :
    iter 205 776470866980626 = 1 ∧ iter 205 6988237802825633 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 776470866980626 ↔ P 6988237802825633 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 68398713434. -/
theorem cell28_meet : iter 42 776470866980626 = iter 42 6988237802825633 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 2975: [0, 1, 2, 4, 6, 11, 12, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3427282 ≠ iter k 30845537 ∧
    iter k 6855058 ≠ iter k 61695521 ∧
    iter k 13712914 ≠ iter k 123416225 ∧
    iter k 54846226 ≠ iter k 493616033 ∧
    iter k 219397906 ≠ iter k 1974581153 ∧
    iter k 7019589394 ≠ iter k 63176304545 ∧
    iter k 14042033938 ≠ iter k 126378305441 ∧
    iter k 56157826834 ≠ iter k 505420441505 ∧
    iter k 224620998418 ≠ iter k 2021588985761 ∧
    iter k 449339223826 ≠ iter k 4044053014433 ∧
    iter k 898473684754 ≠ iter k 8086263162785 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2975
