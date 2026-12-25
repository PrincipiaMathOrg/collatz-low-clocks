set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2816.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2816, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2816 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2816.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2816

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










/-- Cell 0 at j = 2816: u = 0 + 2816*2 = 5632, B = 3244114, arrivals 82/155. -/
theorem cell0_arrivals :
    iter 82 3244114 = 1 ∧ iter 155 29197025 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3244114 ↔ P 29197025 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3244114 ≠ iter k 29197025 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2816: u = 1 + 2816*4 = 11265, B = 6488722, arrivals 64/148. -/
theorem cell1_arrivals :
    iter 64 6488722 = 1 ∧ iter 148 58398497 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6488722 ↔ P 58398497 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 147, value 2. -/
theorem cell1_meet : iter 147 6488722 = iter 147 58398497 := by
  decide +kernel
/-- Cell 2 at j = 2816: u = 7 + 2816*8 = 22535, B = 12980242, arrivals 111/133. -/
theorem cell2_arrivals :
    iter 111 12980242 = 1 ∧ iter 133 116822177 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12980242 ↔ P 116822177 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 132, value 2. -/
theorem cell2_meet : iter 132 12980242 = iter 132 116822177 := by
  decide +kernel
/-- Cell 3 at j = 2816: u = 11 + 2816*16 = 45067, B = 25958674, arrivals 82/158. -/
theorem cell3_arrivals :
    iter 82 25958674 = 1 ∧ iter 158 233628065 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25958674 ↔ P 233628065 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 157, value 2. -/
theorem cell3_meet : iter 157 25958674 = iter 157 233628065 := by
  decide +kernel
/-- Cell 4 at j = 2816: u = 19 + 2816*32 = 90131, B = 51915538, arrivals 135/135. -/
theorem cell4_arrivals :
    iter 135 51915538 = 1 ∧ iter 135 467239841 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51915538 ↔ P 467239841 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 69, value 356420. -/
theorem cell4_meet : iter 69 51915538 = iter 69 467239841 := by
  decide +kernel
/-- Cell 5 at j = 2816: u = 3 + 2816*64 = 180227, B = 103810834, arrivals 187/187. -/
theorem cell5_arrivals :
    iter 187 103810834 = 1 ∧ iter 187 934297505 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103810834 ↔ P 934297505 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 31, value 2080910. -/
theorem cell5_meet : iter 31 103810834 = iter 31 934297505 := by
  decide +kernel
/-- Cell 6 at j = 2816: u = 99 + 2816*128 = 360547, B = 207675154, arrivals 123/169. -/
theorem cell6_arrivals :
    iter 123 207675154 = 1 ∧ iter 169 1869076385 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207675154 ↔ P 1869076385 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 168, value 2. -/
theorem cell6_meet : iter 168 207675154 = iter 168 1869076385 := by
  decide +kernel
/-- Cell 7 at j = 2816: u = 35 + 2816*256 = 720931, B = 415256338, arrivals 138/138. -/
theorem cell7_arrivals :
    iter 138 415256338 = 1 ∧ iter 138 3737307041 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 415256338 ↔ P 3737307041 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 41572523. -/
theorem cell7_meet : iter 16 415256338 = iter 16 3737307041 := by
  decide +kernel
/-- Cell 8 at j = 2816: u = 419 + 2816*512 = 1442211, B = 830713618, arrivals 193/193. -/
theorem cell8_arrivals :
    iter 193 830713618 = 1 ∧ iter 193 7476422561 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 830713618 ↔ P 7476422561 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 62373872. -/
theorem cell8_meet : iter 18 830713618 = iter 18 7476422561 := by
  decide +kernel
/-- Cell 9 at j = 2816: u = 675 + 2816*1024 = 2884259, B = 1661333266, arrivals 72/107. -/
theorem cell9_arrivals :
    iter 72 1661333266 = 1 ∧ iter 107 14951999393 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1661333266 ↔ P 14951999393 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1661333266 ≠ iter k 14951999393 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2816: u = 163 + 2816*2048 = 5767331, B = 3321982738, arrivals 141/222. -/
theorem cell10_arrivals :
    iter 141 3321982738 = 1 ∧ iter 222 29897844641 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3321982738 ↔ P 29897844641 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3321982738 ≠ iter k 29897844641 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2816: u = 1187 + 2816*4096 = 11535523, B = 6644461330, arrivals 128/158. -/
theorem cell11_arrivals :
    iter 128 6644461330 = 1 ∧ iter 158 59800151969 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6644461330 ↔ P 59800151969 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 157, value 2. -/
theorem cell11_meet : iter 157 6644461330 = iter 157 59800151969 := by
  decide +kernel
/-- Cell 12 at j = 2816: u = 7331 + 2816*8192 = 23076003, B = 13291777810, arrivals 110/143. -/
theorem cell12_arrivals :
    iter 110 13291777810 = 1 ∧ iter 143 119626000289 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13291777810 ↔ P 119626000289 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13291777810 ≠ iter k 119626000289 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2816: u = 3235 + 2816*16384 = 46140579, B = 26576973586, arrivals 160/160. -/
theorem cell13_arrivals :
    iter 160 26576973586 = 1 ∧ iter 160 239192762273 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26576973586 ↔ P 239192762273 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 95, value 17840. -/
theorem cell13_meet : iter 95 26576973586 = iter 95 239192762273 := by
  decide +kernel
/-- Cell 14 at j = 2816: u = 11427 + 2816*32768 = 92286115, B = 53156802322, arrivals 234/234. -/
theorem cell14_arrivals :
    iter 234 53156802322 = 1 ∧ iter 234 478411220897 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53156802322 ↔ P 478411220897 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 156, value 776. -/
theorem cell14_meet : iter 156 53156802322 = iter 156 478411220897 := by
  decide +kernel
/-- Cell 16 at j = 2816: u = 27811 + 2816*131072 = 369126563, B = 212616900370, arrivals 217/236. -/
theorem cell16_arrivals :
    iter 217 212616900370 = 1 ∧ iter 236 1913552103329 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212616900370 ↔ P 1913552103329 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 212616900370 ≠ iter k 1913552103329 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2816: u = 224419 + 2816*262144 = 738421923, B = 425331027730, arrivals 134/202. -/
theorem cell17_arrivals :
    iter 134 425331027730 = 1 ∧ iter 202 3827979249569 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 425331027730 ↔ P 3827979249569 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 201, value 2. -/
theorem cell17_meet : iter 201 425331027730 = iter 201 3827979249569 := by
  decide +kernel
/-- Cell 18 at j = 2816: u = 93347 + 2816*524288 = 1476488355, B = 850457292562, arrivals 173/173. -/
theorem cell18_arrivals :
    iter 173 850457292562 = 1 ∧ iter 173 7654115633057 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 850457292562 ↔ P 7654115633057 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 52, value 53333840. -/
theorem cell18_meet : iter 52 850457292562 = iter 52 7654115633057 := by
  decide +kernel
/-- Cell 28 at j = 2816: u = 409824419 + 2816*452984832 = 1276015111331, B = 734984704126738, arrivals 178/254. -/
theorem cell28_arrivals :
    iter 178 734984704126738 = 1 ∧ iter 254 6614862337140641 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 734984704126738 ↔ P 6614862337140641 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 253, value 2. -/
theorem cell28_meet : iter 253 734984704126738 = iter 253 6614862337140641 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2816: [0, 9, 10, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3244114 ≠ iter k 29197025 ∧
    iter k 1661333266 ≠ iter k 14951999393 ∧
    iter k 3321982738 ≠ iter k 29897844641 ∧
    iter k 13291777810 ≠ iter k 119626000289 ∧
    iter k 212616900370 ≠ iter k 1913552103329 :=
  ⟨cell0_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2816
