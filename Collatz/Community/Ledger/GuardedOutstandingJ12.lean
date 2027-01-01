set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 12.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 12, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 12 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 12.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ12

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







/-- Cell 0 at j = 12: u = 0 + 12*2 = 24, B = 13906, arrivals 60/125. -/
theorem cell0_arrivals :
    iter 60 13906 = 1 ∧ iter 125 125153 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13906 ↔ P 125153 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 13906 ≠ iter k 125153 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 12: u = 1 + 12*4 = 49, B = 28306, arrivals 99/99. -/
theorem cell1_arrivals :
    iter 99 28306 = 1 ∧ iter 99 254753 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28306 ↔ P 254753 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 39, value 182. -/
theorem cell1_meet : iter 39 28306 = iter 39 254753 := by
  decide +kernel
/-- Cell 2 at j = 12: u = 7 + 12*8 = 103, B = 59410, arrivals 65/119. -/
theorem cell2_arrivals :
    iter 65 59410 = 1 ∧ iter 119 534689 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59410 ↔ P 534689 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 118, value 2. -/
theorem cell2_meet : iter 118 59410 = iter 118 534689 := by
  decide +kernel
/-- Cell 3 at j = 12: u = 11 + 12*16 = 203, B = 117010, arrivals 128/128. -/
theorem cell3_arrivals :
    iter 128 117010 = 1 ∧ iter 128 1053089 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117010 ↔ P 1053089 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 43, value 1253. -/
theorem cell3_meet : iter 43 117010 = iter 43 1053089 := by
  decide +kernel
/-- Cell 4 at j = 12: u = 19 + 12*32 = 403, B = 232210, arrivals 53/121. -/
theorem cell4_arrivals :
    iter 53 232210 = 1 ∧ iter 121 2089889 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232210 ↔ P 2089889 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 120, value 2. -/
theorem cell4_meet : iter 120 232210 = iter 120 2089889 := by
  decide +kernel
/-- Cell 5 at j = 12: u = 3 + 12*64 = 771, B = 444178, arrivals 65/122. -/
theorem cell5_arrivals :
    iter 65 444178 = 1 ∧ iter 122 3997601 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 444178 ↔ P 3997601 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 444178 ≠ iter k 3997601 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 12: u = 99 + 12*128 = 1635, B = 941842, arrivals 74/74. -/
theorem cell6_arrivals :
    iter 74 941842 = 1 ∧ iter 74 8476577 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 941842 ↔ P 8476577 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 53039. -/
theorem cell6_meet : iter 20 941842 = iter 20 8476577 := by
  decide +kernel
/-- Cell 7 at j = 12: u = 35 + 12*256 = 3107, B = 1789714, arrivals 67/67. -/
theorem cell7_arrivals :
    iter 67 1789714 = 1 ∧ iter 67 16107425 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1789714 ↔ P 16107425 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 179174. -/
theorem cell7_meet : iter 16 1789714 = iter 16 16107425 := by
  decide +kernel
/-- Cell 8 at j = 12: u = 419 + 12*512 = 6563, B = 3780370, arrivals 114/76. -/
theorem cell8_arrivals :
    iter 114 3780370 = 1 ∧ iter 76 34023329 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3780370 ↔ P 34023329 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 113, value 2. -/
theorem cell8_meet : iter 113 3780370 = iter 113 34023329 := by
  decide +kernel
/-- Cell 9 at j = 12: u = 675 + 12*1024 = 12963, B = 7466770, arrivals 153/123. -/
theorem cell9_arrivals :
    iter 153 7466770 = 1 ∧ iter 123 67200929 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7466770 ↔ P 67200929 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 152, value 2. -/
theorem cell9_meet : iter 152 7466770 = iter 152 67200929 := by
  decide +kernel
/-- Cell 10 at j = 12: u = 163 + 12*2048 = 24739, B = 14249746, arrivals 116/89. -/
theorem cell10_arrivals :
    iter 116 14249746 = 1 ∧ iter 89 128247713 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14249746 ↔ P 128247713 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 14249746 ≠ iter k 128247713 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 12: u = 1187 + 12*4096 = 50339, B = 28995346, arrivals 155/155. -/
theorem cell11_arrivals :
    iter 155 28995346 = 1 ∧ iter 155 260958113 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28995346 ↔ P 260958113 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 45, value 8621. -/
theorem cell11_meet : iter 45 28995346 = iter 45 260958113 := by
  decide +kernel
/-- Cell 12 at j = 12: u = 7331 + 12*8192 = 105635, B = 60845842, arrivals 75/91. -/
theorem cell12_arrivals :
    iter 75 60845842 = 1 ∧ iter 91 547612577 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60845842 ↔ P 547612577 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 90, value 2. -/
theorem cell12_meet : iter 90 60845842 = iter 90 547612577 := by
  decide +kernel
/-- Cell 13 at j = 12: u = 3235 + 12*16384 = 199843, B = 115109650, arrivals 100/100. -/
theorem cell13_arrivals :
    iter 100 115109650 = 1 ∧ iter 100 1035986849 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115109650 ↔ P 1035986849 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 59, value 41114. -/
theorem cell13_meet : iter 59 115109650 = iter 59 1035986849 := by
  decide +kernel
/-- Cell 14 at j = 12: u = 11427 + 12*32768 = 404643, B = 233074450, arrivals 158/158. -/
theorem cell14_arrivals :
    iter 158 233074450 = 1 ∧ iter 158 2097670049 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233074450 ↔ P 2097670049 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 61, value 62435. -/
theorem cell14_meet : iter 61 233074450 = iter 61 2097670049 := by
  decide +kernel
/-- Cell 16 at j = 12: u = 27811 + 12*131072 = 1600675, B = 921988882, arrivals 141/141. -/
theorem cell16_arrivals :
    iter 141 921988882 = 1 ∧ iter 141 8297899937 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 921988882 ↔ P 8297899937 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 107, value 8930. -/
theorem cell16_meet : iter 107 921988882 = iter 107 8297899937 := by
  decide +kernel
/-- Cell 17 at j = 12: u = 224419 + 12*262144 = 3370147, B = 1941204754, arrivals 80/115. -/
theorem cell17_arrivals :
    iter 80 1941204754 = 1 ∧ iter 115 17470842785 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1941204754 ↔ P 17470842785 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 1941204754 ≠ iter k 17470842785 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 12: u = 93347 + 12*524288 = 6384803, B = 3677646610, arrivals 108/108. -/
theorem cell18_arrivals :
    iter 108 3677646610 = 1 ∧ iter 108 33098819489 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3677646610 ↔ P 33098819489 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 40, value 3887534. -/
theorem cell18_meet : iter 40 3677646610 = iter 40 33098819489 := by
  decide +kernel
/-- Cell 28 at j = 12: u = 409824419 + 12*452984832 = 5845642403, B = 3367090024210, arrivals 91/259. -/
theorem cell28_arrivals :
    iter 91 3367090024210 = 1 ∧ iter 259 30303810217889 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3367090024210 ↔ P 30303810217889 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 258, value 2. -/
theorem cell28_meet : iter 258 3367090024210 = iter 258 30303810217889 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 12: [0, 5, 10, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13906 ≠ iter k 125153 ∧
    iter k 444178 ≠ iter k 3997601 ∧
    iter k 14249746 ≠ iter k 128247713 ∧
    iter k 1941204754 ≠ iter k 17470842785 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell10_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ12
