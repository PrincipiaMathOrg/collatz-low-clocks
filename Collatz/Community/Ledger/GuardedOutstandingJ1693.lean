set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1693.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1693, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1693 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1693.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1693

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










/-- Cell 0 at j = 1693: u = 0 + 1693*2 = 3386, B = 1950418, arrivals 148/102. -/
theorem cell0_arrivals :
    iter 148 1950418 = 1 ∧ iter 102 17553761 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1950418 ↔ P 17553761 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 147, value 2. -/
theorem cell0_meet : iter 147 1950418 = iter 147 17553761 := by
  decide +kernel
/-- Cell 1 at j = 1693: u = 1 + 1693*4 = 6773, B = 3901330, arrivals 117/133. -/
theorem cell1_arrivals :
    iter 117 3901330 = 1 ∧ iter 133 35111969 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3901330 ↔ P 35111969 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 132, value 2. -/
theorem cell1_meet : iter 132 3901330 = iter 132 35111969 := by
  decide +kernel
/-- Cell 2 at j = 1693: u = 7 + 1693*8 = 13551, B = 7805458, arrivals 85/161. -/
theorem cell2_arrivals :
    iter 85 7805458 = 1 ∧ iter 161 70249121 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7805458 ↔ P 70249121 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 160, value 2. -/
theorem cell2_meet : iter 160 7805458 = iter 160 70249121 := by
  decide +kernel
/-- Cell 3 at j = 1693: u = 11 + 1693*16 = 27099, B = 15609106, arrivals 86/135. -/
theorem cell3_arrivals :
    iter 86 15609106 = 1 ∧ iter 135 140481953 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15609106 ↔ P 140481953 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 15609106 ≠ iter k 140481953 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1693: u = 19 + 1693*32 = 54195, B = 31216402, arrivals 136/87. -/
theorem cell4_arrivals :
    iter 136 31216402 = 1 ∧ iter 87 280947617 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31216402 ↔ P 280947617 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 31216402 ≠ iter k 280947617 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1693: u = 3 + 1693*64 = 108355, B = 62412562, arrivals 126/126. -/
theorem cell5_arrivals :
    iter 126 62412562 = 1 ∧ iter 126 561713057 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62412562 ↔ P 561713057 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 98, value 3818. -/
theorem cell5_meet : iter 98 62412562 = iter 98 561713057 := by
  decide +kernel
/-- Cell 6 at j = 1693: u = 99 + 1693*128 = 216803, B = 124878610, arrivals 73/73. -/
theorem cell6_arrivals :
    iter 73 124878610 = 1 ∧ iter 73 1123907489 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124878610 ↔ P 1123907489 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 30, value 5006432. -/
theorem cell6_meet : iter 30 124878610 = iter 30 1123907489 := by
  decide +kernel
/-- Cell 7 at j = 1693: u = 35 + 1693*256 = 433443, B = 249663250, arrivals 109/139. -/
theorem cell7_arrivals :
    iter 109 249663250 = 1 ∧ iter 139 2246969249 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249663250 ↔ P 2246969249 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 138, value 2. -/
theorem cell7_meet : iter 138 249663250 = iter 138 2246969249 := by
  decide +kernel
/-- Cell 8 at j = 1693: u = 419 + 1693*512 = 867235, B = 499527442, arrivals 224/186. -/
theorem cell8_arrivals :
    iter 224 499527442 = 1 ∧ iter 186 4495746977 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 499527442 ↔ P 4495746977 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 223, value 2. -/
theorem cell8_meet : iter 223 499527442 = iter 223 4495746977 := by
  decide +kernel
/-- Cell 9 at j = 1693: u = 675 + 1693*1024 = 1734307, B = 998960914, arrivals 122/92. -/
theorem cell9_arrivals :
    iter 122 998960914 = 1 ∧ iter 92 8990648225 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 998960914 ↔ P 8990648225 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 121, value 2. -/
theorem cell9_meet : iter 121 998960914 = iter 121 8990648225 := by
  decide +kernel
/-- Cell 10 at j = 1693: u = 163 + 1693*2048 = 3467427, B = 1997238034, arrivals 112/131. -/
theorem cell10_arrivals :
    iter 112 1997238034 = 1 ∧ iter 131 17975142305 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1997238034 ↔ P 17975142305 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1997238034 ≠ iter k 17975142305 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1693: u = 1187 + 1693*4096 = 6935715, B = 3994971922, arrivals 132/132. -/
theorem cell11_arrivals :
    iter 132 3994971922 = 1 ∧ iter 132 35954747297 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3994971922 ↔ P 35954747297 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 80, value 29288144. -/
theorem cell11_meet : iter 80 3994971922 = iter 80 35954747297 := by
  decide +kernel
/-- Cell 12 at j = 1693: u = 7331 + 1693*8192 = 13876387, B = 7992798994, arrivals 79/128. -/
theorem cell12_arrivals :
    iter 79 7992798994 = 1 ∧ iter 128 71935190945 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7992798994 ↔ P 71935190945 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7992798994 ≠ iter k 71935190945 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1693: u = 3235 + 1693*16384 = 27741347, B = 15979015954, arrivals 115/115. -/
theorem cell13_arrivals :
    iter 115 15979015954 = 1 ∧ iter 115 143811143585 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15979015954 ↔ P 143811143585 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 91, value 236. -/
theorem cell13_meet : iter 91 15979015954 = iter 91 143811143585 := by
  decide +kernel
/-- Cell 14 at j = 1693: u = 11427 + 1693*32768 = 55487651, B = 31960887058, arrivals 162/162. -/
theorem cell14_arrivals :
    iter 162 31960887058 = 1 ∧ iter 162 287647983521 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31960887058 ↔ P 287647983521 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 124, value 1721. -/
theorem cell14_meet : iter 124 31960887058 = iter 124 287647983521 := by
  decide +kernel
/-- Cell 16 at j = 1693: u = 27811 + 1693*131072 = 221932707, B = 127833239314, arrivals 259/164. -/
theorem cell16_arrivals :
    iter 259 127833239314 = 1 ∧ iter 164 1150499153825 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127833239314 ↔ P 1150499153825 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 127833239314 ≠ iter k 1150499153825 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1693: u = 224419 + 1693*262144 = 444034211, B = 255763705618, arrivals 100/306. -/
theorem cell17_arrivals :
    iter 100 255763705618 = 1 ∧ iter 306 2301873350561 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255763705618 ↔ P 2301873350561 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 305, value 2. -/
theorem cell17_meet : iter 305 255763705618 = iter 305 2301873350561 := by
  decide +kernel
/-- Cell 18 at j = 1693: u = 93347 + 1693*524288 = 887712931, B = 511322648338, arrivals 120/250. -/
theorem cell18_arrivals :
    iter 120 511322648338 = 1 ∧ iter 250 4601903835041 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 511322648338 ↔ P 4601903835041 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 249, value 2. -/
theorem cell18_meet : iter 249 511322648338 = iter 249 4601903835041 := by
  decide +kernel
/-- Cell 28 at j = 1693: u = 409824419 + 1693*452984832 = 767313144995, B = 441972371517202, arrivals 174/155. -/
theorem cell28_arrivals :
    iter 174 441972371517202 = 1 ∧ iter 155 3977751343654817 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 441972371517202 ↔ P 3977751343654817 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 441972371517202 ≠ iter k 3977751343654817 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1693: [3, 4, 10, 12, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 15609106 ≠ iter k 140481953 ∧
    iter k 31216402 ≠ iter k 280947617 ∧
    iter k 1997238034 ≠ iter k 17975142305 ∧
    iter k 7992798994 ≠ iter k 71935190945 ∧
    iter k 127833239314 ≠ iter k 1150499153825 ∧
    iter k 441972371517202 ≠ iter k 3977751343654817 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1693
