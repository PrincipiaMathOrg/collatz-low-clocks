set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 580.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 580, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 580 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 580.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ580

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










/-- Cell 0 at j = 580: u = 0 + 580*2 = 1160, B = 668242, arrivals 64/110. -/
theorem cell0_arrivals :
    iter 64 668242 = 1 ∧ iter 110 6014177 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 668242 ↔ P 6014177 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 109, value 2. -/
theorem cell0_meet : iter 109 668242 = iter 109 6014177 := by
  decide +kernel
/-- Cell 1 at j = 580: u = 1 + 580*4 = 2321, B = 1336978, arrivals 65/65. -/
theorem cell1_arrivals :
    iter 65 1336978 = 1 ∧ iter 65 12032801 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1336978 ↔ P 12032801 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 33, value 2234. -/
theorem cell1_meet : iter 33 1336978 = iter 33 12032801 := by
  decide +kernel
/-- Cell 2 at j = 580: u = 7 + 580*8 = 4647, B = 2676754, arrivals 131/85. -/
theorem cell2_arrivals :
    iter 131 2676754 = 1 ∧ iter 85 24090785 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2676754 ↔ P 24090785 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 130, value 2. -/
theorem cell2_meet : iter 130 2676754 = iter 130 24090785 := by
  decide +kernel
/-- Cell 3 at j = 580: u = 11 + 580*16 = 9291, B = 5351698, arrivals 170/105. -/
theorem cell3_arrivals :
    iter 170 5351698 = 1 ∧ iter 105 48165281 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5351698 ↔ P 48165281 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5351698 ≠ iter k 48165281 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 580: u = 19 + 580*32 = 18579, B = 10701586, arrivals 114/98. -/
theorem cell4_arrivals :
    iter 114 10701586 = 1 ∧ iter 98 96314273 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10701586 ↔ P 96314273 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 113, value 2. -/
theorem cell4_meet : iter 113 10701586 = iter 113 96314273 := by
  decide +kernel
/-- Cell 5 at j = 580: u = 3 + 580*64 = 37123, B = 21382930, arrivals 172/172. -/
theorem cell5_arrivals :
    iter 172 21382930 = 1 ∧ iter 172 192446369 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21382930 ↔ P 192446369 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 106, value 47. -/
theorem cell5_meet : iter 106 21382930 = iter 106 192446369 := by
  decide +kernel
/-- Cell 6 at j = 580: u = 99 + 580*128 = 74339, B = 42819346, arrivals 192/192. -/
theorem cell6_arrivals :
    iter 192 42819346 = 1 ∧ iter 192 385374113 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42819346 ↔ P 385374113 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 904241. -/
theorem cell6_meet : iter 23 42819346 = iter 23 385374113 := by
  decide +kernel
/-- Cell 7 at j = 580: u = 35 + 580*256 = 148515, B = 85544722, arrivals 101/101. -/
theorem cell7_arrivals :
    iter 101 85544722 = 1 ∧ iter 101 769902497 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85544722 ↔ P 769902497 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 8564132. -/
theorem cell7_meet : iter 16 85544722 = iter 16 769902497 := by
  decide +kernel
/-- Cell 8 at j = 580: u = 419 + 580*512 = 297379, B = 171290386, arrivals 194/129. -/
theorem cell8_arrivals :
    iter 194 171290386 = 1 ∧ iter 129 1541613473 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171290386 ↔ P 1541613473 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 171290386 ≠ iter k 1541613473 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 580: u = 675 + 580*1024 = 594595, B = 342486802, arrivals 119/171. -/
theorem cell9_arrivals :
    iter 119 342486802 = 1 ∧ iter 171 3082381217 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 342486802 ↔ P 3082381217 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 170, value 2. -/
theorem cell9_meet : iter 170 342486802 = iter 170 3082381217 := by
  decide +kernel
/-- Cell 10 at j = 580: u = 163 + 580*2048 = 1188003, B = 684289810, arrivals 120/139. -/
theorem cell10_arrivals :
    iter 120 684289810 = 1 ∧ iter 139 6158608289 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 684289810 ↔ P 6158608289 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 684289810 ≠ iter k 6158608289 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 580: u = 1187 + 580*4096 = 2376867, B = 1369075474, arrivals 89/89. -/
theorem cell11_arrivals :
    iter 89 1369075474 = 1 ∧ iter 89 12321679265 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1369075474 ↔ P 12321679265 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 32525489. -/
theorem cell11_meet : iter 26 1369075474 = iter 26 12321679265 := by
  decide +kernel
/-- Cell 12 at j = 580: u = 7331 + 580*8192 = 4758691, B = 2741006098, arrivals 60/141. -/
theorem cell12_arrivals :
    iter 60 2741006098 = 1 ∧ iter 141 24669054881 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2741006098 ↔ P 24669054881 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2741006098 ≠ iter k 24669054881 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 580: u = 3235 + 580*16384 = 9505955, B = 5475430162, arrivals 180/191. -/
theorem cell13_arrivals :
    iter 180 5475430162 = 1 ∧ iter 191 49278871457 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5475430162 ↔ P 49278871457 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5475430162 ≠ iter k 49278871457 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 580: u = 11427 + 580*32768 = 19016867, B = 10953715474, arrivals 162/162. -/
theorem cell14_arrivals :
    iter 162 10953715474 = 1 ∧ iter 162 98583439265 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10953715474 ↔ P 98583439265 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 72, value 1044452. -/
theorem cell14_meet : iter 72 10953715474 = iter 72 98583439265 := by
  decide +kernel
/-- Cell 16 at j = 580: u = 27811 + 580*131072 = 76049571, B = 43804552978, arrivals 221/194. -/
theorem cell16_arrivals :
    iter 221 43804552978 = 1 ∧ iter 194 394240976801 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43804552978 ↔ P 394240976801 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 43804552978 ≠ iter k 394240976801 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 580: u = 224419 + 580*262144 = 152267939, B = 87706332946, arrivals 127/192. -/
theorem cell17_arrivals :
    iter 127 87706332946 = 1 ∧ iter 192 789356996513 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87706332946 ↔ P 789356996513 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 87706332946 ≠ iter k 789356996513 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 580: u = 93347 + 580*524288 = 304180387, B = 175207902994, arrivals 96/269. -/
theorem cell18_arrivals :
    iter 96 175207902994 = 1 ∧ iter 269 1576871126945 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175207902994 ↔ P 1576871126945 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 175207902994 ≠ iter k 1576871126945 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 580: u = 409824419 + 580*452984832 = 263141026979, B = 151569231539986, arrivals 209/282. -/
theorem cell28_arrivals :
    iter 209 151569231539986 = 1 ∧ iter 282 1364123083859873 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151569231539986 ↔ P 1364123083859873 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 151569231539986 ≠ iter k 1364123083859873 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 580: [3, 8, 10, 12, 13, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5351698 ≠ iter k 48165281 ∧
    iter k 171290386 ≠ iter k 1541613473 ∧
    iter k 684289810 ≠ iter k 6158608289 ∧
    iter k 2741006098 ≠ iter k 24669054881 ∧
    iter k 5475430162 ≠ iter k 49278871457 ∧
    iter k 43804552978 ≠ iter k 394240976801 ∧
    iter k 87706332946 ≠ iter k 789356996513 ∧
    iter k 175207902994 ≠ iter k 1576871126945 ∧
    iter k 151569231539986 ≠ iter k 1364123083859873 :=
  ⟨cell3_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ580
