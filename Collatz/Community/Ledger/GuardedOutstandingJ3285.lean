set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3285.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3285, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3285 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3285.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3285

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










/-- Cell 0 at j = 3285: u = 0 + 3285*2 = 6570, B = 3784402, arrivals 179/179. -/
theorem cell0_arrivals :
    iter 179 3784402 = 1 ∧ iter 179 34059617 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3784402 ↔ P 34059617 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 23, value 239753. -/
theorem cell0_meet : iter 23 3784402 = iter 23 34059617 := by
  decide +kernel
/-- Cell 1 at j = 3285: u = 1 + 3285*4 = 13141, B = 7569298, arrivals 77/153. -/
theorem cell1_arrivals :
    iter 77 7569298 = 1 ∧ iter 153 68123681 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7569298 ↔ P 68123681 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 152, value 2. -/
theorem cell1_meet : iter 152 7569298 = iter 152 68123681 := by
  decide +kernel
/-- Cell 2 at j = 3285: u = 7 + 3285*8 = 26287, B = 15141394, arrivals 73/97. -/
theorem cell2_arrivals :
    iter 73 15141394 = 1 ∧ iter 97 136272545 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15141394 ↔ P 136272545 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 96, value 2. -/
theorem cell2_meet : iter 96 15141394 = iter 96 136272545 := by
  decide +kernel
/-- Cell 3 at j = 3285: u = 11 + 3285*16 = 52571, B = 30280978, arrivals 98/136. -/
theorem cell3_arrivals :
    iter 98 30280978 = 1 ∧ iter 136 272528801 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30280978 ↔ P 272528801 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 135, value 2. -/
theorem cell3_meet : iter 135 30280978 = iter 135 272528801 := by
  decide +kernel
/-- Cell 4 at j = 3285: u = 19 + 3285*32 = 105139, B = 60560146, arrivals 164/164. -/
theorem cell4_arrivals :
    iter 164 60560146 = 1 ∧ iter 164 545041313 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60560146 ↔ P 545041313 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 89, value 290. -/
theorem cell4_meet : iter 89 60560146 = iter 89 545041313 := by
  decide +kernel
/-- Cell 5 at j = 3285: u = 3 + 3285*64 = 210243, B = 121100050, arrivals 230/138. -/
theorem cell5_arrivals :
    iter 230 121100050 = 1 ∧ iter 138 1089900449 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121100050 ↔ P 1089900449 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 229, value 2. -/
theorem cell5_meet : iter 229 121100050 = iter 229 1089900449 := by
  decide +kernel
/-- Cell 6 at j = 3285: u = 99 + 3285*128 = 420579, B = 242253586, arrivals 139/77. -/
theorem cell6_arrivals :
    iter 139 242253586 = 1 ∧ iter 77 2180282273 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242253586 ↔ P 2180282273 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 138, value 2. -/
theorem cell6_meet : iter 138 242253586 = iter 138 2180282273 := by
  decide +kernel
/-- Cell 7 at j = 3285: u = 35 + 3285*256 = 840995, B = 484413202, arrivals 83/83. -/
theorem cell7_arrivals :
    iter 83 484413202 = 1 ∧ iter 83 4359718817 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 484413202 ↔ P 4359718817 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 47, value 324038. -/
theorem cell7_meet : iter 47 484413202 = iter 47 4359718817 := by
  decide +kernel
/-- Cell 8 at j = 3285: u = 419 + 3285*512 = 1682339, B = 969027346, arrivals 79/103. -/
theorem cell8_arrivals :
    iter 79 969027346 = 1 ∧ iter 103 8721246113 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 969027346 ↔ P 8721246113 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 102, value 2. -/
theorem cell8_meet : iter 102 969027346 = iter 102 8721246113 := by
  decide +kernel
/-- Cell 9 at j = 3285: u = 675 + 3285*1024 = 3364515, B = 1937960722, arrivals 104/104. -/
theorem cell9_arrivals :
    iter 104 1937960722 = 1 ∧ iter 104 17441646497 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1937960722 ↔ P 17441646497 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 40925018. -/
theorem cell9_meet : iter 23 1937960722 = iter 23 17441646497 := by
  decide +kernel
/-- Cell 10 at j = 3285: u = 163 + 3285*2048 = 6727843, B = 3875237650, arrivals 189/189. -/
theorem cell10_arrivals :
    iter 189 3875237650 = 1 ∧ iter 189 34877138849 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3875237650 ↔ P 34877138849 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 38, value 147470402. -/
theorem cell10_meet : iter 38 3875237650 = iter 38 34877138849 := by
  decide +kernel
/-- Cell 11 at j = 3285: u = 1187 + 3285*4096 = 13456547, B = 7750971154, arrivals 228/163. -/
theorem cell11_arrivals :
    iter 228 7750971154 = 1 ∧ iter 163 69758740385 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7750971154 ↔ P 69758740385 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7750971154 ≠ iter k 69758740385 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3285: u = 7331 + 3285*8192 = 26918051, B = 15504797458, arrivals 107/191. -/
theorem cell12_arrivals :
    iter 107 15504797458 = 1 ∧ iter 191 139543177121 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15504797458 ↔ P 139543177121 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 190, value 2. -/
theorem cell12_meet : iter 190 15504797458 = iter 190 139543177121 := by
  decide +kernel
/-- Cell 13 at j = 3285: u = 3235 + 3285*16384 = 53824675, B = 31003012882, arrivals 165/192. -/
theorem cell13_arrivals :
    iter 165 31003012882 = 1 ∧ iter 192 279027115937 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31003012882 ↔ P 279027115937 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 31003012882 ≠ iter k 279027115937 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3285: u = 11427 + 3285*32768 = 107654307, B = 62008880914, arrivals 231/193. -/
theorem cell14_arrivals :
    iter 231 62008880914 = 1 ∧ iter 193 558079928225 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62008880914 ↔ P 558079928225 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 230, value 2. -/
theorem cell14_meet : iter 230 62008880914 = iter 230 558079928225 := by
  decide +kernel
/-- Cell 16 at j = 3285: u = 27811 + 3285*131072 = 430599331, B = 248025214738, arrivals 92/171. -/
theorem cell16_arrivals :
    iter 92 248025214738 = 1 ∧ iter 171 2232226932641 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248025214738 ↔ P 2232226932641 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 248025214738 ≠ iter k 2232226932641 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3285: u = 224419 + 3285*262144 = 861367459, B = 496147656466, arrivals 112/172. -/
theorem cell17_arrivals :
    iter 112 496147656466 = 1 ∧ iter 172 4465328908193 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 496147656466 ↔ P 4465328908193 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 171, value 2. -/
theorem cell17_meet : iter 171 496147656466 = iter 171 4465328908193 := by
  decide +kernel
/-- Cell 18 at j = 3285: u = 93347 + 3285*524288 = 1722379427, B = 992090550034, arrivals 121/246. -/
theorem cell18_arrivals :
    iter 121 992090550034 = 1 ∧ iter 246 8928814950305 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 992090550034 ↔ P 8928814950305 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 992090550034 ≠ iter k 8928814950305 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3285: u = 409824419 + 3285*452984832 = 1488464997539, B = 857355838582546, arrivals 229/229. -/
theorem cell28_arrivals :
    iter 229 857355838582546 = 1 ∧ iter 229 7716202547242913 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 857355838582546 ↔ P 7716202547242913 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 77, value 7664064005. -/
theorem cell28_meet : iter 77 857355838582546 = iter 77 7716202547242913 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3285: [11, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7750971154 ≠ iter k 69758740385 ∧
    iter k 31003012882 ≠ iter k 279027115937 ∧
    iter k 248025214738 ≠ iter k 2232226932641 ∧
    iter k 992090550034 ≠ iter k 8928814950305 :=
  ⟨cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3285
