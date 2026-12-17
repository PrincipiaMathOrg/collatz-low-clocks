set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 20.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 20, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 20 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 20.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ20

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








/-- Cell 0 at j = 20: u = 0 + 20*2 = 40, B = 23122, arrivals 48/89. -/
theorem cell0_arrivals :
    iter 48 23122 = 1 ∧ iter 89 208097 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23122 ↔ P 208097 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 23122 ≠ iter k 208097 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 20: u = 1 + 20*4 = 81, B = 46738, arrivals 38/76. -/
theorem cell1_arrivals :
    iter 38 46738 = 1 ∧ iter 76 420641 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46738 ↔ P 420641 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 75, value 2. -/
theorem cell1_meet : iter 75 46738 = iter 75 420641 := by
  decide +kernel
/-- Cell 2 at j = 20: u = 7 + 20*8 = 167, B = 96274, arrivals 50/104. -/
theorem cell2_arrivals :
    iter 50 96274 = 1 ∧ iter 104 866465 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96274 ↔ P 866465 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 103, value 2. -/
theorem cell2_meet : iter 103 96274 = iter 103 866465 := by
  decide +kernel
/-- Cell 3 at j = 20: u = 11 + 20*16 = 331, B = 190738, arrivals 162/54. -/
theorem cell3_arrivals :
    iter 162 190738 = 1 ∧ iter 54 1716641 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190738 ↔ P 1716641 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 161, value 2. -/
theorem cell3_meet : iter 161 190738 = iter 161 1716641 := by
  decide +kernel
/-- Cell 4 at j = 20: u = 19 + 20*32 = 659, B = 379666, arrivals 117/79. -/
theorem cell4_arrivals :
    iter 117 379666 = 1 ∧ iter 79 3416993 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 379666 ↔ P 3416993 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 116, value 2. -/
theorem cell4_meet : iter 116 379666 = iter 116 3416993 := by
  decide +kernel
/-- Cell 5 at j = 20: u = 3 + 20*64 = 1283, B = 739090, arrivals 72/137. -/
theorem cell5_arrivals :
    iter 72 739090 = 1 ∧ iter 137 6651809 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 739090 ↔ P 6651809 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 739090 ≠ iter k 6651809 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 20: u = 99 + 20*128 = 2659, B = 1531666, arrivals 108/146. -/
theorem cell6_arrivals :
    iter 108 1531666 = 1 ∧ iter 146 13784993 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1531666 ↔ P 13784993 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 145, value 2. -/
theorem cell6_meet : iter 145 1531666 = iter 145 13784993 := by
  decide +kernel
/-- Cell 7 at j = 20: u = 35 + 20*256 = 5155, B = 2969362, arrivals 66/66. -/
theorem cell7_arrivals :
    iter 66 2969362 = 1 ∧ iter 66 26724257 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2969362 ↔ P 26724257 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 297272. -/
theorem cell7_meet : iter 16 2969362 = iter 16 26724257 := by
  decide +kernel
/-- Cell 8 at j = 20: u = 419 + 20*512 = 10659, B = 6139666, arrivals 72/148. -/
theorem cell8_arrivals :
    iter 72 6139666 = 1 ∧ iter 148 55256993 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6139666 ↔ P 55256993 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 147, value 2. -/
theorem cell8_meet : iter 147 6139666 = iter 147 55256993 := by
  decide +kernel
/-- Cell 9 at j = 20: u = 675 + 20*1024 = 21155, B = 12185362, arrivals 168/92. -/
theorem cell9_arrivals :
    iter 168 12185362 = 1 ∧ iter 92 109668257 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12185362 ↔ P 109668257 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 167, value 2. -/
theorem cell9_meet : iter 167 12185362 = iter 167 109668257 := by
  decide +kernel
/-- Cell 10 at j = 20: u = 163 + 20*2048 = 41123, B = 23686930, arrivals 123/115. -/
theorem cell10_arrivals :
    iter 123 23686930 = 1 ∧ iter 115 213182369 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23686930 ↔ P 213182369 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 122, value 2. -/
theorem cell10_meet : iter 122 23686930 = iter 122 213182369 := by
  decide +kernel
/-- Cell 11 at j = 20: u = 1187 + 20*4096 = 83107, B = 47869714, arrivals 81/59. -/
theorem cell11_arrivals :
    iter 81 47869714 = 1 ∧ iter 59 430827425 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47869714 ↔ P 430827425 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 80, value 2. -/
theorem cell11_meet : iter 80 47869714 = iter 80 430827425 := by
  decide +kernel
/-- Cell 12 at j = 20: u = 7331 + 20*8192 = 171171, B = 98594578, arrivals 114/160. -/
theorem cell12_arrivals :
    iter 114 98594578 = 1 ∧ iter 160 887351201 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98594578 ↔ P 887351201 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 159, value 2. -/
theorem cell12_meet : iter 159 98594578 = iter 159 887351201 := by
  decide +kernel
/-- Cell 13 at j = 20: u = 3235 + 20*16384 = 330915, B = 190607122, arrivals 88/172. -/
theorem cell13_arrivals :
    iter 88 190607122 = 1 ∧ iter 172 1715464097 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190607122 ↔ P 1715464097 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 171, value 2. -/
theorem cell13_meet : iter 171 190607122 = iter 171 1715464097 := by
  decide +kernel
/-- Cell 14 at j = 20: u = 11427 + 20*32768 = 666787, B = 384069394, arrivals 84/173. -/
theorem cell14_arrivals :
    iter 84 384069394 = 1 ∧ iter 173 3456624545 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 384069394 ↔ P 3456624545 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 384069394 ≠ iter k 3456624545 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 20: u = 27811 + 20*131072 = 2649251, B = 1525968658, arrivals 118/129. -/
theorem cell16_arrivals :
    iter 118 1525968658 = 1 ∧ iter 129 13733717921 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1525968658 ↔ P 13733717921 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 1525968658 ≠ iter k 13733717921 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 20: u = 224419 + 20*262144 = 5467299, B = 3149164306, arrivals 176/133. -/
theorem cell17_arrivals :
    iter 176 3149164306 = 1 ∧ iter 133 28342478753 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3149164306 ↔ P 28342478753 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 3149164306 ≠ iter k 28342478753 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 20: u = 93347 + 20*524288 = 10579107, B = 6093565714, arrivals 123/150. -/
theorem cell18_arrivals :
    iter 123 6093565714 = 1 ∧ iter 150 54842091425 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6093565714 ↔ P 54842091425 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 6093565714 ≠ iter k 54842091425 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 20: u = 409824419 + 20*452984832 = 9469521059, B = 5454444130066, arrivals 171/139. -/
theorem cell28_arrivals :
    iter 171 5454444130066 = 1 ∧ iter 139 49089997170593 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5454444130066 ↔ P 49089997170593 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 170, value 2. -/
theorem cell28_meet : iter 170 5454444130066 = iter 170 49089997170593 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 20: [0, 5, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 23122 ≠ iter k 208097 ∧
    iter k 739090 ≠ iter k 6651809 ∧
    iter k 384069394 ≠ iter k 3456624545 ∧
    iter k 1525968658 ≠ iter k 13733717921 ∧
    iter k 3149164306 ≠ iter k 28342478753 ∧
    iter k 6093565714 ≠ iter k 54842091425 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ20
