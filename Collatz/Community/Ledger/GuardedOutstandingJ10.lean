set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 10.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 10, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 10 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 10.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ10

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





/-- Cell 0 at j = 10: u = 0 + 10*2 = 20, B = 11602, arrivals 55/112. -/
theorem cell0_arrivals :
    iter 55 11602 = 1 ∧ iter 112 104417 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11602 ↔ P 104417 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 11602 ≠ iter k 104417 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 10: u = 1 + 10*4 = 41, B = 23698, arrivals 67/51. -/
theorem cell1_arrivals :
    iter 67 23698 = 1 ∧ iter 51 213281 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23698 ↔ P 213281 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 66, value 2. -/
theorem cell1_meet : iter 66 23698 = iter 66 213281 := by
  decide +kernel
/-- Cell 2 at j = 10: u = 7 + 10*8 = 87, B = 50194, arrivals 46/130. -/
theorem cell2_arrivals :
    iter 46 50194 = 1 ∧ iter 130 451745 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50194 ↔ P 451745 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 129, value 2. -/
theorem cell2_meet : iter 129 50194 = iter 129 451745 := by
  decide +kernel
/-- Cell 3 at j = 10: u = 11 + 10*16 = 171, B = 98578, arrivals 104/96. -/
theorem cell3_arrivals :
    iter 104 98578 = 1 ∧ iter 96 887201 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98578 ↔ P 887201 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 103, value 2. -/
theorem cell3_meet : iter 103 98578 = iter 103 887201 := by
  decide +kernel
/-- Cell 4 at j = 10: u = 19 + 10*32 = 339, B = 195346, arrivals 105/51. -/
theorem cell4_arrivals :
    iter 105 195346 = 1 ∧ iter 51 1758113 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195346 ↔ P 1758113 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 104, value 2. -/
theorem cell4_meet : iter 104 195346 = iter 104 1758113 := by
  decide +kernel
/-- Cell 5 at j = 10: u = 3 + 10*64 = 643, B = 370450, arrivals 125/93. -/
theorem cell5_arrivals :
    iter 125 370450 = 1 ∧ iter 93 3334049 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 370450 ↔ P 3334049 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 124, value 2. -/
theorem cell5_meet : iter 124 370450 = iter 124 3334049 := by
  decide +kernel
/-- Cell 6 at j = 10: u = 99 + 10*128 = 1379, B = 794386, arrivals 126/126. -/
theorem cell6_arrivals :
    iter 126 794386 = 1 ∧ iter 126 7149473 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 794386 ↔ P 7149473 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 66, value 182. -/
theorem cell6_meet : iter 66 794386 = iter 66 7149473 := by
  decide +kernel
/-- Cell 7 at j = 10: u = 35 + 10*256 = 2595, B = 1494802, arrivals 138/138. -/
theorem cell7_arrivals :
    iter 138 1494802 = 1 ∧ iter 138 13453217 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1494802 ↔ P 13453217 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 24, value 47351. -/
theorem cell7_meet : iter 24 1494802 = iter 24 13453217 := by
  decide +kernel
/-- Cell 8 at j = 10: u = 419 + 10*512 = 5539, B = 3190546, arrivals 101/71. -/
theorem cell8_arrivals :
    iter 101 3190546 = 1 ∧ iter 71 28714913 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3190546 ↔ P 28714913 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 100, value 2. -/
theorem cell8_meet : iter 100 3190546 = iter 100 28714913 := by
  decide +kernel
/-- Cell 9 at j = 10: u = 675 + 10*1024 = 10915, B = 6287122, arrivals 56/56. -/
theorem cell9_arrivals :
    iter 56 6287122 = 1 ∧ iter 56 56584097 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6287122 ↔ P 56584097 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 224048. -/
theorem cell9_meet : iter 27 6287122 = iter 27 56584097 := by
  decide +kernel
/-- Cell 10 at j = 10: u = 163 + 10*2048 = 20643, B = 11890450, arrivals 141/141. -/
theorem cell10_arrivals :
    iter 141 11890450 = 1 ∧ iter 141 107014049 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11890450 ↔ P 107014049 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 51, value 4475. -/
theorem cell10_meet : iter 51 11890450 = iter 51 107014049 := by
  decide +kernel
/-- Cell 11 at j = 10: u = 1187 + 10*4096 = 42147, B = 24276754, arrivals 104/104. -/
theorem cell11_arrivals :
    iter 104 24276754 = 1 ∧ iter 104 218490785 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24276754 ↔ P 218490785 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 47, value 48719. -/
theorem cell11_meet : iter 47 24276754 = iter 47 218490785 := by
  decide +kernel
/-- Cell 12 at j = 10: u = 7331 + 10*8192 = 89251, B = 51408658, arrivals 102/178. -/
theorem cell12_arrivals :
    iter 102 51408658 = 1 ∧ iter 178 462677921 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51408658 ↔ P 462677921 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 177, value 2. -/
theorem cell12_meet : iter 177 51408658 = iter 177 462677921 := by
  decide +kernel
/-- Cell 13 at j = 10: u = 3235 + 10*16384 = 167075, B = 96235282, arrivals 125/182. -/
theorem cell13_arrivals :
    iter 125 96235282 = 1 ∧ iter 182 866117537 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96235282 ↔ P 866117537 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 96235282 ≠ iter k 866117537 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 10: u = 11427 + 10*32768 = 339107, B = 195325714, arrivals 153/180. -/
theorem cell14_arrivals :
    iter 153 195325714 = 1 ∧ iter 180 1757931425 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195325714 ↔ P 1757931425 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 195325714 ≠ iter k 1757931425 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 10: u = 27811 + 10*131072 = 1338531, B = 770993938, arrivals 117/174. -/
theorem cell16_arrivals :
    iter 117 770993938 = 1 ∧ iter 174 6938945441 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 770993938 ↔ P 6938945441 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 770993938 ≠ iter k 6938945441 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 10: u = 224419 + 10*262144 = 2845859, B = 1639214866, arrivals 75/91. -/
theorem cell17_arrivals :
    iter 75 1639214866 = 1 ∧ iter 91 14752933793 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1639214866 ↔ P 14752933793 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 90, value 2. -/
theorem cell17_meet : iter 90 1639214866 = iter 90 14752933793 := by
  decide +kernel
/-- Cell 18 at j = 10: u = 93347 + 10*524288 = 5336227, B = 3073666834, arrivals 141/141. -/
theorem cell18_arrivals :
    iter 141 3073666834 = 1 ∧ iter 141 27663001505 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3073666834 ↔ P 27663001505 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 124, value 497. -/
theorem cell18_meet : iter 124 3073666834 = iter 124 27663001505 := by
  decide +kernel
/-- Cell 28 at j = 10: u = 409824419 + 10*452984832 = 4939672739, B = 2845251497746, arrivals 189/189. -/
theorem cell28_arrivals :
    iter 189 2845251497746 = 1 ∧ iter 189 25607263479713 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2845251497746 ↔ P 25607263479713 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 101, value 9947. -/
theorem cell28_meet : iter 101 2845251497746 = iter 101 25607263479713 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 10: [0, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11602 ≠ iter k 104417 ∧
    iter k 96235282 ≠ iter k 866117537 ∧
    iter k 195325714 ≠ iter k 1757931425 ∧
    iter k 770993938 ≠ iter k 6938945441 :=
  ⟨cell0_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ10
