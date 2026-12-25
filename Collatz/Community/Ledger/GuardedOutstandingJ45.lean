set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 45.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 45, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 45 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 45.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ45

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










/-- Cell 0 at j = 45: u = 0 + 45*2 = 90, B = 51922, arrivals 38/149. -/
theorem cell0_arrivals :
    iter 38 51922 = 1 ∧ iter 149 467297 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51922 ↔ P 467297 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 51922 ≠ iter k 467297 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 45: u = 1 + 45*4 = 181, B = 104338, arrivals 58/185. -/
theorem cell1_arrivals :
    iter 58 104338 = 1 ∧ iter 185 939041 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104338 ↔ P 939041 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 104338 ≠ iter k 939041 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 45: u = 7 + 45*8 = 367, B = 211474, arrivals 56/70. -/
theorem cell2_arrivals :
    iter 56 211474 = 1 ∧ iter 70 1903265 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211474 ↔ P 1903265 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 69, value 2. -/
theorem cell2_meet : iter 69 211474 = iter 69 1903265 := by
  decide +kernel
/-- Cell 3 at j = 45: u = 11 + 45*16 = 731, B = 421138, arrivals 49/103. -/
theorem cell3_arrivals :
    iter 49 421138 = 1 ∧ iter 103 3790241 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 421138 ↔ P 3790241 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 102, value 2. -/
theorem cell3_meet : iter 102 421138 = iter 102 3790241 := by
  decide +kernel
/-- Cell 4 at j = 45: u = 19 + 45*32 = 1459, B = 840466, arrivals 42/218. -/
theorem cell4_arrivals :
    iter 42 840466 = 1 ∧ iter 218 7564193 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 840466 ↔ P 7564193 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 217, value 2. -/
theorem cell4_meet : iter 217 840466 = iter 217 7564193 := by
  decide +kernel
/-- Cell 5 at j = 45: u = 3 + 45*64 = 2883, B = 1660690, arrivals 70/70. -/
theorem cell5_arrivals :
    iter 70 1660690 = 1 ∧ iter 70 14946209 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1660690 ↔ P 14946209 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 44, value 2963. -/
theorem cell5_meet : iter 44 1660690 = iter 44 14946209 := by
  decide +kernel
/-- Cell 6 at j = 45: u = 99 + 45*128 = 5859, B = 3374866, arrivals 163/90. -/
theorem cell6_arrivals :
    iter 163 3374866 = 1 ∧ iter 90 30373793 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3374866 ↔ P 30373793 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 3374866 ≠ iter k 30373793 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 45: u = 35 + 45*256 = 11555, B = 6655762, arrivals 110/137. -/
theorem cell7_arrivals :
    iter 110 6655762 = 1 ∧ iter 137 59901857 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6655762 ↔ P 59901857 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 6655762 ≠ iter k 59901857 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 45: u = 419 + 45*512 = 23459, B = 13512466, arrivals 62/160. -/
theorem cell8_arrivals :
    iter 62 13512466 = 1 ∧ iter 160 121612193 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13512466 ↔ P 121612193 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 159, value 2. -/
theorem cell8_meet : iter 159 13512466 = iter 159 121612193 := by
  decide +kernel
/-- Cell 9 at j = 45: u = 675 + 45*1024 = 46755, B = 26930962, arrivals 77/158. -/
theorem cell9_arrivals :
    iter 77 26930962 = 1 ∧ iter 158 242378657 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26930962 ↔ P 242378657 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 26930962 ≠ iter k 242378657 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 45: u = 163 + 45*2048 = 92323, B = 53178130, arrivals 113/197. -/
theorem cell10_arrivals :
    iter 113 53178130 = 1 ∧ iter 197 478603169 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53178130 ↔ P 478603169 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 196, value 2. -/
theorem cell10_meet : iter 196 53178130 = iter 196 478603169 := by
  decide +kernel
/-- Cell 11 at j = 45: u = 1187 + 45*4096 = 185507, B = 106852114, arrivals 130/98. -/
theorem cell11_arrivals :
    iter 130 106852114 = 1 ∧ iter 98 961669025 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106852114 ↔ P 961669025 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 129, value 2. -/
theorem cell11_meet : iter 129 106852114 = iter 129 961669025 := by
  decide +kernel
/-- Cell 12 at j = 45: u = 7331 + 45*8192 = 375971, B = 216559378, arrivals 80/180. -/
theorem cell12_arrivals :
    iter 80 216559378 = 1 ∧ iter 180 1949034401 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216559378 ↔ P 1949034401 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 179, value 2. -/
theorem cell12_meet : iter 179 216559378 = iter 179 1949034401 := by
  decide +kernel
/-- Cell 13 at j = 45: u = 3235 + 45*16384 = 740515, B = 426536722, arrivals 116/189. -/
theorem cell13_arrivals :
    iter 116 426536722 = 1 ∧ iter 189 3838830497 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 426536722 ↔ P 3838830497 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 426536722 ≠ iter k 3838830497 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 45: u = 11427 + 45*32768 = 1485987, B = 855928594, arrivals 133/171. -/
theorem cell14_arrivals :
    iter 133 855928594 = 1 ∧ iter 171 7703357345 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 855928594 ↔ P 7703357345 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 170, value 2. -/
theorem cell14_meet : iter 170 855928594 = iter 170 7703357345 := by
  decide +kernel
/-- Cell 16 at j = 45: u = 27811 + 45*131072 = 5926051, B = 3413405458, arrivals 192/135. -/
theorem cell16_arrivals :
    iter 192 3413405458 = 1 ∧ iter 135 30720649121 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3413405458 ↔ P 30720649121 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 3413405458 ≠ iter k 30720649121 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 45: u = 224419 + 45*262144 = 12020899, B = 6924037906, arrivals 147/193. -/
theorem cell17_arrivals :
    iter 147 6924037906 = 1 ∧ iter 193 62316341153 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6924037906 ↔ P 62316341153 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 192, value 2. -/
theorem cell17_meet : iter 192 6924037906 = iter 192 62316341153 := by
  decide +kernel
/-- Cell 18 at j = 45: u = 93347 + 45*524288 = 23686307, B = 13643312914, arrivals 121/232. -/
theorem cell18_arrivals :
    iter 121 13643312914 = 1 ∧ iter 232 122789816225 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13643312914 ↔ P 122789816225 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 13643312914 ≠ iter k 122789816225 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 45: u = 409824419 + 45*452984832 = 20794141859, B = 11977425710866, arrivals 142/302. -/
theorem cell28_arrivals :
    iter 142 11977425710866 = 1 ∧ iter 302 107796831397793 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11977425710866 ↔ P 107796831397793 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 301, value 2. -/
theorem cell28_meet : iter 301 11977425710866 = iter 301 107796831397793 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 45: [0, 1, 6, 7, 9, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 51922 ≠ iter k 467297 ∧
    iter k 104338 ≠ iter k 939041 ∧
    iter k 3374866 ≠ iter k 30373793 ∧
    iter k 6655762 ≠ iter k 59901857 ∧
    iter k 26930962 ≠ iter k 242378657 ∧
    iter k 426536722 ≠ iter k 3838830497 ∧
    iter k 3413405458 ≠ iter k 30720649121 ∧
    iter k 13643312914 ≠ iter k 122789816225 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ45
