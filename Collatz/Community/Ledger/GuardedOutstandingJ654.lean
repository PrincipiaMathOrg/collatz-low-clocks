set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 654.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 654, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 654 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 654.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ654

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










/-- Cell 0 at j = 654: u = 0 + 654*2 = 1308, B = 753490, arrivals 164/164. -/
theorem cell0_arrivals :
    iter 164 753490 = 1 ∧ iter 164 6781409 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 753490 ↔ P 6781409 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 58, value 392384. -/
theorem cell0_meet : iter 58 753490 = iter 58 6781409 := by
  decide +kernel
/-- Cell 1 at j = 654: u = 1 + 654*4 = 2617, B = 1507474, arrivals 119/46. -/
theorem cell1_arrivals :
    iter 119 1507474 = 1 ∧ iter 46 13567265 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1507474 ↔ P 13567265 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1507474 ≠ iter k 13567265 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 654: u = 7 + 654*8 = 5239, B = 3017746, arrivals 250/90. -/
theorem cell2_arrivals :
    iter 250 3017746 = 1 ∧ iter 90 27159713 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3017746 ↔ P 27159713 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 249, value 2. -/
theorem cell2_meet : iter 249 3017746 = iter 249 27159713 := by
  decide +kernel
/-- Cell 3 at j = 654: u = 11 + 654*16 = 10475, B = 6033682, arrivals 113/94. -/
theorem cell3_arrivals :
    iter 113 6033682 = 1 ∧ iter 94 54303137 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6033682 ↔ P 54303137 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6033682 ≠ iter k 54303137 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 654: u = 19 + 654*32 = 20947, B = 12065554, arrivals 111/95. -/
theorem cell4_arrivals :
    iter 111 12065554 = 1 ∧ iter 95 108589985 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12065554 ↔ P 108589985 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 110, value 2. -/
theorem cell4_meet : iter 110 12065554 = iter 110 108589985 := by
  decide +kernel
/-- Cell 5 at j = 654: u = 3 + 654*64 = 41859, B = 24110866, arrivals 66/169. -/
theorem cell5_arrivals :
    iter 66 24110866 = 1 ∧ iter 169 216997793 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24110866 ↔ P 216997793 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 24110866 ≠ iter k 216997793 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 654: u = 99 + 654*128 = 83811, B = 48275218, arrivals 94/170. -/
theorem cell6_arrivals :
    iter 94 48275218 = 1 ∧ iter 170 434476961 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48275218 ↔ P 434476961 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 169, value 2. -/
theorem cell6_meet : iter 169 48275218 = iter 169 434476961 := by
  decide +kernel
/-- Cell 7 at j = 654: u = 35 + 654*256 = 167459, B = 96456466, arrivals 98/98. -/
theorem cell7_arrivals :
    iter 98 96456466 = 1 ∧ iter 98 868108193 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96456466 ↔ P 868108193 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 23, value 2036927. -/
theorem cell7_meet : iter 23 96456466 = iter 23 868108193 := by
  decide +kernel
/-- Cell 8 at j = 654: u = 419 + 654*512 = 335267, B = 193113874, arrivals 153/153. -/
theorem cell8_arrivals :
    iter 153 193113874 = 1 ∧ iter 153 1738024865 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193113874 ↔ P 1738024865 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 21749843. -/
theorem cell8_meet : iter 19 193113874 = iter 19 1738024865 := by
  decide +kernel
/-- Cell 9 at j = 654: u = 675 + 654*1024 = 670371, B = 386133778, arrivals 119/116. -/
theorem cell9_arrivals :
    iter 119 386133778 = 1 ∧ iter 116 3475204001 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 386133778 ↔ P 3475204001 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 386133778 ≠ iter k 3475204001 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 654: u = 163 + 654*2048 = 1339555, B = 771583762, arrivals 128/117. -/
theorem cell10_arrivals :
    iter 128 771583762 = 1 ∧ iter 117 6944253857 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 771583762 ↔ P 6944253857 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 771583762 ≠ iter k 6944253857 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 654: u = 1187 + 654*4096 = 2679971, B = 1543663378, arrivals 102/118. -/
theorem cell11_arrivals :
    iter 102 1543663378 = 1 ∧ iter 118 13892970401 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1543663378 ↔ P 13892970401 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 117, value 2. -/
theorem cell11_meet : iter 117 1543663378 = iter 117 13892970401 := by
  decide +kernel
/-- Cell 12 at j = 654: u = 7331 + 654*8192 = 5364899, B = 3090181906, arrivals 260/119. -/
theorem cell12_arrivals :
    iter 260 3090181906 = 1 ∧ iter 119 27811637153 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3090181906 ↔ P 27811637153 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3090181906 ≠ iter k 27811637153 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 654: u = 3235 + 654*16384 = 10718371, B = 6173781778, arrivals 177/139. -/
theorem cell13_arrivals :
    iter 177 6173781778 = 1 ∧ iter 139 55564036001 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6173781778 ↔ P 55564036001 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 176, value 2. -/
theorem cell13_meet : iter 176 6173781778 = iter 176 55564036001 := by
  decide +kernel
/-- Cell 14 at j = 654: u = 11427 + 654*32768 = 21441699, B = 12350418706, arrivals 132/159. -/
theorem cell14_arrivals :
    iter 132 12350418706 = 1 ∧ iter 159 111153768353 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12350418706 ↔ P 111153768353 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 12350418706 ≠ iter k 111153768353 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 654: u = 27811 + 654*131072 = 85748899, B = 49391365906, arrivals 161/218. -/
theorem cell16_arrivals :
    iter 161 49391365906 = 1 ∧ iter 218 444522293153 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49391365906 ↔ P 444522293153 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 49391365906 ≠ iter k 444522293153 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 654: u = 224419 + 654*262144 = 171666595, B = 98879958802, arrivals 105/311. -/
theorem cell17_arrivals :
    iter 105 98879958802 = 1 ∧ iter 311 889919629217 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98879958802 ↔ P 889919629217 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 310, value 2. -/
theorem cell17_meet : iter 310 98879958802 = iter 310 889919629217 := by
  decide +kernel
/-- Cell 18 at j = 654: u = 93347 + 654*524288 = 342977699, B = 197555154706, arrivals 174/174. -/
theorem cell18_arrivals :
    iter 174 197555154706 = 1 ∧ iter 174 1777996392353 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197555154706 ↔ P 1777996392353 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 40, value 23203307. -/
theorem cell18_meet : iter 40 197555154706 = iter 40 1777996392353 := by
  decide +kernel
/-- Cell 28 at j = 654: u = 409824419 + 654*452984832 = 296661904547, B = 170877257019154, arrivals 309/309. -/
theorem cell28_arrivals :
    iter 309 170877257019154 = 1 ∧ iter 309 1537895313172385 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170877257019154 ↔ P 1537895313172385 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 91, value 203897135. -/
theorem cell28_meet : iter 91 170877257019154 = iter 91 1537895313172385 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 654: [1, 3, 5, 9, 10, 12, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1507474 ≠ iter k 13567265 ∧
    iter k 6033682 ≠ iter k 54303137 ∧
    iter k 24110866 ≠ iter k 216997793 ∧
    iter k 386133778 ≠ iter k 3475204001 ∧
    iter k 771583762 ≠ iter k 6944253857 ∧
    iter k 3090181906 ≠ iter k 27811637153 ∧
    iter k 12350418706 ≠ iter k 111153768353 ∧
    iter k 49391365906 ≠ iter k 444522293153 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ654
