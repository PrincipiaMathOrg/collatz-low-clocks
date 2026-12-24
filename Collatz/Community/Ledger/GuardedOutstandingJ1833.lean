set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1833.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1833, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1833 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1833.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1833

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










/-- Cell 0 at j = 1833: u = 0 + 1833*2 = 3666, B = 2111698, arrivals 72/118. -/
theorem cell0_arrivals :
    iter 72 2111698 = 1 ∧ iter 118 19005281 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2111698 ↔ P 19005281 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 117, value 2. -/
theorem cell0_meet : iter 117 2111698 = iter 117 19005281 := by
  decide +kernel
/-- Cell 1 at j = 1833: u = 1 + 1833*4 = 7333, B = 4223890, arrivals 87/87. -/
theorem cell1_arrivals :
    iter 87 4223890 = 1 ∧ iter 87 38015009 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4223890 ↔ P 38015009 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 80, value 128. -/
theorem cell1_meet : iter 80 4223890 = iter 80 38015009 := by
  decide +kernel
/-- Cell 2 at j = 1833: u = 7 + 1833*8 = 14671, B = 8450578, arrivals 131/131. -/
theorem cell2_arrivals :
    iter 131 8450578 = 1 ∧ iter 131 76055201 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8450578 ↔ P 76055201 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 54, value 398. -/
theorem cell2_meet : iter 54 8450578 = iter 54 76055201 := by
  decide +kernel
/-- Cell 3 at j = 1833: u = 11 + 1833*16 = 29339, B = 16899346, arrivals 197/197. -/
theorem cell3_arrivals :
    iter 197 16899346 = 1 ∧ iter 197 152094113 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16899346 ↔ P 152094113 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 23, value 3211859. -/
theorem cell3_meet : iter 23 16899346 = iter 23 152094113 := by
  decide +kernel
/-- Cell 4 at j = 1833: u = 19 + 1833*32 = 58675, B = 33796882, arrivals 198/198. -/
theorem cell4_arrivals :
    iter 198 33796882 = 1 ∧ iter 198 304171937 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33796882 ↔ P 304171937 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 53, value 2317673. -/
theorem cell4_meet : iter 53 33796882 = iter 53 304171937 := by
  decide +kernel
/-- Cell 5 at j = 1833: u = 3 + 1833*64 = 117315, B = 67573522, arrivals 91/161. -/
theorem cell5_arrivals :
    iter 91 67573522 = 1 ∧ iter 161 608161697 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67573522 ↔ P 608161697 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 160, value 2. -/
theorem cell5_meet : iter 160 67573522 = iter 160 608161697 := by
  decide +kernel
/-- Cell 6 at j = 1833: u = 99 + 1833*128 = 234723, B = 135200530, arrivals 92/124. -/
theorem cell6_arrivals :
    iter 92 135200530 = 1 ∧ iter 124 1216804769 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135200530 ↔ P 1216804769 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 123, value 2. -/
theorem cell6_meet : iter 123 135200530 = iter 123 1216804769 := by
  decide +kernel
/-- Cell 7 at j = 1833: u = 35 + 1833*256 = 469283, B = 270307090, arrivals 163/163. -/
theorem cell7_arrivals :
    iter 163 270307090 = 1 ∧ iter 163 2432763809 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270307090 ↔ P 2432763809 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 40591847. -/
theorem cell7_meet : iter 17 270307090 = iter 17 2432763809 := by
  decide +kernel
/-- Cell 8 at j = 1833: u = 419 + 1833*512 = 938915, B = 540815122, arrivals 80/80. -/
theorem cell8_arrivals :
    iter 80 540815122 = 1 ∧ iter 80 4867336097 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 540815122 ↔ P 4867336097 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 30455201. -/
theorem cell8_meet : iter 20 540815122 = iter 20 4867336097 := by
  decide +kernel
/-- Cell 9 at j = 1833: u = 675 + 1833*1024 = 1877667, B = 1081536274, arrivals 95/95. -/
theorem cell9_arrivals :
    iter 95 1081536274 = 1 ∧ iter 95 9733826465 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1081536274 ↔ P 9733826465 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 30452555. -/
theorem cell9_meet : iter 21 1081536274 = iter 21 9733826465 := by
  decide +kernel
/-- Cell 10 at j = 1833: u = 163 + 1833*2048 = 3754147, B = 2162388754, arrivals 147/128. -/
theorem cell10_arrivals :
    iter 147 2162388754 = 1 ∧ iter 128 19461498785 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2162388754 ↔ P 19461498785 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2162388754 ≠ iter k 19461498785 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1833: u = 1187 + 1833*4096 = 7509155, B = 4325273362, arrivals 129/129. -/
theorem cell11_arrivals :
    iter 129 4325273362 = 1 ∧ iter 129 38927460257 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4325273362 ↔ P 38927460257 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 77067497. -/
theorem cell11_meet : iter 28 4325273362 = iter 28 38927460257 := by
  decide +kernel
/-- Cell 12 at j = 1833: u = 7331 + 1833*8192 = 15023267, B = 8653401874, arrivals 141/133. -/
theorem cell12_arrivals :
    iter 141 8653401874 = 1 ∧ iter 133 77880616865 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8653401874 ↔ P 77880616865 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 140, value 2. -/
theorem cell12_meet : iter 140 8653401874 = iter 140 77880616865 := by
  decide +kernel
/-- Cell 13 at j = 1833: u = 3235 + 1833*16384 = 30035107, B = 17300221714, arrivals 131/188. -/
theorem cell13_arrivals :
    iter 131 17300221714 = 1 ∧ iter 188 155701995425 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17300221714 ↔ P 155701995425 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17300221714 ≠ iter k 155701995425 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1833: u = 11427 + 1833*32768 = 60075171, B = 34603298578, arrivals 132/132. -/
theorem cell14_arrivals :
    iter 132 34603298578 = 1 ∧ iter 132 311429687201 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34603298578 ↔ P 311429687201 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 61, value 83423648. -/
theorem cell14_meet : iter 61 34603298578 = iter 61 311429687201 := by
  decide +kernel
/-- Cell 16 at j = 1833: u = 27811 + 1833*131072 = 240282787, B = 138402885394, arrivals 191/199. -/
theorem cell16_arrivals :
    iter 191 138402885394 = 1 ∧ iter 199 1245625968545 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138402885394 ↔ P 1245625968545 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 198, value 2. -/
theorem cell16_meet : iter 198 138402885394 = iter 198 1245625968545 := by
  decide +kernel
/-- Cell 17 at j = 1833: u = 224419 + 1833*262144 = 480734371, B = 276902997778, arrivals 200/200. -/
theorem cell17_arrivals :
    iter 200 276902997778 = 1 ∧ iter 200 2492126980001 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276902997778 ↔ P 2492126980001 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 108, value 49619. -/
theorem cell17_meet : iter 108 276902997778 = iter 108 2492126980001 := by
  decide +kernel
/-- Cell 18 at j = 1833: u = 93347 + 1833*524288 = 961113251, B = 553601232658, arrivals 231/212. -/
theorem cell18_arrivals :
    iter 231 553601232658 = 1 ∧ iter 212 4982411093921 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 553601232658 ↔ P 4982411093921 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 553601232658 ≠ iter k 4982411093921 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1833: u = 409824419 + 1833*452984832 = 830731021475, B = 478501068369682, arrivals 198/198. -/
theorem cell28_arrivals :
    iter 198 478501068369682 = 1 ∧ iter 198 4306509615327137 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 478501068369682 ↔ P 4306509615327137 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 149869461809. -/
theorem cell28_meet : iter 37 478501068369682 = iter 37 4306509615327137 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 1833: [10, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2162388754 ≠ iter k 19461498785 ∧
    iter k 17300221714 ≠ iter k 155701995425 ∧
    iter k 553601232658 ≠ iter k 4982411093921 :=
  ⟨cell10_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1833
