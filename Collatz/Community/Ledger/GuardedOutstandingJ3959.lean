set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3959.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3959, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3959 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3959.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3959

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










/-- Cell 0 at j = 3959: u = 0 + 3959*2 = 7918, B = 4560850, arrivals 127/146. -/
theorem cell0_arrivals :
    iter 127 4560850 = 1 ∧ iter 146 41047649 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4560850 ↔ P 41047649 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4560850 ≠ iter k 41047649 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3959: u = 1 + 3959*4 = 15837, B = 9122194, arrivals 147/147. -/
theorem cell1_arrivals :
    iter 147 9122194 = 1 ∧ iter 147 82099745 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9122194 ↔ P 82099745 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 81, value 47. -/
theorem cell1_meet : iter 81 9122194 = iter 81 82099745 := by
  decide +kernel
/-- Cell 2 at j = 3959: u = 7 + 3959*8 = 31679, B = 18247186, arrivals 167/159. -/
theorem cell2_arrivals :
    iter 167 18247186 = 1 ∧ iter 159 164224673 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18247186 ↔ P 164224673 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 166, value 2. -/
theorem cell2_meet : iter 166 18247186 = iter 166 164224673 := by
  decide +kernel
/-- Cell 3 at j = 3959: u = 11 + 3959*16 = 63355, B = 36492562, arrivals 149/144. -/
theorem cell3_arrivals :
    iter 149 36492562 = 1 ∧ iter 144 328433057 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36492562 ↔ P 328433057 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 36492562 ≠ iter k 328433057 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3959: u = 19 + 3959*32 = 126707, B = 72983314, arrivals 150/161. -/
theorem cell4_arrivals :
    iter 150 72983314 = 1 ∧ iter 161 656849825 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72983314 ↔ P 656849825 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 72983314 ≠ iter k 656849825 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3959: u = 3 + 3959*64 = 253379, B = 145946386, arrivals 151/97. -/
theorem cell5_arrivals :
    iter 151 145946386 = 1 ∧ iter 97 1313517473 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145946386 ↔ P 1313517473 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 150, value 2. -/
theorem cell5_meet : iter 150 145946386 = iter 150 1313517473 := by
  decide +kernel
/-- Cell 6 at j = 3959: u = 99 + 3959*128 = 506851, B = 291946258, arrivals 147/147. -/
theorem cell6_arrivals :
    iter 147 291946258 = 1 ∧ iter 147 2627516321 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291946258 ↔ P 2627516321 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 20807534. -/
theorem cell6_meet : iter 26 291946258 = iter 26 2627516321 := by
  decide +kernel
/-- Cell 7 at j = 3959: u = 35 + 3959*256 = 1013539, B = 583798546, arrivals 172/172. -/
theorem cell7_arrivals :
    iter 172 583798546 = 1 ∧ iter 172 5254186913 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 583798546 ↔ P 5254186913 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 26, value 41608370. -/
theorem cell7_meet : iter 26 583798546 = iter 26 5254186913 := by
  decide +kernel
/-- Cell 8 at j = 3959: u = 419 + 3959*512 = 2027427, B = 1167798034, arrivals 154/154. -/
theorem cell8_arrivals :
    iter 154 1167798034 = 1 ∧ iter 154 10510182305 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1167798034 ↔ P 10510182305 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 24661055. -/
theorem cell8_meet : iter 23 1167798034 = iter 23 10510182305 := by
  decide +kernel
/-- Cell 9 at j = 3959: u = 675 + 3959*1024 = 4054691, B = 2335502098, arrivals 166/155. -/
theorem cell9_arrivals :
    iter 166 2335502098 = 1 ∧ iter 155 21019518881 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2335502098 ↔ P 21019518881 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2335502098 ≠ iter k 21019518881 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3959: u = 163 + 3959*2048 = 8108195, B = 4670320402, arrivals 259/213. -/
theorem cell10_arrivals :
    iter 259 4670320402 = 1 ∧ iter 213 42032883617 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4670320402 ↔ P 42032883617 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 258, value 2. -/
theorem cell10_meet : iter 258 4670320402 = iter 258 42032883617 := by
  decide +kernel
/-- Cell 11 at j = 3959: u = 1187 + 3959*4096 = 16217251, B = 9341136658, arrivals 157/168. -/
theorem cell11_arrivals :
    iter 157 9341136658 = 1 ∧ iter 168 84070229921 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9341136658 ↔ P 84070229921 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9341136658 ≠ iter k 84070229921 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3959: u = 7331 + 3959*8192 = 32439459, B = 18685128466, arrivals 101/158. -/
theorem cell12_arrivals :
    iter 101 18685128466 = 1 ∧ iter 158 168166156193 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18685128466 ↔ P 168166156193 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18685128466 ≠ iter k 168166156193 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3959: u = 3235 + 3959*16384 = 64867491, B = 37363674898, arrivals 105/186. -/
theorem cell13_arrivals :
    iter 105 37363674898 = 1 ∧ iter 186 336273074081 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37363674898 ↔ P 336273074081 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 37363674898 ≠ iter k 336273074081 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3959: u = 11427 + 3959*32768 = 129739939, B = 74730204946, arrivals 141/171. -/
theorem cell14_arrivals :
    iter 141 74730204946 = 1 ∧ iter 171 672571844513 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74730204946 ↔ P 672571844513 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 170, value 2. -/
theorem cell14_meet : iter 170 74730204946 = iter 170 672571844513 := by
  decide +kernel
/-- Cell 16 at j = 3959: u = 27811 + 3959*131072 = 518941859, B = 298910510866, arrivals 143/143. -/
theorem cell16_arrivals :
    iter 143 298910510866 = 1 ∧ iter 143 2690194597793 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298910510866 ↔ P 2690194597793 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 133, value 11. -/
theorem cell16_meet : iter 133 298910510866 = iter 133 2690194597793 := by
  decide +kernel
/-- Cell 17 at j = 3959: u = 224419 + 3959*262144 = 1038052515, B = 597918248722, arrivals 144/182. -/
theorem cell17_arrivals :
    iter 144 597918248722 = 1 ∧ iter 182 5381264238497 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 597918248722 ↔ P 5381264238497 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 181, value 2. -/
theorem cell17_meet : iter 181 597918248722 = iter 181 5381264238497 := by
  decide +kernel
/-- Cell 18 at j = 3959: u = 93347 + 3959*524288 = 2075749539, B = 1195631734546, arrivals 248/191. -/
theorem cell18_arrivals :
    iter 248 1195631734546 = 1 ∧ iter 191 10760685610913 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1195631734546 ↔ P 10760685610913 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1195631734546 ≠ iter k 10760685610913 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3959: u = 409824419 + 3959*452984832 = 1793776774307, B = 1033215422000914, arrivals 180/180. -/
theorem cell28_arrivals :
    iter 180 1033215422000914 = 1 ∧ iter 180 9298938798008225 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1033215422000914 ↔ P 9298938798008225 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 90, value 3382364. -/
theorem cell28_meet : iter 90 1033215422000914 = iter 90 9298938798008225 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3959: [0, 3, 4, 9, 11, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4560850 ≠ iter k 41047649 ∧
    iter k 36492562 ≠ iter k 328433057 ∧
    iter k 72983314 ≠ iter k 656849825 ∧
    iter k 2335502098 ≠ iter k 21019518881 ∧
    iter k 9341136658 ≠ iter k 84070229921 ∧
    iter k 18685128466 ≠ iter k 168166156193 ∧
    iter k 37363674898 ≠ iter k 336273074081 ∧
    iter k 1195631734546 ≠ iter k 10760685610913 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3959
