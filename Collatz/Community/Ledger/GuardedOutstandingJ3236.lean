set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3236.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3236, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3236 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3236.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3236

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










/-- Cell 0 at j = 3236: u = 0 + 3236*2 = 6472, B = 3727954, arrivals 95/125. -/
theorem cell0_arrivals :
    iter 95 3727954 = 1 ∧ iter 125 33551585 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3727954 ↔ P 33551585 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 124, value 2. -/
theorem cell0_meet : iter 124 3727954 = iter 124 33551585 := by
  decide +kernel
/-- Cell 1 at j = 3236: u = 1 + 3236*4 = 12945, B = 7456402, arrivals 115/175. -/
theorem cell1_arrivals :
    iter 115 7456402 = 1 ∧ iter 175 67107617 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7456402 ↔ P 67107617 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 174, value 2. -/
theorem cell1_meet : iter 174 7456402 = iter 174 67107617 := by
  decide +kernel
/-- Cell 2 at j = 3236: u = 7 + 3236*8 = 25895, B = 14915602, arrivals 154/154. -/
theorem cell2_arrivals :
    iter 154 14915602 = 1 ∧ iter 154 134240417 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14915602 ↔ P 134240417 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 26, value 1063064. -/
theorem cell2_meet : iter 26 14915602 = iter 26 134240417 := by
  decide +kernel
/-- Cell 3 at j = 3236: u = 11 + 3236*16 = 51787, B = 29829394, arrivals 177/177. -/
theorem cell3_arrivals :
    iter 177 29829394 = 1 ∧ iter 177 268464545 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29829394 ↔ P 268464545 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 73, value 1036739. -/
theorem cell3_meet : iter 73 29829394 = iter 73 268464545 := by
  decide +kernel
/-- Cell 4 at j = 3236: u = 19 + 3236*32 = 103571, B = 59656978, arrivals 164/164. -/
theorem cell4_arrivals :
    iter 164 59656978 = 1 ∧ iter 164 536912801 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59656978 ↔ P 536912801 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 20, value 3359495. -/
theorem cell4_meet : iter 20 59656978 = iter 20 536912801 := by
  decide +kernel
/-- Cell 5 at j = 3236: u = 3 + 3236*64 = 207107, B = 119293714, arrivals 165/184. -/
theorem cell5_arrivals :
    iter 165 119293714 = 1 ∧ iter 184 1073643425 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119293714 ↔ P 1073643425 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 119293714 ≠ iter k 1073643425 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3236: u = 99 + 3236*128 = 414307, B = 238640914, arrivals 120/120. -/
theorem cell6_arrivals :
    iter 120 238640914 = 1 ∧ iter 120 2147768225 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238640914 ↔ P 2147768225 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 55, value 50510. -/
theorem cell6_meet : iter 55 238640914 = iter 55 2147768225 := by
  decide +kernel
/-- Cell 7 at j = 3236: u = 35 + 3236*256 = 828451, B = 477187858, arrivals 159/159. -/
theorem cell7_arrivals :
    iter 159 477187858 = 1 ∧ iter 159 4294690721 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 477187858 ↔ P 4294690721 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 47772668. -/
theorem cell7_meet : iter 16 477187858 = iter 16 4294690721 := by
  decide +kernel
/-- Cell 8 at j = 3236: u = 419 + 3236*512 = 1657251, B = 954576658, arrivals 160/160. -/
theorem cell8_arrivals :
    iter 160 954576658 = 1 ∧ iter 160 8591189921 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 954576658 ↔ P 8591189921 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 154, value 20. -/
theorem cell8_meet : iter 154 954576658 = iter 154 8591189921 := by
  decide +kernel
/-- Cell 9 at j = 3236: u = 675 + 3236*1024 = 3314339, B = 1909059346, arrivals 123/169. -/
theorem cell9_arrivals :
    iter 123 1909059346 = 1 ∧ iter 169 17181534113 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1909059346 ↔ P 17181534113 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 168, value 2. -/
theorem cell9_meet : iter 168 1909059346 = iter 168 17181534113 := by
  decide +kernel
/-- Cell 10 at j = 3236: u = 163 + 3236*2048 = 6627491, B = 3817434898, arrivals 105/208. -/
theorem cell10_arrivals :
    iter 105 3817434898 = 1 ∧ iter 208 34356914081 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3817434898 ↔ P 34356914081 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3817434898 ≠ iter k 34356914081 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3236: u = 1187 + 3236*4096 = 13255843, B = 7635365650, arrivals 182/182. -/
theorem cell11_arrivals :
    iter 182 7635365650 = 1 ∧ iter 182 68718290849 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7635365650 ↔ P 68718290849 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 120930266. -/
theorem cell11_meet : iter 25 7635365650 = iter 25 68718290849 := by
  decide +kernel
/-- Cell 12 at j = 3236: u = 7331 + 3236*8192 = 26516643, B = 15273586450, arrivals 126/202. -/
theorem cell12_arrivals :
    iter 126 15273586450 = 1 ∧ iter 202 137462278049 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15273586450 ↔ P 137462278049 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 201, value 2. -/
theorem cell12_meet : iter 201 15273586450 = iter 201 137462278049 := by
  decide +kernel
/-- Cell 13 at j = 3236: u = 3235 + 3236*16384 = 53021859, B = 30540590866, arrivals 222/192. -/
theorem cell13_arrivals :
    iter 222 30540590866 = 1 ∧ iter 192 274865317793 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30540590866 ↔ P 274865317793 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 221, value 2. -/
theorem cell13_meet : iter 221 30540590866 = iter 221 274865317793 := by
  decide +kernel
/-- Cell 14 at j = 3236: u = 11427 + 3236*32768 = 106048675, B = 61084036882, arrivals 128/174. -/
theorem cell14_arrivals :
    iter 128 61084036882 = 1 ∧ iter 174 549756331937 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61084036882 ↔ P 549756331937 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 173, value 2. -/
theorem cell14_meet : iter 173 61084036882 = iter 173 549756331937 := by
  decide +kernel
/-- Cell 16 at j = 3236: u = 27811 + 3236*131072 = 424176803, B = 244325838610, arrivals 195/168. -/
theorem cell16_arrivals :
    iter 195 244325838610 = 1 ∧ iter 168 2198932547489 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244325838610 ↔ P 2198932547489 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 244325838610 ≠ iter k 2198932547489 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3236: u = 224419 + 3236*262144 = 848522403, B = 488748904210, arrivals 112/191. -/
theorem cell17_arrivals :
    iter 112 488748904210 = 1 ∧ iter 191 4398740137889 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 488748904210 ↔ P 4398740137889 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 488748904210 ≠ iter k 4398740137889 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3236: u = 93347 + 3236*524288 = 1696689315, B = 977293045522, arrivals 140/197. -/
theorem cell18_arrivals :
    iter 140 977293045522 = 1 ∧ iter 197 8795637409697 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 977293045522 ↔ P 8795637409697 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 977293045522 ≠ iter k 8795637409697 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3236: u = 409824419 + 3236*452984832 = 1466268740771, B = 844570794684178, arrivals 183/286. -/
theorem cell28_arrivals :
    iter 183 844570794684178 = 1 ∧ iter 286 7601137152157601 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 844570794684178 ↔ P 7601137152157601 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 844570794684178 ≠ iter k 7601137152157601 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3236: [5, 10, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 119293714 ≠ iter k 1073643425 ∧
    iter k 3817434898 ≠ iter k 34356914081 ∧
    iter k 244325838610 ≠ iter k 2198932547489 ∧
    iter k 488748904210 ≠ iter k 4398740137889 ∧
    iter k 977293045522 ≠ iter k 8795637409697 ∧
    iter k 844570794684178 ≠ iter k 7601137152157601 :=
  ⟨cell5_never_meet k, cell10_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3236
