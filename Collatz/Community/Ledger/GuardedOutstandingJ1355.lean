set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1355.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1355, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1355 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1355.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1355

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










/-- Cell 0 at j = 1355: u = 0 + 1355*2 = 2710, B = 1561042, arrivals 135/146. -/
theorem cell0_arrivals :
    iter 135 1561042 = 1 ∧ iter 146 14049377 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1561042 ↔ P 14049377 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1561042 ≠ iter k 14049377 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1355: u = 1 + 1355*4 = 5421, B = 3122578, arrivals 90/193. -/
theorem cell1_arrivals :
    iter 90 3122578 = 1 ∧ iter 193 28103201 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3122578 ↔ P 28103201 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3122578 ≠ iter k 28103201 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1355: u = 7 + 1355*8 = 10847, B = 6247954, arrivals 137/194. -/
theorem cell2_arrivals :
    iter 137 6247954 = 1 ∧ iter 194 56231585 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6247954 ↔ P 56231585 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6247954 ≠ iter k 56231585 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1355: u = 11 + 1355*16 = 21691, B = 12494098, arrivals 122/92. -/
theorem cell3_arrivals :
    iter 122 12494098 = 1 ∧ iter 92 112446881 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12494098 ↔ P 112446881 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 121, value 2. -/
theorem cell3_meet : iter 121 12494098 = iter 121 112446881 := by
  decide +kernel
/-- Cell 4 at j = 1355: u = 19 + 1355*32 = 43379, B = 24986386, arrivals 123/139. -/
theorem cell4_arrivals :
    iter 123 24986386 = 1 ∧ iter 139 224877473 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24986386 ↔ P 224877473 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 138, value 2. -/
theorem cell4_meet : iter 138 24986386 = iter 138 224877473 := by
  decide +kernel
/-- Cell 5 at j = 1355: u = 3 + 1355*64 = 86723, B = 49952530, arrivals 124/108. -/
theorem cell5_arrivals :
    iter 124 49952530 = 1 ∧ iter 108 449572769 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49952530 ↔ P 449572769 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 123, value 2. -/
theorem cell5_meet : iter 123 49952530 = iter 123 449572769 := by
  decide +kernel
/-- Cell 6 at j = 1355: u = 99 + 1355*128 = 173539, B = 99958546, arrivals 109/133. -/
theorem cell6_arrivals :
    iter 109 99958546 = 1 ∧ iter 133 899626913 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99958546 ↔ P 899626913 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 132, value 2. -/
theorem cell6_meet : iter 132 99958546 = iter 132 899626913 := by
  decide +kernel
/-- Cell 7 at j = 1355: u = 35 + 1355*256 = 346915, B = 199823122, arrivals 134/161. -/
theorem cell7_arrivals :
    iter 134 199823122 = 1 ∧ iter 161 1798408097 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199823122 ↔ P 1798408097 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 199823122 ≠ iter k 1798408097 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1355: u = 419 + 1355*512 = 694179, B = 399847186, arrivals 97/97. -/
theorem cell8_arrivals :
    iter 97 399847186 = 1 ∧ iter 97 3598624673 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 399847186 ↔ P 3598624673 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 87, value 11. -/
theorem cell8_meet : iter 87 399847186 = iter 87 3598624673 := by
  decide +kernel
/-- Cell 9 at j = 1355: u = 675 + 1355*1024 = 1388195, B = 799600402, arrivals 112/136. -/
theorem cell9_arrivals :
    iter 112 799600402 = 1 ∧ iter 136 7196403617 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 799600402 ↔ P 7196403617 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 135, value 2. -/
theorem cell9_meet : iter 135 799600402 = iter 135 7196403617 := by
  decide +kernel
/-- Cell 10 at j = 1355: u = 163 + 1355*2048 = 2775203, B = 1598517010, arrivals 99/202. -/
theorem cell10_arrivals :
    iter 99 1598517010 = 1 ∧ iter 202 14386653089 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1598517010 ↔ P 14386653089 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1598517010 ≠ iter k 14386653089 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1355: u = 1187 + 1355*4096 = 5551267, B = 3197529874, arrivals 165/168. -/
theorem cell11_arrivals :
    iter 165 3197529874 = 1 ∧ iter 168 28777768865 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3197529874 ↔ P 28777768865 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3197529874 ≠ iter k 28777768865 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1355: u = 7331 + 1355*8192 = 11107491, B = 6397914898, arrivals 131/177. -/
theorem cell12_arrivals :
    iter 131 6397914898 = 1 ∧ iter 177 57581234081 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6397914898 ↔ P 57581234081 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 176, value 2. -/
theorem cell12_meet : iter 176 6397914898 = iter 176 57581234081 := by
  decide +kernel
/-- Cell 13 at j = 1355: u = 3235 + 1355*16384 = 22203555, B = 12789247762, arrivals 167/186. -/
theorem cell13_arrivals :
    iter 167 12789247762 = 1 ∧ iter 186 115103229857 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12789247762 ↔ P 115103229857 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 12789247762 ≠ iter k 115103229857 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1355: u = 11427 + 1355*32768 = 44412067, B = 25581350674, arrivals 168/233. -/
theorem cell14_arrivals :
    iter 168 25581350674 = 1 ∧ iter 233 230232156065 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25581350674 ↔ P 230232156065 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 25581350674 ≠ iter k 230232156065 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1355: u = 27811 + 1355*131072 = 177630371, B = 102315093778, arrivals 265/173. -/
theorem cell16_arrivals :
    iter 265 102315093778 = 1 ∧ iter 173 920835844001 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102315093778 ↔ P 920835844001 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 264, value 2. -/
theorem cell16_meet : iter 264 102315093778 = iter 264 920835844001 := by
  decide +kernel
/-- Cell 17 at j = 1355: u = 224419 + 1355*262144 = 355429539, B = 204727414546, arrivals 209/217. -/
theorem cell17_arrivals :
    iter 209 204727414546 = 1 ∧ iter 217 1842546730913 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204727414546 ↔ P 1842546730913 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 216, value 2. -/
theorem cell17_meet : iter 216 204727414546 = iter 216 1842546730913 := by
  decide +kernel
/-- Cell 18 at j = 1355: u = 93347 + 1355*524288 = 710503587, B = 409250066194, arrivals 218/121. -/
theorem cell18_arrivals :
    iter 218 409250066194 = 1 ∧ iter 121 3683250595745 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 409250066194 ↔ P 3683250595745 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 409250066194 ≠ iter k 3683250595745 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1355: u = 409824419 + 1355*452984832 = 614204271779, B = 353781660544786, arrivals 234/188. -/
theorem cell28_arrivals :
    iter 234 353781660544786 = 1 ∧ iter 188 3184034944903073 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 353781660544786 ↔ P 3184034944903073 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 233, value 2. -/
theorem cell28_meet : iter 233 353781660544786 = iter 233 3184034944903073 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1355: [0, 1, 2, 7, 10, 11, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1561042 ≠ iter k 14049377 ∧
    iter k 3122578 ≠ iter k 28103201 ∧
    iter k 6247954 ≠ iter k 56231585 ∧
    iter k 199823122 ≠ iter k 1798408097 ∧
    iter k 1598517010 ≠ iter k 14386653089 ∧
    iter k 3197529874 ≠ iter k 28777768865 ∧
    iter k 12789247762 ≠ iter k 115103229857 ∧
    iter k 25581350674 ≠ iter k 230232156065 ∧
    iter k 409250066194 ≠ iter k 3683250595745 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1355
