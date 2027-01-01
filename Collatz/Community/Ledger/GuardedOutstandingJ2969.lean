set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2969.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2969, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2969 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2969.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2969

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










/-- Cell 0 at j = 2969: u = 0 + 2969*2 = 5938, B = 3420370, arrivals 55/106. -/
theorem cell0_arrivals :
    iter 55 3420370 = 1 ∧ iter 106 30783329 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3420370 ↔ P 30783329 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3420370 ≠ iter k 30783329 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2969: u = 1 + 2969*4 = 11877, B = 6841234, arrivals 145/172. -/
theorem cell1_arrivals :
    iter 145 6841234 = 1 ∧ iter 172 61571105 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6841234 ↔ P 61571105 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6841234 ≠ iter k 61571105 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2969: u = 7 + 2969*8 = 23759, B = 13685266, arrivals 146/89. -/
theorem cell2_arrivals :
    iter 146 13685266 = 1 ∧ iter 89 123167393 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13685266 ↔ P 123167393 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13685266 ≠ iter k 123167393 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2969: u = 11 + 2969*16 = 47515, B = 27368722, arrivals 158/158. -/
theorem cell3_arrivals :
    iter 158 27368722 = 1 ∧ iter 158 246318497 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27368722 ↔ P 246318497 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 46, value 988616. -/
theorem cell3_meet : iter 46 27368722 = iter 46 246318497 := by
  decide +kernel
/-- Cell 4 at j = 2969: u = 19 + 2969*32 = 95027, B = 54735634, arrivals 148/175. -/
theorem cell4_arrivals :
    iter 148 54735634 = 1 ∧ iter 175 492620705 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54735634 ↔ P 492620705 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 54735634 ≠ iter k 492620705 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2969: u = 3 + 2969*64 = 190019, B = 109451026, arrivals 130/149. -/
theorem cell5_arrivals :
    iter 130 109451026 = 1 ∧ iter 149 985059233 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109451026 ↔ P 985059233 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 109451026 ≠ iter k 985059233 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2969: u = 99 + 2969*128 = 380131, B = 218955538, arrivals 161/150. -/
theorem cell6_arrivals :
    iter 161 218955538 = 1 ∧ iter 150 1970599841 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218955538 ↔ P 1970599841 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 218955538 ≠ iter k 1970599841 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2969: u = 35 + 2969*256 = 760099, B = 437817106, arrivals 97/97. -/
theorem cell7_arrivals :
    iter 97 437817106 = 1 ∧ iter 97 3940353953 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 437817106 ↔ P 3940353953 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 65746721. -/
theorem cell7_meet : iter 17 437817106 = iter 17 3940353953 := by
  decide +kernel
/-- Cell 8 at j = 2969: u = 419 + 2969*512 = 1520547, B = 875835154, arrivals 147/171. -/
theorem cell8_arrivals :
    iter 147 875835154 = 1 ∧ iter 171 7882516385 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 875835154 ↔ P 7882516385 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 170, value 2. -/
theorem cell8_meet : iter 170 875835154 = iter 170 7882516385 := by
  decide +kernel
/-- Cell 9 at j = 2969: u = 675 + 2969*1024 = 3040931, B = 1751576338, arrivals 164/134. -/
theorem cell9_arrivals :
    iter 164 1751576338 = 1 ∧ iter 134 15764187041 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1751576338 ↔ P 15764187041 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 163, value 2. -/
theorem cell9_meet : iter 163 1751576338 = iter 163 15764187041 := by
  decide +kernel
/-- Cell 10 at j = 2969: u = 163 + 2969*2048 = 6080675, B = 3502468882, arrivals 238/135. -/
theorem cell10_arrivals :
    iter 238 3502468882 = 1 ∧ iter 135 31522219937 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3502468882 ↔ P 31522219937 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3502468882 ≠ iter k 31522219937 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2969: u = 1187 + 2969*4096 = 12162211, B = 7005433618, arrivals 117/117. -/
theorem cell11_arrivals :
    iter 117 7005433618 = 1 ∧ iter 117 63048902561 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7005433618 ↔ P 63048902561 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 166429937. -/
theorem cell11_meet : iter 26 7005433618 = iter 26 63048902561 := by
  decide +kernel
/-- Cell 12 at j = 2969: u = 7331 + 2969*8192 = 24329379, B = 14013722386, arrivals 175/183. -/
theorem cell12_arrivals :
    iter 175 14013722386 = 1 ∧ iter 183 126123501473 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14013722386 ↔ P 126123501473 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 182, value 2. -/
theorem cell12_meet : iter 182 14013722386 = iter 182 126123501473 := by
  decide +kernel
/-- Cell 13 at j = 2969: u = 3235 + 2969*16384 = 48647331, B = 28020862738, arrivals 214/268. -/
theorem cell13_arrivals :
    iter 214 28020862738 = 1 ∧ iter 268 252187764641 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28020862738 ↔ P 252187764641 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 267, value 2. -/
theorem cell13_meet : iter 267 28020862738 = iter 267 252187764641 := by
  decide +kernel
/-- Cell 14 at j = 2969: u = 11427 + 2969*32768 = 97299619, B = 56044580626, arrivals 169/177. -/
theorem cell14_arrivals :
    iter 169 56044580626 = 1 ∧ iter 177 504401225633 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56044580626 ↔ P 504401225633 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 176, value 2. -/
theorem cell14_meet : iter 176 56044580626 = iter 176 504401225633 := by
  decide +kernel
/-- Cell 16 at j = 2969: u = 27811 + 2969*131072 = 389180579, B = 224168013586, arrivals 155/141. -/
theorem cell16_arrivals :
    iter 155 224168013586 = 1 ∧ iter 141 2017512122273 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224168013586 ↔ P 2017512122273 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 154, value 2. -/
theorem cell16_meet : iter 154 224168013586 = iter 154 2017512122273 := by
  decide +kernel
/-- Cell 17 at j = 2969: u = 224419 + 2969*262144 = 778529955, B = 448433254162, arrivals 142/245. -/
theorem cell17_arrivals :
    iter 142 448433254162 = 1 ∧ iter 245 4035899287457 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 448433254162 ↔ P 4035899287457 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 448433254162 ≠ iter k 4035899287457 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2969: u = 93347 + 2969*524288 = 1556704419, B = 896661745426, arrivals 157/189. -/
theorem cell18_arrivals :
    iter 157 896661745426 = 1 ∧ iter 189 8069955708833 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 896661745426 ↔ P 8069955708833 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 188, value 2. -/
theorem cell18_meet : iter 188 896661745426 = iter 188 8069955708833 := by
  decide +kernel
/-- Cell 28 at j = 2969: u = 409824419 + 2969*452984832 = 1345321790627, B = 774905351401234, arrivals 251/251. -/
theorem cell28_arrivals :
    iter 251 774905351401234 = 1 ∧ iter 251 6974148162611105 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 774905351401234 ↔ P 6974148162611105 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 161803397657. -/
theorem cell28_meet : iter 36 774905351401234 = iter 36 6974148162611105 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2969: [0, 1, 2, 4, 5, 6, 10, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3420370 ≠ iter k 30783329 ∧
    iter k 6841234 ≠ iter k 61571105 ∧
    iter k 13685266 ≠ iter k 123167393 ∧
    iter k 54735634 ≠ iter k 492620705 ∧
    iter k 109451026 ≠ iter k 985059233 ∧
    iter k 218955538 ≠ iter k 1970599841 ∧
    iter k 3502468882 ≠ iter k 31522219937 ∧
    iter k 448433254162 ≠ iter k 4035899287457 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2969
