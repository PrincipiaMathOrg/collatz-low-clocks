set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1648.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1648, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1648 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1648.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1648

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










/-- Cell 0 at j = 1648: u = 0 + 1648*2 = 3296, B = 1898578, arrivals 70/159. -/
theorem cell0_arrivals :
    iter 70 1898578 = 1 ∧ iter 159 17087201 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1898578 ↔ P 17087201 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1898578 ≠ iter k 17087201 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1648: u = 1 + 1648*4 = 6593, B = 3797650, arrivals 87/76. -/
theorem cell1_arrivals :
    iter 87 3797650 = 1 ∧ iter 76 34178849 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3797650 ↔ P 34178849 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3797650 ≠ iter k 34178849 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1648: u = 7 + 1648*8 = 13191, B = 7598098, arrivals 226/188. -/
theorem cell2_arrivals :
    iter 226 7598098 = 1 ∧ iter 188 68382881 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7598098 ↔ P 68382881 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 225, value 2. -/
theorem cell2_meet : iter 225 7598098 = iter 225 68382881 := by
  decide +kernel
/-- Cell 3 at j = 1648: u = 11 + 1648*16 = 26379, B = 15194386, arrivals 89/73. -/
theorem cell3_arrivals :
    iter 89 15194386 = 1 ∧ iter 73 136749473 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15194386 ↔ P 136749473 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 88, value 2. -/
theorem cell3_meet : iter 88 15194386 = iter 88 136749473 := by
  decide +kernel
/-- Cell 4 at j = 1648: u = 19 + 1648*32 = 52755, B = 30386962, arrivals 90/201. -/
theorem cell4_arrivals :
    iter 90 30386962 = 1 ∧ iter 201 273482657 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30386962 ↔ P 273482657 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 30386962 ≠ iter k 273482657 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1648: u = 3 + 1648*64 = 105475, B = 60753682, arrivals 183/183. -/
theorem cell5_arrivals :
    iter 183 60753682 = 1 ∧ iter 183 546783137 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60753682 ↔ P 546783137 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 11546732. -/
theorem cell5_meet : iter 23 60753682 = iter 23 546783137 := by
  decide +kernel
/-- Cell 6 at j = 1648: u = 99 + 1648*128 = 211043, B = 121560850, arrivals 138/76. -/
theorem cell6_arrivals :
    iter 138 121560850 = 1 ∧ iter 76 1094047649 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121560850 ↔ P 1094047649 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 137, value 2. -/
theorem cell6_meet : iter 137 121560850 = iter 137 1094047649 := by
  decide +kernel
/-- Cell 7 at j = 1648: u = 35 + 1648*256 = 421923, B = 243027730, arrivals 112/112. -/
theorem cell7_arrivals :
    iter 112 243027730 = 1 ∧ iter 112 2187249569 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243027730 ↔ P 2187249569 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 24330215. -/
theorem cell7_meet : iter 16 243027730 = iter 16 2187249569 := by
  decide +kernel
/-- Cell 8 at j = 1648: u = 419 + 1648*512 = 844195, B = 486256402, arrivals 194/194. -/
theorem cell8_arrivals :
    iter 194 486256402 = 1 ∧ iter 194 4376307617 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 486256402 ↔ P 4376307617 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 36510410. -/
theorem cell8_meet : iter 18 486256402 = iter 18 4376307617 := by
  decide +kernel
/-- Cell 9 at j = 1648: u = 675 + 1648*1024 = 1688227, B = 972418834, arrivals 206/133. -/
theorem cell9_arrivals :
    iter 206 972418834 = 1 ∧ iter 133 8751769505 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 972418834 ↔ P 8751769505 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 972418834 ≠ iter k 8751769505 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1648: u = 163 + 1648*2048 = 3375267, B = 1944153874, arrivals 80/196. -/
theorem cell10_arrivals :
    iter 80 1944153874 = 1 ∧ iter 196 17497384865 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1944153874 ↔ P 17497384865 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 195, value 2. -/
theorem cell10_meet : iter 195 1944153874 = iter 195 17497384865 := by
  decide +kernel
/-- Cell 11 at j = 1648: u = 1187 + 1648*4096 = 6751395, B = 3888803602, arrivals 170/162. -/
theorem cell11_arrivals :
    iter 170 3888803602 = 1 ∧ iter 162 34999232417 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3888803602 ↔ P 34999232417 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 169, value 2. -/
theorem cell11_meet : iter 169 3888803602 = iter 169 34999232417 := by
  decide +kernel
/-- Cell 12 at j = 1648: u = 7331 + 1648*8192 = 13507747, B = 7780462354, arrivals 190/209. -/
theorem cell12_arrivals :
    iter 190 7780462354 = 1 ∧ iter 209 70024161185 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7780462354 ↔ P 70024161185 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7780462354 ≠ iter k 70024161185 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1648: u = 3235 + 1648*16384 = 27004067, B = 15554342674, arrivals 153/172. -/
theorem cell13_arrivals :
    iter 153 15554342674 = 1 ∧ iter 172 139989084065 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15554342674 ↔ P 139989084065 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15554342674 ≠ iter k 139989084065 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1648: u = 11427 + 1648*32768 = 54013091, B = 31111540498, arrivals 89/154. -/
theorem cell14_arrivals :
    iter 89 31111540498 = 1 ∧ iter 154 280003864481 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31111540498 ↔ P 280003864481 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 31111540498 ≠ iter k 280003864481 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1648: u = 27811 + 1648*131072 = 216034467, B = 124435853074, arrivals 202/202. -/
theorem cell16_arrivals :
    iter 202 124435853074 = 1 ∧ iter 202 1119922677665 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124435853074 ↔ P 1119922677665 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 75, value 4449422. -/
theorem cell16_meet : iter 75 124435853074 = iter 75 1119922677665 := by
  decide +kernel
/-- Cell 17 at j = 1648: u = 224419 + 1648*262144 = 432237731, B = 248968933138, arrivals 141/141. -/
theorem cell17_arrivals :
    iter 141 248968933138 = 1 ∧ iter 141 2240720398241 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248968933138 ↔ P 2240720398241 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 40, value 87725918. -/
theorem cell17_meet : iter 40 248968933138 = iter 40 2240720398241 := by
  decide +kernel
/-- Cell 18 at j = 1648: u = 93347 + 1648*524288 = 864119971, B = 497733103378, arrivals 158/177. -/
theorem cell18_arrivals :
    iter 158 497733103378 = 1 ∧ iter 177 4479597930401 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 497733103378 ↔ P 4479597930401 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 497733103378 ≠ iter k 4479597930401 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1648: u = 409824419 + 1648*452984832 = 746928827555, B = 430231004671762, arrivals 342/193. -/
theorem cell28_arrivals :
    iter 342 430231004671762 = 1 ∧ iter 193 3872079042045857 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 430231004671762 ↔ P 3872079042045857 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 430231004671762 ≠ iter k 3872079042045857 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1648: [0, 1, 4, 9, 12, 13, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1898578 ≠ iter k 17087201 ∧
    iter k 3797650 ≠ iter k 34178849 ∧
    iter k 30386962 ≠ iter k 273482657 ∧
    iter k 972418834 ≠ iter k 8751769505 ∧
    iter k 7780462354 ≠ iter k 70024161185 ∧
    iter k 15554342674 ≠ iter k 139989084065 ∧
    iter k 31111540498 ≠ iter k 280003864481 ∧
    iter k 497733103378 ≠ iter k 4479597930401 ∧
    iter k 430231004671762 ≠ iter k 3872079042045857 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1648
