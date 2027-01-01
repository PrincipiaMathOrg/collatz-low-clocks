set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3787.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3787, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3787 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3787.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3787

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










/-- Cell 0 at j = 3787: u = 0 + 3787*2 = 7574, B = 4362706, arrivals 100/149. -/
theorem cell0_arrivals :
    iter 100 4362706 = 1 ∧ iter 149 39264353 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4362706 ↔ P 39264353 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4362706 ≠ iter k 39264353 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3787: u = 1 + 3787*4 = 15149, B = 8725906, arrivals 101/204. -/
theorem cell1_arrivals :
    iter 101 8725906 = 1 ∧ iter 204 78533153 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8725906 ↔ P 78533153 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8725906 ≠ iter k 78533153 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3787: u = 7 + 3787*8 = 30303, B = 17454610, arrivals 113/178. -/
theorem cell2_arrivals :
    iter 113 17454610 = 1 ∧ iter 178 157091489 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17454610 ↔ P 157091489 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17454610 ≠ iter k 157091489 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3787: u = 11 + 3787*16 = 60603, B = 34907410, arrivals 206/206. -/
theorem cell3_arrivals :
    iter 206 34907410 = 1 ∧ iter 206 314166689 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34907410 ↔ P 314166689 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 52, value 1595864. -/
theorem cell3_meet : iter 52 34907410 = iter 52 314166689 := by
  decide +kernel
/-- Cell 4 at j = 3787: u = 19 + 3787*32 = 121203, B = 69813010, arrivals 104/226. -/
theorem cell4_arrivals :
    iter 104 69813010 = 1 ∧ iter 226 628317089 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69813010 ↔ P 628317089 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 225, value 2. -/
theorem cell4_meet : iter 225 69813010 = iter 225 628317089 := by
  decide +kernel
/-- Cell 5 at j = 3787: u = 3 + 3787*64 = 242371, B = 139605778, arrivals 105/105. -/
theorem cell5_arrivals :
    iter 105 139605778 = 1 ∧ iter 105 1256452001 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139605778 ↔ P 1256452001 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 68, value 2630. -/
theorem cell5_meet : iter 68 139605778 = iter 68 1256452001 := by
  decide +kernel
/-- Cell 6 at j = 3787: u = 99 + 3787*128 = 484835, B = 279265042, arrivals 155/136. -/
theorem cell6_arrivals :
    iter 155 279265042 = 1 ∧ iter 136 2513385377 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279265042 ↔ P 2513385377 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 279265042 ≠ iter k 2513385377 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3787: u = 35 + 3787*256 = 969507, B = 558436114, arrivals 183/107. -/
theorem cell7_arrivals :
    iter 183 558436114 = 1 ∧ iter 107 5025925025 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 558436114 ↔ P 5025925025 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 182, value 2. -/
theorem cell7_meet : iter 182 558436114 = iter 182 5025925025 := by
  decide +kernel
/-- Cell 8 at j = 3787: u = 419 + 3787*512 = 1939363, B = 1117073170, arrivals 127/192. -/
theorem cell8_arrivals :
    iter 127 1117073170 = 1 ∧ iter 192 10053658529 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1117073170 ↔ P 10053658529 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1117073170 ≠ iter k 10053658529 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3787: u = 675 + 3787*1024 = 3878563, B = 2234052370, arrivals 212/185. -/
theorem cell9_arrivals :
    iter 212 2234052370 = 1 ∧ iter 185 20106471329 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2234052370 ↔ P 20106471329 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2234052370 ≠ iter k 20106471329 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3787: u = 163 + 3787*2048 = 7755939, B = 4467420946, arrivals 110/159. -/
theorem cell10_arrivals :
    iter 110 4467420946 = 1 ∧ iter 159 40206788513 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4467420946 ↔ P 40206788513 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4467420946 ≠ iter k 40206788513 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3787: u = 1187 + 3787*4096 = 15512739, B = 8935337746, arrivals 168/214. -/
theorem cell11_arrivals :
    iter 168 8935337746 = 1 ∧ iter 214 80418039713 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8935337746 ↔ P 80418039713 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 213, value 2. -/
theorem cell11_meet : iter 213 8935337746 = iter 213 80418039713 := by
  decide +kernel
/-- Cell 12 at j = 3787: u = 7331 + 3787*8192 = 31030435, B = 17873530642, arrivals 188/188. -/
theorem cell12_arrivals :
    iter 188 17873530642 = 1 ∧ iter 188 160861775777 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17873530642 ↔ P 160861775777 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 75, value 71012. -/
theorem cell12_meet : iter 75 17873530642 = iter 75 160861775777 := by
  decide +kernel
/-- Cell 13 at j = 3787: u = 3235 + 3787*16384 = 62049443, B = 35740479250, arrivals 189/162. -/
theorem cell13_arrivals :
    iter 189 35740479250 = 1 ∧ iter 162 321664313249 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35740479250 ↔ P 321664313249 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 35740479250 ≠ iter k 321664313249 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3787: u = 11427 + 3787*32768 = 124103843, B = 71483813650, arrivals 144/217. -/
theorem cell14_arrivals :
    iter 144 71483813650 = 1 ∧ iter 217 643354322849 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71483813650 ↔ P 643354322849 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 71483813650 ≠ iter k 643354322849 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3787: u = 27811 + 3787*131072 = 496397475, B = 285924945682, arrivals 146/146. -/
theorem cell16_arrivals :
    iter 146 285924945682 = 1 ∧ iter 146 2573324511137 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285924945682 ↔ P 2573324511137 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 55, value 249041. -/
theorem cell16_meet : iter 55 285924945682 = iter 55 2573324511137 := by
  decide +kernel
/-- Cell 17 at j = 3787: u = 224419 + 3787*262144 = 992963747, B = 571947118354, arrivals 136/215. -/
theorem cell17_arrivals :
    iter 136 571947118354 = 1 ∧ iter 215 5147524065185 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 571947118354 ↔ P 5147524065185 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 571947118354 ≠ iter k 5147524065185 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3787: u = 93347 + 3787*524288 = 1985572003, B = 1143689473810, arrivals 221/286. -/
theorem cell18_arrivals :
    iter 221 1143689473810 = 1 ∧ iter 286 10293205264289 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1143689473810 ↔ P 10293205264289 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1143689473810 ≠ iter k 10293205264289 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3787: u = 409824419 + 3787*452984832 = 1715863383203, B = 988337308725010, arrivals 264/245. -/
theorem cell28_arrivals :
    iter 264 988337308725010 = 1 ∧ iter 245 8895035778525089 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 988337308725010 ↔ P 8895035778525089 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 988337308725010 ≠ iter k 8895035778525089 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 12 opposite-parity cells at j = 3787: [0, 1, 2, 6, 8, 9, 10, 13, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4362706 ≠ iter k 39264353 ∧
    iter k 8725906 ≠ iter k 78533153 ∧
    iter k 17454610 ≠ iter k 157091489 ∧
    iter k 279265042 ≠ iter k 2513385377 ∧
    iter k 1117073170 ≠ iter k 10053658529 ∧
    iter k 2234052370 ≠ iter k 20106471329 ∧
    iter k 4467420946 ≠ iter k 40206788513 ∧
    iter k 35740479250 ≠ iter k 321664313249 ∧
    iter k 71483813650 ≠ iter k 643354322849 ∧
    iter k 571947118354 ≠ iter k 5147524065185 ∧
    iter k 1143689473810 ≠ iter k 10293205264289 ∧
    iter k 988337308725010 ≠ iter k 8895035778525089 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3787
