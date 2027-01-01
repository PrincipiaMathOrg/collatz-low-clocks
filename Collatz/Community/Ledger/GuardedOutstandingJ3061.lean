set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3061.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3061, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3061 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3061.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3061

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










/-- Cell 0 at j = 3061: u = 0 + 3061*2 = 6122, B = 3526354, arrivals 87/144. -/
theorem cell0_arrivals :
    iter 87 3526354 = 1 ∧ iter 144 31737185 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3526354 ↔ P 31737185 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3526354 ≠ iter k 31737185 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3061: u = 1 + 3061*4 = 12245, B = 7053202, arrivals 145/145. -/
theorem cell1_arrivals :
    iter 145 7053202 = 1 ∧ iter 145 63478817 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7053202 ↔ P 63478817 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 85, value 182. -/
theorem cell1_meet : iter 85 7053202 = iter 85 63478817 := by
  decide +kernel
/-- Cell 2 at j = 3061: u = 7 + 3061*8 = 24495, B = 14109202, arrivals 89/119. -/
theorem cell2_arrivals :
    iter 89 14109202 = 1 ∧ iter 119 126982817 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14109202 ↔ P 126982817 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 118, value 2. -/
theorem cell2_meet : iter 118 14109202 = iter 118 126982817 := by
  decide +kernel
/-- Cell 3 at j = 3061: u = 11 + 3061*16 = 48987, B = 28216594, arrivals 139/212. -/
theorem cell3_arrivals :
    iter 139 28216594 = 1 ∧ iter 212 253949345 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28216594 ↔ P 253949345 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28216594 ≠ iter k 253949345 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3061: u = 19 + 3061*32 = 97971, B = 56431378, arrivals 175/121. -/
theorem cell4_arrivals :
    iter 175 56431378 = 1 ∧ iter 121 507882401 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56431378 ↔ P 507882401 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 174, value 2. -/
theorem cell4_meet : iter 174 56431378 = iter 174 507882401 := by
  decide +kernel
/-- Cell 5 at j = 3061: u = 3 + 3061*64 = 195907, B = 112842514, arrivals 119/119. -/
theorem cell5_arrivals :
    iter 119 112842514 = 1 ∧ iter 119 1015582625 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112842514 ↔ P 1015582625 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 45, value 2717408. -/
theorem cell5_meet : iter 45 112842514 = iter 45 1015582625 := by
  decide +kernel
/-- Cell 6 at j = 3061: u = 99 + 3061*128 = 391907, B = 225738514, arrivals 215/150. -/
theorem cell6_arrivals :
    iter 215 225738514 = 1 ∧ iter 150 2031646625 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225738514 ↔ P 2031646625 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 225738514 ≠ iter k 2031646625 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3061: u = 35 + 3061*256 = 783651, B = 451383058, arrivals 197/94. -/
theorem cell7_arrivals :
    iter 197 451383058 = 1 ∧ iter 94 4062447521 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 451383058 ↔ P 4062447521 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 451383058 ≠ iter k 4062447521 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3061: u = 419 + 3061*512 = 1567651, B = 902967058, arrivals 144/144. -/
theorem cell8_arrivals :
    iter 144 902967058 = 1 ∧ iter 144 8126703521 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 902967058 ↔ P 8126703521 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 57205406. -/
theorem cell8_meet : iter 23 902967058 = iter 23 8126703521 := by
  decide +kernel
/-- Cell 9 at j = 3061: u = 675 + 3061*1024 = 3135139, B = 1805840146, arrivals 180/180. -/
theorem cell9_arrivals :
    iter 180 1805840146 = 1 ∧ iter 180 16252561313 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1805840146 ↔ P 16252561313 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 85803644. -/
theorem cell9_meet : iter 25 1805840146 = iter 25 16252561313 := by
  decide +kernel
/-- Cell 10 at j = 3061: u = 163 + 3061*2048 = 6269091, B = 3610996498, arrivals 200/173. -/
theorem cell10_arrivals :
    iter 200 3610996498 = 1 ∧ iter 173 32498968481 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3610996498 ↔ P 32498968481 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3610996498 ≠ iter k 32498968481 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3061: u = 1187 + 3061*4096 = 12539043, B = 7222488850, arrivals 182/155. -/
theorem cell11_arrivals :
    iter 182 7222488850 = 1 ∧ iter 155 65002399649 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7222488850 ↔ P 65002399649 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7222488850 ≠ iter k 65002399649 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3061: u = 7331 + 3061*8192 = 25083043, B = 14447832850, arrivals 156/286. -/
theorem cell12_arrivals :
    iter 156 14447832850 = 1 ∧ iter 286 130030495649 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14447832850 ↔ P 130030495649 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 285, value 2. -/
theorem cell12_meet : iter 285 14447832850 = iter 285 130030495649 := by
  decide +kernel
/-- Cell 13 at j = 3061: u = 3235 + 3061*16384 = 50154659, B = 28889083666, arrivals 146/146. -/
theorem cell13_arrivals :
    iter 146 28889083666 = 1 ∧ iter 146 260001752993 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28889083666 ↔ P 260001752993 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 33, value 144771806. -/
theorem cell13_meet : iter 33 28889083666 = iter 33 260001752993 := by
  decide +kernel
/-- Cell 14 at j = 3061: u = 11427 + 3061*32768 = 100314275, B = 57781022482, arrivals 131/250. -/
theorem cell14_arrivals :
    iter 131 57781022482 = 1 ∧ iter 250 520029202337 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57781022482 ↔ P 520029202337 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 57781022482 ≠ iter k 520029202337 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3061: u = 27811 + 3061*131072 = 401239203, B = 231113781010, arrivals 179/214. -/
theorem cell16_arrivals :
    iter 179 231113781010 = 1 ∧ iter 214 2080024029089 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231113781010 ↔ P 2080024029089 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 231113781010 ≠ iter k 2080024029089 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3061: u = 224419 + 3061*262144 = 802647203, B = 462324789010, arrivals 226/142. -/
theorem cell17_arrivals :
    iter 226 462324789010 = 1 ∧ iter 142 4160923101089 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 462324789010 ↔ P 4160923101089 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 225, value 2. -/
theorem cell17_meet : iter 225 462324789010 = iter 225 4160923101089 := by
  decide +kernel
/-- Cell 18 at j = 3061: u = 93347 + 3061*524288 = 1604938915, B = 924444815122, arrivals 132/246. -/
theorem cell18_arrivals :
    iter 132 924444815122 = 1 ∧ iter 246 8320003336097 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 924444815122 ↔ P 8320003336097 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 245, value 2. -/
theorem cell18_meet : iter 245 924444815122 = iter 245 8320003336097 := by
  decide +kernel
/-- Cell 28 at j = 3061: u = 409824419 + 3061*452984832 = 1386996395171, B = 798909923618578, arrivals 148/213. -/
theorem cell28_arrivals :
    iter 148 798909923618578 = 1 ∧ iter 213 7190189312567201 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 798909923618578 ↔ P 7190189312567201 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 798909923618578 ≠ iter k 7190189312567201 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3061: [0, 3, 6, 7, 10, 11, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3526354 ≠ iter k 31737185 ∧
    iter k 28216594 ≠ iter k 253949345 ∧
    iter k 225738514 ≠ iter k 2031646625 ∧
    iter k 451383058 ≠ iter k 4062447521 ∧
    iter k 3610996498 ≠ iter k 32498968481 ∧
    iter k 7222488850 ≠ iter k 65002399649 ∧
    iter k 57781022482 ≠ iter k 520029202337 ∧
    iter k 231113781010 ≠ iter k 2080024029089 ∧
    iter k 798909923618578 ≠ iter k 7190189312567201 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3061
