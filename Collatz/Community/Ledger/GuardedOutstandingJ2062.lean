set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2062.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2062, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2062 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2062.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2062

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










/-- Cell 0 at j = 2062: u = 0 + 2062*2 = 4124, B = 2375506, arrivals 69/115. -/
theorem cell0_arrivals :
    iter 69 2375506 = 1 ∧ iter 115 21379553 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2375506 ↔ P 21379553 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 114, value 2. -/
theorem cell0_meet : iter 114 2375506 = iter 114 21379553 := by
  decide +kernel
/-- Cell 1 at j = 2062: u = 1 + 2062*4 = 8249, B = 4751506, arrivals 70/51. -/
theorem cell1_arrivals :
    iter 70 4751506 = 1 ∧ iter 51 42763553 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4751506 ↔ P 42763553 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4751506 ≠ iter k 42763553 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2062: u = 7 + 2062*8 = 16503, B = 9505810, arrivals 85/139. -/
theorem cell2_arrivals :
    iter 85 9505810 = 1 ∧ iter 139 85552289 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9505810 ↔ P 85552289 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 138, value 2. -/
theorem cell2_meet : iter 138 9505810 = iter 138 85552289 := by
  decide +kernel
/-- Cell 3 at j = 2062: u = 11 + 2062*16 = 33003, B = 19009810, arrivals 86/259. -/
theorem cell3_arrivals :
    iter 86 19009810 = 1 ∧ iter 259 171088289 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19009810 ↔ P 171088289 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 19009810 ≠ iter k 171088289 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2062: u = 19 + 2062*32 = 66003, B = 38017810, arrivals 214/119. -/
theorem cell4_arrivals :
    iter 214 38017810 = 1 ∧ iter 119 342160289 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38017810 ↔ P 342160289 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 38017810 ≠ iter k 342160289 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2062: u = 3 + 2062*64 = 131971, B = 76015378, arrivals 88/177. -/
theorem cell5_arrivals :
    iter 88 76015378 = 1 ∧ iter 177 684138401 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76015378 ↔ P 684138401 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 76015378 ≠ iter k 684138401 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2062: u = 99 + 2062*128 = 264035, B = 152084242, arrivals 159/121. -/
theorem cell6_arrivals :
    iter 159 152084242 = 1 ∧ iter 121 1368758177 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152084242 ↔ P 1368758177 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 158, value 2. -/
theorem cell6_meet : iter 158 152084242 = iter 158 1368758177 := by
  decide +kernel
/-- Cell 7 at j = 2062: u = 35 + 2062*256 = 527907, B = 304074514, arrivals 160/160. -/
theorem cell7_arrivals :
    iter 160 304074514 = 1 ∧ iter 160 2736670625 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304074514 ↔ P 2736670625 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 24, value 9631973. -/
theorem cell7_meet : iter 24 304074514 = iter 24 2736670625 := by
  decide +kernel
/-- Cell 8 at j = 2062: u = 419 + 2062*512 = 1056163, B = 608349970, arrivals 161/161. -/
theorem cell8_arrivals :
    iter 161 608349970 = 1 ∧ iter 161 5475149729 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 608349970 ↔ P 5475149729 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 68516651. -/
theorem cell8_meet : iter 19 608349970 = iter 19 5475149729 := by
  decide +kernel
/-- Cell 9 at j = 2062: u = 675 + 2062*1024 = 2112163, B = 1216605970, arrivals 265/265. -/
theorem cell9_arrivals :
    iter 265 1216605970 = 1 ∧ iter 265 10949453729 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1216605970 ↔ P 10949453729 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 60, value 52795163. -/
theorem cell9_meet : iter 60 1216605970 = iter 60 10949453729 := by
  decide +kernel
/-- Cell 10 at j = 2062: u = 163 + 2062*2048 = 4223139, B = 2432528146, arrivals 125/190. -/
theorem cell10_arrivals :
    iter 125 2432528146 = 1 ∧ iter 190 21892753313 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2432528146 ↔ P 21892753313 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2432528146 ≠ iter k 21892753313 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2062: u = 1187 + 2062*4096 = 8447139, B = 4865552146, arrivals 99/164. -/
theorem cell11_arrivals :
    iter 99 4865552146 = 1 ∧ iter 164 43789969313 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4865552146 ↔ P 43789969313 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4865552146 ≠ iter k 43789969313 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2062: u = 7331 + 2062*8192 = 16899235, B = 9733959442, arrivals 95/95. -/
theorem cell12_arrivals :
    iter 95 9733959442 = 1 ∧ iter 95 87605634977 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9733959442 ↔ P 87605634977 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 56, value 38153. -/
theorem cell12_meet : iter 56 9733959442 = iter 56 87605634977 := by
  decide +kernel
/-- Cell 13 at j = 2062: u = 3235 + 2062*16384 = 33787043, B = 19461336850, arrivals 166/185. -/
theorem cell13_arrivals :
    iter 166 19461336850 = 1 ∧ iter 185 175152031649 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19461336850 ↔ P 175152031649 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 19461336850 ≠ iter k 175152031649 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2062: u = 11427 + 2062*32768 = 67579043, B = 38925528850, arrivals 194/194. -/
theorem cell14_arrivals :
    iter 194 38925528850 = 1 ∧ iter 194 350329759649 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38925528850 ↔ P 350329759649 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 47, value 26038361. -/
theorem cell14_meet : iter 47 38925528850 = iter 47 350329759649 := by
  decide +kernel
/-- Cell 16 at j = 2062: u = 27811 + 2062*131072 = 270298275, B = 155691806482, arrivals 196/188. -/
theorem cell16_arrivals :
    iter 196 155691806482 = 1 ∧ iter 188 1401226258337 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155691806482 ↔ P 1401226258337 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 195, value 2. -/
theorem cell16_meet : iter 195 155691806482 = iter 195 1401226258337 := by
  decide +kernel
/-- Cell 17 at j = 2062: u = 224419 + 2062*262144 = 540765347, B = 311480839954, arrivals 100/170. -/
theorem cell17_arrivals :
    iter 100 311480839954 = 1 ∧ iter 170 2803327559585 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 311480839954 ↔ P 2803327559585 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 169, value 2. -/
theorem cell17_meet : iter 169 311480839954 = iter 169 2803327559585 := by
  decide +kernel
/-- Cell 18 at j = 2062: u = 93347 + 2062*524288 = 1081175203, B = 622756917010, arrivals 190/190. -/
theorem cell18_arrivals :
    iter 190 622756917010 = 1 ∧ iter 190 5604812253089 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 622756917010 ↔ P 5604812253089 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 64, value 2316944. -/
theorem cell18_meet : iter 64 622756917010 = iter 64 5604812253089 := by
  decide +kernel
/-- Cell 28 at j = 2062: u = 409824419 + 2062*452984832 = 934464548003, B = 538251579649810, arrivals 206/233. -/
theorem cell28_arrivals :
    iter 206 538251579649810 = 1 ∧ iter 233 4844264216848289 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 538251579649810 ↔ P 4844264216848289 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 538251579649810 ≠ iter k 4844264216848289 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2062: [1, 3, 4, 5, 10, 11, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4751506 ≠ iter k 42763553 ∧
    iter k 19009810 ≠ iter k 171088289 ∧
    iter k 38017810 ≠ iter k 342160289 ∧
    iter k 76015378 ≠ iter k 684138401 ∧
    iter k 2432528146 ≠ iter k 21892753313 ∧
    iter k 4865552146 ≠ iter k 43789969313 ∧
    iter k 19461336850 ≠ iter k 175152031649 ∧
    iter k 538251579649810 ≠ iter k 4844264216848289 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2062
