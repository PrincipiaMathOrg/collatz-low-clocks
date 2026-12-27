set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2912.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2912, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2912 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2912.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2912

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










/-- Cell 0 at j = 2912: u = 0 + 2912*2 = 5824, B = 3354706, arrivals 106/136. -/
theorem cell0_arrivals :
    iter 106 3354706 = 1 ∧ iter 136 30192353 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3354706 ↔ P 30192353 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 135, value 2. -/
theorem cell0_meet : iter 135 3354706 = iter 135 30192353 := by
  decide +kernel
/-- Cell 1 at j = 2912: u = 1 + 2912*4 = 11649, B = 6709906, arrivals 80/80. -/
theorem cell1_arrivals :
    iter 80 6709906 = 1 ∧ iter 80 60389153 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6709906 ↔ P 60389153 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 40, value 7094. -/
theorem cell1_meet : iter 40 6709906 = iter 40 60389153 := by
  decide +kernel
/-- Cell 2 at j = 2912: u = 7 + 2912*8 = 23303, B = 13422610, arrivals 81/81. -/
theorem cell2_arrivals :
    iter 81 13422610 = 1 ∧ iter 81 120803489 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13422610 ↔ P 120803489 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 50, value 3368. -/
theorem cell2_meet : iter 50 13422610 = iter 50 120803489 := by
  decide +kernel
/-- Cell 3 at j = 2912: u = 11 + 2912*16 = 46603, B = 26843410, arrivals 109/82. -/
theorem cell3_arrivals :
    iter 109 26843410 = 1 ∧ iter 82 241590689 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26843410 ↔ P 241590689 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26843410 ≠ iter k 241590689 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2912: u = 19 + 2912*32 = 93203, B = 53685010, arrivals 83/148. -/
theorem cell4_arrivals :
    iter 83 53685010 = 1 ∧ iter 148 483165089 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53685010 ↔ P 483165089 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 53685010 ≠ iter k 483165089 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2912: u = 3 + 2912*64 = 186371, B = 107349778, arrivals 84/84. -/
theorem cell5_arrivals :
    iter 84 107349778 = 1 ∧ iter 84 966148001 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107349778 ↔ P 966148001 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 18135731. -/
theorem cell5_meet : iter 20 107349778 = iter 20 966148001 := by
  decide +kernel
/-- Cell 6 at j = 2912: u = 99 + 2912*128 = 372835, B = 214753042, arrivals 234/161. -/
theorem cell6_arrivals :
    iter 234 214753042 = 1 ∧ iter 161 1932777377 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214753042 ↔ P 1932777377 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 214753042 ≠ iter k 1932777377 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2912: u = 35 + 2912*256 = 745507, B = 429412114, arrivals 162/162. -/
theorem cell7_arrivals :
    iter 162 429412114 = 1 ∧ iter 162 3864709025 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 429412114 ↔ P 3864709025 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 42989699. -/
theorem cell7_meet : iter 16 429412114 = iter 16 3864709025 := by
  decide +kernel
/-- Cell 8 at j = 2912: u = 419 + 2912*512 = 1491363, B = 859025170, arrivals 114/114. -/
theorem cell8_arrivals :
    iter 114 859025170 = 1 ∧ iter 114 7731226529 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 859025170 ↔ P 7731226529 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 64499636. -/
theorem cell8_meet : iter 18 859025170 = iter 18 7731226529 := by
  decide +kernel
/-- Cell 9 at j = 2912: u = 675 + 2912*1024 = 2982563, B = 1717956370, arrivals 191/153. -/
theorem cell9_arrivals :
    iter 191 1717956370 = 1 ∧ iter 153 15461607329 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1717956370 ↔ P 15461607329 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 190, value 2. -/
theorem cell9_meet : iter 190 1717956370 = iter 190 15461607329 := by
  decide +kernel
/-- Cell 10 at j = 2912: u = 163 + 2912*2048 = 5963939, B = 3435228946, arrivals 89/314. -/
theorem cell10_arrivals :
    iter 89 3435228946 = 1 ∧ iter 314 30917060513 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3435228946 ↔ P 30917060513 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3435228946 ≠ iter k 30917060513 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2912: u = 1187 + 2912*4096 = 11928739, B = 6870953746, arrivals 155/155. -/
theorem cell11_arrivals :
    iter 155 6870953746 = 1 ∧ iter 155 61838583713 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6870953746 ↔ P 61838583713 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 120, value 1973. -/
theorem cell11_meet : iter 120 6870953746 = iter 120 61838583713 := by
  decide +kernel
/-- Cell 12 at j = 2912: u = 7331 + 2912*8192 = 23862435, B = 13744762642, arrivals 91/167. -/
theorem cell12_arrivals :
    iter 91 13744762642 = 1 ∧ iter 167 123702863777 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13744762642 ↔ P 123702863777 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 166, value 2. -/
theorem cell12_meet : iter 166 13744762642 = iter 166 123702863777 := by
  decide +kernel
/-- Cell 13 at j = 2912: u = 3235 + 2912*16384 = 47713443, B = 27482943250, arrivals 157/141. -/
theorem cell13_arrivals :
    iter 157 27482943250 = 1 ∧ iter 141 247346489249 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27482943250 ↔ P 247346489249 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 156, value 2. -/
theorem cell13_meet : iter 156 27482943250 = iter 156 247346489249 := by
  decide +kernel
/-- Cell 14 at j = 2912: u = 11427 + 2912*32768 = 95431843, B = 54968741650, arrivals 177/177. -/
theorem cell14_arrivals :
    iter 177 54968741650 = 1 ∧ iter 177 494718674849 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54968741650 ↔ P 494718674849 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 83, value 151121153. -/
theorem cell14_meet : iter 83 54968741650 = iter 83 494718674849 := by
  decide +kernel
/-- Cell 16 at j = 2912: u = 27811 + 2912*131072 = 381709475, B = 219864657682, arrivals 160/160. -/
theorem cell16_arrivals :
    iter 160 219864657682 = 1 ∧ iter 160 1978781919137 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219864657682 ↔ P 1978781919137 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 85, value 207290. -/
theorem cell16_meet : iter 85 219864657682 = iter 85 1978781919137 := by
  decide +kernel
/-- Cell 17 at j = 2912: u = 224419 + 2912*262144 = 763587747, B = 439826542354, arrivals 275/191. -/
theorem cell17_arrivals :
    iter 275 439826542354 = 1 ∧ iter 191 3958438881185 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 439826542354 ↔ P 3958438881185 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 274, value 2. -/
theorem cell17_meet : iter 274 439826542354 = iter 274 3958438881185 := by
  decide +kernel
/-- Cell 18 at j = 2912: u = 93347 + 2912*524288 = 1526820003, B = 879448321810, arrivals 162/162. -/
theorem cell18_arrivals :
    iter 162 879448321810 = 1 ∧ iter 162 7915034896289 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 879448321810 ↔ P 7915034896289 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 135, value 209. -/
theorem cell18_meet : iter 135 879448321810 = iter 135 7915034896289 := by
  decide +kernel
/-- Cell 28 at j = 2912: u = 409824419 + 2912*452984832 = 1319501655203, B = 760032953397010, arrivals 243/216. -/
theorem cell28_arrivals :
    iter 243 760032953397010 = 1 ∧ iter 216 6840296580573089 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 760032953397010 ↔ P 6840296580573089 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 760032953397010 ≠ iter k 6840296580573089 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 2912: [3, 4, 6, 10, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 26843410 ≠ iter k 241590689 ∧
    iter k 53685010 ≠ iter k 483165089 ∧
    iter k 214753042 ≠ iter k 1932777377 ∧
    iter k 3435228946 ≠ iter k 30917060513 ∧
    iter k 760032953397010 ≠ iter k 6840296580573089 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2912
