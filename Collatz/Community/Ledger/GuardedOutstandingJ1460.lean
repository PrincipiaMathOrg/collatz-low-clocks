set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1460.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1460, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1460 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1460.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1460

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










/-- Cell 0 at j = 1460: u = 0 + 1460*2 = 2920, B = 1682002, arrivals 59/135. -/
theorem cell0_arrivals :
    iter 59 1682002 = 1 ∧ iter 135 15138017 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1682002 ↔ P 15138017 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 134, value 2. -/
theorem cell0_meet : iter 134 1682002 = iter 134 15138017 := by
  decide +kernel
/-- Cell 1 at j = 1460: u = 1 + 1460*4 = 5841, B = 3364498, arrivals 144/98. -/
theorem cell1_arrivals :
    iter 144 3364498 = 1 ∧ iter 98 30280481 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3364498 ↔ P 30280481 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 143, value 2. -/
theorem cell1_meet : iter 143 3364498 = iter 143 30280481 := by
  decide +kernel
/-- Cell 2 at j = 1460: u = 7 + 1460*8 = 11687, B = 6731794, arrivals 183/75. -/
theorem cell2_arrivals :
    iter 183 6731794 = 1 ∧ iter 75 60586145 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6731794 ↔ P 60586145 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 182, value 2. -/
theorem cell2_meet : iter 182 6731794 = iter 182 60586145 := by
  decide +kernel
/-- Cell 3 at j = 1460: u = 11 + 1460*16 = 23371, B = 13461778, arrivals 165/157. -/
theorem cell3_arrivals :
    iter 165 13461778 = 1 ∧ iter 157 121156001 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13461778 ↔ P 121156001 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 164, value 2. -/
theorem cell3_meet : iter 164 13461778 = iter 164 121156001 := by
  decide +kernel
/-- Cell 4 at j = 1460: u = 19 + 1460*32 = 46739, B = 26921746, arrivals 147/82. -/
theorem cell4_arrivals :
    iter 147 26921746 = 1 ∧ iter 82 242295713 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26921746 ↔ P 242295713 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 26921746 ≠ iter k 242295713 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1460: u = 3 + 1460*64 = 93443, B = 53823250, arrivals 83/159. -/
theorem cell5_arrivals :
    iter 83 53823250 = 1 ∧ iter 159 484409249 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53823250 ↔ P 484409249 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 158, value 2. -/
theorem cell5_meet : iter 158 53823250 = iter 158 484409249 := by
  decide +kernel
/-- Cell 6 at j = 1460: u = 99 + 1460*128 = 186979, B = 107699986, arrivals 79/141. -/
theorem cell6_arrivals :
    iter 79 107699986 = 1 ∧ iter 141 969299873 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107699986 ↔ P 969299873 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 140, value 2. -/
theorem cell6_meet : iter 140 107699986 = iter 140 969299873 := by
  decide +kernel
/-- Cell 7 at j = 1460: u = 35 + 1460*256 = 373795, B = 215306002, arrivals 80/80. -/
theorem cell7_arrivals :
    iter 80 215306002 = 1 ∧ iter 80 1937754017 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215306002 ↔ P 1937754017 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 21554912. -/
theorem cell7_meet : iter 16 215306002 = iter 16 1937754017 := by
  decide +kernel
/-- Cell 8 at j = 1460: u = 419 + 1460*512 = 747939, B = 430812946, arrivals 170/59. -/
theorem cell8_arrivals :
    iter 170 430812946 = 1 ∧ iter 59 3877316513 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 430812946 ↔ P 3877316513 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 430812946 ≠ iter k 3877316513 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1460: u = 675 + 1460*1024 = 1495715, B = 861531922, arrivals 144/106. -/
theorem cell9_arrivals :
    iter 144 861531922 = 1 ∧ iter 106 7753787297 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 861531922 ↔ P 7753787297 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 143, value 2. -/
theorem cell9_meet : iter 143 861531922 = iter 143 7753787297 := by
  decide +kernel
/-- Cell 10 at j = 1460: u = 163 + 1460*2048 = 2990243, B = 1722380050, arrivals 115/145. -/
theorem cell10_arrivals :
    iter 115 1722380050 = 1 ∧ iter 145 15501420449 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1722380050 ↔ P 15501420449 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 144, value 2. -/
theorem cell10_meet : iter 144 1722380050 = iter 144 15501420449 := by
  decide +kernel
/-- Cell 11 at j = 1460: u = 1187 + 1460*4096 = 5981347, B = 3445255954, arrivals 173/173. -/
theorem cell11_arrivals :
    iter 173 3445255954 = 1 ∧ iter 173 31007303585 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3445255954 ↔ P 31007303585 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 36377714. -/
theorem cell11_meet : iter 24 3445255954 = iter 24 31007303585 := by
  decide +kernel
/-- Cell 12 at j = 1460: u = 7331 + 1460*8192 = 11967651, B = 6893367058, arrivals 101/258. -/
theorem cell12_arrivals :
    iter 101 6893367058 = 1 ∧ iter 258 62040303521 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6893367058 ↔ P 62040303521 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6893367058 ≠ iter k 62040303521 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1460: u = 3235 + 1460*16384 = 23923875, B = 13780152082, arrivals 167/343. -/
theorem cell13_arrivals :
    iter 167 13780152082 = 1 ∧ iter 343 124021368737 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13780152082 ↔ P 124021368737 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 342, value 2. -/
theorem cell13_meet : iter 342 13780152082 = iter 342 124021368737 := by
  decide +kernel
/-- Cell 14 at j = 1460: u = 11427 + 1460*32768 = 47852707, B = 27563159314, arrivals 87/87. -/
theorem cell14_arrivals :
    iter 87 27563159314 = 1 ∧ iter 87 248068433825 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27563159314 ↔ P 248068433825 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 45, value 2731520. -/
theorem cell14_meet : iter 45 27563159314 = iter 45 248068433825 := by
  decide +kernel
/-- Cell 16 at j = 1460: u = 27811 + 1460*131072 = 191392931, B = 110242328338, arrivals 235/235. -/
theorem cell16_arrivals :
    iter 235 110242328338 = 1 ∧ iter 235 992180955041 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110242328338 ↔ P 992180955041 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 89, value 4735631. -/
theorem cell16_meet : iter 89 110242328338 = iter 89 992180955041 := by
  decide +kernel
/-- Cell 17 at j = 1460: u = 224419 + 1460*262144 = 382954659, B = 220581883666, arrivals 90/263. -/
theorem cell17_arrivals :
    iter 90 220581883666 = 1 ∧ iter 263 1985236952993 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220581883666 ↔ P 1985236952993 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 220581883666 ≠ iter k 1985236952993 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1460: u = 93347 + 1460*524288 = 765553827, B = 440959004434, arrivals 153/123. -/
theorem cell18_arrivals :
    iter 153 440959004434 = 1 ∧ iter 123 3968631039905 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 440959004434 ↔ P 3968631039905 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 152, value 2. -/
theorem cell18_meet : iter 152 440959004434 = iter 152 3968631039905 := by
  decide +kernel
/-- Cell 28 at j = 1460: u = 409824419 + 1460*452984832 = 661767679139, B = 381178183184146, arrivals 269/196. -/
theorem cell28_arrivals :
    iter 269 381178183184146 = 1 ∧ iter 196 3430603648657313 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 381178183184146 ↔ P 3430603648657313 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 381178183184146 ≠ iter k 3430603648657313 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 1460: [4, 8, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 26921746 ≠ iter k 242295713 ∧
    iter k 430812946 ≠ iter k 3877316513 ∧
    iter k 6893367058 ≠ iter k 62040303521 ∧
    iter k 220581883666 ≠ iter k 1985236952993 ∧
    iter k 381178183184146 ≠ iter k 3430603648657313 :=
  ⟨cell4_never_meet k, cell8_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1460
