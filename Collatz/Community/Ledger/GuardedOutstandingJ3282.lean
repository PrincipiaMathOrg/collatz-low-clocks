set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3282.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3282, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3282 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3282.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3282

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










/-- Cell 0 at j = 3282: u = 0 + 3282*2 = 6564, B = 3780946, arrivals 106/95. -/
theorem cell0_arrivals :
    iter 106 3780946 = 1 ∧ iter 95 34028513 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3780946 ↔ P 34028513 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3780946 ≠ iter k 34028513 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3282: u = 1 + 3282*4 = 13129, B = 7562386, arrivals 77/161. -/
theorem cell1_arrivals :
    iter 77 7562386 = 1 ∧ iter 161 68061473 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7562386 ↔ P 68061473 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 160, value 2. -/
theorem cell1_meet : iter 160 7562386 = iter 160 68061473 := by
  decide +kernel
/-- Cell 2 at j = 3282: u = 7 + 3282*8 = 26263, B = 15127570, arrivals 108/181. -/
theorem cell2_arrivals :
    iter 108 15127570 = 1 ∧ iter 181 136148129 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15127570 ↔ P 136148129 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15127570 ≠ iter k 136148129 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3282: u = 11 + 3282*16 = 52523, B = 30253330, arrivals 98/79. -/
theorem cell3_arrivals :
    iter 98 30253330 = 1 ∧ iter 79 272279969 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30253330 ↔ P 272279969 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30253330 ≠ iter k 272279969 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3282: u = 19 + 3282*32 = 105043, B = 60504850, arrivals 80/229. -/
theorem cell4_arrivals :
    iter 80 60504850 = 1 ∧ iter 229 544543649 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60504850 ↔ P 544543649 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 60504850 ≠ iter k 544543649 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3282: u = 3 + 3282*64 = 210051, B = 120989458, arrivals 165/165. -/
theorem cell5_arrivals :
    iter 165 120989458 = 1 ∧ iter 165 1088905121 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120989458 ↔ P 1088905121 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 97, value 133202. -/
theorem cell5_meet : iter 97 120989458 = iter 97 1088905121 := by
  decide +kernel
/-- Cell 6 at j = 3282: u = 99 + 3282*128 = 420195, B = 242032402, arrivals 177/109. -/
theorem cell6_arrivals :
    iter 177 242032402 = 1 ∧ iter 109 2178291617 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242032402 ↔ P 2178291617 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 176, value 2. -/
theorem cell6_meet : iter 176 242032402 = iter 176 2178291617 := by
  decide +kernel
/-- Cell 7 at j = 3282: u = 35 + 3282*256 = 840227, B = 483970834, arrivals 140/186. -/
theorem cell7_arrivals :
    iter 140 483970834 = 1 ∧ iter 186 4355737505 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 483970834 ↔ P 4355737505 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 185, value 2. -/
theorem cell7_meet : iter 185 483970834 = iter 185 4355737505 := by
  decide +kernel
/-- Cell 8 at j = 3282: u = 419 + 3282*512 = 1680803, B = 968142610, arrivals 84/84. -/
theorem cell8_arrivals :
    iter 84 968142610 = 1 ∧ iter 84 8713283489 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 968142610 ↔ P 8713283489 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 163558541. -/
theorem cell8_meet : iter 20 968142610 = iter 20 8713283489 := by
  decide +kernel
/-- Cell 9 at j = 3282: u = 675 + 3282*1024 = 3361443, B = 1936191250, arrivals 188/112. -/
theorem cell9_arrivals :
    iter 188 1936191250 = 1 ∧ iter 112 17425721249 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1936191250 ↔ P 17425721249 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 187, value 2. -/
theorem cell9_meet : iter 187 1936191250 = iter 187 17425721249 := by
  decide +kernel
/-- Cell 10 at j = 3282: u = 163 + 3282*2048 = 6721699, B = 3871698706, arrivals 116/116. -/
theorem cell10_arrivals :
    iter 116 3871698706 = 1 ∧ iter 116 34845288353 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3871698706 ↔ P 34845288353 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 79, value 25958. -/
theorem cell10_meet : iter 79 3871698706 = iter 79 34845288353 := by
  decide +kernel
/-- Cell 11 at j = 3282: u = 1187 + 3282*4096 = 13444259, B = 7743893266, arrivals 190/152. -/
theorem cell11_arrivals :
    iter 190 7743893266 = 1 ∧ iter 152 69695039393 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7743893266 ↔ P 69695039393 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 189, value 2. -/
theorem cell11_meet : iter 189 7743893266 = iter 189 69695039393 := by
  decide +kernel
/-- Cell 12 at j = 3282: u = 7331 + 3282*8192 = 26893475, B = 15490641682, arrivals 118/191. -/
theorem cell12_arrivals :
    iter 118 15490641682 = 1 ∧ iter 191 139415775137 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15490641682 ↔ P 139415775137 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15490641682 ≠ iter k 139415775137 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3282: u = 3235 + 3282*16384 = 53775523, B = 30974701330, arrivals 192/154. -/
theorem cell13_arrivals :
    iter 192 30974701330 = 1 ∧ iter 154 278772311969 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30974701330 ↔ P 278772311969 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 191, value 2. -/
theorem cell13_meet : iter 191 30974701330 = iter 191 278772311969 := by
  decide +kernel
/-- Cell 14 at j = 3282: u = 11427 + 3282*32768 = 107556003, B = 61952257810, arrivals 185/174. -/
theorem cell14_arrivals :
    iter 185 61952257810 = 1 ∧ iter 174 557570320289 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61952257810 ↔ P 557570320289 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 61952257810 ≠ iter k 557570320289 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3282: u = 27811 + 3282*131072 = 430206115, B = 247798722322, arrivals 176/157. -/
theorem cell16_arrivals :
    iter 176 247798722322 = 1 ∧ iter 157 2230188500897 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247798722322 ↔ P 2230188500897 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 247798722322 ≠ iter k 2230188500897 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3282: u = 224419 + 3282*262144 = 860581027, B = 495694671634, arrivals 242/177. -/
theorem cell17_arrivals :
    iter 242 495694671634 = 1 ∧ iter 177 4461252044705 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 495694671634 ↔ P 4461252044705 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 495694671634 ≠ iter k 4461252044705 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3282: u = 93347 + 3282*524288 = 1720806563, B = 991184580370, arrivals 178/197. -/
theorem cell18_arrivals :
    iter 178 991184580370 = 1 ∧ iter 197 8920661223329 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 991184580370 ↔ P 8920661223329 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 991184580370 ≠ iter k 8920661223329 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3282: u = 409824419 + 3282*452984832 = 1487106043043, B = 856573080792850, arrivals 202/178. -/
theorem cell28_arrivals :
    iter 202 856573080792850 = 1 ∧ iter 178 7709157727135649 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 856573080792850 ↔ P 7709157727135649 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 201, value 2. -/
theorem cell28_meet : iter 201 856573080792850 = iter 201 7709157727135649 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3282: [0, 2, 3, 4, 12, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3780946 ≠ iter k 34028513 ∧
    iter k 15127570 ≠ iter k 136148129 ∧
    iter k 30253330 ≠ iter k 272279969 ∧
    iter k 60504850 ≠ iter k 544543649 ∧
    iter k 15490641682 ≠ iter k 139415775137 ∧
    iter k 61952257810 ≠ iter k 557570320289 ∧
    iter k 247798722322 ≠ iter k 2230188500897 ∧
    iter k 495694671634 ≠ iter k 4461252044705 ∧
    iter k 991184580370 ≠ iter k 8920661223329 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3282
