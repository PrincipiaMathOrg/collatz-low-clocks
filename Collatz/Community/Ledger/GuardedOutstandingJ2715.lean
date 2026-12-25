set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2715.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2715, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2715 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2715.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2715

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










/-- Cell 0 at j = 2715: u = 0 + 2715*2 = 5430, B = 3127762, arrivals 147/74. -/
theorem cell0_arrivals :
    iter 147 3127762 = 1 ∧ iter 74 28149857 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3127762 ↔ P 28149857 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3127762 ≠ iter k 28149857 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2715: u = 1 + 2715*4 = 10861, B = 6256018, arrivals 91/148. -/
theorem cell1_arrivals :
    iter 91 6256018 = 1 ∧ iter 148 56304161 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6256018 ↔ P 56304161 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6256018 ≠ iter k 56304161 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2715: u = 7 + 2715*8 = 21727, B = 12514834, arrivals 195/92. -/
theorem cell2_arrivals :
    iter 195 12514834 = 1 ∧ iter 92 112633505 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12514834 ↔ P 112633505 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12514834 ≠ iter k 112633505 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2715: u = 11 + 2715*16 = 43451, B = 25027858, arrivals 131/107. -/
theorem cell3_arrivals :
    iter 131 25027858 = 1 ∧ iter 107 225250721 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25027858 ↔ P 225250721 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 130, value 2. -/
theorem cell3_meet : iter 130 25027858 = iter 130 225250721 := by
  decide +kernel
/-- Cell 4 at j = 2715: u = 19 + 2715*32 = 86899, B = 50053906, arrivals 124/124. -/
theorem cell4_arrivals :
    iter 124 50053906 = 1 ∧ iter 124 450485153 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50053906 ↔ P 450485153 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 66, value 101819. -/
theorem cell4_meet : iter 66 50053906 = iter 66 450485153 := by
  decide +kernel
/-- Cell 5 at j = 2715: u = 3 + 2715*64 = 173763, B = 100087570, arrivals 79/209. -/
theorem cell5_arrivals :
    iter 79 100087570 = 1 ∧ iter 209 900788129 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100087570 ↔ P 900788129 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 208, value 2. -/
theorem cell5_meet : iter 208 100087570 = iter 208 900788129 := by
  decide +kernel
/-- Cell 6 at j = 2715: u = 99 + 2715*128 = 347619, B = 200228626, arrivals 180/180. -/
theorem cell6_arrivals :
    iter 180 200228626 = 1 ∧ iter 180 1802057633 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200228626 ↔ P 1802057633 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 38, value 617188349. -/
theorem cell6_meet : iter 38 200228626 = iter 38 1802057633 := by
  decide +kernel
/-- Cell 7 at j = 2715: u = 35 + 2715*256 = 695075, B = 400363282, arrivals 127/127. -/
theorem cell7_arrivals :
    iter 127 400363282 = 1 ∧ iter 127 3603269537 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 400363282 ↔ P 3603269537 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 59, value 428987. -/
theorem cell7_meet : iter 59 400363282 = iter 59 3603269537 := by
  decide +kernel
/-- Cell 8 at j = 2715: u = 419 + 2715*512 = 1390499, B = 800927506, arrivals 98/144. -/
theorem cell8_arrivals :
    iter 98 800927506 = 1 ∧ iter 144 7208347553 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 800927506 ↔ P 7208347553 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 143, value 2. -/
theorem cell8_meet : iter 143 800927506 = iter 143 7208347553 := by
  decide +kernel
/-- Cell 9 at j = 2715: u = 675 + 2715*1024 = 2780835, B = 1601761042, arrivals 99/129. -/
theorem cell9_arrivals :
    iter 99 1601761042 = 1 ∧ iter 129 14415849377 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1601761042 ↔ P 14415849377 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 128, value 2. -/
theorem cell9_meet : iter 128 1601761042 = iter 128 14415849377 := by
  decide +kernel
/-- Cell 10 at j = 2715: u = 163 + 2715*2048 = 5560483, B = 3202838290, arrivals 138/130. -/
theorem cell10_arrivals :
    iter 138 3202838290 = 1 ∧ iter 130 28825544609 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3202838290 ↔ P 28825544609 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 137, value 2. -/
theorem cell10_meet : iter 137 3202838290 = iter 137 28825544609 := by
  decide +kernel
/-- Cell 11 at j = 2715: u = 1187 + 2715*4096 = 11121827, B = 6406172434, arrivals 115/147. -/
theorem cell11_arrivals :
    iter 115 6406172434 = 1 ∧ iter 147 57655551905 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6406172434 ↔ P 57655551905 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 146, value 2. -/
theorem cell11_meet : iter 146 6406172434 = iter 146 57655551905 := by
  decide +kernel
/-- Cell 12 at j = 2715: u = 7331 + 2715*8192 = 22248611, B = 12815200018, arrivals 102/186. -/
theorem cell12_arrivals :
    iter 102 12815200018 = 1 ∧ iter 186 115336800161 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12815200018 ↔ P 115336800161 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 185, value 2. -/
theorem cell12_meet : iter 185 12815200018 = iter 185 115336800161 := by
  decide +kernel
/-- Cell 13 at j = 2715: u = 3235 + 2715*16384 = 44485795, B = 25623818002, arrivals 217/244. -/
theorem cell13_arrivals :
    iter 217 25623818002 = 1 ∧ iter 244 230614362017 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25623818002 ↔ P 230614362017 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25623818002 ≠ iter k 230614362017 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2715: u = 11427 + 2715*32768 = 88976547, B = 51250491154, arrivals 134/199. -/
theorem cell14_arrivals :
    iter 134 51250491154 = 1 ∧ iter 199 461254420385 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51250491154 ↔ P 461254420385 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 51250491154 ≠ iter k 461254420385 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2715: u = 27811 + 2715*131072 = 355888291, B = 204991655698, arrivals 152/152. -/
theorem cell16_arrivals :
    iter 152 204991655698 = 1 ∧ iter 152 1844924901281 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204991655698 ↔ P 1844924901281 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 405836741. -/
theorem cell16_meet : iter 28 204991655698 = iter 28 1844924901281 := by
  decide +kernel
/-- Cell 17 at j = 2715: u = 224419 + 2715*262144 = 711945379, B = 410080538386, arrivals 191/153. -/
theorem cell17_arrivals :
    iter 191 410080538386 = 1 ∧ iter 153 3690724845473 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 410080538386 ↔ P 3690724845473 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 190, value 2. -/
theorem cell17_meet : iter 190 410080538386 = iter 190 3690724845473 := by
  decide +kernel
/-- Cell 18 at j = 2715: u = 93347 + 2715*524288 = 1423535267, B = 819956313874, arrivals 222/222. -/
theorem cell18_arrivals :
    iter 222 819956313874 = 1 ∧ iter 222 7379606824865 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 819956313874 ↔ P 7379606824865 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 165, value 17003. -/
theorem cell18_meet : iter 165 819956313874 = iter 165 7379606824865 := by
  decide +kernel
/-- Cell 28 at j = 2715: u = 409824419 + 2715*452984832 = 1230263643299, B = 708631858540306, arrivals 197/197. -/
theorem cell28_arrivals :
    iter 197 708631858540306 = 1 ∧ iter 197 6377686726862753 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 708631858540306 ↔ P 6377686726862753 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 44, value 421354089398. -/
theorem cell28_meet : iter 44 708631858540306 = iter 44 6377686726862753 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2715: [0, 1, 2, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3127762 ≠ iter k 28149857 ∧
    iter k 6256018 ≠ iter k 56304161 ∧
    iter k 12514834 ≠ iter k 112633505 ∧
    iter k 25623818002 ≠ iter k 230614362017 ∧
    iter k 51250491154 ≠ iter k 461254420385 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2715
