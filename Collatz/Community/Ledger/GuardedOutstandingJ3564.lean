set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3564.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3564, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3564 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3564.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3564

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










/-- Cell 0 at j = 3564: u = 0 + 3564*2 = 7128, B = 4105810, arrivals 76/176. -/
theorem cell0_arrivals :
    iter 76 4105810 = 1 ∧ iter 176 36952289 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4105810 ↔ P 36952289 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 175, value 2. -/
theorem cell0_meet : iter 175 4105810 = iter 175 36952289 := by
  decide +kernel
/-- Cell 1 at j = 3564: u = 1 + 3564*4 = 14257, B = 8212114, arrivals 77/142. -/
theorem cell1_arrivals :
    iter 77 8212114 = 1 ∧ iter 142 73909025 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8212114 ↔ P 73909025 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8212114 ≠ iter k 73909025 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3564: u = 7 + 3564*8 = 28519, B = 16427026, arrivals 113/178. -/
theorem cell2_arrivals :
    iter 113 16427026 = 1 ∧ iter 178 147843233 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16427026 ↔ P 147843233 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16427026 ≠ iter k 147843233 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3564: u = 11 + 3564*16 = 57035, B = 32852242, arrivals 152/152. -/
theorem cell3_arrivals :
    iter 152 32852242 = 1 ∧ iter 152 295670177 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32852242 ↔ P 295670177 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 40, value 312545. -/
theorem cell3_meet : iter 40 32852242 = iter 40 295670177 := by
  decide +kernel
/-- Cell 4 at j = 3564: u = 19 + 3564*32 = 114067, B = 65702674, arrivals 61/61. -/
theorem cell4_arrivals :
    iter 61 65702674 = 1 ∧ iter 61 591324065 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65702674 ↔ P 591324065 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 29, value 585344. -/
theorem cell4_meet : iter 29 65702674 = iter 29 591324065 := by
  decide +kernel
/-- Cell 5 at j = 3564: u = 3 + 3564*64 = 228099, B = 131385106, arrivals 181/154. -/
theorem cell5_arrivals :
    iter 181 131385106 = 1 ∧ iter 154 1182465953 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131385106 ↔ P 1182465953 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 131385106 ≠ iter k 1182465953 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3564: u = 99 + 3564*128 = 456291, B = 262823698, arrivals 98/174. -/
theorem cell6_arrivals :
    iter 98 262823698 = 1 ∧ iter 174 2365413281 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262823698 ↔ P 2365413281 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 173, value 2. -/
theorem cell6_meet : iter 173 262823698 = iter 173 2365413281 := by
  decide +kernel
/-- Cell 7 at j = 3564: u = 35 + 3564*256 = 912419, B = 525553426, arrivals 64/64. -/
theorem cell7_arrivals :
    iter 64 525553426 = 1 ∧ iter 64 4729980833 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 525553426 ↔ P 4729980833 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 52614686. -/
theorem cell7_meet : iter 16 525553426 = iter 16 4729980833 := by
  decide +kernel
/-- Cell 8 at j = 3564: u = 419 + 3564*512 = 1825187, B = 1051307794, arrivals 119/100. -/
theorem cell8_arrivals :
    iter 119 1051307794 = 1 ∧ iter 100 9461770145 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1051307794 ↔ P 9461770145 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1051307794 ≠ iter k 9461770145 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3564: u = 675 + 3564*1024 = 3650211, B = 2102521618, arrivals 185/185. -/
theorem cell9_arrivals :
    iter 185 2102521618 = 1 ∧ iter 185 18922694561 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2102521618 ↔ P 18922694561 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 52, value 96121019. -/
theorem cell9_meet : iter 52 2102521618 = iter 52 18922694561 := by
  decide +kernel
/-- Cell 10 at j = 3564: u = 163 + 3564*2048 = 7299235, B = 4204359442, arrivals 67/251. -/
theorem cell10_arrivals :
    iter 67 4204359442 = 1 ∧ iter 251 37839234977 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4204359442 ↔ P 37839234977 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 250, value 2. -/
theorem cell10_meet : iter 250 4204359442 = iter 250 37839234977 := by
  decide +kernel
/-- Cell 11 at j = 3564: u = 1187 + 3564*4096 = 14599331, B = 8409214738, arrivals 152/152. -/
theorem cell11_arrivals :
    iter 152 8409214738 = 1 ∧ iter 152 75682932641 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8409214738 ↔ P 75682932641 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 82, value 21143. -/
theorem cell11_meet : iter 82 8409214738 = iter 82 75682932641 := by
  decide +kernel
/-- Cell 12 at j = 3564: u = 7331 + 3564*8192 = 29203619, B = 16821284626, arrivals 169/169. -/
theorem cell12_arrivals :
    iter 169 16821284626 = 1 ∧ iter 169 151391561633 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16821284626 ↔ P 151391561633 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 44, value 1111331. -/
theorem cell12_meet : iter 44 16821284626 = iter 44 151391561633 := by
  decide +kernel
/-- Cell 13 at j = 3564: u = 3235 + 3564*16384 = 58395811, B = 33635987218, arrivals 105/227. -/
theorem cell13_arrivals :
    iter 105 33635987218 = 1 ∧ iter 227 302723884961 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33635987218 ↔ P 302723884961 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 226, value 2. -/
theorem cell13_meet : iter 226 33635987218 = iter 226 302723884961 := by
  decide +kernel
/-- Cell 14 at j = 3564: u = 11427 + 3564*32768 = 116796579, B = 67274829586, arrivals 155/155. -/
theorem cell14_arrivals :
    iter 155 67274829586 = 1 ∧ iter 155 605473466273 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67274829586 ↔ P 605473466273 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 149, value 20. -/
theorem cell14_meet : iter 149 67274829586 = iter 149 605473466273 := by
  decide +kernel
/-- Cell 16 at j = 3564: u = 27811 + 3564*131072 = 467168419, B = 269089009426, arrivals 230/257. -/
theorem cell16_arrivals :
    iter 230 269089009426 = 1 ∧ iter 257 2421801084833 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269089009426 ↔ P 2421801084833 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 269089009426 ≠ iter k 2421801084833 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3564: u = 224419 + 3564*262144 = 934505635, B = 538275245842, arrivals 158/131. -/
theorem cell17_arrivals :
    iter 158 538275245842 = 1 ∧ iter 131 4844477212577 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 538275245842 ↔ P 4844477212577 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 538275245842 ≠ iter k 4844477212577 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3564: u = 93347 + 3564*524288 = 1868655779, B = 1076345728786, arrivals 129/259. -/
theorem cell18_arrivals :
    iter 129 1076345728786 = 1 ∧ iter 259 9687111559073 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1076345728786 ↔ P 9687111559073 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 258, value 2. -/
theorem cell18_meet : iter 258 1076345728786 = iter 258 9687111559073 := by
  decide +kernel
/-- Cell 28 at j = 3564: u = 409824419 + 3564*452984832 = 1614847765667, B = 930152313024274, arrivals 199/218. -/
theorem cell28_arrivals :
    iter 199 930152313024274 = 1 ∧ iter 218 8371370817218465 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 930152313024274 ↔ P 8371370817218465 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 930152313024274 ≠ iter k 8371370817218465 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3564: [1, 2, 5, 8, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8212114 ≠ iter k 73909025 ∧
    iter k 16427026 ≠ iter k 147843233 ∧
    iter k 131385106 ≠ iter k 1182465953 ∧
    iter k 1051307794 ≠ iter k 9461770145 ∧
    iter k 269089009426 ≠ iter k 2421801084833 ∧
    iter k 538275245842 ≠ iter k 4844477212577 ∧
    iter k 930152313024274 ≠ iter k 8371370817218465 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell8_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3564
