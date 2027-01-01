set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3344.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3344, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3344 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3344.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3344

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










/-- Cell 0 at j = 3344: u = 0 + 3344*2 = 6688, B = 3852370, arrivals 84/263. -/
theorem cell0_arrivals :
    iter 84 3852370 = 1 ∧ iter 263 34671329 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3852370 ↔ P 34671329 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3852370 ≠ iter k 34671329 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3344: u = 1 + 3344*4 = 13377, B = 7705234, arrivals 169/142. -/
theorem cell1_arrivals :
    iter 169 7705234 = 1 ∧ iter 142 69347105 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7705234 ↔ P 69347105 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7705234 ≠ iter k 69347105 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3344: u = 7 + 3344*8 = 26759, B = 15413266, arrivals 181/181. -/
theorem cell2_arrivals :
    iter 181 15413266 = 1 ∧ iter 181 138719393 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15413266 ↔ P 138719393 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 45, value 123725. -/
theorem cell2_meet : iter 45 15413266 = iter 45 138719393 := by
  decide +kernel
/-- Cell 3 at j = 3344: u = 11 + 3344*16 = 53515, B = 30824722, arrivals 155/106. -/
theorem cell3_arrivals :
    iter 155 30824722 = 1 ∧ iter 106 277422497 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30824722 ↔ P 277422497 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30824722 ≠ iter k 277422497 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3344: u = 19 + 3344*32 = 107027, B = 61647634, arrivals 107/137. -/
theorem cell4_arrivals :
    iter 107 61647634 = 1 ∧ iter 137 554828705 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61647634 ↔ P 554828705 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 136, value 2. -/
theorem cell4_meet : iter 136 61647634 = iter 136 554828705 := by
  decide +kernel
/-- Cell 5 at j = 3344: u = 3 + 3344*64 = 214019, B = 123275026, arrivals 73/73. -/
theorem cell5_arrivals :
    iter 73 123275026 = 1 ∧ iter 73 1109475233 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123275026 ↔ P 1109475233 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 41, value 21719. -/
theorem cell5_meet : iter 41 123275026 = iter 41 1109475233 := by
  decide +kernel
/-- Cell 6 at j = 3344: u = 99 + 3344*128 = 428131, B = 246603538, arrivals 74/158. -/
theorem cell6_arrivals :
    iter 74 246603538 = 1 ∧ iter 158 2219431841 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246603538 ↔ P 2219431841 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 157, value 2. -/
theorem cell6_meet : iter 157 246603538 = iter 157 2219431841 := by
  decide +kernel
/-- Cell 7 at j = 3344: u = 35 + 3344*256 = 856099, B = 493113106, arrivals 75/75. -/
theorem cell7_arrivals :
    iter 75 493113106 = 1 ∧ iter 75 4438017953 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 493113106 ↔ P 4438017953 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 49366991. -/
theorem cell7_meet : iter 16 493113106 = iter 16 4438017953 := by
  decide +kernel
/-- Cell 8 at j = 3344: u = 419 + 3344*512 = 1712547, B = 986427154, arrivals 157/157. -/
theorem cell8_arrivals :
    iter 157 986427154 = 1 ∧ iter 157 8877844385 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 986427154 ↔ P 8877844385 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 74065574. -/
theorem cell8_meet : iter 18 986427154 = iter 18 8877844385 := by
  decide +kernel
/-- Cell 9 at j = 3344: u = 675 + 3344*1024 = 3424931, B = 1972760338, arrivals 161/161. -/
theorem cell9_arrivals :
    iter 161 1972760338 = 1 ∧ iter 161 17754843041 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1972760338 ↔ P 17754843041 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 50, value 13361294. -/
theorem cell9_meet : iter 50 1972760338 = iter 50 17754843041 := by
  decide +kernel
/-- Cell 10 at j = 3344: u = 163 + 3344*2048 = 6848675, B = 3944836882, arrivals 189/178. -/
theorem cell10_arrivals :
    iter 189 3944836882 = 1 ∧ iter 178 35503531937 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3944836882 ↔ P 35503531937 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3944836882 ≠ iter k 35503531937 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3344: u = 1187 + 3344*4096 = 13698211, B = 7890169618, arrivals 179/144. -/
theorem cell11_arrivals :
    iter 179 7890169618 = 1 ∧ iter 144 71011526561 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7890169618 ↔ P 71011526561 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7890169618 ≠ iter k 71011526561 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3344: u = 7331 + 3344*8192 = 27401379, B = 15783194386, arrivals 218/148. -/
theorem cell12_arrivals :
    iter 218 15783194386 = 1 ∧ iter 148 142048749473 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15783194386 ↔ P 142048749473 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 217, value 2. -/
theorem cell12_meet : iter 217 15783194386 = iter 217 142048749473 := by
  decide +kernel
/-- Cell 13 at j = 3344: u = 3235 + 3344*16384 = 54791331, B = 31559806738, arrivals 219/219. -/
theorem cell13_arrivals :
    iter 219 31559806738 = 1 ∧ iter 219 284038260641 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31559806738 ↔ P 284038260641 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 75, value 10156286. -/
theorem cell13_meet : iter 75 31559806738 = iter 75 284038260641 := by
  decide +kernel
/-- Cell 14 at j = 3344: u = 11427 + 3344*32768 = 109587619, B = 63122468626, arrivals 182/120. -/
theorem cell14_arrivals :
    iter 182 63122468626 = 1 ∧ iter 120 568102217633 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63122468626 ↔ P 568102217633 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 181, value 2. -/
theorem cell14_meet : iter 181 63122468626 = iter 181 568102217633 := by
  decide +kernel
/-- Cell 16 at j = 3344: u = 27811 + 3344*131072 = 438332579, B = 252479565586, arrivals 176/184. -/
theorem cell16_arrivals :
    iter 176 252479565586 = 1 ∧ iter 184 2272316090273 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252479565586 ↔ P 2272316090273 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 183, value 2. -/
theorem cell16_meet : iter 183 252479565586 = iter 183 2272316090273 := by
  decide +kernel
/-- Cell 17 at j = 3344: u = 224419 + 3344*262144 = 876833955, B = 505056358162, arrivals 153/185. -/
theorem cell17_arrivals :
    iter 153 505056358162 = 1 ∧ iter 185 4545507223457 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 505056358162 ↔ P 4545507223457 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 184, value 2. -/
theorem cell17_meet : iter 184 505056358162 = iter 184 4545507223457 := by
  decide +kernel
/-- Cell 18 at j = 3344: u = 93347 + 3344*524288 = 1753312419, B = 1009907953426, arrivals 197/178. -/
theorem cell18_arrivals :
    iter 197 1009907953426 = 1 ∧ iter 178 9089171580833 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1009907953426 ↔ P 9089171580833 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1009907953426 ≠ iter k 9089171580833 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3344: u = 409824419 + 3344*452984832 = 1515191102627, B = 872750075113234, arrivals 305/313. -/
theorem cell28_arrivals :
    iter 305 872750075113234 = 1 ∧ iter 313 7854750676019105 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 872750075113234 ↔ P 7854750676019105 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 312, value 2. -/
theorem cell28_meet : iter 312 872750075113234 = iter 312 7854750676019105 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3344: [0, 1, 3, 10, 11, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3852370 ≠ iter k 34671329 ∧
    iter k 7705234 ≠ iter k 69347105 ∧
    iter k 30824722 ≠ iter k 277422497 ∧
    iter k 3944836882 ≠ iter k 35503531937 ∧
    iter k 7890169618 ≠ iter k 71011526561 ∧
    iter k 1009907953426 ≠ iter k 9089171580833 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell10_never_meet k, cell11_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3344
