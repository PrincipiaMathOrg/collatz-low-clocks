set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2045.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2045, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2045 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2045.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2045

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










/-- Cell 0 at j = 2045: u = 0 + 2045*2 = 4090, B = 2355922, arrivals 107/91. -/
theorem cell0_arrivals :
    iter 107 2355922 = 1 ∧ iter 91 21203297 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2355922 ↔ P 21203297 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 106, value 2. -/
theorem cell0_meet : iter 106 2355922 = iter 106 21203297 := by
  decide +kernel
/-- Cell 1 at j = 2045: u = 1 + 2045*4 = 8181, B = 4712338, arrivals 54/116. -/
theorem cell1_arrivals :
    iter 54 4712338 = 1 ∧ iter 116 42411041 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4712338 ↔ P 42411041 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 115, value 2. -/
theorem cell1_meet : iter 115 4712338 = iter 115 42411041 := by
  decide +kernel
/-- Cell 2 at j = 2045: u = 7 + 2045*8 = 16367, B = 9427474, arrivals 117/147. -/
theorem cell2_arrivals :
    iter 117 9427474 = 1 ∧ iter 147 84847265 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9427474 ↔ P 84847265 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 146, value 2. -/
theorem cell2_meet : iter 146 9427474 = iter 146 84847265 := by
  decide +kernel
/-- Cell 3 at j = 2045: u = 11 + 2045*16 = 32731, B = 18853138, arrivals 91/91. -/
theorem cell3_arrivals :
    iter 91 18853138 = 1 ∧ iter 91 169678241 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18853138 ↔ P 169678241 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 20, value 1061687. -/
theorem cell3_meet : iter 20 18853138 = iter 20 169678241 := by
  decide +kernel
/-- Cell 4 at j = 2045: u = 19 + 2045*32 = 65459, B = 37704466, arrivals 157/95. -/
theorem cell4_arrivals :
    iter 157 37704466 = 1 ∧ iter 95 339340193 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37704466 ↔ P 339340193 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 156, value 2. -/
theorem cell4_meet : iter 156 37704466 = iter 156 339340193 := by
  decide +kernel
/-- Cell 5 at j = 2045: u = 3 + 2045*64 = 130883, B = 75388690, arrivals 215/215. -/
theorem cell5_arrivals :
    iter 215 75388690 = 1 ∧ iter 215 678498209 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75388690 ↔ P 678498209 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 14328233. -/
theorem cell5_meet : iter 23 75388690 = iter 23 678498209 := by
  decide +kernel
/-- Cell 6 at j = 2045: u = 99 + 2045*128 = 261859, B = 150830866, arrivals 94/197. -/
theorem cell6_arrivals :
    iter 94 150830866 = 1 ∧ iter 197 1357477793 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150830866 ↔ P 1357477793 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 150830866 ≠ iter k 1357477793 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2045: u = 35 + 2045*256 = 523555, B = 301567762, arrivals 106/106. -/
theorem cell7_arrivals :
    iter 106 301567762 = 1 ∧ iter 106 2714109857 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301567762 ↔ P 2714109857 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 25, value 4776284. -/
theorem cell7_meet : iter 25 301567762 = iter 25 2714109857 := by
  decide +kernel
/-- Cell 8 at j = 2045: u = 419 + 2045*512 = 1047459, B = 603336466, arrivals 96/96. -/
theorem cell8_arrivals :
    iter 96 603336466 = 1 ∧ iter 96 5430028193 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 603336466 ↔ P 5430028193 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 28, value 32250656. -/
theorem cell8_meet : iter 28 603336466 = iter 28 5430028193 := by
  decide +kernel
/-- Cell 9 at j = 2045: u = 675 + 2045*1024 = 2094755, B = 1206578962, arrivals 135/124. -/
theorem cell9_arrivals :
    iter 135 1206578962 = 1 ∧ iter 124 10859210657 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1206578962 ↔ P 10859210657 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1206578962 ≠ iter k 10859210657 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2045: u = 163 + 2045*2048 = 4188323, B = 2412474130, arrivals 98/163. -/
theorem cell10_arrivals :
    iter 98 2412474130 = 1 ∧ iter 163 21712267169 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2412474130 ↔ P 21712267169 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2412474130 ≠ iter k 21712267169 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2045: u = 1187 + 2045*4096 = 8377507, B = 4825444114, arrivals 175/137. -/
theorem cell11_arrivals :
    iter 175 4825444114 = 1 ∧ iter 137 43428997025 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4825444114 ↔ P 43428997025 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 174, value 2. -/
theorem cell11_meet : iter 174 4825444114 = iter 174 43428997025 := by
  decide +kernel
/-- Cell 12 at j = 2045: u = 7331 + 2045*8192 = 16759971, B = 9653743378, arrivals 127/195. -/
theorem cell12_arrivals :
    iter 127 9653743378 = 1 ∧ iter 195 86883690401 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9653743378 ↔ P 86883690401 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 194, value 2. -/
theorem cell12_meet : iter 194 9653743378 = iter 194 86883690401 := by
  decide +kernel
/-- Cell 13 at j = 2045: u = 3235 + 2045*16384 = 33508515, B = 19300904722, arrivals 158/158. -/
theorem cell13_arrivals :
    iter 158 19300904722 = 1 ∧ iter 158 173708142497 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19300904722 ↔ P 173708142497 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 58, value 1531910. -/
theorem cell13_meet : iter 58 19300904722 = iter 58 173708142497 := by
  decide +kernel
/-- Cell 14 at j = 2045: u = 11427 + 2045*32768 = 67021987, B = 38604664594, arrivals 129/178. -/
theorem cell14_arrivals :
    iter 129 38604664594 = 1 ∧ iter 178 347441981345 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38604664594 ↔ P 347441981345 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 38604664594 ≠ iter k 347441981345 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2045: u = 27811 + 2045*131072 = 268070051, B = 154408349458, arrivals 131/142. -/
theorem cell16_arrivals :
    iter 131 154408349458 = 1 ∧ iter 142 1389675145121 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154408349458 ↔ P 1389675145121 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 154408349458 ≠ iter k 1389675145121 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2045: u = 224419 + 2045*262144 = 536308899, B = 308913925906, arrivals 143/143. -/
theorem cell17_arrivals :
    iter 143 308913925906 = 1 ∧ iter 143 2780225333153 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308913925906 ↔ P 2780225333153 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 114, value 70058. -/
theorem cell17_meet : iter 114 308913925906 = iter 114 2780225333153 := by
  decide +kernel
/-- Cell 18 at j = 2045: u = 93347 + 2045*524288 = 1072262307, B = 617623088914, arrivals 171/171. -/
theorem cell18_arrivals :
    iter 171 617623088914 = 1 ∧ iter 171 5558607800225 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 617623088914 ↔ P 5558607800225 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 99, value 233183. -/
theorem cell18_meet : iter 99 617623088914 = iter 99 5558607800225 := by
  decide +kernel
/-- Cell 28 at j = 2045: u = 409824419 + 2045*452984832 = 926763805859, B = 533815952174866, arrivals 149/149. -/
theorem cell28_arrivals :
    iter 149 533815952174866 = 1 ∧ iter 149 4804343569573793 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 533815952174866 ↔ P 4804343569573793 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 85, value 55920476. -/
theorem cell28_meet : iter 85 533815952174866 = iter 85 4804343569573793 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2045: [6, 9, 10, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 150830866 ≠ iter k 1357477793 ∧
    iter k 1206578962 ≠ iter k 10859210657 ∧
    iter k 2412474130 ≠ iter k 21712267169 ∧
    iter k 38604664594 ≠ iter k 347441981345 ∧
    iter k 154408349458 ≠ iter k 1389675145121 :=
  ⟨cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2045
