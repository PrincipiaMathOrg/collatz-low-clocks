set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 760.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 760, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 760 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 760.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ760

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










/-- Cell 0 at j = 760: u = 0 + 760*2 = 1520, B = 875602, arrivals 131/123. -/
theorem cell0_arrivals :
    iter 131 875602 = 1 ∧ iter 123 7880417 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 875602 ↔ P 7880417 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 130, value 2. -/
theorem cell0_meet : iter 130 875602 = iter 130 7880417 := by
  decide +kernel
/-- Cell 1 at j = 760: u = 1 + 760*4 = 3041, B = 1751698, arrivals 170/124. -/
theorem cell1_arrivals :
    iter 170 1751698 = 1 ∧ iter 124 15765281 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1751698 ↔ P 15765281 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 169, value 2. -/
theorem cell1_meet : iter 169 1751698 = iter 169 15765281 := by
  decide +kernel
/-- Cell 2 at j = 760: u = 7 + 760*8 = 6087, B = 3506194, arrivals 144/133. -/
theorem cell2_arrivals :
    iter 144 3506194 = 1 ∧ iter 133 31555745 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3506194 ↔ P 31555745 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3506194 ≠ iter k 31555745 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 760: u = 11 + 760*16 = 12171, B = 7010578, arrivals 102/218. -/
theorem cell3_arrivals :
    iter 102 7010578 = 1 ∧ iter 218 63095201 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7010578 ↔ P 63095201 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 217, value 2. -/
theorem cell3_meet : iter 217 7010578 = iter 217 63095201 := by
  decide +kernel
/-- Cell 4 at j = 760: u = 19 + 760*32 = 24339, B = 14019346, arrivals 165/165. -/
theorem cell4_arrivals :
    iter 165 14019346 = 1 ∧ iter 165 126174113 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14019346 ↔ P 126174113 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 33, value 632297. -/
theorem cell4_meet : iter 33 14019346 = iter 33 126174113 := by
  decide +kernel
/-- Cell 5 at j = 760: u = 3 + 760*64 = 48643, B = 28018450, arrivals 128/128. -/
theorem cell5_arrivals :
    iter 128 28018450 = 1 ∧ iter 128 252166049 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28018450 ↔ P 252166049 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 62, value 47. -/
theorem cell5_meet : iter 62 28018450 = iter 62 252166049 := by
  decide +kernel
/-- Cell 6 at j = 760: u = 99 + 760*128 = 97379, B = 56090386, arrivals 194/167. -/
theorem cell6_arrivals :
    iter 194 56090386 = 1 ∧ iter 167 504813473 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56090386 ↔ P 504813473 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 56090386 ≠ iter k 504813473 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 760: u = 35 + 760*256 = 194595, B = 112086802, arrivals 106/106. -/
theorem cell7_arrivals :
    iter 106 112086802 = 1 ∧ iter 106 1008781217 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112086802 ↔ P 1008781217 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 11221337. -/
theorem cell7_meet : iter 16 112086802 = iter 16 1008781217 := by
  decide +kernel
/-- Cell 8 at j = 760: u = 419 + 760*512 = 389539, B = 224374546, arrivals 150/150. -/
theorem cell8_arrivals :
    iter 150 224374546 = 1 ∧ iter 150 2019370913 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224374546 ↔ P 2019370913 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 16847093. -/
theorem cell8_meet : iter 18 224374546 = iter 18 2019370913 := by
  decide +kernel
/-- Cell 9 at j = 760: u = 675 + 760*1024 = 778915, B = 448655122, arrivals 124/246. -/
theorem cell9_arrivals :
    iter 124 448655122 = 1 ∧ iter 246 4037896097 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 448655122 ↔ P 4037896097 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 245, value 2. -/
theorem cell9_meet : iter 245 448655122 = iter 245 4037896097 := by
  decide +kernel
/-- Cell 10 at j = 760: u = 163 + 760*2048 = 1556643, B = 896626450, arrivals 179/141. -/
theorem cell10_arrivals :
    iter 179 896626450 = 1 ∧ iter 141 8069638049 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 896626450 ↔ P 8069638049 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 178, value 2. -/
theorem cell10_meet : iter 178 896626450 = iter 178 8069638049 := by
  decide +kernel
/-- Cell 11 at j = 760: u = 1187 + 760*4096 = 3114147, B = 1793748754, arrivals 110/110. -/
theorem cell11_arrivals :
    iter 110 1793748754 = 1 ∧ iter 110 16143738785 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1793748754 ↔ P 16143738785 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 35, value 6741758. -/
theorem cell11_meet : iter 35 1793748754 = iter 35 16143738785 := by
  decide +kernel
/-- Cell 12 at j = 760: u = 7331 + 760*8192 = 6233251, B = 3590352658, arrivals 143/181. -/
theorem cell12_arrivals :
    iter 143 3590352658 = 1 ∧ iter 181 32313173921 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3590352658 ↔ P 32313173921 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 180, value 2. -/
theorem cell12_meet : iter 180 3590352658 = iter 180 32313173921 := by
  decide +kernel
/-- Cell 13 at j = 760: u = 3235 + 760*16384 = 12455075, B = 7174123282, arrivals 90/212. -/
theorem cell13_arrivals :
    iter 90 7174123282 = 1 ∧ iter 212 64567109537 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7174123282 ↔ P 64567109537 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 211, value 2. -/
theorem cell13_meet : iter 211 7174123282 = iter 211 64567109537 := by
  decide +kernel
/-- Cell 14 at j = 760: u = 11427 + 760*32768 = 24915107, B = 14351101714, arrivals 202/137. -/
theorem cell14_arrivals :
    iter 202 14351101714 = 1 ∧ iter 137 129159915425 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14351101714 ↔ P 129159915425 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 14351101714 ≠ iter k 129159915425 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 760: u = 27811 + 760*131072 = 99642531, B = 57394097938, arrivals 196/177. -/
theorem cell16_arrivals :
    iter 196 57394097938 = 1 ∧ iter 177 516546881441 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57394097938 ↔ P 516546881441 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 57394097938 ≠ iter k 516546881441 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 760: u = 224419 + 760*262144 = 199453859, B = 114885422866, arrivals 116/224. -/
theorem cell17_arrivals :
    iter 116 114885422866 = 1 ∧ iter 224 1033968805793 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114885422866 ↔ P 1033968805793 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 223, value 2. -/
theorem cell17_meet : iter 223 114885422866 = iter 223 1033968805793 := by
  decide +kernel
/-- Cell 18 at j = 760: u = 93347 + 760*524288 = 398552227, B = 229566082834, arrivals 187/187. -/
theorem cell18_arrivals :
    iter 187 229566082834 = 1 ∧ iter 187 2066094745505 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229566082834 ↔ P 2066094745505 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 118, value 2372078. -/
theorem cell18_meet : iter 118 229566082834 = iter 118 2066094745505 := by
  decide +kernel
/-- Cell 28 at j = 760: u = 409824419 + 760*452984832 = 344678296739, B = 198534698921746, arrivals 154/230. -/
theorem cell28_arrivals :
    iter 154 198534698921746 = 1 ∧ iter 230 1786812290295713 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198534698921746 ↔ P 1786812290295713 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 229, value 2. -/
theorem cell28_meet : iter 229 198534698921746 = iter 229 1786812290295713 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 760: [2, 6, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3506194 ≠ iter k 31555745 ∧
    iter k 56090386 ≠ iter k 504813473 ∧
    iter k 14351101714 ≠ iter k 129159915425 ∧
    iter k 57394097938 ≠ iter k 516546881441 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ760
