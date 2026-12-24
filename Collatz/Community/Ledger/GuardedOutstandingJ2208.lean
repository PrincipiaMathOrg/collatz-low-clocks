set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2208.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2208, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2208 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2208.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2208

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










/-- Cell 0 at j = 2208: u = 0 + 2208*2 = 4416, B = 2543698, arrivals 104/161. -/
theorem cell0_arrivals :
    iter 104 2543698 = 1 ∧ iter 161 22893281 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2543698 ↔ P 22893281 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2543698 ≠ iter k 22893281 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2208: u = 1 + 2208*4 = 8833, B = 5087890, arrivals 43/143. -/
theorem cell1_arrivals :
    iter 43 5087890 = 1 ∧ iter 143 45791009 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5087890 ↔ P 45791009 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 142, value 2. -/
theorem cell1_meet : iter 142 5087890 = iter 142 45791009 := by
  decide +kernel
/-- Cell 2 at j = 2208: u = 7 + 2208*8 = 17671, B = 10178578, arrivals 117/182. -/
theorem cell2_arrivals :
    iter 117 10178578 = 1 ∧ iter 182 91607201 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10178578 ↔ P 91607201 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10178578 ≠ iter k 91607201 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2208: u = 11 + 2208*16 = 35339, B = 20355346, arrivals 164/107. -/
theorem cell3_arrivals :
    iter 164 20355346 = 1 ∧ iter 107 183198113 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20355346 ↔ P 183198113 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20355346 ≠ iter k 183198113 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2208: u = 19 + 2208*32 = 70675, B = 40708882, arrivals 165/108. -/
theorem cell4_arrivals :
    iter 165 40708882 = 1 ∧ iter 108 366379937 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40708882 ↔ P 366379937 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 40708882 ≠ iter k 366379937 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2208: u = 3 + 2208*64 = 141315, B = 81397522, arrivals 112/109. -/
theorem cell5_arrivals :
    iter 112 81397522 = 1 ∧ iter 109 732577697 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81397522 ↔ P 732577697 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 81397522 ≠ iter k 732577697 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2208: u = 99 + 2208*128 = 282723, B = 162848530, arrivals 148/213. -/
theorem cell6_arrivals :
    iter 148 162848530 = 1 ∧ iter 213 1465636769 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162848530 ↔ P 1465636769 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 162848530 ≠ iter k 1465636769 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2208: u = 35 + 2208*256 = 565283, B = 325603090, arrivals 206/206. -/
theorem cell7_arrivals :
    iter 206 325603090 = 1 ∧ iter 206 2930427809 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 325603090 ↔ P 2930427809 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 32597075. -/
theorem cell7_meet : iter 16 325603090 = iter 16 2930427809 := by
  decide +kernel
/-- Cell 8 at j = 2208: u = 419 + 2208*512 = 1130915, B = 651407122, arrivals 112/112. -/
theorem cell8_arrivals :
    iter 112 651407122 = 1 ∧ iter 112 5862664097 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 651407122 ↔ P 5862664097 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 48910700. -/
theorem cell8_meet : iter 18 651407122 = iter 18 5862664097 := by
  decide +kernel
/-- Cell 9 at j = 2208: u = 675 + 2208*1024 = 2261667, B = 1302720274, arrivals 105/113. -/
theorem cell9_arrivals :
    iter 105 1302720274 = 1 ∧ iter 113 11724482465 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1302720274 ↔ P 11724482465 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 112, value 2. -/
theorem cell9_meet : iter 112 1302720274 = iter 112 11724482465 := by
  decide +kernel
/-- Cell 10 at j = 2208: u = 163 + 2208*2048 = 4522147, B = 2604756754, arrivals 125/171. -/
theorem cell10_arrivals :
    iter 125 2604756754 = 1 ∧ iter 171 23442810785 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2604756754 ↔ P 23442810785 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 170, value 2. -/
theorem cell10_meet : iter 170 2604756754 = iter 170 23442810785 := by
  decide +kernel
/-- Cell 11 at j = 2208: u = 1187 + 2208*4096 = 9045155, B = 5210009362, arrivals 191/118. -/
theorem cell11_arrivals :
    iter 191 5210009362 = 1 ∧ iter 118 46890084257 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5210009362 ↔ P 46890084257 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5210009362 ≠ iter k 46890084257 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2208: u = 7331 + 2208*8192 = 18095267, B = 10422873874, arrivals 211/192. -/
theorem cell12_arrivals :
    iter 211 10422873874 = 1 ∧ iter 192 93805864865 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10422873874 ↔ P 93805864865 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10422873874 ≠ iter k 93805864865 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2208: u = 3235 + 2208*16384 = 36179107, B = 20839165714, arrivals 155/155. -/
theorem cell13_arrivals :
    iter 155 20839165714 = 1 ∧ iter 155 187552491425 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20839165714 ↔ P 187552491425 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 53, value 158784077. -/
theorem cell13_meet : iter 53 20839165714 = iter 53 187552491425 := by
  decide +kernel
/-- Cell 14 at j = 2208: u = 11427 + 2208*32768 = 72363171, B = 41681186578, arrivals 167/102. -/
theorem cell14_arrivals :
    iter 167 41681186578 = 1 ∧ iter 102 375130679201 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41681186578 ↔ P 375130679201 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 41681186578 ≠ iter k 375130679201 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2208: u = 27811 + 2208*131072 = 289434787, B = 166714437394, arrivals 185/185. -/
theorem cell16_arrivals :
    iter 185 166714437394 = 1 ∧ iter 185 1500429936545 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166714437394 ↔ P 1500429936545 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 50, value 376379579. -/
theorem cell16_meet : iter 50 166714437394 = iter 50 1500429936545 := by
  decide +kernel
/-- Cell 17 at j = 2208: u = 224419 + 2208*262144 = 579038371, B = 333526101778, arrivals 178/159. -/
theorem cell17_arrivals :
    iter 178 333526101778 = 1 ∧ iter 159 3001734916001 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 333526101778 ↔ P 3001734916001 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 333526101778 ≠ iter k 3001734916001 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2208: u = 93347 + 2208*524288 = 1157721251, B = 666847440658, arrivals 217/217. -/
theorem cell18_arrivals :
    iter 217 666847440658 = 1 ∧ iter 217 6001626965921 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 666847440658 ↔ P 6001626965921 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 75, value 23844314. -/
theorem cell18_meet : iter 75 666847440658 = iter 75 6001626965921 := by
  decide +kernel
/-- Cell 28 at j = 2208: u = 409824419 + 2208*452984832 = 1000600333475, B = 576345792081682, arrivals 230/184. -/
theorem cell28_arrivals :
    iter 230 576345792081682 = 1 ∧ iter 184 5187112128735137 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 576345792081682 ↔ P 5187112128735137 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 229, value 2. -/
theorem cell28_meet : iter 229 576345792081682 = iter 229 5187112128735137 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 2208: [0, 2, 3, 4, 5, 6, 11, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2543698 ≠ iter k 22893281 ∧
    iter k 10178578 ≠ iter k 91607201 ∧
    iter k 20355346 ≠ iter k 183198113 ∧
    iter k 40708882 ≠ iter k 366379937 ∧
    iter k 81397522 ≠ iter k 732577697 ∧
    iter k 162848530 ≠ iter k 1465636769 ∧
    iter k 5210009362 ≠ iter k 46890084257 ∧
    iter k 10422873874 ≠ iter k 93805864865 ∧
    iter k 41681186578 ≠ iter k 375130679201 ∧
    iter k 333526101778 ≠ iter k 3001734916001 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2208
