set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3882.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3882, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3882 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3882.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3882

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










/-- Cell 0 at j = 3882: u = 0 + 3882*2 = 7764, B = 4472146, arrivals 184/146. -/
theorem cell0_arrivals :
    iter 184 4472146 = 1 ∧ iter 146 40249313 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4472146 ↔ P 40249313 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 183, value 2. -/
theorem cell0_meet : iter 183 4472146 = iter 183 40249313 := by
  decide +kernel
/-- Cell 1 at j = 3882: u = 1 + 3882*4 = 15529, B = 8944786, arrivals 139/158. -/
theorem cell1_arrivals :
    iter 139 8944786 = 1 ∧ iter 158 80503073 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8944786 ↔ P 80503073 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8944786 ≠ iter k 80503073 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3882: u = 7 + 3882*8 = 31063, B = 17892370, arrivals 110/94. -/
theorem cell2_arrivals :
    iter 110 17892370 = 1 ∧ iter 94 161031329 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17892370 ↔ P 161031329 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 109, value 2. -/
theorem cell2_meet : iter 109 17892370 = iter 109 161031329 := by
  decide +kernel
/-- Cell 3 at j = 3882: u = 11 + 3882*16 = 62123, B = 35782930, arrivals 141/141. -/
theorem cell3_arrivals :
    iter 141 35782930 = 1 ∧ iter 141 322046369 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35782930 ↔ P 322046369 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 35, value 10893629. -/
theorem cell3_meet : iter 35 35782930 = iter 35 322046369 := by
  decide +kernel
/-- Cell 4 at j = 3882: u = 19 + 3882*32 = 124243, B = 71564050, arrivals 85/142. -/
theorem cell4_arrivals :
    iter 85 71564050 = 1 ∧ iter 142 644076449 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71564050 ↔ P 644076449 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 71564050 ≠ iter k 644076449 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3882: u = 3 + 3882*64 = 248451, B = 143107858, arrivals 86/124. -/
theorem cell5_arrivals :
    iter 86 143107858 = 1 ∧ iter 124 1287970721 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143107858 ↔ P 1287970721 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 123, value 2. -/
theorem cell5_meet : iter 123 143107858 = iter 123 1287970721 := by
  decide +kernel
/-- Cell 6 at j = 3882: u = 99 + 3882*128 = 496995, B = 286269202, arrivals 190/190. -/
theorem cell6_arrivals :
    iter 190 286269202 = 1 ∧ iter 190 2576422817 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286269202 ↔ P 2576422817 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 24181238. -/
theorem cell6_meet : iter 21 286269202 = iter 21 2576422817 := by
  decide +kernel
/-- Cell 7 at j = 3882: u = 35 + 3882*256 = 993827, B = 572444434, arrivals 164/164. -/
theorem cell7_arrivals :
    iter 164 572444434 = 1 ∧ iter 164 5151999905 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 572444434 ↔ P 5151999905 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 31, value 3824921. -/
theorem cell7_meet : iter 31 572444434 = iter 31 5151999905 := by
  decide +kernel
/-- Cell 8 at j = 3882: u = 419 + 3882*512 = 1988003, B = 1145089810, arrivals 116/116. -/
theorem cell8_arrivals :
    iter 116 1145089810 = 1 ∧ iter 116 10305808289 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1145089810 ↔ P 10305808289 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 290178146. -/
theorem cell8_meet : iter 21 1145089810 = iter 21 10305808289 := by
  decide +kernel
/-- Cell 9 at j = 3882: u = 675 + 3882*1024 = 3975843, B = 2290085650, arrivals 155/155. -/
theorem cell9_arrivals :
    iter 155 2290085650 = 1 ∧ iter 155 20610770849 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2290085650 ↔ P 20610770849 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 76, value 368489. -/
theorem cell9_meet : iter 76 2290085650 = iter 76 20610770849 := by
  decide +kernel
/-- Cell 10 at j = 3882: u = 163 + 3882*2048 = 7950499, B = 4579487506, arrivals 175/194. -/
theorem cell10_arrivals :
    iter 175 4579487506 = 1 ∧ iter 194 41215387553 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4579487506 ↔ P 41215387553 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4579487506 ≠ iter k 41215387553 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3882: u = 1187 + 3882*4096 = 15901859, B = 9159470866, arrivals 95/233. -/
theorem cell11_arrivals :
    iter 95 9159470866 = 1 ∧ iter 233 82435237793 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9159470866 ↔ P 82435237793 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 232, value 2. -/
theorem cell11_meet : iter 232 9159470866 = iter 232 82435237793 := by
  decide +kernel
/-- Cell 12 at j = 3882: u = 7331 + 3882*8192 = 31808675, B = 18321796882, arrivals 93/150. -/
theorem cell12_arrivals :
    iter 93 18321796882 = 1 ∧ iter 150 164896171937 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18321796882 ↔ P 164896171937 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18321796882 ≠ iter k 164896171937 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3882: u = 3235 + 3882*16384 = 63605923, B = 36637011730, arrivals 170/170. -/
theorem cell13_arrivals :
    iter 170 36637011730 = 1 ∧ iter 170 329733105569 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36637011730 ↔ P 329733105569 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 87, value 2879. -/
theorem cell13_meet : iter 87 36637011730 = iter 87 329733105569 := by
  decide +kernel
/-- Cell 14 at j = 3882: u = 11427 + 3882*32768 = 127216803, B = 73276878610, arrivals 179/282. -/
theorem cell14_arrivals :
    iter 179 73276878610 = 1 ∧ iter 282 659491907489 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73276878610 ↔ P 659491907489 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 73276878610 ≠ iter k 659491907489 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3882: u = 27811 + 3882*131072 = 508849315, B = 293097205522, arrivals 162/162. -/
theorem cell16_arrivals :
    iter 162 293097205522 = 1 ∧ iter 162 2637874849697 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293097205522 ↔ P 2637874849697 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 126, value 1316. -/
theorem cell16_meet : iter 126 293097205522 = iter 126 2637874849697 := by
  decide +kernel
/-- Cell 17 at j = 3882: u = 224419 + 3882*262144 = 1017867427, B = 586291638034, arrivals 125/147. -/
theorem cell17_arrivals :
    iter 125 586291638034 = 1 ∧ iter 147 5276624742305 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 586291638034 ↔ P 5276624742305 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 146, value 2. -/
theorem cell17_meet : iter 146 586291638034 = iter 146 5276624742305 := by
  decide +kernel
/-- Cell 18 at j = 3882: u = 93347 + 3882*524288 = 2035379363, B = 1172378513170, arrivals 202/164. -/
theorem cell18_arrivals :
    iter 202 1172378513170 = 1 ∧ iter 164 10551406618529 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1172378513170 ↔ P 10551406618529 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 201, value 2. -/
theorem cell18_meet : iter 201 1172378513170 = iter 201 10551406618529 := by
  decide +kernel
/-- Cell 28 at j = 3882: u = 409824419 + 3882*452984832 = 1758896942243, B = 1013124638732050, arrivals 142/329. -/
theorem cell28_arrivals :
    iter 142 1013124638732050 = 1 ∧ iter 329 9118121748588449 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1013124638732050 ↔ P 9118121748588449 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1013124638732050 ≠ iter k 9118121748588449 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3882: [1, 4, 10, 12, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8944786 ≠ iter k 80503073 ∧
    iter k 71564050 ≠ iter k 644076449 ∧
    iter k 4579487506 ≠ iter k 41215387553 ∧
    iter k 18321796882 ≠ iter k 164896171937 ∧
    iter k 73276878610 ≠ iter k 659491907489 ∧
    iter k 1013124638732050 ≠ iter k 9118121748588449 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3882
