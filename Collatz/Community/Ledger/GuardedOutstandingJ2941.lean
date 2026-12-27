set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2941.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2941, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2941 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2941.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2941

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










/-- Cell 0 at j = 2941: u = 0 + 2941*2 = 5882, B = 3388114, arrivals 44/190. -/
theorem cell0_arrivals :
    iter 44 3388114 = 1 ∧ iter 190 30493025 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3388114 ↔ P 30493025 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 189, value 2. -/
theorem cell0_meet : iter 189 3388114 = iter 189 30493025 := by
  decide +kernel
/-- Cell 1 at j = 2941: u = 1 + 2941*4 = 11765, B = 6776722, arrivals 61/183. -/
theorem cell1_arrivals :
    iter 61 6776722 = 1 ∧ iter 183 60990497 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6776722 ↔ P 60990497 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 182, value 2. -/
theorem cell1_meet : iter 182 6776722 = iter 182 60990497 := by
  decide +kernel
/-- Cell 2 at j = 2941: u = 7 + 2941*8 = 23535, B = 13556242, arrivals 108/146. -/
theorem cell2_arrivals :
    iter 108 13556242 = 1 ∧ iter 146 122006177 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13556242 ↔ P 122006177 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 145, value 2. -/
theorem cell2_meet : iter 145 13556242 = iter 145 122006177 := by
  decide +kernel
/-- Cell 3 at j = 2941: u = 11 + 2941*16 = 47067, B = 27110674, arrivals 63/147. -/
theorem cell3_arrivals :
    iter 63 27110674 = 1 ∧ iter 147 243996065 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27110674 ↔ P 243996065 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 146, value 2. -/
theorem cell3_meet : iter 146 27110674 = iter 146 243996065 := by
  decide +kernel
/-- Cell 4 at j = 2941: u = 19 + 2941*32 = 94131, B = 54219538, arrivals 129/129. -/
theorem cell4_arrivals :
    iter 129 54219538 = 1 ∧ iter 129 487975841 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54219538 ↔ P 487975841 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 64, value 5447. -/
theorem cell4_meet : iter 64 54219538 = iter 64 487975841 := by
  decide +kernel
/-- Cell 5 at j = 2941: u = 3 + 2941*64 = 188227, B = 108418834, arrivals 160/103. -/
theorem cell5_arrivals :
    iter 160 108418834 = 1 ∧ iter 103 975769505 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108418834 ↔ P 975769505 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 108418834 ≠ iter k 975769505 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2941: u = 99 + 2941*128 = 376547, B = 216891154, arrivals 150/150. -/
theorem cell6_arrivals :
    iter 150 216891154 = 1 ∧ iter 150 1952020385 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216891154 ↔ P 1952020385 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 32, value 6521438. -/
theorem cell6_meet : iter 32 216891154 = iter 32 1952020385 := by
  decide +kernel
/-- Cell 7 at j = 2941: u = 35 + 2941*256 = 752931, B = 433688338, arrivals 105/132. -/
theorem cell7_arrivals :
    iter 105 433688338 = 1 ∧ iter 132 3903195041 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 433688338 ↔ P 3903195041 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 433688338 ≠ iter k 3903195041 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2941: u = 419 + 2941*512 = 1506211, B = 867577618, arrivals 114/236. -/
theorem cell8_arrivals :
    iter 114 867577618 = 1 ∧ iter 236 7808198561 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 867577618 ↔ P 7808198561 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 235, value 2. -/
theorem cell8_meet : iter 235 867577618 = iter 235 7808198561 := by
  decide +kernel
/-- Cell 9 at j = 2941: u = 675 + 2941*1024 = 3012259, B = 1735061266, arrivals 191/153. -/
theorem cell9_arrivals :
    iter 191 1735061266 = 1 ∧ iter 153 15615551393 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1735061266 ↔ P 15615551393 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 190, value 2. -/
theorem cell9_meet : iter 190 1735061266 = iter 190 15615551393 := by
  decide +kernel
/-- Cell 10 at j = 2941: u = 163 + 2941*2048 = 6023331, B = 3469438738, arrivals 116/165. -/
theorem cell10_arrivals :
    iter 116 3469438738 = 1 ∧ iter 165 31224948641 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3469438738 ↔ P 31224948641 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3469438738 ≠ iter k 31224948641 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2941: u = 1187 + 2941*4096 = 12047523, B = 6939373330, arrivals 182/90. -/
theorem cell11_arrivals :
    iter 182 6939373330 = 1 ∧ iter 90 62454359969 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6939373330 ↔ P 62454359969 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 181, value 2. -/
theorem cell11_meet : iter 181 6939373330 = iter 181 62454359969 := by
  decide +kernel
/-- Cell 12 at j = 2941: u = 7331 + 2941*8192 = 24100003, B = 13881601810, arrivals 118/156. -/
theorem cell12_arrivals :
    iter 118 13881601810 = 1 ∧ iter 156 124934416289 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13881601810 ↔ P 124934416289 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 155, value 2. -/
theorem cell12_meet : iter 155 13881601810 = iter 155 124934416289 := by
  decide +kernel
/-- Cell 13 at j = 2941: u = 3235 + 2941*16384 = 48188579, B = 27756621586, arrivals 111/195. -/
theorem cell13_arrivals :
    iter 111 27756621586 = 1 ∧ iter 195 249809594273 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27756621586 ↔ P 249809594273 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 194, value 2. -/
theorem cell13_meet : iter 194 27756621586 = iter 194 249809594273 := by
  decide +kernel
/-- Cell 14 at j = 2941: u = 11427 + 2941*32768 = 96382115, B = 55516098322, arrivals 120/196. -/
theorem cell14_arrivals :
    iter 120 55516098322 = 1 ∧ iter 196 499644884897 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55516098322 ↔ P 499644884897 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 195, value 2. -/
theorem cell14_meet : iter 195 55516098322 = iter 195 499644884897 := by
  decide +kernel
/-- Cell 16 at j = 2941: u = 27811 + 2941*131072 = 385510563, B = 222054084370, arrivals 141/187. -/
theorem cell16_arrivals :
    iter 141 222054084370 = 1 ∧ iter 187 1998486759329 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222054084370 ↔ P 1998486759329 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 186, value 2. -/
theorem cell16_meet : iter 186 222054084370 = iter 186 1998486759329 := by
  decide +kernel
/-- Cell 17 at j = 2941: u = 224419 + 2941*262144 = 771189923, B = 444205395730, arrivals 161/161. -/
theorem cell17_arrivals :
    iter 161 444205395730 = 1 ∧ iter 161 3997848561569 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 444205395730 ↔ P 3997848561569 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 139, value 533. -/
theorem cell17_meet : iter 139 444205395730 = iter 139 3997848561569 := by
  decide +kernel
/-- Cell 18 at j = 2941: u = 93347 + 2941*524288 = 1542024355, B = 888206028562, arrivals 181/189. -/
theorem cell18_arrivals :
    iter 181 888206028562 = 1 ∧ iter 189 7993854257057 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 888206028562 ↔ P 7993854257057 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 188, value 2. -/
theorem cell18_meet : iter 188 888206028562 = iter 188 7993854257057 := by
  decide +kernel
/-- Cell 28 at j = 2941: u = 409824419 + 2941*452984832 = 1332638215331, B = 767599612030738, arrivals 167/194. -/
theorem cell28_arrivals :
    iter 167 767599612030738 = 1 ∧ iter 194 6908396508276641 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 767599612030738 ↔ P 6908396508276641 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 767599612030738 ≠ iter k 6908396508276641 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 2941: [5, 7, 10, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 108418834 ≠ iter k 975769505 ∧
    iter k 433688338 ≠ iter k 3903195041 ∧
    iter k 3469438738 ≠ iter k 31224948641 ∧
    iter k 767599612030738 ≠ iter k 6908396508276641 :=
  ⟨cell5_never_meet k, cell7_never_meet k, cell10_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2941
