set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2094.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2094, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2094 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2094.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2094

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










/-- Cell 0 at j = 2094: u = 0 + 2094*2 = 4188, B = 2412370, arrivals 88/96. -/
theorem cell0_arrivals :
    iter 88 2412370 = 1 ∧ iter 96 21711329 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2412370 ↔ P 21711329 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 95, value 2. -/
theorem cell0_meet : iter 95 2412370 = iter 95 21711329 := by
  decide +kernel
/-- Cell 1 at j = 2094: u = 1 + 2094*4 = 8377, B = 4825234, arrivals 97/135. -/
theorem cell1_arrivals :
    iter 97 4825234 = 1 ∧ iter 135 43427105 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4825234 ↔ P 43427105 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 134, value 2. -/
theorem cell1_meet : iter 134 4825234 = iter 134 43427105 := by
  decide +kernel
/-- Cell 2 at j = 2094: u = 7 + 2094*8 = 16759, B = 9653266, arrivals 98/155. -/
theorem cell2_arrivals :
    iter 98 9653266 = 1 ∧ iter 155 86879393 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9653266 ↔ P 86879393 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9653266 ≠ iter k 86879393 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2094: u = 11 + 2094*16 = 33515, B = 19304722, arrivals 99/183. -/
theorem cell3_arrivals :
    iter 99 19304722 = 1 ∧ iter 183 173742497 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19304722 ↔ P 173742497 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 182, value 2. -/
theorem cell3_meet : iter 182 19304722 = iter 182 173742497 := by
  decide +kernel
/-- Cell 4 at j = 2094: u = 19 + 2094*32 = 67027, B = 38607634, arrivals 68/138. -/
theorem cell4_arrivals :
    iter 68 38607634 = 1 ∧ iter 138 347468705 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38607634 ↔ P 347468705 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 137, value 2. -/
theorem cell4_meet : iter 137 38607634 = iter 137 347468705 := by
  decide +kernel
/-- Cell 5 at j = 2094: u = 3 + 2094*64 = 134019, B = 77195026, arrivals 166/101. -/
theorem cell5_arrivals :
    iter 166 77195026 = 1 ∧ iter 101 694755233 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77195026 ↔ P 694755233 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 77195026 ≠ iter k 694755233 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2094: u = 99 + 2094*128 = 268131, B = 154443538, arrivals 251/281. -/
theorem cell6_arrivals :
    iter 251 154443538 = 1 ∧ iter 281 1389991841 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154443538 ↔ P 1389991841 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 280, value 2. -/
theorem cell6_meet : iter 280 154443538 = iter 280 1389991841 := by
  decide +kernel
/-- Cell 7 at j = 2094: u = 35 + 2094*256 = 536099, B = 308793106, arrivals 103/179. -/
theorem cell7_arrivals :
    iter 103 308793106 = 1 ∧ iter 179 2779137953 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308793106 ↔ P 2779137953 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 178, value 2. -/
theorem cell7_meet : iter 178 308793106 = iter 178 2779137953 := by
  decide +kernel
/-- Cell 8 at j = 2094: u = 419 + 2094*512 = 1072547, B = 617787154, arrivals 96/96. -/
theorem cell8_arrivals :
    iter 96 617787154 = 1 ∧ iter 96 5560084385 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 617787154 ↔ P 5560084385 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 69579533. -/
theorem cell8_meet : iter 19 617787154 = iter 19 5560084385 := by
  decide +kernel
/-- Cell 9 at j = 2094: u = 675 + 2094*1024 = 2144931, B = 1235480338, arrivals 124/124. -/
theorem cell9_arrivals :
    iter 124 1235480338 = 1 ∧ iter 124 11119323041 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1235480338 ↔ P 11119323041 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 56, value 392240. -/
theorem cell9_meet : iter 56 1235480338 = iter 56 11119323041 := by
  decide +kernel
/-- Cell 10 at j = 2094: u = 163 + 2094*2048 = 4288675, B = 2470276882, arrivals 106/144. -/
theorem cell10_arrivals :
    iter 106 2470276882 = 1 ∧ iter 144 22232491937 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2470276882 ↔ P 22232491937 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 143, value 2. -/
theorem cell10_meet : iter 143 2470276882 = iter 143 22232491937 := by
  decide +kernel
/-- Cell 11 at j = 2094: u = 1187 + 2094*4096 = 8578211, B = 4941049618, arrivals 145/145. -/
theorem cell11_arrivals :
    iter 145 4941049618 = 1 ∧ iter 145 44469446561 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4941049618 ↔ P 44469446561 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 116, value 2522. -/
theorem cell11_meet : iter 116 4941049618 = iter 116 44469446561 := by
  decide +kernel
/-- Cell 12 at j = 2094: u = 7331 + 2094*8192 = 17161379, B = 9884954386, arrivals 165/127. -/
theorem cell12_arrivals :
    iter 165 9884954386 = 1 ∧ iter 127 88964589473 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9884954386 ↔ P 88964589473 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 164, value 2. -/
theorem cell12_meet : iter 164 9884954386 = iter 164 88964589473 := by
  decide +kernel
/-- Cell 13 at j = 2094: u = 3235 + 2094*16384 = 34311331, B = 19763326738, arrivals 185/185. -/
theorem cell13_arrivals :
    iter 185 19763326738 = 1 ∧ iter 185 177869940641 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19763326738 ↔ P 177869940641 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 36, value 334259723. -/
theorem cell13_meet : iter 36 19763326738 = iter 36 177869940641 := by
  decide +kernel
/-- Cell 14 at j = 2094: u = 11427 + 2094*32768 = 68627619, B = 39529508626, arrivals 110/148. -/
theorem cell14_arrivals :
    iter 110 39529508626 = 1 ∧ iter 148 355765577633 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39529508626 ↔ P 355765577633 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 147, value 2. -/
theorem cell14_meet : iter 147 39529508626 = iter 147 355765577633 := by
  decide +kernel
/-- Cell 16 at j = 2094: u = 27811 + 2094*131072 = 274492579, B = 158107725586, arrivals 150/177. -/
theorem cell16_arrivals :
    iter 150 158107725586 = 1 ∧ iter 177 1422969530273 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158107725586 ↔ P 1422969530273 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 158107725586 ≠ iter k 1422969530273 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2094: u = 224419 + 2094*262144 = 549153955, B = 316312678162, arrivals 151/162. -/
theorem cell17_arrivals :
    iter 151 316312678162 = 1 ∧ iter 162 2846814103457 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316312678162 ↔ P 2846814103457 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 316312678162 ≠ iter k 2846814103457 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2094: u = 93347 + 2094*524288 = 1097952419, B = 632420593426, arrivals 152/152. -/
theorem cell18_arrivals :
    iter 152 632420593426 = 1 ∧ iter 152 5691785340833 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 632420593426 ↔ P 5691785340833 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 62, value 254112734. -/
theorem cell18_meet : iter 62 632420593426 = iter 62 5691785340833 := by
  decide +kernel
/-- Cell 28 at j = 2094: u = 409824419 + 2094*452984832 = 948960062627, B = 546600996073234, arrivals 298/206. -/
theorem cell28_arrivals :
    iter 298 546600996073234 = 1 ∧ iter 206 4919408964659105 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 546600996073234 ↔ P 4919408964659105 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 297, value 2. -/
theorem cell28_meet : iter 297 546600996073234 = iter 297 4919408964659105 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2094: [2, 5, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9653266 ≠ iter k 86879393 ∧
    iter k 77195026 ≠ iter k 694755233 ∧
    iter k 158107725586 ≠ iter k 1422969530273 ∧
    iter k 316312678162 ≠ iter k 2846814103457 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2094
