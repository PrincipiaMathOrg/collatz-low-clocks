set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1126.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1126, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1126 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1126.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1126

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










/-- Cell 0 at j = 1126: u = 0 + 1126*2 = 2252, B = 1297234, arrivals 133/141. -/
theorem cell0_arrivals :
    iter 133 1297234 = 1 ∧ iter 141 11675105 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1297234 ↔ P 11675105 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 140, value 2. -/
theorem cell0_meet : iter 140 1297234 = iter 140 11675105 := by
  decide +kernel
/-- Cell 1 at j = 1126: u = 1 + 1126*4 = 4505, B = 2594962, arrivals 115/115. -/
theorem cell1_arrivals :
    iter 115 2594962 = 1 ∧ iter 115 23354657 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2594962 ↔ P 23354657 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 60, value 155. -/
theorem cell1_meet : iter 60 2594962 = iter 60 23354657 := by
  decide +kernel
/-- Cell 2 at j = 1126: u = 7 + 1126*8 = 9015, B = 5192722, arrivals 67/124. -/
theorem cell2_arrivals :
    iter 67 5192722 = 1 ∧ iter 124 46734497 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5192722 ↔ P 46734497 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5192722 ≠ iter k 46734497 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1126: u = 11 + 1126*16 = 18027, B = 10383634, arrivals 68/106. -/
theorem cell3_arrivals :
    iter 68 10383634 = 1 ∧ iter 106 93452705 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10383634 ↔ P 93452705 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 105, value 2. -/
theorem cell3_meet : iter 105 10383634 = iter 105 93452705 := by
  decide +kernel
/-- Cell 4 at j = 1126: u = 19 + 1126*32 = 36051, B = 20765458, arrivals 137/210. -/
theorem cell4_arrivals :
    iter 137 20765458 = 1 ∧ iter 210 186889121 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20765458 ↔ P 186889121 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 20765458 ≠ iter k 186889121 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1126: u = 3 + 1126*64 = 72067, B = 41510674, arrivals 165/127. -/
theorem cell5_arrivals :
    iter 165 41510674 = 1 ∧ iter 127 373596065 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41510674 ↔ P 373596065 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 164, value 2. -/
theorem cell5_meet : iter 164 41510674 = iter 164 373596065 := by
  decide +kernel
/-- Cell 6 at j = 1126: u = 99 + 1126*128 = 144227, B = 83074834, arrivals 128/207. -/
theorem cell6_arrivals :
    iter 128 83074834 = 1 ∧ iter 207 747673505 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83074834 ↔ P 747673505 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 83074834 ≠ iter k 747673505 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1126: u = 35 + 1126*256 = 288291, B = 166055698, arrivals 213/121. -/
theorem cell7_arrivals :
    iter 213 166055698 = 1 ∧ iter 121 1494501281 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166055698 ↔ P 1494501281 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 212, value 2. -/
theorem cell7_meet : iter 212 166055698 = iter 212 1494501281 := by
  decide +kernel
/-- Cell 8 at j = 1126: u = 419 + 1126*512 = 576931, B = 332312338, arrivals 130/125. -/
theorem cell8_arrivals :
    iter 130 332312338 = 1 ∧ iter 125 2990811041 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 332312338 ↔ P 2990811041 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 332312338 ≠ iter k 2990811041 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1126: u = 675 + 1126*1024 = 1153699, B = 664530706, arrivals 123/215. -/
theorem cell9_arrivals :
    iter 123 664530706 = 1 ∧ iter 215 5980776353 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 664530706 ↔ P 5980776353 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 214, value 2. -/
theorem cell9_meet : iter 214 664530706 = iter 214 5980776353 := by
  decide +kernel
/-- Cell 10 at j = 1126: u = 163 + 1126*2048 = 2306211, B = 1328377618, arrivals 143/235. -/
theorem cell10_arrivals :
    iter 143 1328377618 = 1 ∧ iter 235 11955398561 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1328377618 ↔ P 11955398561 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 234, value 2. -/
theorem cell10_meet : iter 234 1328377618 = iter 234 11955398561 := by
  decide +kernel
/-- Cell 11 at j = 1126: u = 1187 + 1126*4096 = 4613283, B = 2657251090, arrivals 144/198. -/
theorem cell11_arrivals :
    iter 144 2657251090 = 1 ∧ iter 198 23915259809 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2657251090 ↔ P 23915259809 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 197, value 2. -/
theorem cell11_meet : iter 197 2657251090 = iter 197 23915259809 := by
  decide +kernel
/-- Cell 12 at j = 1126: u = 7331 + 1126*8192 = 9231523, B = 5317357330, arrivals 183/183. -/
theorem cell12_arrivals :
    iter 183 5317357330 = 1 ∧ iter 183 47856215969 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5317357330 ↔ P 47856215969 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 60, value 8546264. -/
theorem cell12_meet : iter 60 5317357330 = iter 60 47856215969 := by
  decide +kernel
/-- Cell 13 at j = 1126: u = 3235 + 1126*16384 = 18451619, B = 10628132626, arrivals 146/173. -/
theorem cell13_arrivals :
    iter 146 10628132626 = 1 ∧ iter 173 95653193633 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10628132626 ↔ P 95653193633 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 10628132626 ≠ iter k 95653193633 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1126: u = 11427 + 1126*32768 = 36908195, B = 21259120402, arrivals 220/147. -/
theorem cell14_arrivals :
    iter 220 21259120402 = 1 ∧ iter 147 191332083617 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21259120402 ↔ P 191332083617 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 21259120402 ≠ iter k 191332083617 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1126: u = 27811 + 1126*131072 = 147614883, B = 85026172690, arrivals 222/157. -/
theorem cell16_arrivals :
    iter 222 85026172690 = 1 ∧ iter 157 765235554209 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85026172690 ↔ P 765235554209 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 85026172690 ≠ iter k 765235554209 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1126: u = 224419 + 1126*262144 = 295398563, B = 170149572370, arrivals 131/196. -/
theorem cell17_arrivals :
    iter 131 170149572370 = 1 ∧ iter 196 1531346151329 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170149572370 ↔ P 1531346151329 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 170149572370 ≠ iter k 1531346151329 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1126: u = 93347 + 1126*524288 = 590441635, B = 340094381842, arrivals 197/224. -/
theorem cell18_arrivals :
    iter 197 340094381842 = 1 ∧ iter 224 3060849436577 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 340094381842 ↔ P 3060849436577 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 340094381842 ≠ iter k 3060849436577 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1126: u = 409824419 + 1126*452984832 = 510470745251, B = 294031149264658, arrivals 156/259. -/
theorem cell28_arrivals :
    iter 156 294031149264658 = 1 ∧ iter 259 2646280343381921 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294031149264658 ↔ P 2646280343381921 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 294031149264658 ≠ iter k 2646280343381921 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 1126: [2, 4, 6, 8, 13, 14, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5192722 ≠ iter k 46734497 ∧
    iter k 20765458 ≠ iter k 186889121 ∧
    iter k 83074834 ≠ iter k 747673505 ∧
    iter k 332312338 ≠ iter k 2990811041 ∧
    iter k 10628132626 ≠ iter k 95653193633 ∧
    iter k 21259120402 ≠ iter k 191332083617 ∧
    iter k 85026172690 ≠ iter k 765235554209 ∧
    iter k 170149572370 ≠ iter k 1531346151329 ∧
    iter k 340094381842 ≠ iter k 3060849436577 ∧
    iter k 294031149264658 ≠ iter k 2646280343381921 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1126
