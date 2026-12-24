set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1984.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1984, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1984 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1984.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1984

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










/-- Cell 0 at j = 1984: u = 0 + 1984*2 = 3968, B = 2285650, arrivals 88/183. -/
theorem cell0_arrivals :
    iter 88 2285650 = 1 ∧ iter 183 20570849 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2285650 ↔ P 20570849 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2285650 ≠ iter k 20570849 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1984: u = 1 + 1984*4 = 7937, B = 4571794, arrivals 154/146. -/
theorem cell1_arrivals :
    iter 154 4571794 = 1 ∧ iter 146 41146145 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4571794 ↔ P 41146145 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 153, value 2. -/
theorem cell1_meet : iter 153 4571794 = iter 153 41146145 := by
  decide +kernel
/-- Cell 2 at j = 1984: u = 7 + 1984*8 = 15879, B = 9146386, arrivals 58/93. -/
theorem cell2_arrivals :
    iter 58 9146386 = 1 ∧ iter 93 82317473 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9146386 ↔ P 82317473 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9146386 ≠ iter k 82317473 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1984: u = 11 + 1984*16 = 31755, B = 18290962, arrivals 148/148. -/
theorem cell3_arrivals :
    iter 148 18290962 = 1 ∧ iter 148 164618657 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18290962 ↔ P 164618657 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 32, value 1649909. -/
theorem cell3_meet : iter 32 18290962 = iter 32 164618657 := by
  decide +kernel
/-- Cell 4 at j = 1984: u = 19 + 1984*32 = 63507, B = 36580114, arrivals 187/187. -/
theorem cell4_arrivals :
    iter 187 36580114 = 1 ∧ iter 187 329221025 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36580114 ↔ P 329221025 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 57, value 156782. -/
theorem cell4_meet : iter 57 36580114 = iter 57 329221025 := by
  decide +kernel
/-- Cell 5 at j = 1984: u = 3 + 1984*64 = 126979, B = 73139986, arrivals 150/150. -/
theorem cell5_arrivals :
    iter 150 73139986 = 1 ∧ iter 150 658259873 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73139986 ↔ P 658259873 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 19, value 8237540. -/
theorem cell5_meet : iter 19 73139986 = iter 19 658259873 := by
  decide +kernel
/-- Cell 6 at j = 1984: u = 99 + 1984*128 = 254051, B = 146333458, arrivals 159/124. -/
theorem cell6_arrivals :
    iter 159 146333458 = 1 ∧ iter 124 1317001121 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146333458 ↔ P 1317001121 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 146333458 ≠ iter k 1317001121 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1984: u = 35 + 1984*256 = 507939, B = 292572946, arrivals 236/236. -/
theorem cell7_arrivals :
    iter 236 292572946 = 1 ∧ iter 236 2633156513 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292572946 ↔ P 2633156513 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 29290331. -/
theorem cell7_meet : iter 16 292572946 = iter 16 2633156513 := by
  decide +kernel
/-- Cell 8 at j = 1984: u = 419 + 1984*512 = 1016227, B = 585346834, arrivals 134/134. -/
theorem cell8_arrivals :
    iter 134 585346834 = 1 ∧ iter 134 5268121505 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 585346834 ↔ P 5268121505 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 43950584. -/
theorem cell8_meet : iter 18 585346834 = iter 18 5268121505 := by
  decide +kernel
/-- Cell 9 at j = 1984: u = 675 + 1984*1024 = 2032291, B = 1170599698, arrivals 135/165. -/
theorem cell9_arrivals :
    iter 135 1170599698 = 1 ∧ iter 165 10535397281 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1170599698 ↔ P 10535397281 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 164, value 2. -/
theorem cell9_meet : iter 164 1170599698 = iter 164 10535397281 := by
  decide +kernel
/-- Cell 10 at j = 1984: u = 163 + 1984*2048 = 4063395, B = 2340515602, arrivals 98/239. -/
theorem cell10_arrivals :
    iter 98 2340515602 = 1 ∧ iter 239 21064640417 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2340515602 ↔ P 21064640417 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2340515602 ≠ iter k 21064640417 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1984: u = 1187 + 1984*4096 = 8127651, B = 4681527058, arrivals 175/156. -/
theorem cell11_arrivals :
    iter 175 4681527058 = 1 ∧ iter 156 42133743521 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4681527058 ↔ P 42133743521 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4681527058 ≠ iter k 42133743521 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1984: u = 7331 + 1984*8192 = 16260259, B = 9365909266, arrivals 176/195. -/
theorem cell12_arrivals :
    iter 176 9365909266 = 1 ∧ iter 195 84293183393 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9365909266 ↔ P 84293183393 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9365909266 ≠ iter k 84293183393 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1984: u = 3235 + 1984*16384 = 32509091, B = 18725236498, arrivals 169/269. -/
theorem cell13_arrivals :
    iter 169 18725236498 = 1 ∧ iter 269 168527128481 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18725236498 ↔ P 168527128481 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 268, value 2. -/
theorem cell13_meet : iter 268 18725236498 = iter 268 168527128481 := by
  decide +kernel
/-- Cell 14 at j = 1984: u = 11427 + 1984*32768 = 65023139, B = 37453328146, arrivals 167/243. -/
theorem cell14_arrivals :
    iter 167 37453328146 = 1 ∧ iter 243 337079953313 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37453328146 ↔ P 337079953313 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 242, value 2. -/
theorem cell14_meet : iter 242 37453328146 = iter 242 337079953313 := by
  decide +kernel
/-- Cell 16 at j = 1984: u = 27811 + 1984*131072 = 260074659, B = 149803003666, arrivals 161/245. -/
theorem cell16_arrivals :
    iter 161 149803003666 = 1 ∧ iter 245 1348227032993 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149803003666 ↔ P 1348227032993 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 244, value 2. -/
theorem cell16_meet : iter 244 149803003666 = iter 244 1348227032993 := by
  decide +kernel
/-- Cell 17 at j = 1984: u = 224419 + 1984*262144 = 520318115, B = 299703234322, arrivals 108/246. -/
theorem cell17_arrivals :
    iter 108 299703234322 = 1 ∧ iter 246 2697329108897 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299703234322 ↔ P 2697329108897 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 245, value 2. -/
theorem cell17_meet : iter 245 299703234322 = iter 245 2697329108897 := by
  decide +kernel
/-- Cell 18 at j = 1984: u = 93347 + 1984*524288 = 1040280739, B = 599201705746, arrivals 163/274. -/
theorem cell18_arrivals :
    iter 163 599201705746 = 1 ∧ iter 274 5392815351713 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 599201705746 ↔ P 5392815351713 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 599201705746 ≠ iter k 5392815351713 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1984: u = 409824419 + 1984*452984832 = 899131731107, B = 517899877117714, arrivals 179/195. -/
theorem cell28_arrivals :
    iter 179 517899877117714 = 1 ∧ iter 195 4661098894059425 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 517899877117714 ↔ P 4661098894059425 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 194, value 2. -/
theorem cell28_meet : iter 194 517899877117714 = iter 194 4661098894059425 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1984: [0, 2, 6, 10, 11, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2285650 ≠ iter k 20570849 ∧
    iter k 9146386 ≠ iter k 82317473 ∧
    iter k 146333458 ≠ iter k 1317001121 ∧
    iter k 2340515602 ≠ iter k 21064640417 ∧
    iter k 4681527058 ≠ iter k 42133743521 ∧
    iter k 9365909266 ≠ iter k 84293183393 ∧
    iter k 599201705746 ≠ iter k 5392815351713 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1984
