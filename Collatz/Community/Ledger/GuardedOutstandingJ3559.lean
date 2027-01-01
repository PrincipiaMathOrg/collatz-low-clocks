set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3559.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3559, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3559 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3559.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3559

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










/-- Cell 0 at j = 3559: u = 0 + 3559*2 = 7118, B = 4100050, arrivals 130/73. -/
theorem cell0_arrivals :
    iter 130 4100050 = 1 ∧ iter 73 36900449 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4100050 ↔ P 36900449 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4100050 ≠ iter k 36900449 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3559: u = 1 + 3559*4 = 14237, B = 8200594, arrivals 66/74. -/
theorem cell1_arrivals :
    iter 66 8200594 = 1 ∧ iter 74 73805345 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8200594 ↔ P 73805345 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 73, value 2. -/
theorem cell1_meet : iter 73 8200594 = iter 73 73805345 := by
  decide +kernel
/-- Cell 2 at j = 3559: u = 7 + 3559*8 = 28479, B = 16403986, arrivals 132/132. -/
theorem cell2_arrivals :
    iter 132 16403986 = 1 ∧ iter 132 147635873 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16403986 ↔ P 147635873 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 28, value 292286. -/
theorem cell2_meet : iter 28 16403986 = iter 28 147635873 := by
  decide +kernel
/-- Cell 3 at j = 3559: u = 11 + 3559*16 = 56955, B = 32806162, arrivals 217/125. -/
theorem cell3_arrivals :
    iter 217 32806162 = 1 ∧ iter 125 295255457 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32806162 ↔ P 295255457 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 216, value 2. -/
theorem cell3_meet : iter 216 32806162 = iter 216 295255457 := by
  decide +kernel
/-- Cell 4 at j = 3559: u = 19 + 3559*32 = 113907, B = 65610514, arrivals 199/218. -/
theorem cell4_arrivals :
    iter 199 65610514 = 1 ∧ iter 218 590494625 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65610514 ↔ P 590494625 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 65610514 ≠ iter k 590494625 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3559: u = 3 + 3559*64 = 227779, B = 131200786, arrivals 154/146. -/
theorem cell5_arrivals :
    iter 154 131200786 = 1 ∧ iter 146 1180807073 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131200786 ↔ P 1180807073 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 153, value 2. -/
theorem cell5_meet : iter 153 131200786 = iter 153 1180807073 := by
  decide +kernel
/-- Cell 6 at j = 3559: u = 99 + 3559*128 = 455651, B = 262455058, arrivals 155/155. -/
theorem cell6_arrivals :
    iter 155 262455058 = 1 ∧ iter 155 2362095521 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262455058 ↔ P 2362095521 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 43, value 2809019. -/
theorem cell6_meet : iter 43 262455058 = iter 43 2362095521 := by
  decide +kernel
/-- Cell 7 at j = 3559: u = 35 + 3559*256 = 911139, B = 524816146, arrivals 156/129. -/
theorem cell7_arrivals :
    iter 156 524816146 = 1 ∧ iter 129 4723345313 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 524816146 ↔ P 4723345313 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 524816146 ≠ iter k 4723345313 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3559: u = 419 + 3559*512 = 1822627, B = 1049833234, arrivals 92/149. -/
theorem cell8_arrivals :
    iter 92 1049833234 = 1 ∧ iter 149 9448499105 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1049833234 ↔ P 9448499105 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1049833234 ≠ iter k 9448499105 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3559: u = 675 + 3559*1024 = 3645091, B = 2099572498, arrivals 131/131. -/
theorem cell9_arrivals :
    iter 131 2099572498 = 1 ∧ iter 131 18896152481 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2099572498 ↔ P 18896152481 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 45, value 5617856. -/
theorem cell9_meet : iter 45 2099572498 = iter 45 18896152481 := by
  decide +kernel
/-- Cell 10 at j = 3559: u = 163 + 3559*2048 = 7288995, B = 4198461202, arrivals 159/151. -/
theorem cell10_arrivals :
    iter 159 4198461202 = 1 ∧ iter 151 37786150817 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4198461202 ↔ P 37786150817 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 158, value 2. -/
theorem cell10_meet : iter 158 4198461202 = iter 158 37786150817 := by
  decide +kernel
/-- Cell 11 at j = 3559: u = 1187 + 3559*4096 = 14578851, B = 8397418258, arrivals 160/225. -/
theorem cell11_arrivals :
    iter 160 8397418258 = 1 ∧ iter 225 75576764321 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8397418258 ↔ P 75576764321 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8397418258 ≠ iter k 75576764321 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3559: u = 7331 + 3559*8192 = 29162659, B = 16797691666, arrivals 226/172. -/
theorem cell12_arrivals :
    iter 226 16797691666 = 1 ∧ iter 172 151179224993 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16797691666 ↔ P 151179224993 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 225, value 2. -/
theorem cell12_meet : iter 225 16797691666 = iter 225 151179224993 := by
  decide +kernel
/-- Cell 13 at j = 3559: u = 3235 + 3559*16384 = 58313891, B = 33588801298, arrivals 227/154. -/
theorem cell13_arrivals :
    iter 227 33588801298 = 1 ∧ iter 154 302299211681 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33588801298 ↔ P 302299211681 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 33588801298 ≠ iter k 302299211681 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3559: u = 11427 + 3559*32768 = 116632739, B = 67180457746, arrivals 174/190. -/
theorem cell14_arrivals :
    iter 174 67180457746 = 1 ∧ iter 190 604624119713 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67180457746 ↔ P 604624119713 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 189, value 2. -/
theorem cell14_meet : iter 189 67180457746 = iter 189 604624119713 := by
  decide +kernel
/-- Cell 16 at j = 3559: u = 27811 + 3559*131072 = 466513059, B = 268711522066, arrivals 157/230. -/
theorem cell16_arrivals :
    iter 157 268711522066 = 1 ∧ iter 230 2418403698593 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268711522066 ↔ P 2418403698593 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 268711522066 ≠ iter k 2418403698593 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3559: u = 224419 + 3559*262144 = 933194915, B = 537520271122, arrivals 231/177. -/
theorem cell17_arrivals :
    iter 231 537520271122 = 1 ∧ iter 177 4837682440097 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 537520271122 ↔ P 4837682440097 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 230, value 2. -/
theorem cell17_meet : iter 230 537520271122 = iter 230 4837682440097 := by
  decide +kernel
/-- Cell 18 at j = 3559: u = 93347 + 3559*524288 = 1866034339, B = 1074835779346, arrivals 167/143. -/
theorem cell18_arrivals :
    iter 167 1074835779346 = 1 ∧ iter 143 9673522014113 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1074835779346 ↔ P 9673522014113 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 166, value 2. -/
theorem cell18_meet : iter 166 1074835779346 = iter 166 9673522014113 := by
  decide +kernel
/-- Cell 28 at j = 3559: u = 409824419 + 3559*452984832 = 1612582841507, B = 928847716708114, arrivals 148/148. -/
theorem cell28_arrivals :
    iter 148 928847716708114 = 1 ∧ iter 148 8359629450373025 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 928847716708114 ↔ P 8359629450373025 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 51, value 12944412461. -/
theorem cell28_meet : iter 51 928847716708114 = iter 51 8359629450373025 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3559: [0, 4, 7, 8, 11, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4100050 ≠ iter k 36900449 ∧
    iter k 65610514 ≠ iter k 590494625 ∧
    iter k 524816146 ≠ iter k 4723345313 ∧
    iter k 1049833234 ≠ iter k 9448499105 ∧
    iter k 8397418258 ≠ iter k 75576764321 ∧
    iter k 33588801298 ≠ iter k 302299211681 ∧
    iter k 268711522066 ≠ iter k 2418403698593 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell7_never_meet k, cell8_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3559
