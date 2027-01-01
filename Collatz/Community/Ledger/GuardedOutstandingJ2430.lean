set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2430.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2430, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2430 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2430.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2430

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










/-- Cell 0 at j = 2430: u = 0 + 2430*2 = 4860, B = 2799442, arrivals 74/74. -/
theorem cell0_arrivals :
    iter 74 2799442 = 1 ∧ iter 74 25194977 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2799442 ↔ P 25194977 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 30, value 112232. -/
theorem cell0_meet : iter 30 2799442 = iter 30 25194977 := by
  decide +kernel
/-- Cell 1 at j = 2430: u = 1 + 2430*4 = 9721, B = 5599378, arrivals 121/151. -/
theorem cell1_arrivals :
    iter 121 5599378 = 1 ∧ iter 151 50394401 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5599378 ↔ P 50394401 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 150, value 2. -/
theorem cell1_meet : iter 150 5599378 = iter 150 50394401 := by
  decide +kernel
/-- Cell 2 at j = 2430: u = 7 + 2430*8 = 19447, B = 11201554, arrivals 160/122. -/
theorem cell2_arrivals :
    iter 160 11201554 = 1 ∧ iter 122 100813985 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11201554 ↔ P 100813985 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 159, value 2. -/
theorem cell2_meet : iter 159 11201554 = iter 159 100813985 := by
  decide +kernel
/-- Cell 3 at j = 2430: u = 11 + 2430*16 = 38891, B = 22401298, arrivals 123/153. -/
theorem cell3_arrivals :
    iter 123 22401298 = 1 ∧ iter 153 201611681 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22401298 ↔ P 201611681 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 152, value 2. -/
theorem cell3_meet : iter 152 22401298 = iter 152 201611681 := by
  decide +kernel
/-- Cell 4 at j = 2430: u = 19 + 2430*32 = 77779, B = 44800786, arrivals 162/154. -/
theorem cell4_arrivals :
    iter 162 44800786 = 1 ∧ iter 154 403207073 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44800786 ↔ P 403207073 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 161, value 2. -/
theorem cell4_meet : iter 161 44800786 = iter 161 403207073 := by
  decide +kernel
/-- Cell 5 at j = 2430: u = 3 + 2430*64 = 155523, B = 89581330, arrivals 155/155. -/
theorem cell5_arrivals :
    iter 155 89581330 = 1 ∧ iter 155 806231969 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89581330 ↔ P 806231969 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 56, value 3161. -/
theorem cell5_meet : iter 56 89581330 = iter 56 806231969 := by
  decide +kernel
/-- Cell 6 at j = 2430: u = 99 + 2430*128 = 311139, B = 179216146, arrivals 94/156. -/
theorem cell6_arrivals :
    iter 94 179216146 = 1 ∧ iter 156 1612945313 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179216146 ↔ P 1612945313 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 155, value 2. -/
theorem cell6_meet : iter 155 179216146 = iter 155 1612945313 := by
  decide +kernel
/-- Cell 7 at j = 2430: u = 35 + 2430*256 = 622115, B = 358338322, arrivals 138/127. -/
theorem cell7_arrivals :
    iter 138 358338322 = 1 ∧ iter 127 3225044897 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 358338322 ↔ P 3225044897 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 358338322 ≠ iter k 3225044897 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2430: u = 419 + 2430*512 = 1244579, B = 716877586, arrivals 177/177. -/
theorem cell8_arrivals :
    iter 177 716877586 = 1 ∧ iter 177 6451898273 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 716877586 ↔ P 6451898273 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 80739794. -/
theorem cell8_meet : iter 19 716877586 = iter 19 6451898273 := by
  decide +kernel
/-- Cell 9 at j = 2430: u = 675 + 2430*1024 = 2488995, B = 1433661202, arrivals 178/205. -/
theorem cell9_arrivals :
    iter 178 1433661202 = 1 ∧ iter 205 12902950817 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1433661202 ↔ P 12902950817 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1433661202 ≠ iter k 12902950817 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2430: u = 163 + 2430*2048 = 4976803, B = 2866638610, arrivals 130/133. -/
theorem cell10_arrivals :
    iter 130 2866638610 = 1 ∧ iter 133 25799747489 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2866638610 ↔ P 25799747489 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2866638610 ≠ iter k 25799747489 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2430: u = 1187 + 2430*4096 = 9954467, B = 5733773074, arrivals 85/131. -/
theorem cell11_arrivals :
    iter 85 5733773074 = 1 ∧ iter 131 51603957665 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5733773074 ↔ P 51603957665 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 130, value 2. -/
theorem cell11_meet : iter 130 5733773074 = iter 130 51603957665 := by
  decide +kernel
/-- Cell 12 at j = 2430: u = 7331 + 2430*8192 = 19913891, B = 11470401298, arrivals 227/132. -/
theorem cell12_arrivals :
    iter 227 11470401298 = 1 ∧ iter 132 103233611681 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11470401298 ↔ P 103233611681 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11470401298 ≠ iter k 103233611681 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2430: u = 3235 + 2430*16384 = 39816355, B = 22934220562, arrivals 136/136. -/
theorem cell13_arrivals :
    iter 136 22934220562 = 1 ∧ iter 136 206407985057 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22934220562 ↔ P 206407985057 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 41, value 327281735. -/
theorem cell13_meet : iter 41 22934220562 = iter 41 206407985057 := by
  decide +kernel
/-- Cell 14 at j = 2430: u = 11427 + 2430*32768 = 79637667, B = 45871296274, arrivals 164/210. -/
theorem cell14_arrivals :
    iter 164 45871296274 = 1 ∧ iter 210 412841666465 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45871296274 ↔ P 412841666465 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 209, value 2. -/
theorem cell14_meet : iter 209 45871296274 = iter 209 412841666465 := by
  decide +kernel
/-- Cell 16 at j = 2430: u = 27811 + 2430*131072 = 318532771, B = 183474876178, arrivals 193/231. -/
theorem cell16_arrivals :
    iter 193 183474876178 = 1 ∧ iter 231 1651273885601 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183474876178 ↔ P 1651273885601 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 230, value 2. -/
theorem cell16_meet : iter 230 183474876178 = iter 230 1651273885601 := by
  decide +kernel
/-- Cell 17 at j = 2430: u = 224419 + 2430*262144 = 637234339, B = 367046979346, arrivals 186/189. -/
theorem cell17_arrivals :
    iter 186 367046979346 = 1 ∧ iter 189 3303422814113 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 367046979346 ↔ P 3303422814113 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 367046979346 ≠ iter k 3303422814113 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2430: u = 93347 + 2430*524288 = 1274113187, B = 733889195794, arrivals 141/130. -/
theorem cell18_arrivals :
    iter 141 733889195794 = 1 ∧ iter 130 6605002762145 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 733889195794 ↔ P 6605002762145 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 733889195794 ≠ iter k 6605002762145 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2430: u = 409824419 + 2430*452984832 = 1101162966179, B = 634269868519186, arrivals 257/303. -/
theorem cell28_arrivals :
    iter 257 634269868519186 = 1 ∧ iter 303 5708428816672673 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 634269868519186 ↔ P 5708428816672673 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 302, value 2. -/
theorem cell28_meet : iter 302 634269868519186 = iter 302 5708428816672673 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2430: [7, 9, 10, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 358338322 ≠ iter k 3225044897 ∧
    iter k 1433661202 ≠ iter k 12902950817 ∧
    iter k 2866638610 ≠ iter k 25799747489 ∧
    iter k 11470401298 ≠ iter k 103233611681 ∧
    iter k 367046979346 ≠ iter k 3303422814113 ∧
    iter k 733889195794 ≠ iter k 6605002762145 :=
  ⟨cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2430
