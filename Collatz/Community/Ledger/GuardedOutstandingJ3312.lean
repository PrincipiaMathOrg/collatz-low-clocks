set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3312.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3312, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3312 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3312.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3312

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










/-- Cell 0 at j = 3312: u = 0 + 3312*2 = 6624, B = 3815506, arrivals 87/106. -/
theorem cell0_arrivals :
    iter 87 3815506 = 1 ∧ iter 106 34339553 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3815506 ↔ P 34339553 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3815506 ≠ iter k 34339553 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3312: u = 1 + 3312*4 = 13249, B = 7631506, arrivals 115/115. -/
theorem cell1_arrivals :
    iter 115 7631506 = 1 ∧ iter 115 68683553 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7631506 ↔ P 68683553 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 28, value 407936. -/
theorem cell1_meet : iter 28 7631506 = iter 28 68683553 := by
  decide +kernel
/-- Cell 2 at j = 3312: u = 7 + 3312*8 = 26503, B = 15265810, arrivals 162/97. -/
theorem cell2_arrivals :
    iter 162 15265810 = 1 ∧ iter 97 137392289 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15265810 ↔ P 137392289 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15265810 ≠ iter k 137392289 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3312: u = 11 + 3312*16 = 53003, B = 30529810, arrivals 109/109. -/
theorem cell3_arrivals :
    iter 109 30529810 = 1 ∧ iter 109 274768289 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30529810 ↔ P 274768289 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 84, value 4664. -/
theorem cell3_meet : iter 84 30529810 = iter 84 274768289 := by
  decide +kernel
/-- Cell 4 at j = 3312: u = 19 + 3312*32 = 106003, B = 61057810, arrivals 145/164. -/
theorem cell4_arrivals :
    iter 145 61057810 = 1 ∧ iter 164 549520289 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61057810 ↔ P 549520289 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 61057810 ≠ iter k 549520289 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3312: u = 3 + 3312*64 = 211971, B = 122095378, arrivals 111/92. -/
theorem cell5_arrivals :
    iter 111 122095378 = 1 ∧ iter 92 1098858401 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122095378 ↔ P 1098858401 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 122095378 ≠ iter k 1098858401 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3312: u = 99 + 3312*128 = 424035, B = 244244242, arrivals 147/158. -/
theorem cell6_arrivals :
    iter 147 244244242 = 1 ∧ iter 158 2198198177 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244244242 ↔ P 2198198177 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 244244242 ≠ iter k 2198198177 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3312: u = 35 + 3312*256 = 847907, B = 488394514, arrivals 110/110. -/
theorem cell7_arrivals :
    iter 110 488394514 = 1 ∧ iter 110 4395550625 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 488394514 ↔ P 4395550625 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 48894599. -/
theorem cell7_meet : iter 16 488394514 = iter 16 4395550625 := by
  decide +kernel
/-- Cell 8 at j = 3312: u = 419 + 3312*512 = 1696163, B = 976989970, arrivals 187/187. -/
theorem cell8_arrivals :
    iter 187 976989970 = 1 ∧ iter 187 8792909729 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 976989970 ↔ P 8792909729 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 73356986. -/
theorem cell8_meet : iter 18 976989970 = iter 18 8792909729 := by
  decide +kernel
/-- Cell 9 at j = 3312: u = 675 + 3312*1024 = 3392163, B = 1953885970, arrivals 150/150. -/
theorem cell9_arrivals :
    iter 150 1953885970 = 1 ∧ iter 150 17584973729 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1953885970 ↔ P 17584973729 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 58, value 155081. -/
theorem cell9_meet : iter 58 1953885970 = iter 58 17584973729 := by
  decide +kernel
/-- Cell 10 at j = 3312: u = 163 + 3312*2048 = 6783139, B = 3907088146, arrivals 113/162. -/
theorem cell10_arrivals :
    iter 113 3907088146 = 1 ∧ iter 162 35163793313 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3907088146 ↔ P 35163793313 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3907088146 ≠ iter k 35163793313 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3312: u = 1187 + 3312*4096 = 13567139, B = 7814672146, arrivals 114/114. -/
theorem cell11_arrivals :
    iter 114 7814672146 = 1 ∧ iter 114 70332049313 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7814672146 ↔ P 70332049313 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 57, value 1240499. -/
theorem cell11_meet : iter 57 7814672146 = iter 57 70332049313 := by
  decide +kernel
/-- Cell 12 at j = 3312: u = 7331 + 3312*8192 = 27139235, B = 15632199442, arrivals 134/153. -/
theorem cell12_arrivals :
    iter 134 15632199442 = 1 ∧ iter 153 140689794977 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15632199442 ↔ P 140689794977 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15632199442 ≠ iter k 140689794977 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3312: u = 3235 + 3312*16384 = 54267043, B = 31257816850, arrivals 341/230. -/
theorem cell13_arrivals :
    iter 341 31257816850 = 1 ∧ iter 230 281320351649 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31257816850 ↔ P 281320351649 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 31257816850 ≠ iter k 281320351649 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3312: u = 11427 + 3312*32768 = 108539043, B = 62518488850, arrivals 166/296. -/
theorem cell14_arrivals :
    iter 166 62518488850 = 1 ∧ iter 296 562666399649 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62518488850 ↔ P 562666399649 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 295, value 2. -/
theorem cell14_meet : iter 295 62518488850 = iter 295 562666399649 := by
  decide +kernel
/-- Cell 16 at j = 3312: u = 27811 + 3312*131072 = 434138275, B = 250063646482, arrivals 157/157. -/
theorem cell16_arrivals :
    iter 157 250063646482 = 1 ∧ iter 157 2250572818337 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250063646482 ↔ P 2250572818337 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 102, value 318638. -/
theorem cell16_meet : iter 102 250063646482 = iter 102 2250572818337 := by
  decide +kernel
/-- Cell 17 at j = 3312: u = 224419 + 3312*262144 = 868445347, B = 500224519954, arrivals 177/158. -/
theorem cell17_arrivals :
    iter 177 500224519954 = 1 ∧ iter 158 4502020679585 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 500224519954 ↔ P 4502020679585 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 500224519954 ≠ iter k 4502020679585 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3312: u = 93347 + 3312*524288 = 1736535203, B = 1000244277010, arrivals 113/140. -/
theorem cell18_arrivals :
    iter 113 1000244277010 = 1 ∧ iter 140 9002198493089 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1000244277010 ↔ P 9002198493089 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1000244277010 ≠ iter k 9002198493089 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3312: u = 409824419 + 3312*452984832 = 1500695588003, B = 864400658689810, arrivals 229/332. -/
theorem cell28_arrivals :
    iter 229 864400658689810 = 1 ∧ iter 332 7779605928208289 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 864400658689810 ↔ P 7779605928208289 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 864400658689810 ≠ iter k 7779605928208289 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 3312: [0, 2, 4, 5, 6, 10, 12, 13, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3815506 ≠ iter k 34339553 ∧
    iter k 15265810 ≠ iter k 137392289 ∧
    iter k 61057810 ≠ iter k 549520289 ∧
    iter k 122095378 ≠ iter k 1098858401 ∧
    iter k 244244242 ≠ iter k 2198198177 ∧
    iter k 3907088146 ≠ iter k 35163793313 ∧
    iter k 15632199442 ≠ iter k 140689794977 ∧
    iter k 31257816850 ≠ iter k 281320351649 ∧
    iter k 500224519954 ≠ iter k 4502020679585 ∧
    iter k 1000244277010 ≠ iter k 9002198493089 ∧
    iter k 864400658689810 ≠ iter k 7779605928208289 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3312
