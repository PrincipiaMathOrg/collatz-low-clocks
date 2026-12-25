set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2596.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2596, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2596 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2596.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2596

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










/-- Cell 0 at j = 2596: u = 0 + 2596*2 = 5192, B = 2990674, arrivals 166/166. -/
theorem cell0_arrivals :
    iter 166 2990674 = 1 ∧ iter 166 26916065 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2990674 ↔ P 26916065 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 62, value 97337. -/
theorem cell0_meet : iter 62 2990674 = iter 62 26916065 := by
  decide +kernel
/-- Cell 1 at j = 2596: u = 1 + 2596*4 = 10385, B = 5981842, arrivals 56/162. -/
theorem cell1_arrivals :
    iter 56 5981842 = 1 ∧ iter 162 53836577 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5981842 ↔ P 53836577 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 161, value 2. -/
theorem cell1_meet : iter 161 5981842 = iter 161 53836577 := by
  decide +kernel
/-- Cell 2 at j = 2596: u = 7 + 2596*8 = 20775, B = 11966482, arrivals 79/141. -/
theorem cell2_arrivals :
    iter 79 11966482 = 1 ∧ iter 141 107698337 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11966482 ↔ P 107698337 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 140, value 2. -/
theorem cell2_meet : iter 140 11966482 = iter 140 107698337 := by
  decide +kernel
/-- Cell 3 at j = 2596: u = 11 + 2596*16 = 41547, B = 23931154, arrivals 207/104. -/
theorem cell3_arrivals :
    iter 207 23931154 = 1 ∧ iter 104 215380385 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23931154 ↔ P 215380385 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23931154 ≠ iter k 215380385 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2596: u = 19 + 2596*32 = 83091, B = 47860498, arrivals 189/170. -/
theorem cell4_arrivals :
    iter 189 47860498 = 1 ∧ iter 170 430744481 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47860498 ↔ P 430744481 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 47860498 ≠ iter k 430744481 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2596: u = 3 + 2596*64 = 166147, B = 95700754, arrivals 114/114. -/
theorem cell5_arrivals :
    iter 114 95700754 = 1 ∧ iter 114 861306785 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95700754 ↔ P 861306785 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 54, value 1093790. -/
theorem cell5_meet : iter 54 95700754 = iter 54 861306785 := by
  decide +kernel
/-- Cell 6 at j = 2596: u = 99 + 2596*128 = 332387, B = 191454994, arrivals 164/164. -/
theorem cell6_arrivals :
    iter 164 191454994 = 1 ∧ iter 164 1723094945 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191454994 ↔ P 1723094945 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 97, value 2603. -/
theorem cell6_meet : iter 97 191454994 = iter 97 1723094945 := by
  decide +kernel
/-- Cell 7 at j = 2596: u = 35 + 2596*256 = 664611, B = 382816018, arrivals 84/84. -/
theorem cell7_arrivals :
    iter 84 382816018 = 1 ∧ iter 84 3445344161 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 382816018 ↔ P 3445344161 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 38324828. -/
theorem cell7_meet : iter 16 382816018 = iter 16 3445344161 := by
  decide +kernel
/-- Cell 8 at j = 2596: u = 419 + 2596*512 = 1329571, B = 765832978, arrivals 147/166. -/
theorem cell8_arrivals :
    iter 147 765832978 = 1 ∧ iter 166 6892496801 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 765832978 ↔ P 6892496801 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 765832978 ≠ iter k 6892496801 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2596: u = 675 + 2596*1024 = 2658979, B = 1531571986, arrivals 205/213. -/
theorem cell9_arrivals :
    iter 205 1531571986 = 1 ∧ iter 213 13784147873 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1531571986 ↔ P 13784147873 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 212, value 2. -/
theorem cell9_meet : iter 212 1531571986 = iter 212 13784147873 := by
  decide +kernel
/-- Cell 10 at j = 2596: u = 163 + 2596*2048 = 5316771, B = 3062460178, arrivals 176/187. -/
theorem cell10_arrivals :
    iter 176 3062460178 = 1 ∧ iter 187 27562141601 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3062460178 ↔ P 27562141601 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3062460178 ≠ iter k 27562141601 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2596: u = 1187 + 2596*4096 = 10634403, B = 6125416210, arrivals 169/169. -/
theorem cell11_arrivals :
    iter 169 6125416210 = 1 ∧ iter 169 55128745889 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6125416210 ↔ P 55128745889 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 97015421. -/
theorem cell11_meet : iter 25 6125416210 = iter 25 55128745889 := by
  decide +kernel
/-- Cell 12 at j = 2596: u = 7331 + 2596*8192 = 21273763, B = 12253687570, arrivals 151/159. -/
theorem cell12_arrivals :
    iter 151 12253687570 = 1 ∧ iter 159 110283188129 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12253687570 ↔ P 110283188129 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 158, value 2. -/
theorem cell12_meet : iter 158 12253687570 = iter 158 110283188129 := by
  decide +kernel
/-- Cell 13 at j = 2596: u = 3235 + 2596*16384 = 42536099, B = 24500793106, arrivals 114/217. -/
theorem cell13_arrivals :
    iter 114 24500793106 = 1 ∧ iter 217 220507137953 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24500793106 ↔ P 220507137953 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24500793106 ≠ iter k 220507137953 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2596: u = 11427 + 2596*32768 = 85077155, B = 49004441362, arrivals 191/237. -/
theorem cell14_arrivals :
    iter 191 49004441362 = 1 ∧ iter 237 441039972257 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49004441362 ↔ P 441039972257 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 236, value 2. -/
theorem cell14_meet : iter 236 49004441362 = iter 236 441039972257 := by
  decide +kernel
/-- Cell 16 at j = 2596: u = 27811 + 2596*131072 = 340290723, B = 196007456530, arrivals 125/220. -/
theorem cell16_arrivals :
    iter 125 196007456530 = 1 ∧ iter 220 1764067108769 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196007456530 ↔ P 1764067108769 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 196007456530 ≠ iter k 1764067108769 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2596: u = 224419 + 2596*262144 = 680750243, B = 392112140050, arrivals 118/194. -/
theorem cell17_arrivals :
    iter 118 392112140050 = 1 ∧ iter 194 3529009260449 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 392112140050 ↔ P 3529009260449 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 193, value 2. -/
theorem cell17_meet : iter 193 392112140050 = iter 193 3529009260449 := by
  decide +kernel
/-- Cell 18 at j = 2596: u = 93347 + 2596*524288 = 1361144995, B = 784019517202, arrivals 263/184. -/
theorem cell18_arrivals :
    iter 263 784019517202 = 1 ∧ iter 184 7056175654817 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 784019517202 ↔ P 7056175654817 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 784019517202 ≠ iter k 7056175654817 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2596: u = 409824419 + 2596*452984832 = 1176358448291, B = 677582466215698, arrivals 170/235. -/
theorem cell28_arrivals :
    iter 170 677582466215698 = 1 ∧ iter 235 6098242195941281 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 677582466215698 ↔ P 6098242195941281 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 677582466215698 ≠ iter k 6098242195941281 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2596: [3, 4, 8, 10, 13, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 23931154 ≠ iter k 215380385 ∧
    iter k 47860498 ≠ iter k 430744481 ∧
    iter k 765832978 ≠ iter k 6892496801 ∧
    iter k 3062460178 ≠ iter k 27562141601 ∧
    iter k 24500793106 ≠ iter k 220507137953 ∧
    iter k 196007456530 ≠ iter k 1764067108769 ∧
    iter k 784019517202 ≠ iter k 7056175654817 ∧
    iter k 677582466215698 ≠ iter k 6098242195941281 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2596
