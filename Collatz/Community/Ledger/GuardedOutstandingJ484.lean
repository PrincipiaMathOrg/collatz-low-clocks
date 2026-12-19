set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 484.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 484, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 484 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 484.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ484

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










/-- Cell 0 at j = 484: u = 0 + 484*2 = 968, B = 557650, arrivals 62/135. -/
theorem cell0_arrivals :
    iter 62 557650 = 1 ∧ iter 135 5018849 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 557650 ↔ P 5018849 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 557650 ≠ iter k 5018849 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 484: u = 1 + 484*4 = 1937, B = 1115794, arrivals 79/79. -/
theorem cell1_arrivals :
    iter 79 1115794 = 1 ∧ iter 79 10042145 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1115794 ↔ P 10042145 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 64, value 38. -/
theorem cell1_meet : iter 64 1115794 = iter 64 10042145 := by
  decide +kernel
/-- Cell 2 at j = 484: u = 7 + 484*8 = 3879, B = 2234386, arrivals 80/137. -/
theorem cell2_arrivals :
    iter 80 2234386 = 1 ∧ iter 137 20109473 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2234386 ↔ P 20109473 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2234386 ≠ iter k 20109473 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 484: u = 11 + 484*16 = 7755, B = 4466962, arrivals 81/138. -/
theorem cell3_arrivals :
    iter 81 4466962 = 1 ∧ iter 138 40202657 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4466962 ↔ P 40202657 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4466962 ≠ iter k 40202657 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 484: u = 19 + 484*32 = 15507, B = 8932114, arrivals 120/120. -/
theorem cell4_arrivals :
    iter 120 8932114 = 1 ∧ iter 120 80389025 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8932114 ↔ P 80389025 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 19, value 335333. -/
theorem cell4_meet : iter 19 8932114 = iter 19 80389025 := by
  decide +kernel
/-- Cell 5 at j = 484: u = 3 + 484*64 = 30979, B = 17843986, arrivals 186/113. -/
theorem cell5_arrivals :
    iter 186 17843986 = 1 ∧ iter 113 160595873 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17843986 ↔ P 160595873 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 17843986 ≠ iter k 160595873 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 484: u = 99 + 484*128 = 62051, B = 35741458, arrivals 84/168. -/
theorem cell6_arrivals :
    iter 84 35741458 = 1 ∧ iter 168 321673121 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35741458 ↔ P 321673121 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 167, value 2. -/
theorem cell6_meet : iter 167 35741458 = iter 167 321673121 := by
  decide +kernel
/-- Cell 7 at j = 484: u = 35 + 484*256 = 123939, B = 71388946, arrivals 85/85. -/
theorem cell7_arrivals :
    iter 85 71388946 = 1 ∧ iter 85 642500513 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71388946 ↔ P 642500513 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 7146956. -/
theorem cell7_meet : iter 16 71388946 = iter 16 642500513 := by
  decide +kernel
/-- Cell 8 at j = 484: u = 419 + 484*512 = 248227, B = 142978834, arrivals 227/86. -/
theorem cell8_arrivals :
    iter 227 142978834 = 1 ∧ iter 86 1286809505 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142978834 ↔ P 1286809505 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 142978834 ≠ iter k 1286809505 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 484: u = 675 + 484*1024 = 496291, B = 285863698, arrivals 144/87. -/
theorem cell9_arrivals :
    iter 144 285863698 = 1 ∧ iter 87 2572773281 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285863698 ↔ P 2572773281 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 285863698 ≠ iter k 2572773281 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 484: u = 163 + 484*2048 = 991395, B = 571043602, arrivals 118/126. -/
theorem cell10_arrivals :
    iter 118 571043602 = 1 ∧ iter 126 5139392417 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 571043602 ↔ P 5139392417 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 125, value 2. -/
theorem cell10_meet : iter 125 571043602 = iter 125 5139392417 := by
  decide +kernel
/-- Cell 11 at j = 484: u = 1187 + 484*4096 = 1983651, B = 1142583058, arrivals 135/89. -/
theorem cell11_arrivals :
    iter 135 1142583058 = 1 ∧ iter 89 10283247521 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1142583058 ↔ P 10283247521 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 134, value 2. -/
theorem cell11_meet : iter 134 1142583058 = iter 134 10283247521 := by
  decide +kernel
/-- Cell 12 at j = 484: u = 7331 + 484*8192 = 3972259, B = 2288021266, arrivals 90/166. -/
theorem cell12_arrivals :
    iter 90 2288021266 = 1 ∧ iter 166 20592191393 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2288021266 ↔ P 20592191393 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 165, value 2. -/
theorem cell12_meet : iter 165 2288021266 = iter 165 20592191393 := by
  decide +kernel
/-- Cell 13 at j = 484: u = 3235 + 484*16384 = 7933091, B = 4569460498, arrivals 121/240. -/
theorem cell13_arrivals :
    iter 121 4569460498 = 1 ∧ iter 240 41125144481 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4569460498 ↔ P 41125144481 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 4569460498 ≠ iter k 41125144481 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 484: u = 11427 + 484*32768 = 15871139, B = 9141776146, arrivals 122/176. -/
theorem cell14_arrivals :
    iter 122 9141776146 = 1 ∧ iter 176 82275985313 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9141776146 ↔ P 82275985313 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 175, value 2. -/
theorem cell14_meet : iter 175 9141776146 = iter 175 82275985313 := by
  decide +kernel
/-- Cell 16 at j = 484: u = 27811 + 484*131072 = 63466659, B = 36556795666, arrivals 178/178. -/
theorem cell16_arrivals :
    iter 178 36556795666 = 1 ∧ iter 178 329011160993 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36556795666 ↔ P 329011160993 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 83, value 3722321. -/
theorem cell16_meet : iter 83 36556795666 = iter 83 329011160993 := by
  decide +kernel
/-- Cell 17 at j = 484: u = 224419 + 484*262144 = 127102115, B = 73210818322, arrivals 125/141. -/
theorem cell17_arrivals :
    iter 125 73210818322 = 1 ∧ iter 141 658897364897 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73210818322 ↔ P 658897364897 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 140, value 2. -/
theorem cell17_meet : iter 140 73210818322 = iter 140 658897364897 := by
  decide +kernel
/-- Cell 18 at j = 484: u = 93347 + 484*524288 = 253848739, B = 146216873746, arrivals 145/245. -/
theorem cell18_arrivals :
    iter 145 146216873746 = 1 ∧ iter 245 1315951863713 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146216873746 ↔ P 1315951863713 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 244, value 2. -/
theorem cell18_meet : iter 244 146216873746 = iter 244 1315951863713 := by
  decide +kernel
/-- Cell 28 at j = 484: u = 409824419 + 484*452984832 = 219654483107, B = 126520982269714, arrivals 215/196. -/
theorem cell28_arrivals :
    iter 215 126520982269714 = 1 ∧ iter 196 1138688840427425 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126520982269714 ↔ P 1138688840427425 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 126520982269714 ≠ iter k 1138688840427425 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 484: [0, 2, 3, 5, 8, 9, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 557650 ≠ iter k 5018849 ∧
    iter k 2234386 ≠ iter k 20109473 ∧
    iter k 4466962 ≠ iter k 40202657 ∧
    iter k 17843986 ≠ iter k 160595873 ∧
    iter k 142978834 ≠ iter k 1286809505 ∧
    iter k 285863698 ≠ iter k 2572773281 ∧
    iter k 4569460498 ≠ iter k 41125144481 ∧
    iter k 126520982269714 ≠ iter k 1138688840427425 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ484
