set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1105.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1105, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1105 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1105.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1105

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










/-- Cell 0 at j = 1105: u = 0 + 1105*2 = 2210, B = 1273042, arrivals 87/141. -/
theorem cell0_arrivals :
    iter 87 1273042 = 1 ∧ iter 141 11457377 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1273042 ↔ P 11457377 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 140, value 2. -/
theorem cell0_meet : iter 140 1273042 = iter 140 11457377 := by
  decide +kernel
/-- Cell 1 at j = 1105: u = 1 + 1105*4 = 4421, B = 2546578, arrivals 58/104. -/
theorem cell1_arrivals :
    iter 58 2546578 = 1 ∧ iter 104 22919201 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2546578 ↔ P 22919201 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 103, value 2. -/
theorem cell1_meet : iter 103 2546578 = iter 103 22919201 := by
  decide +kernel
/-- Cell 2 at j = 1105: u = 7 + 1105*8 = 8847, B = 5095954, arrivals 162/116. -/
theorem cell2_arrivals :
    iter 162 5095954 = 1 ∧ iter 116 45863585 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5095954 ↔ P 45863585 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 161, value 2. -/
theorem cell2_meet : iter 161 5095954 = iter 161 45863585 := by
  decide +kernel
/-- Cell 3 at j = 1105: u = 11 + 1105*16 = 17691, B = 10190098, arrivals 90/171. -/
theorem cell3_arrivals :
    iter 90 10190098 = 1 ∧ iter 171 91710881 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10190098 ↔ P 91710881 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10190098 ≠ iter k 91710881 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1105: u = 19 + 1105*32 = 35379, B = 20378386, arrivals 145/164. -/
theorem cell4_arrivals :
    iter 145 20378386 = 1 ∧ iter 164 183405473 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20378386 ↔ P 183405473 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 20378386 ≠ iter k 183405473 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1105: u = 3 + 1105*64 = 70723, B = 40736530, arrivals 108/108. -/
theorem cell5_arrivals :
    iter 108 40736530 = 1 ∧ iter 108 366628769 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40736530 ↔ P 366628769 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 39, value 775109. -/
theorem cell5_meet : iter 39 40736530 = iter 39 366628769 := by
  decide +kernel
/-- Cell 6 at j = 1105: u = 99 + 1105*128 = 141539, B = 81526546, arrivals 193/139. -/
theorem cell6_arrivals :
    iter 193 81526546 = 1 ∧ iter 139 733738913 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81526546 ↔ P 733738913 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 192, value 2. -/
theorem cell6_meet : iter 192 81526546 = iter 192 733738913 := by
  decide +kernel
/-- Cell 7 at j = 1105: u = 35 + 1105*256 = 282915, B = 162959122, arrivals 110/110. -/
theorem cell7_arrivals :
    iter 110 162959122 = 1 ∧ iter 110 1466632097 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162959122 ↔ P 1466632097 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 24471470. -/
theorem cell7_meet : iter 17 162959122 = iter 17 1466632097 := by
  decide +kernel
/-- Cell 8 at j = 1105: u = 419 + 1105*512 = 566179, B = 326119186, arrivals 176/168. -/
theorem cell8_arrivals :
    iter 176 326119186 = 1 ∧ iter 168 2935072673 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 326119186 ↔ P 2935072673 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 175, value 2. -/
theorem cell8_meet : iter 175 326119186 = iter 175 2935072673 := by
  decide +kernel
/-- Cell 9 at j = 1105: u = 675 + 1105*1024 = 1132195, B = 652144402, arrivals 115/96. -/
theorem cell9_arrivals :
    iter 115 652144402 = 1 ∧ iter 96 5869299617 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 652144402 ↔ P 5869299617 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 652144402 ≠ iter k 5869299617 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1105: u = 163 + 1105*2048 = 2263203, B = 1303605010, arrivals 113/113. -/
theorem cell10_arrivals :
    iter 113 1303605010 = 1 ∧ iter 113 11732445089 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1303605010 ↔ P 11732445089 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 83, value 14762. -/
theorem cell10_meet : iter 83 1303605010 = iter 83 11732445089 := by
  decide +kernel
/-- Cell 11 at j = 1105: u = 1187 + 1105*4096 = 4527267, B = 2607705874, arrivals 152/98. -/
theorem cell11_arrivals :
    iter 152 2607705874 = 1 ∧ iter 98 23469352865 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2607705874 ↔ P 23469352865 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 151, value 2. -/
theorem cell11_meet : iter 151 2607705874 = iter 151 23469352865 := by
  decide +kernel
/-- Cell 12 at j = 1105: u = 7331 + 1105*8192 = 9059491, B = 5218266898, arrivals 99/180. -/
theorem cell12_arrivals :
    iter 99 5218266898 = 1 ∧ iter 180 46964402081 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5218266898 ↔ P 46964402081 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5218266898 ≠ iter k 46964402081 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1105: u = 3235 + 1105*16384 = 18107555, B = 10429951762, arrivals 108/108. -/
theorem cell13_arrivals :
    iter 108 10429951762 = 1 ∧ iter 108 93869565857 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10429951762 ↔ P 93869565857 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 63, value 77609. -/
theorem cell13_meet : iter 63 10429951762 = iter 63 93869565857 := by
  decide +kernel
/-- Cell 14 at j = 1105: u = 11427 + 1105*32768 = 36220067, B = 20862758674, arrivals 155/212. -/
theorem cell14_arrivals :
    iter 155 20862758674 = 1 ∧ iter 212 187764828065 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20862758674 ↔ P 187764828065 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 20862758674 ≠ iter k 187764828065 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1105: u = 27811 + 1105*131072 = 144862371, B = 83440725778, arrivals 111/111. -/
theorem cell16_arrivals :
    iter 111 83440725778 = 1 ∧ iter 111 750966532001 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83440725778 ↔ P 750966532001 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 55, value 17660468. -/
theorem cell16_meet : iter 55 83440725778 = iter 55 750966532001 := by
  decide +kernel
/-- Cell 17 at j = 1105: u = 224419 + 1105*262144 = 289893539, B = 166978678546, arrivals 215/123. -/
theorem cell17_arrivals :
    iter 215 166978678546 = 1 ∧ iter 123 1502808106913 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166978678546 ↔ P 1502808106913 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 214, value 2. -/
theorem cell17_meet : iter 214 166978678546 = iter 214 1502808106913 := by
  decide +kernel
/-- Cell 18 at j = 1105: u = 93347 + 1105*524288 = 579431587, B = 333752594194, arrivals 159/124. -/
theorem cell18_arrivals :
    iter 159 333752594194 = 1 ∧ iter 124 3003773347745 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 333752594194 ↔ P 3003773347745 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 333752594194 ≠ iter k 3003773347745 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1105: u = 409824419 + 1105*452984832 = 500958063779, B = 288551844736786, arrivals 221/191. -/
theorem cell28_arrivals :
    iter 221 288551844736786 = 1 ∧ iter 191 2596966602631073 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288551844736786 ↔ P 2596966602631073 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 220, value 2. -/
theorem cell28_meet : iter 220 288551844736786 = iter 220 2596966602631073 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1105: [3, 4, 9, 12, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10190098 ≠ iter k 91710881 ∧
    iter k 20378386 ≠ iter k 183405473 ∧
    iter k 652144402 ≠ iter k 5869299617 ∧
    iter k 5218266898 ≠ iter k 46964402081 ∧
    iter k 20862758674 ≠ iter k 187764828065 ∧
    iter k 333752594194 ≠ iter k 3003773347745 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1105
