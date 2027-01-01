set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 270.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 270, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 270 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 270.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ270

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










/-- Cell 0 at j = 270: u = 0 + 270*2 = 540, B = 311122, arrivals 88/150. -/
theorem cell0_arrivals :
    iter 88 311122 = 1 ∧ iter 150 2800097 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 311122 ↔ P 2800097 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 149, value 2. -/
theorem cell0_meet : iter 149 311122 = iter 149 2800097 := by
  decide +kernel
/-- Cell 1 at j = 270: u = 1 + 270*4 = 1081, B = 622738, arrivals 75/67. -/
theorem cell1_arrivals :
    iter 75 622738 = 1 ∧ iter 67 5604641 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 622738 ↔ P 5604641 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 74, value 2. -/
theorem cell1_meet : iter 74 622738 = iter 74 5604641 := by
  decide +kernel
/-- Cell 2 at j = 270: u = 7 + 270*8 = 2167, B = 1248274, arrivals 133/106. -/
theorem cell2_arrivals :
    iter 133 1248274 = 1 ∧ iter 106 11234465 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1248274 ↔ P 11234465 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1248274 ≠ iter k 11234465 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 270: u = 11 + 270*16 = 4331, B = 2494738, arrivals 91/161. -/
theorem cell3_arrivals :
    iter 91 2494738 = 1 ∧ iter 161 22452641 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2494738 ↔ P 22452641 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 160, value 2. -/
theorem cell3_meet : iter 160 2494738 = iter 160 22452641 := by
  decide +kernel
/-- Cell 4 at j = 270: u = 19 + 270*32 = 8659, B = 4987666, arrivals 116/70. -/
theorem cell4_arrivals :
    iter 116 4987666 = 1 ∧ iter 70 44888993 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4987666 ↔ P 44888993 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 115, value 2. -/
theorem cell4_meet : iter 115 4987666 = iter 115 44888993 := by
  decide +kernel
/-- Cell 5 at j = 270: u = 3 + 270*64 = 17283, B = 9955090, arrivals 155/155. -/
theorem cell5_arrivals :
    iter 155 9955090 = 1 ∧ iter 155 89595809 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9955090 ↔ P 89595809 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 95, value 182. -/
theorem cell5_meet : iter 95 9955090 = iter 95 89595809 := by
  decide +kernel
/-- Cell 6 at j = 270: u = 99 + 270*128 = 34659, B = 19963666, arrivals 94/94. -/
theorem cell6_arrivals :
    iter 94 19963666 = 1 ∧ iter 94 179672993 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19963666 ↔ P 179672993 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 66, value 1505. -/
theorem cell6_meet : iter 66 19963666 = iter 66 179672993 := by
  decide +kernel
/-- Cell 7 at j = 270: u = 35 + 270*256 = 69155, B = 39833362, arrivals 111/111. -/
theorem cell7_arrivals :
    iter 111 39833362 = 1 ∧ iter 111 358500257 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39833362 ↔ P 358500257 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 25, value 1892666. -/
theorem cell7_meet : iter 25 39833362 = iter 25 358500257 := by
  decide +kernel
/-- Cell 8 at j = 270: u = 419 + 270*512 = 138659, B = 79867666, arrivals 185/185. -/
theorem cell8_arrivals :
    iter 185 79867666 = 1 ∧ iter 185 718808993 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79867666 ↔ P 718808993 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 8995259. -/
theorem cell8_meet : iter 19 79867666 = iter 19 718808993 := by
  decide +kernel
/-- Cell 9 at j = 270: u = 675 + 270*1024 = 277155, B = 159641362, arrivals 186/97. -/
theorem cell9_arrivals :
    iter 186 159641362 = 1 ∧ iter 97 1436772257 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159641362 ↔ P 1436772257 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 159641362 ≠ iter k 1436772257 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 270: u = 163 + 270*2048 = 553123, B = 318598930, arrivals 57/266. -/
theorem cell10_arrivals :
    iter 57 318598930 = 1 ∧ iter 266 2867390369 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 318598930 ↔ P 2867390369 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 318598930 ≠ iter k 2867390369 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 270: u = 1187 + 270*4096 = 1107107, B = 637693714, arrivals 115/115. -/
theorem cell11_arrivals :
    iter 115 637693714 = 1 ∧ iter 115 5739243425 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 637693714 ↔ P 5739243425 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 35, value 2396756. -/
theorem cell11_meet : iter 35 637693714 = iter 35 5739243425 := by
  decide +kernel
/-- Cell 12 at j = 270: u = 7331 + 270*8192 = 2219171, B = 1278242578, arrivals 143/116. -/
theorem cell12_arrivals :
    iter 143 1278242578 = 1 ∧ iter 116 11504183201 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1278242578 ↔ P 11504183201 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1278242578 ≠ iter k 11504183201 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 270: u = 3235 + 270*16384 = 4426915, B = 2549903122, arrivals 171/228. -/
theorem cell13_arrivals :
    iter 171 2549903122 = 1 ∧ iter 228 22949128097 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2549903122 ↔ P 22949128097 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2549903122 ≠ iter k 22949128097 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 270: u = 11427 + 270*32768 = 8858787, B = 5102661394, arrivals 172/183. -/
theorem cell14_arrivals :
    iter 172 5102661394 = 1 ∧ iter 183 45923952545 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5102661394 ↔ P 45923952545 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 5102661394 ≠ iter k 45923952545 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 270: u = 27811 + 270*131072 = 35417251, B = 20400336658, arrivals 231/120. -/
theorem cell16_arrivals :
    iter 231 20400336658 = 1 ∧ iter 120 183603029921 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20400336658 ↔ P 183603029921 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 20400336658 ≠ iter k 183603029921 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 270: u = 224419 + 270*262144 = 71003299, B = 40897900306, arrivals 105/105. -/
theorem cell17_arrivals :
    iter 105 40897900306 = 1 ∧ iter 105 368081102753 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40897900306 ↔ P 368081102753 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 98, value 128. -/
theorem cell17_meet : iter 98 40897900306 = iter 98 368081102753 := by
  decide +kernel
/-- Cell 18 at j = 270: u = 93347 + 270*524288 = 141651107, B = 81591037714, arrivals 233/130. -/
theorem cell18_arrivals :
    iter 233 81591037714 = 1 ∧ iter 130 734319339425 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81591037714 ↔ P 734319339425 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 81591037714 ≠ iter k 734319339425 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 270: u = 409824419 + 270*452984832 = 122715729059, B = 70684259938066, arrivals 227/227. -/
theorem cell28_arrivals :
    iter 227 70684259938066 = 1 ∧ iter 227 636158339442593 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70684259938066 ↔ P 636158339442593 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 49, value 35461984943. -/
theorem cell28_meet : iter 49 70684259938066 = iter 49 636158339442593 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 270: [2, 9, 10, 12, 13, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1248274 ≠ iter k 11234465 ∧
    iter k 159641362 ≠ iter k 1436772257 ∧
    iter k 318598930 ≠ iter k 2867390369 ∧
    iter k 1278242578 ≠ iter k 11504183201 ∧
    iter k 2549903122 ≠ iter k 22949128097 ∧
    iter k 5102661394 ≠ iter k 45923952545 ∧
    iter k 20400336658 ≠ iter k 183603029921 ∧
    iter k 81591037714 ≠ iter k 734319339425 :=
  ⟨cell2_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ270
