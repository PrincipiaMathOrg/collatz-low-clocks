set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 653.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 653, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 653 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 653.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ653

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










/-- Cell 0 at j = 653: u = 0 + 653*2 = 1306, B = 752338, arrivals 61/91. -/
theorem cell0_arrivals :
    iter 61 752338 = 1 ∧ iter 91 6771041 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 752338 ↔ P 6771041 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 90, value 2. -/
theorem cell0_meet : iter 90 752338 = iter 90 6771041 := by
  decide +kernel
/-- Cell 1 at j = 653: u = 1 + 653*4 = 2613, B = 1505170, arrivals 46/184. -/
theorem cell1_arrivals :
    iter 46 1505170 = 1 ∧ iter 184 13546529 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1505170 ↔ P 13546529 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 183, value 2. -/
theorem cell1_meet : iter 183 1505170 = iter 183 13546529 := by
  decide +kernel
/-- Cell 2 at j = 653: u = 7 + 653*8 = 5231, B = 3013138, arrivals 63/90. -/
theorem cell2_arrivals :
    iter 63 3013138 = 1 ∧ iter 90 27118241 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3013138 ↔ P 27118241 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3013138 ≠ iter k 27118241 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 653: u = 11 + 653*16 = 10459, B = 6024466, arrivals 64/110. -/
theorem cell3_arrivals :
    iter 64 6024466 = 1 ∧ iter 110 54220193 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6024466 ↔ P 54220193 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 109, value 2. -/
theorem cell3_meet : iter 109 6024466 = iter 109 54220193 := by
  decide +kernel
/-- Cell 4 at j = 653: u = 19 + 653*32 = 20915, B = 12047122, arrivals 111/176. -/
theorem cell4_arrivals :
    iter 111 12047122 = 1 ∧ iter 176 108424097 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12047122 ↔ P 108424097 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 12047122 ≠ iter k 108424097 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 653: u = 3 + 653*64 = 41795, B = 24074002, arrivals 177/104. -/
theorem cell5_arrivals :
    iter 177 24074002 = 1 ∧ iter 104 216666017 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24074002 ↔ P 216666017 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 24074002 ≠ iter k 216666017 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 653: u = 99 + 653*128 = 83683, B = 48201490, arrivals 113/113. -/
theorem cell6_arrivals :
    iter 113 48201490 = 1 ∧ iter 113 433813409 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48201490 ↔ P 433813409 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 37, value 3668573. -/
theorem cell6_meet : iter 37 48201490 = iter 37 433813409 := by
  decide +kernel
/-- Cell 7 at j = 653: u = 35 + 653*256 = 167203, B = 96309010, arrivals 82/82. -/
theorem cell7_arrivals :
    iter 82 96309010 = 1 ∧ iter 82 866781089 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96309010 ↔ P 866781089 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 57, value 45866. -/
theorem cell7_meet : iter 57 96309010 = iter 57 866781089 := by
  decide +kernel
/-- Cell 8 at j = 653: u = 419 + 653*512 = 334755, B = 192818962, arrivals 83/83. -/
theorem cell8_arrivals :
    iter 83 192818962 = 1 ∧ iter 83 1735370657 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192818962 ↔ P 1735370657 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 46, value 773894. -/
theorem cell8_meet : iter 46 192818962 = iter 46 1735370657 := by
  decide +kernel
/-- Cell 9 at j = 653: u = 675 + 653*1024 = 669347, B = 385543954, arrivals 108/192. -/
theorem cell9_arrivals :
    iter 108 385543954 = 1 ∧ iter 192 3469895585 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 385543954 ↔ P 3469895585 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 191, value 2. -/
theorem cell9_meet : iter 191 385543954 = iter 191 3469895585 := by
  decide +kernel
/-- Cell 10 at j = 653: u = 163 + 653*2048 = 1337507, B = 770404114, arrivals 101/185. -/
theorem cell10_arrivals :
    iter 101 770404114 = 1 ∧ iter 185 6933637025 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 770404114 ↔ P 6933637025 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 184, value 2. -/
theorem cell10_meet : iter 184 770404114 = iter 184 6933637025 := by
  decide +kernel
/-- Cell 11 at j = 653: u = 1187 + 653*4096 = 2675875, B = 1541304082, arrivals 118/156. -/
theorem cell11_arrivals :
    iter 118 1541304082 = 1 ∧ iter 156 13871736737 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1541304082 ↔ P 13871736737 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 155, value 2. -/
theorem cell11_meet : iter 155 1541304082 = iter 155 13871736737 := by
  decide +kernel
/-- Cell 12 at j = 653: u = 7331 + 653*8192 = 5356707, B = 3085463314, arrivals 119/287. -/
theorem cell12_arrivals :
    iter 119 3085463314 = 1 ∧ iter 287 27769169825 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3085463314 ↔ P 27769169825 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 286, value 2. -/
theorem cell12_meet : iter 286 3085463314 = iter 286 27769169825 := by
  decide +kernel
/-- Cell 13 at j = 653: u = 3235 + 653*16384 = 10701987, B = 6164344594, arrivals 196/120. -/
theorem cell13_arrivals :
    iter 196 6164344594 = 1 ∧ iter 120 55479101345 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6164344594 ↔ P 55479101345 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 195, value 2. -/
theorem cell13_meet : iter 195 6164344594 = iter 195 55479101345 := by
  decide +kernel
/-- Cell 14 at j = 653: u = 11427 + 653*32768 = 21408931, B = 12331544338, arrivals 151/186. -/
theorem cell14_arrivals :
    iter 151 12331544338 = 1 ∧ iter 186 110983899041 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12331544338 ↔ P 110983899041 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 12331544338 ≠ iter k 110983899041 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 653: u = 27811 + 653*131072 = 85617827, B = 49315868434, arrivals 161/161. -/
theorem cell16_arrivals :
    iter 161 49315868434 = 1 ∧ iter 161 443842815905 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49315868434 ↔ P 443842815905 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 92, value 264809. -/
theorem cell16_meet : iter 92 49315868434 = iter 92 443842815905 := by
  decide +kernel
/-- Cell 17 at j = 653: u = 224419 + 653*262144 = 171404451, B = 98728963858, arrivals 124/208. -/
theorem cell17_arrivals :
    iter 124 98728963858 = 1 ∧ iter 208 888560674721 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98728963858 ↔ P 888560674721 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 207, value 2. -/
theorem cell17_meet : iter 207 98728963858 = iter 207 888560674721 := by
  decide +kernel
/-- Cell 18 at j = 653: u = 93347 + 653*524288 = 342453411, B = 197253164818, arrivals 201/117. -/
theorem cell18_arrivals :
    iter 201 197253164818 = 1 ∧ iter 117 1775278483361 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197253164818 ↔ P 1775278483361 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 200, value 2. -/
theorem cell18_meet : iter 200 197253164818 = iter 200 1775278483361 := by
  decide +kernel
/-- Cell 28 at j = 653: u = 409824419 + 653*452984832 = 296208919715, B = 170616337755922, arrivals 271/271. -/
theorem cell28_arrivals :
    iter 271 170616337755922 = 1 ∧ iter 271 1535547039803297 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170616337755922 ↔ P 1535547039803297 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 52, value 1188853787. -/
theorem cell28_meet : iter 52 170616337755922 = iter 52 1535547039803297 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 653: [2, 4, 5, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3013138 ≠ iter k 27118241 ∧
    iter k 12047122 ≠ iter k 108424097 ∧
    iter k 24074002 ≠ iter k 216666017 ∧
    iter k 12331544338 ≠ iter k 110983899041 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ653
