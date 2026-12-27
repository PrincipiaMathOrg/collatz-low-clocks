set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 537.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 537, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 537 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 537.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ537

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










/-- Cell 0 at j = 537: u = 0 + 537*2 = 1074, B = 618706, arrivals 121/151. -/
theorem cell0_arrivals :
    iter 121 618706 = 1 ∧ iter 151 5568353 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 618706 ↔ P 5568353 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 150, value 2. -/
theorem cell0_meet : iter 150 618706 = iter 150 5568353 := by
  decide +kernel
/-- Cell 1 at j = 537: u = 1 + 537*4 = 2149, B = 1237906, arrivals 114/95. -/
theorem cell1_arrivals :
    iter 114 1237906 = 1 ∧ iter 95 11141153 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1237906 ↔ P 11141153 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1237906 ≠ iter k 11141153 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 537: u = 7 + 537*8 = 4303, B = 2478610, arrivals 58/96. -/
theorem cell2_arrivals :
    iter 58 2478610 = 1 ∧ iter 96 22307489 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2478610 ↔ P 22307489 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 95, value 2. -/
theorem cell2_meet : iter 95 2478610 = iter 95 22307489 := by
  decide +kernel
/-- Cell 3 at j = 537: u = 11 + 537*16 = 8603, B = 4955410, arrivals 97/97. -/
theorem cell3_arrivals :
    iter 97 4955410 = 1 ∧ iter 97 44598689 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4955410 ↔ P 44598689 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 49, value 22376. -/
theorem cell3_meet : iter 49 4955410 = iter 49 44598689 := by
  decide +kernel
/-- Cell 4 at j = 537: u = 19 + 537*32 = 17203, B = 9909010, arrivals 98/155. -/
theorem cell4_arrivals :
    iter 98 9909010 = 1 ∧ iter 155 89181089 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9909010 ↔ P 89181089 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 9909010 ≠ iter k 89181089 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 537: u = 3 + 537*64 = 34371, B = 19797778, arrivals 259/156. -/
theorem cell5_arrivals :
    iter 259 19797778 = 1 ∧ iter 156 178180001 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19797778 ↔ P 178180001 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 19797778 ≠ iter k 178180001 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 537: u = 99 + 537*128 = 68835, B = 39649042, arrivals 111/127. -/
theorem cell6_arrivals :
    iter 111 39649042 = 1 ∧ iter 127 356841377 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39649042 ↔ P 356841377 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 126, value 2. -/
theorem cell6_meet : iter 126 39649042 = iter 126 356841377 := by
  decide +kernel
/-- Cell 7 at j = 537: u = 35 + 537*256 = 137507, B = 79204114, arrivals 158/158. -/
theorem cell7_arrivals :
    iter 158 79204114 = 1 ∧ iter 158 712837025 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79204114 ↔ P 712837025 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 11894033. -/
theorem cell7_meet : iter 17 79204114 = iter 17 712837025 := by
  decide +kernel
/-- Cell 8 at j = 537: u = 419 + 537*512 = 275363, B = 158609170, arrivals 129/121. -/
theorem cell8_arrivals :
    iter 129 158609170 = 1 ∧ iter 121 1427482529 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158609170 ↔ P 1427482529 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 128, value 2. -/
theorem cell8_meet : iter 128 158609170 = iter 128 1427482529 := by
  decide +kernel
/-- Cell 9 at j = 537: u = 675 + 537*1024 = 550563, B = 317124370, arrivals 103/130. -/
theorem cell9_arrivals :
    iter 103 317124370 = 1 ∧ iter 130 2854119329 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 317124370 ↔ P 2854119329 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 317124370 ≠ iter k 2854119329 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 537: u = 163 + 537*2048 = 1099939, B = 633564946, arrivals 161/150. -/
theorem cell10_arrivals :
    iter 161 633564946 = 1 ∧ iter 150 5702084513 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 633564946 ↔ P 5702084513 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 633564946 ≠ iter k 5702084513 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 537: u = 1187 + 537*4096 = 2200739, B = 1267625746, arrivals 105/105. -/
theorem cell11_arrivals :
    iter 105 1267625746 = 1 ∧ iter 105 11408631713 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1267625746 ↔ P 11408631713 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 58, value 11180. -/
theorem cell11_meet : iter 58 1267625746 = iter 58 11408631713 := by
  decide +kernel
/-- Cell 12 at j = 537: u = 7331 + 537*8192 = 4406435, B = 2538106642, arrivals 247/209. -/
theorem cell12_arrivals :
    iter 247 2538106642 = 1 ∧ iter 209 22842959777 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2538106642 ↔ P 22842959777 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 246, value 2. -/
theorem cell12_meet : iter 246 2538106642 = iter 246 22842959777 := by
  decide +kernel
/-- Cell 13 at j = 537: u = 3235 + 537*16384 = 8801443, B = 5069631250, arrivals 164/210. -/
theorem cell13_arrivals :
    iter 164 5069631250 = 1 ∧ iter 210 45626681249 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5069631250 ↔ P 45626681249 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 209, value 2. -/
theorem cell13_meet : iter 209 5069631250 = iter 209 45626681249 := by
  decide +kernel
/-- Cell 14 at j = 537: u = 11427 + 537*32768 = 17607843, B = 10142117650, arrivals 211/154. -/
theorem cell14_arrivals :
    iter 211 10142117650 = 1 ∧ iter 154 91279058849 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10142117650 ↔ P 91279058849 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 10142117650 ≠ iter k 91279058849 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 537: u = 27811 + 537*131072 = 70413475, B = 40558161682, arrivals 213/270. -/
theorem cell16_arrivals :
    iter 213 40558161682 = 1 ∧ iter 270 365023455137 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40558161682 ↔ P 365023455137 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 40558161682 ≠ iter k 365023455137 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 537: u = 224419 + 537*262144 = 140995747, B = 81213550354, arrivals 138/138. -/
theorem cell17_arrivals :
    iter 138 81213550354 = 1 ∧ iter 138 730921953185 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81213550354 ↔ P 730921953185 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 50, value 2263583. -/
theorem cell17_meet : iter 50 81213550354 = iter 50 730921953185 := by
  decide +kernel
/-- Cell 18 at j = 537: u = 93347 + 537*524288 = 281636003, B = 162222337810, arrivals 169/207. -/
theorem cell18_arrivals :
    iter 169 162222337810 = 1 ∧ iter 207 1460001040289 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162222337810 ↔ P 1460001040289 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 206, value 2. -/
theorem cell18_meet : iter 206 162222337810 = iter 206 1460001040289 := by
  decide +kernel
/-- Cell 28 at j = 537: u = 409824419 + 537*452984832 = 243662679203, B = 140349703221010, arrivals 201/201. -/
theorem cell28_arrivals :
    iter 201 140349703221010 = 1 ∧ iter 201 1263147328989089 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140349703221010 ↔ P 1263147328989089 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 29305590419. -/
theorem cell28_meet : iter 36 140349703221010 = iter 36 1263147328989089 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 537: [1, 4, 5, 9, 10, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1237906 ≠ iter k 11141153 ∧
    iter k 9909010 ≠ iter k 89181089 ∧
    iter k 19797778 ≠ iter k 178180001 ∧
    iter k 317124370 ≠ iter k 2854119329 ∧
    iter k 633564946 ≠ iter k 5702084513 ∧
    iter k 10142117650 ≠ iter k 91279058849 ∧
    iter k 40558161682 ≠ iter k 365023455137 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ537
