set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 62.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 62, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 62 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 62.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ62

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










/-- Cell 0 at j = 62: u = 0 + 62*2 = 124, B = 71506, arrivals 67/51. -/
theorem cell0_arrivals :
    iter 67 71506 = 1 ∧ iter 51 643553 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71506 ↔ P 643553 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 66, value 2. -/
theorem cell0_meet : iter 66 71506 = iter 66 643553 := by
  decide +kernel
/-- Cell 1 at j = 62: u = 1 + 62*4 = 249, B = 143506, arrivals 76/95. -/
theorem cell1_arrivals :
    iter 76 143506 = 1 ∧ iter 95 1291553 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143506 ↔ P 1291553 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 143506 ≠ iter k 1291553 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 62: u = 7 + 62*8 = 503, B = 289810, arrivals 66/88. -/
theorem cell2_arrivals :
    iter 66 289810 = 1 ∧ iter 88 2608289 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289810 ↔ P 2608289 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 87, value 2. -/
theorem cell2_meet : iter 87 289810 = iter 87 2608289 := by
  decide +kernel
/-- Cell 3 at j = 62: u = 11 + 62*16 = 1003, B = 577810, arrivals 119/105. -/
theorem cell3_arrivals :
    iter 119 577810 = 1 ∧ iter 105 5200289 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 577810 ↔ P 5200289 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 118, value 2. -/
theorem cell3_meet : iter 118 577810 = iter 118 5200289 := by
  decide +kernel
/-- Cell 4 at j = 62: u = 19 + 62*32 = 2003, B = 1153810, arrivals 60/125. -/
theorem cell4_arrivals :
    iter 60 1153810 = 1 ∧ iter 125 10384289 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1153810 ↔ P 10384289 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 1153810 ≠ iter k 10384289 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 62: u = 3 + 62*64 = 3971, B = 2287378, arrivals 88/88. -/
theorem cell5_arrivals :
    iter 88 2287378 = 1 ∧ iter 88 20586401 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2287378 ↔ P 20586401 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 60, value 1226. -/
theorem cell5_meet : iter 60 2287378 = iter 60 20586401 := by
  decide +kernel
/-- Cell 6 at j = 62: u = 99 + 62*128 = 8035, B = 4628242, arrivals 127/127. -/
theorem cell6_arrivals :
    iter 127 4628242 = 1 ∧ iter 127 41654177 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4628242 ↔ P 41654177 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 109955. -/
theorem cell6_meet : iter 26 4628242 = iter 26 41654177 := by
  decide +kernel
/-- Cell 7 at j = 62: u = 35 + 62*256 = 15907, B = 9162514, arrivals 82/90. -/
theorem cell7_arrivals :
    iter 82 9162514 = 1 ∧ iter 90 82462625 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9162514 ↔ P 82462625 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 89, value 2. -/
theorem cell7_meet : iter 89 9162514 = iter 89 82462625 := by
  decide +kernel
/-- Cell 8 at j = 62: u = 419 + 62*512 = 32163, B = 18525970, arrivals 148/148. -/
theorem cell8_arrivals :
    iter 148 18525970 = 1 ∧ iter 148 166733729 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18525970 ↔ P 166733729 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 2086526. -/
theorem cell8_meet : iter 19 18525970 = iter 19 166733729 := by
  decide +kernel
/-- Cell 9 at j = 62: u = 675 + 62*1024 = 64163, B = 36957970, arrivals 168/168. -/
theorem cell9_arrivals :
    iter 168 36957970 = 1 ∧ iter 168 332621729 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36957970 ↔ P 332621729 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 38, value 1406423. -/
theorem cell9_meet : iter 38 36957970 = iter 38 332621729 := by
  decide +kernel
/-- Cell 10 at j = 62: u = 163 + 62*2048 = 127139, B = 73232146, arrivals 150/131. -/
theorem cell10_arrivals :
    iter 150 73232146 = 1 ∧ iter 131 659089313 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73232146 ↔ P 659089313 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 73232146 ≠ iter k 659089313 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 62: u = 1187 + 62*4096 = 255139, B = 146960146, arrivals 113/113. -/
theorem cell11_arrivals :
    iter 113 146960146 = 1 ∧ iter 113 1322641313 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146960146 ↔ P 1322641313 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 32, value 1472924. -/
theorem cell11_meet : iter 32 146960146 = iter 32 1322641313 := by
  decide +kernel
/-- Cell 12 at j = 62: u = 7331 + 62*8192 = 515235, B = 296775442, arrivals 125/98. -/
theorem cell12_arrivals :
    iter 125 296775442 = 1 ∧ iter 98 2670978977 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296775442 ↔ P 2670978977 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 296775442 ≠ iter k 2670978977 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 62: u = 3235 + 62*16384 = 1019043, B = 586968850, arrivals 137/210. -/
theorem cell13_arrivals :
    iter 137 586968850 = 1 ∧ iter 210 5282719649 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 586968850 ↔ P 5282719649 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 586968850 ≠ iter k 5282719649 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 62: u = 11427 + 62*32768 = 2043043, B = 1176792850, arrivals 200/116. -/
theorem cell14_arrivals :
    iter 200 1176792850 = 1 ∧ iter 116 10591135649 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1176792850 ↔ P 10591135649 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 199, value 2. -/
theorem cell14_meet : iter 199 1176792850 = iter 199 10591135649 := by
  decide +kernel
/-- Cell 16 at j = 62: u = 27811 + 62*131072 = 8154275, B = 4696862482, arrivals 156/156. -/
theorem cell16_arrivals :
    iter 156 4696862482 = 1 ∧ iter 156 42271762337 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4696862482 ↔ P 42271762337 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 150, value 20. -/
theorem cell16_meet : iter 150 4696862482 = iter 150 42271762337 := by
  decide +kernel
/-- Cell 17 at j = 62: u = 224419 + 62*262144 = 16477347, B = 9490951954, arrivals 138/222. -/
theorem cell17_arrivals :
    iter 138 9490951954 = 1 ∧ iter 222 85418567585 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9490951954 ↔ P 85418567585 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 221, value 2. -/
theorem cell17_meet : iter 221 9490951954 = iter 221 85418567585 := by
  decide +kernel
/-- Cell 18 at j = 62: u = 93347 + 62*524288 = 32599203, B = 18777141010, arrivals 139/139. -/
theorem cell18_arrivals :
    iter 139 18777141010 = 1 ∧ iter 139 168994269089 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18777141010 ↔ P 168994269089 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 79, value 377669. -/
theorem cell18_meet : iter 79 18777141010 = iter 79 168994269089 := by
  decide +kernel
/-- Cell 28 at j = 62: u = 409824419 + 62*452984832 = 28494884003, B = 16413053185810, arrivals 163/163. -/
theorem cell28_arrivals :
    iter 163 16413053185810 = 1 ∧ iter 163 147717478672289 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16413053185810 ↔ P 147717478672289 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 60, value 325675262. -/
theorem cell28_meet : iter 60 16413053185810 = iter 60 147717478672289 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 62: [1, 4, 10, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 143506 ≠ iter k 1291553 ∧
    iter k 1153810 ≠ iter k 10384289 ∧
    iter k 73232146 ≠ iter k 659089313 ∧
    iter k 296775442 ≠ iter k 2670978977 ∧
    iter k 586968850 ≠ iter k 5282719649 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ62
