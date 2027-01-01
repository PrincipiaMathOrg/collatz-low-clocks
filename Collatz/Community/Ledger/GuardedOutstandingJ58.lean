set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 58.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 58, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 58 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 58.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ58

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










/-- Cell 0 at j = 58: u = 0 + 58*2 = 116, B = 66898, arrivals 62/151. -/
theorem cell0_arrivals :
    iter 62 66898 = 1 ∧ iter 151 602081 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66898 ↔ P 602081 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 66898 ≠ iter k 602081 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 58: u = 1 + 58*4 = 233, B = 134290, arrivals 76/49. -/
theorem cell1_arrivals :
    iter 76 134290 = 1 ∧ iter 49 1208609 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134290 ↔ P 1208609 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 134290 ≠ iter k 1208609 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 58: u = 7 + 58*8 = 471, B = 271378, arrivals 61/115. -/
theorem cell2_arrivals :
    iter 61 271378 = 1 ∧ iter 115 2442401 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271378 ↔ P 2442401 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 114, value 2. -/
theorem cell2_meet : iter 114 271378 = iter 114 2442401 := by
  decide +kernel
/-- Cell 3 at j = 58: u = 11 + 58*16 = 939, B = 540946, arrivals 116/154. -/
theorem cell3_arrivals :
    iter 116 540946 = 1 ∧ iter 154 4868513 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 540946 ↔ P 4868513 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 153, value 2. -/
theorem cell3_meet : iter 153 540946 = iter 153 4868513 := by
  decide +kernel
/-- Cell 4 at j = 58: u = 19 + 58*32 = 1875, B = 1080082, arrivals 47/63. -/
theorem cell4_arrivals :
    iter 47 1080082 = 1 ∧ iter 63 9720737 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1080082 ↔ P 9720737 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 62, value 2. -/
theorem cell4_meet : iter 62 1080082 = iter 62 9720737 := by
  decide +kernel
/-- Cell 5 at j = 58: u = 3 + 58*64 = 3715, B = 2139922, arrivals 99/99. -/
theorem cell5_arrivals :
    iter 99 2139922 = 1 ∧ iter 99 19259297 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2139922 ↔ P 19259297 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 40, value 61076. -/
theorem cell5_meet : iter 40 2139922 = iter 40 19259297 := by
  decide +kernel
/-- Cell 6 at j = 58: u = 99 + 58*128 = 7523, B = 4333330, arrivals 138/138. -/
theorem cell6_arrivals :
    iter 138 4333330 = 1 ∧ iter 138 38999969 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4333330 ↔ P 38999969 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 37, value 109937. -/
theorem cell6_meet : iter 37 4333330 = iter 37 38999969 := by
  decide +kernel
/-- Cell 7 at j = 58: u = 35 + 58*256 = 14883, B = 8572690, arrivals 139/158. -/
theorem cell7_arrivals :
    iter 139 8572690 = 1 ∧ iter 158 77154209 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8572690 ↔ P 77154209 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 8572690 ≠ iter k 77154209 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 58: u = 419 + 58*512 = 30115, B = 17346322, arrivals 105/105. -/
theorem cell8_arrivals :
    iter 105 17346322 = 1 ∧ iter 105 156116897 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17346322 ↔ P 156116897 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 39, value 990164. -/
theorem cell8_meet : iter 39 17346322 = iter 39 156116897 := by
  decide +kernel
/-- Cell 9 at j = 58: u = 675 + 58*1024 = 60067, B = 34598674, arrivals 84/84. -/
theorem cell9_arrivals :
    iter 84 34598674 = 1 ∧ iter 84 311388065 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34598674 ↔ P 311388065 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 39, value 219440. -/
theorem cell9_meet : iter 39 34598674 = iter 39 311388065 := by
  decide +kernel
/-- Cell 10 at j = 58: u = 163 + 58*2048 = 118947, B = 68513554, arrivals 88/172. -/
theorem cell10_arrivals :
    iter 88 68513554 = 1 ∧ iter 172 616621985 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68513554 ↔ P 616621985 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 171, value 2. -/
theorem cell10_meet : iter 171 68513554 = iter 171 616621985 := by
  decide +kernel
/-- Cell 11 at j = 58: u = 1187 + 58*4096 = 238755, B = 137522962, arrivals 143/143. -/
theorem cell11_arrivals :
    iter 143 137522962 = 1 ∧ iter 143 1237706657 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137522962 ↔ P 1237706657 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 2450378. -/
theorem cell11_meet : iter 28 137522962 = iter 28 1237706657 := by
  decide +kernel
/-- Cell 12 at j = 58: u = 7331 + 58*8192 = 482467, B = 277901074, arrivals 87/144. -/
theorem cell12_arrivals :
    iter 87 277901074 = 1 ∧ iter 144 2501109665 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277901074 ↔ P 2501109665 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 277901074 ≠ iter k 2501109665 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 58: u = 3235 + 58*16384 = 953507, B = 549220114, arrivals 107/202. -/
theorem cell13_arrivals :
    iter 107 549220114 = 1 ∧ iter 202 4942981025 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 549220114 ↔ P 4942981025 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 549220114 ≠ iter k 4942981025 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 58: u = 11427 + 58*32768 = 1911971, B = 1101295378, arrivals 111/138. -/
theorem cell14_arrivals :
    iter 111 1101295378 = 1 ∧ iter 138 9911658401 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1101295378 ↔ P 9911658401 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 1101295378 ≠ iter k 9911658401 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 58: u = 27811 + 58*131072 = 7629987, B = 4394872594, arrivals 159/110. -/
theorem cell16_arrivals :
    iter 159 4394872594 = 1 ∧ iter 110 39553853345 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4394872594 ↔ P 39553853345 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 4394872594 ≠ iter k 39553853345 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 58: u = 224419 + 58*262144 = 15428771, B = 8886972178, arrivals 130/176. -/
theorem cell17_arrivals :
    iter 130 8886972178 = 1 ∧ iter 176 79982749601 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8886972178 ↔ P 79982749601 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 175, value 2. -/
theorem cell17_meet : iter 175 8886972178 = iter 175 79982749601 := by
  decide +kernel
/-- Cell 18 at j = 58: u = 93347 + 58*524288 = 30502051, B = 17569181458, arrivals 199/150. -/
theorem cell18_arrivals :
    iter 199 17569181458 = 1 ∧ iter 150 158122633121 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17569181458 ↔ P 158122633121 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 17569181458 ≠ iter k 158122633121 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 58: u = 409824419 + 58*452984832 = 26682944675, B = 15369376132882, arrivals 155/220. -/
theorem cell28_arrivals :
    iter 155 15369376132882 = 1 ∧ iter 220 138324385195937 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15369376132882 ↔ P 138324385195937 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 15369376132882 ≠ iter k 138324385195937 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 58: [0, 1, 7, 12, 13, 14, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 66898 ≠ iter k 602081 ∧
    iter k 134290 ≠ iter k 1208609 ∧
    iter k 8572690 ≠ iter k 77154209 ∧
    iter k 277901074 ≠ iter k 2501109665 ∧
    iter k 549220114 ≠ iter k 4942981025 ∧
    iter k 1101295378 ≠ iter k 9911658401 ∧
    iter k 4394872594 ≠ iter k 39553853345 ∧
    iter k 17569181458 ≠ iter k 158122633121 ∧
    iter k 15369376132882 ≠ iter k 138324385195937 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell7_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ58
