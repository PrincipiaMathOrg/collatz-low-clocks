set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4001.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4001, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4001 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4001.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4001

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










/-- Cell 0 at j = 4001: u = 0 + 4001*2 = 8002, B = 4609234, arrivals 73/122. -/
theorem cell0_arrivals :
    iter 73 4609234 = 1 ∧ iter 122 41483105 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4609234 ↔ P 41483105 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4609234 ≠ iter k 41483105 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4001: u = 1 + 4001*4 = 16005, B = 9218962, arrivals 166/128. -/
theorem cell1_arrivals :
    iter 166 9218962 = 1 ∧ iter 128 82970657 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9218962 ↔ P 82970657 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 165, value 2. -/
theorem cell1_meet : iter 165 9218962 = iter 165 82970657 := by
  decide +kernel
/-- Cell 2 at j = 4001: u = 7 + 4001*8 = 32015, B = 18440722, arrivals 102/159. -/
theorem cell2_arrivals :
    iter 102 18440722 = 1 ∧ iter 159 165966497 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18440722 ↔ P 165966497 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18440722 ≠ iter k 165966497 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4001: u = 11 + 4001*16 = 64027, B = 36879634, arrivals 149/176. -/
theorem cell3_arrivals :
    iter 149 36879634 = 1 ∧ iter 176 331916705 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36879634 ↔ P 331916705 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 36879634 ≠ iter k 331916705 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4001: u = 19 + 4001*32 = 128051, B = 73757458, arrivals 126/77. -/
theorem cell4_arrivals :
    iter 126 73757458 = 1 ∧ iter 77 663817121 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73757458 ↔ P 663817121 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 73757458 ≠ iter k 663817121 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4001: u = 3 + 4001*64 = 256067, B = 147494674, arrivals 143/127. -/
theorem cell5_arrivals :
    iter 143 147494674 = 1 ∧ iter 127 1327452065 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147494674 ↔ P 1327452065 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 142, value 2. -/
theorem cell5_meet : iter 142 147494674 = iter 142 1327452065 := by
  decide +kernel
/-- Cell 6 at j = 4001: u = 99 + 4001*128 = 512227, B = 295042834, arrivals 152/171. -/
theorem cell6_arrivals :
    iter 152 295042834 = 1 ∧ iter 171 2655385505 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295042834 ↔ P 2655385505 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 295042834 ≠ iter k 2655385505 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4001: u = 35 + 4001*256 = 1024291, B = 589991698, arrivals 129/129. -/
theorem cell7_arrivals :
    iter 129 589991698 = 1 ∧ iter 129 5309925281 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 589991698 ↔ P 5309925281 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 88598684. -/
theorem cell7_meet : iter 17 589991698 = iter 17 5309925281 := by
  decide +kernel
/-- Cell 8 at j = 4001: u = 419 + 4001*512 = 2048931, B = 1180184338, arrivals 130/130. -/
theorem cell8_arrivals :
    iter 130 1180184338 = 1 ∧ iter 130 10621659041 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1180184338 ↔ P 10621659041 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 149535740. -/
theorem cell8_meet : iter 22 1180184338 = iter 22 10621659041 := by
  decide +kernel
/-- Cell 9 at j = 4001: u = 675 + 4001*1024 = 4097699, B = 2360274706, arrivals 174/131. -/
theorem cell9_arrivals :
    iter 174 2360274706 = 1 ∧ iter 131 21242472353 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2360274706 ↔ P 21242472353 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2360274706 ≠ iter k 21242472353 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4001: u = 163 + 4001*2048 = 8194211, B = 4719865618, arrivals 83/305. -/
theorem cell10_arrivals :
    iter 83 4719865618 = 1 ∧ iter 305 42478790561 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4719865618 ↔ P 42478790561 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 304, value 2. -/
theorem cell10_meet : iter 304 4719865618 = iter 304 42478790561 := by
  decide +kernel
/-- Cell 11 at j = 4001: u = 1187 + 4001*4096 = 16389283, B = 9440227090, arrivals 133/214. -/
theorem cell11_arrivals :
    iter 133 9440227090 = 1 ∧ iter 214 84962043809 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9440227090 ↔ P 84962043809 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9440227090 ≠ iter k 84962043809 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4001: u = 7331 + 4001*8192 = 32783523, B = 18883309330, arrivals 134/134. -/
theorem cell12_arrivals :
    iter 134 18883309330 = 1 ∧ iter 134 169949783969 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18883309330 ↔ P 169949783969 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 88, value 540776. -/
theorem cell12_meet : iter 88 18883309330 = iter 88 169949783969 := by
  decide +kernel
/-- Cell 13 at j = 4001: u = 3235 + 4001*16384 = 65555619, B = 37760036626, arrivals 178/167. -/
theorem cell13_arrivals :
    iter 178 37760036626 = 1 ∧ iter 167 339840329633 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37760036626 ↔ P 339840329633 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 37760036626 ≠ iter k 339840329633 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4001: u = 11427 + 4001*32768 = 131116195, B = 75522928402, arrivals 152/152. -/
theorem cell14_arrivals :
    iter 152 75522928402 = 1 ∧ iter 152 679706355617 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75522928402 ↔ P 679706355617 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 76, value 16670. -/
theorem cell14_meet : iter 76 75522928402 = iter 76 679706355617 := by
  decide +kernel
/-- Cell 16 at j = 4001: u = 27811 + 4001*131072 = 524446883, B = 302081404690, arrivals 200/303. -/
theorem cell16_arrivals :
    iter 200 302081404690 = 1 ∧ iter 303 2718732642209 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302081404690 ↔ P 2718732642209 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 302081404690 ≠ iter k 2718732642209 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4001: u = 224419 + 4001*262144 = 1049062563, B = 604260036370, arrivals 247/182. -/
theorem cell17_arrivals :
    iter 247 604260036370 = 1 ∧ iter 182 5438340327329 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 604260036370 ↔ P 5438340327329 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 604260036370 ≠ iter k 5438340327329 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4001: u = 93347 + 4001*524288 = 2097769635, B = 1208315309842, arrivals 275/140. -/
theorem cell18_arrivals :
    iter 275 1208315309842 = 1 ∧ iter 140 10874837788577 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1208315309842 ↔ P 10874837788577 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1208315309842 ≠ iter k 10874837788577 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4001: u = 409824419 + 4001*452984832 = 1812802137251, B = 1044174031056658, arrivals 272/272. -/
theorem cell28_arrivals :
    iter 272 1044174031056658 = 1 ∧ iter 272 9397566279509921 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1044174031056658 ↔ P 9397566279509921 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 139, value 1250174. -/
theorem cell28_meet : iter 139 1044174031056658 = iter 139 9397566279509921 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 4001: [0, 2, 3, 4, 6, 9, 11, 13, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4609234 ≠ iter k 41483105 ∧
    iter k 18440722 ≠ iter k 165966497 ∧
    iter k 36879634 ≠ iter k 331916705 ∧
    iter k 73757458 ≠ iter k 663817121 ∧
    iter k 295042834 ≠ iter k 2655385505 ∧
    iter k 2360274706 ≠ iter k 21242472353 ∧
    iter k 9440227090 ≠ iter k 84962043809 ∧
    iter k 37760036626 ≠ iter k 339840329633 ∧
    iter k 302081404690 ≠ iter k 2718732642209 ∧
    iter k 604260036370 ≠ iter k 5438340327329 ∧
    iter k 1208315309842 ≠ iter k 10874837788577 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4001
