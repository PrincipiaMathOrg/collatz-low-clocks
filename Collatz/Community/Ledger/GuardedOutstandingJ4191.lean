set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4191.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4191, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4191 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4191.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4191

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










/-- Cell 0 at j = 4191: u = 0 + 4191*2 = 8382, B = 4828114, arrivals 146/146. -/
theorem cell0_arrivals :
    iter 146 4828114 = 1 ∧ iter 146 43453025 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4828114 ↔ P 43453025 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 26, value 1032326. -/
theorem cell0_meet : iter 26 4828114 = iter 26 43453025 := by
  decide +kernel
/-- Cell 1 at j = 4191: u = 1 + 4191*4 = 16765, B = 9656722, arrivals 136/109. -/
theorem cell1_arrivals :
    iter 136 9656722 = 1 ∧ iter 109 86910497 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9656722 ↔ P 86910497 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9656722 ≠ iter k 86910497 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4191: u = 7 + 4191*8 = 33535, B = 19316242, arrivals 83/83. -/
theorem cell2_arrivals :
    iter 83 19316242 = 1 ∧ iter 83 173846177 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19316242 ↔ P 173846177 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 54, value 911. -/
theorem cell2_meet : iter 54 19316242 = iter 54 173846177 := by
  decide +kernel
/-- Cell 3 at j = 4191: u = 11 + 4191*16 = 67067, B = 38630674, arrivals 111/195. -/
theorem cell3_arrivals :
    iter 111 38630674 = 1 ∧ iter 195 347676065 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38630674 ↔ P 347676065 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 194, value 2. -/
theorem cell3_meet : iter 194 38630674 = iter 194 347676065 := by
  decide +kernel
/-- Cell 4 at j = 4191: u = 19 + 4191*32 = 134131, B = 77259538, arrivals 85/120. -/
theorem cell4_arrivals :
    iter 85 77259538 = 1 ∧ iter 120 695335841 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77259538 ↔ P 695335841 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 77259538 ≠ iter k 695335841 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4191: u = 3 + 4191*64 = 268227, B = 154498834, arrivals 143/205. -/
theorem cell5_arrivals :
    iter 143 154498834 = 1 ∧ iter 205 1390489505 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154498834 ↔ P 1390489505 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 204, value 2. -/
theorem cell5_meet : iter 204 154498834 = iter 204 1390489505 := by
  decide +kernel
/-- Cell 6 at j = 4191: u = 99 + 4191*128 = 536547, B = 309051154, arrivals 103/103. -/
theorem cell6_arrivals :
    iter 103 309051154 = 1 ∧ iter 103 2781460385 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309051154 ↔ P 2781460385 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 7342211. -/
theorem cell6_meet : iter 26 309051154 = iter 26 2781460385 := by
  decide +kernel
/-- Cell 7 at j = 4191: u = 35 + 4191*256 = 1072931, B = 618008338, arrivals 123/123. -/
theorem cell7_arrivals :
    iter 123 618008338 = 1 ∧ iter 123 5562075041 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 618008338 ↔ P 5562075041 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 139208888. -/
theorem cell7_meet : iter 18 618008338 = iter 18 5562075041 := by
  decide +kernel
/-- Cell 8 at j = 4191: u = 419 + 4191*512 = 2146211, B = 1236217618, arrivals 200/154. -/
theorem cell8_arrivals :
    iter 200 1236217618 = 1 ∧ iter 154 11125958561 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1236217618 ↔ P 11125958561 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 199, value 2. -/
theorem cell8_meet : iter 199 1236217618 = iter 199 11125958561 := by
  decide +kernel
/-- Cell 9 at j = 4191: u = 675 + 4191*1024 = 4292259, B = 2472341266, arrivals 163/155. -/
theorem cell9_arrivals :
    iter 163 2472341266 = 1 ∧ iter 155 22251071393 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2472341266 ↔ P 22251071393 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 162, value 2. -/
theorem cell9_meet : iter 162 2472341266 = iter 162 22251071393 := by
  decide +kernel
/-- Cell 10 at j = 4191: u = 163 + 4191*2048 = 8583331, B = 4943998738, arrivals 91/148. -/
theorem cell10_arrivals :
    iter 91 4943998738 = 1 ∧ iter 148 44495988641 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4943998738 ↔ P 44495988641 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4943998738 ≠ iter k 44495988641 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4191: u = 1187 + 4191*4096 = 17167523, B = 9888493330, arrivals 157/146. -/
theorem cell11_arrivals :
    iter 157 9888493330 = 1 ∧ iter 146 88996439969 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9888493330 ↔ P 88996439969 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9888493330 ≠ iter k 88996439969 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4191: u = 7331 + 4191*8192 = 34340003, B = 19779841810, arrivals 93/204. -/
theorem cell12_arrivals :
    iter 93 19779841810 = 1 ∧ iter 204 178018576289 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19779841810 ↔ P 178018576289 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19779841810 ≠ iter k 178018576289 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4191: u = 3235 + 4191*16384 = 68668579, B = 39553101586, arrivals 159/148. -/
theorem cell13_arrivals :
    iter 159 39553101586 = 1 ∧ iter 148 355977914273 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39553101586 ↔ P 355977914273 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 39553101586 ≠ iter k 355977914273 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4191: u = 11427 + 4191*32768 = 137342115, B = 79109058322, arrivals 149/187. -/
theorem cell14_arrivals :
    iter 149 79109058322 = 1 ∧ iter 187 711981524897 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79109058322 ↔ P 711981524897 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 186, value 2. -/
theorem cell14_meet : iter 186 79109058322 = iter 186 711981524897 := by
  decide +kernel
/-- Cell 16 at j = 4191: u = 27811 + 4191*131072 = 549350563, B = 316425924370, arrivals 132/132. -/
theorem cell16_arrivals :
    iter 132 316425924370 = 1 ∧ iter 132 2847833319329 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316425924370 ↔ P 2847833319329 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 106, value 2801. -/
theorem cell16_meet : iter 106 316425924370 = iter 106 2847833319329 := by
  decide +kernel
/-- Cell 17 at j = 4191: u = 224419 + 4191*262144 = 1098869923, B = 632949075730, arrivals 117/209. -/
theorem cell17_arrivals :
    iter 117 632949075730 = 1 ∧ iter 209 5696541681569 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 632949075730 ↔ P 5696541681569 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 208, value 2. -/
theorem cell17_meet : iter 208 632949075730 = iter 208 5696541681569 := by
  decide +kernel
/-- Cell 18 at j = 4191: u = 93347 + 4191*524288 = 2197384355, B = 1265693388562, arrivals 210/313. -/
theorem cell18_arrivals :
    iter 210 1265693388562 = 1 ∧ iter 313 11391240497057 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1265693388562 ↔ P 11391240497057 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1265693388562 ≠ iter k 11391240497057 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4191: u = 409824419 + 4191*452984832 = 1898869255331, B = 1093748691070738, arrivals 185/261. -/
theorem cell28_arrivals :
    iter 185 1093748691070738 = 1 ∧ iter 261 9843738219636641 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1093748691070738 ↔ P 9843738219636641 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 260, value 2. -/
theorem cell28_meet : iter 260 1093748691070738 = iter 260 9843738219636641 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 4191: [1, 4, 10, 11, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9656722 ≠ iter k 86910497 ∧
    iter k 77259538 ≠ iter k 695335841 ∧
    iter k 4943998738 ≠ iter k 44495988641 ∧
    iter k 9888493330 ≠ iter k 88996439969 ∧
    iter k 19779841810 ≠ iter k 178018576289 ∧
    iter k 39553101586 ≠ iter k 355977914273 ∧
    iter k 1265693388562 ≠ iter k 11391240497057 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4191
