set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3940.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3940, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3940 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3940.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3940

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










/-- Cell 0 at j = 3940: u = 0 + 3940*2 = 7880, B = 4538962, arrivals 89/127. -/
theorem cell0_arrivals :
    iter 89 4538962 = 1 ∧ iter 127 40850657 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4538962 ↔ P 40850657 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 126, value 2. -/
theorem cell0_meet : iter 126 4538962 = iter 126 40850657 := by
  decide +kernel
/-- Cell 1 at j = 3940: u = 1 + 3940*4 = 15761, B = 9078418, arrivals 90/90. -/
theorem cell1_arrivals :
    iter 90 9078418 = 1 ∧ iter 90 81705761 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9078418 ↔ P 81705761 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 67, value 344. -/
theorem cell1_meet : iter 67 9078418 = iter 67 81705761 := by
  decide +kernel
/-- Cell 2 at j = 3940: u = 7 + 3940*8 = 31527, B = 18159634, arrivals 148/143. -/
theorem cell2_arrivals :
    iter 148 18159634 = 1 ∧ iter 143 163436705 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18159634 ↔ P 163436705 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18159634 ≠ iter k 163436705 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3940: u = 11 + 3940*16 = 63051, B = 36317458, arrivals 252/92. -/
theorem cell3_arrivals :
    iter 252 36317458 = 1 ∧ iter 92 326857121 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36317458 ↔ P 326857121 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 251, value 2. -/
theorem cell3_meet : iter 251 36317458 = iter 251 326857121 := by
  decide +kernel
/-- Cell 4 at j = 3940: u = 19 + 3940*32 = 126099, B = 72633106, arrivals 93/93. -/
theorem cell4_arrivals :
    iter 93 72633106 = 1 ∧ iter 93 653697953 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72633106 ↔ P 653697953 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 70, value 344. -/
theorem cell4_meet : iter 70 72633106 = iter 70 653697953 := by
  decide +kernel
/-- Cell 5 at j = 3940: u = 3 + 3940*64 = 252163, B = 145245970, arrivals 124/227. -/
theorem cell5_arrivals :
    iter 124 145245970 = 1 ∧ iter 227 1307213729 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145245970 ↔ P 1307213729 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 145245970 ≠ iter k 1307213729 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3940: u = 99 + 3940*128 = 504419, B = 290545426, arrivals 152/144. -/
theorem cell6_arrivals :
    iter 152 290545426 = 1 ∧ iter 144 2614908833 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290545426 ↔ P 2614908833 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 151, value 2. -/
theorem cell6_meet : iter 151 290545426 = iter 151 2614908833 := by
  decide +kernel
/-- Cell 7 at j = 3940: u = 35 + 3940*256 = 1008675, B = 580996882, arrivals 153/153. -/
theorem cell7_arrivals :
    iter 153 580996882 = 1 ∧ iter 153 5228971937 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 580996882 ↔ P 5228971937 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 58165292. -/
theorem cell7_meet : iter 16 580996882 = iter 16 5228971937 := by
  decide +kernel
/-- Cell 8 at j = 3940: u = 419 + 3940*512 = 2017699, B = 1162194706, arrivals 154/154. -/
theorem cell8_arrivals :
    iter 154 1162194706 = 1 ∧ iter 154 10459752353 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1162194706 ↔ P 10459752353 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 18407045. -/
theorem cell8_meet : iter 25 1162194706 = iter 25 10459752353 := by
  decide +kernel
/-- Cell 9 at j = 3940: u = 675 + 3940*1024 = 4035235, B = 2324295442, arrivals 174/128. -/
theorem cell9_arrivals :
    iter 174 2324295442 = 1 ∧ iter 128 20918658977 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2324295442 ↔ P 20918658977 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 173, value 2. -/
theorem cell9_meet : iter 173 2324295442 = iter 173 20918658977 := by
  decide +kernel
/-- Cell 10 at j = 3940: u = 163 + 3940*2048 = 8069283, B = 4647907090, arrivals 137/232. -/
theorem cell10_arrivals :
    iter 137 4647907090 = 1 ∧ iter 232 41831163809 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4647907090 ↔ P 41831163809 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4647907090 ≠ iter k 41831163809 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3940: u = 1187 + 3940*4096 = 16139427, B = 9296310034, arrivals 157/152. -/
theorem cell11_arrivals :
    iter 157 9296310034 = 1 ∧ iter 152 83666790305 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9296310034 ↔ P 83666790305 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9296310034 ≠ iter k 83666790305 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3940: u = 7331 + 3940*8192 = 32283811, B = 18595475218, arrivals 158/158. -/
theorem cell12_arrivals :
    iter 158 18595475218 = 1 ∧ iter 158 167359276961 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18595475218 ↔ P 167359276961 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 152, value 20. -/
theorem cell12_meet : iter 152 18595475218 = iter 152 167359276961 := by
  decide +kernel
/-- Cell 13 at j = 3940: u = 3235 + 3940*16384 = 64556195, B = 37184368402, arrivals 132/132. -/
theorem cell13_arrivals :
    iter 132 37184368402 = 1 ∧ iter 132 334659315617 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37184368402 ↔ P 334659315617 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 60, value 6640463. -/
theorem cell13_meet : iter 60 37184368402 = iter 60 334659315617 := by
  decide +kernel
/-- Cell 14 at j = 3940: u = 11427 + 3940*32768 = 129117347, B = 74371591954, arrivals 133/160. -/
theorem cell14_arrivals :
    iter 133 74371591954 = 1 ∧ iter 160 669344327585 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74371591954 ↔ P 669344327585 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 74371591954 ≠ iter k 669344327585 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3940: u = 27811 + 3940*131072 = 516451491, B = 297476058898, arrivals 135/238. -/
theorem cell16_arrivals :
    iter 135 297476058898 = 1 ∧ iter 238 2677284530081 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297476058898 ↔ P 2677284530081 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 297476058898 ≠ iter k 2677284530081 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3940: u = 224419 + 3940*262144 = 1033071779, B = 595049344786, arrivals 106/182. -/
theorem cell17_arrivals :
    iter 106 595049344786 = 1 ∧ iter 182 5355444103073 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 595049344786 ↔ P 5355444103073 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 181, value 2. -/
theorem cell17_meet : iter 181 595049344786 = iter 181 5355444103073 := by
  decide +kernel
/-- Cell 18 at j = 3940: u = 93347 + 3940*524288 = 2065788067, B = 1189893926674, arrivals 183/248. -/
theorem cell18_arrivals :
    iter 183 1189893926674 = 1 ∧ iter 248 10709045340065 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1189893926674 ↔ P 10709045340065 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1189893926674 ≠ iter k 10709045340065 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3940: u = 409824419 + 3940*452984832 = 1785170062499, B = 1028257955999506, arrivals 245/169. -/
theorem cell28_arrivals :
    iter 245 1028257955999506 = 1 ∧ iter 169 9254321603995553 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1028257955999506 ↔ P 9254321603995553 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 244, value 2. -/
theorem cell28_meet : iter 244 1028257955999506 = iter 244 9254321603995553 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3940: [2, 5, 10, 11, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18159634 ≠ iter k 163436705 ∧
    iter k 145245970 ≠ iter k 1307213729 ∧
    iter k 4647907090 ≠ iter k 41831163809 ∧
    iter k 9296310034 ≠ iter k 83666790305 ∧
    iter k 74371591954 ≠ iter k 669344327585 ∧
    iter k 297476058898 ≠ iter k 2677284530081 ∧
    iter k 1189893926674 ≠ iter k 10709045340065 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3940
