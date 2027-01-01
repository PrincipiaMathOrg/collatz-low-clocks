set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1114.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1114, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1114 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1114.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1114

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










/-- Cell 0 at j = 1114: u = 0 + 1114*2 = 2228, B = 1283410, arrivals 103/179. -/
theorem cell0_arrivals :
    iter 103 1283410 = 1 ∧ iter 179 11550689 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1283410 ↔ P 11550689 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 178, value 2. -/
theorem cell0_meet : iter 178 1283410 = iter 178 11550689 := by
  decide +kernel
/-- Cell 1 at j = 1114: u = 1 + 1114*4 = 4457, B = 2567314, arrivals 85/85. -/
theorem cell1_arrivals :
    iter 85 2567314 = 1 ∧ iter 85 23105825 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2567314 ↔ P 23105825 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 55, value 14672. -/
theorem cell1_meet : iter 55 2567314 = iter 55 23105825 := by
  decide +kernel
/-- Cell 2 at j = 1114: u = 7 + 1114*8 = 8919, B = 5137426, arrivals 143/105. -/
theorem cell2_arrivals :
    iter 143 5137426 = 1 ∧ iter 105 46236833 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5137426 ↔ P 46236833 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 142, value 2. -/
theorem cell2_meet : iter 142 5137426 = iter 142 46236833 := by
  decide +kernel
/-- Cell 3 at j = 1114: u = 11 + 1114*16 = 17835, B = 10273042, arrivals 109/109. -/
theorem cell3_arrivals :
    iter 109 10273042 = 1 ∧ iter 109 92457377 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10273042 ↔ P 92457377 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 45, value 742169. -/
theorem cell3_meet : iter 45 10273042 = iter 45 92457377 := by
  decide +kernel
/-- Cell 4 at j = 1114: u = 19 + 1114*32 = 35667, B = 20544274, arrivals 172/229. -/
theorem cell4_arrivals :
    iter 172 20544274 = 1 ∧ iter 229 184898465 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20544274 ↔ P 184898465 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 20544274 ≠ iter k 184898465 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1114: u = 3 + 1114*64 = 71299, B = 41068306, arrivals 111/111. -/
theorem cell5_arrivals :
    iter 111 41068306 = 1 ∧ iter 111 369614753 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41068306 ↔ P 369614753 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 40, value 390710. -/
theorem cell5_meet : iter 40 41068306 = iter 40 369614753 := by
  decide +kernel
/-- Cell 6 at j = 1114: u = 99 + 1114*128 = 142691, B = 82190098, arrivals 128/128. -/
theorem cell6_arrivals :
    iter 128 82190098 = 1 ∧ iter 128 739710881 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82190098 ↔ P 739710881 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 79, value 4961. -/
theorem cell6_meet : iter 79 82190098 = iter 79 739710881 := by
  decide +kernel
/-- Cell 7 at j = 1114: u = 35 + 1114*256 = 285219, B = 164286226, arrivals 129/64. -/
theorem cell7_arrivals :
    iter 129 164286226 = 1 ∧ iter 64 1478576033 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164286226 ↔ P 1478576033 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 164286226 ≠ iter k 1478576033 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1114: u = 419 + 1114*512 = 570787, B = 328773394, arrivals 141/141. -/
theorem cell8_arrivals :
    iter 141 328773394 = 1 ∧ iter 141 2958960545 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 328773394 ↔ P 2958960545 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 187458158. -/
theorem cell8_meet : iter 23 328773394 = iter 23 2958960545 := by
  decide +kernel
/-- Cell 9 at j = 1114: u = 675 + 1114*1024 = 1141411, B = 657452818, arrivals 188/177. -/
theorem cell9_arrivals :
    iter 188 657452818 = 1 ∧ iter 177 5917075361 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 657452818 ↔ P 5917075361 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 657452818 ≠ iter k 5917075361 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1114: u = 163 + 1114*2048 = 2281635, B = 1314221842, arrivals 116/170. -/
theorem cell10_arrivals :
    iter 116 1314221842 = 1 ∧ iter 170 11827996577 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1314221842 ↔ P 11827996577 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 169, value 2. -/
theorem cell10_meet : iter 169 1314221842 = iter 169 11827996577 := by
  decide +kernel
/-- Cell 11 at j = 1114: u = 1187 + 1114*4096 = 4564131, B = 2628939538, arrivals 179/147. -/
theorem cell11_arrivals :
    iter 179 2628939538 = 1 ∧ iter 147 23660455841 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2628939538 ↔ P 23660455841 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 178, value 2. -/
theorem cell11_meet : iter 178 2628939538 = iter 178 23660455841 := by
  decide +kernel
/-- Cell 12 at j = 1114: u = 7331 + 1114*8192 = 9133219, B = 5260734226, arrivals 164/134. -/
theorem cell12_arrivals :
    iter 164 5260734226 = 1 ∧ iter 134 47346608033 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5260734226 ↔ P 47346608033 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 163, value 2. -/
theorem cell12_meet : iter 163 5260734226 = iter 163 47346608033 := by
  decide +kernel
/-- Cell 13 at j = 1114: u = 3235 + 1114*16384 = 18255011, B = 10514886418, arrivals 135/276. -/
theorem cell13_arrivals :
    iter 135 10514886418 = 1 ∧ iter 276 94633977761 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10514886418 ↔ P 94633977761 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 10514886418 ≠ iter k 94633977761 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1114: u = 11427 + 1114*32768 = 36514979, B = 21032627986, arrivals 247/136. -/
theorem cell14_arrivals :
    iter 247 21032627986 = 1 ∧ iter 136 189293651873 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21032627986 ↔ P 189293651873 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 21032627986 ≠ iter k 189293651873 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1114: u = 27811 + 1114*131072 = 146042019, B = 84120203026, arrivals 157/138. -/
theorem cell16_arrivals :
    iter 157 84120203026 = 1 ∧ iter 138 757081827233 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84120203026 ↔ P 757081827233 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 84120203026 ≠ iter k 757081827233 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1114: u = 224419 + 1114*262144 = 292252835, B = 168337633042, arrivals 150/150. -/
theorem cell17_arrivals :
    iter 150 168337633042 = 1 ∧ iter 150 1515038697377 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168337633042 ↔ P 1515038697377 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 58, value 40082789. -/
theorem cell17_meet : iter 58 168337633042 = iter 58 1515038697377 := by
  decide +kernel
/-- Cell 18 at j = 1114: u = 93347 + 1114*524288 = 584150179, B = 336470503186, arrivals 124/197. -/
theorem cell18_arrivals :
    iter 124 336470503186 = 1 ∧ iter 197 3028234528673 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 336470503186 ↔ P 3028234528673 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 336470503186 ≠ iter k 3028234528673 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1114: u = 409824419 + 1114*452984832 = 505034927267, B = 290900118105874, arrivals 175/294. -/
theorem cell28_arrivals :
    iter 175 290900118105874 = 1 ∧ iter 294 2618101062952865 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290900118105874 ↔ P 2618101062952865 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 290900118105874 ≠ iter k 2618101062952865 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1114: [4, 7, 9, 13, 14, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 20544274 ≠ iter k 184898465 ∧
    iter k 164286226 ≠ iter k 1478576033 ∧
    iter k 657452818 ≠ iter k 5917075361 ∧
    iter k 10514886418 ≠ iter k 94633977761 ∧
    iter k 21032627986 ≠ iter k 189293651873 ∧
    iter k 84120203026 ≠ iter k 757081827233 ∧
    iter k 336470503186 ≠ iter k 3028234528673 ∧
    iter k 290900118105874 ≠ iter k 2618101062952865 :=
  ⟨cell4_never_meet k, cell7_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1114
