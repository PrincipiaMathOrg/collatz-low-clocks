set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4060.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4060, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4060 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4060.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4060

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










/-- Cell 0 at j = 4060: u = 0 + 4060*2 = 8120, B = 4677202, arrivals 62/119. -/
theorem cell0_arrivals :
    iter 62 4677202 = 1 ∧ iter 119 42094817 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4677202 ↔ P 42094817 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4677202 ≠ iter k 42094817 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4060: u = 1 + 4060*4 = 16241, B = 9354898, arrivals 63/120. -/
theorem cell1_arrivals :
    iter 63 9354898 = 1 ∧ iter 120 84194081 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9354898 ↔ P 84194081 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9354898 ≠ iter k 84194081 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4060: u = 7 + 4060*8 = 32487, B = 18712594, arrivals 91/91. -/
theorem cell2_arrivals :
    iter 91 18712594 = 1 ∧ iter 91 168413345 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18712594 ↔ P 168413345 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 81, value 11. -/
theorem cell2_meet : iter 81 18712594 = iter 81 168413345 := by
  decide +kernel
/-- Cell 3 at j = 4060: u = 11 + 4060*16 = 64971, B = 37423378, arrivals 92/141. -/
theorem cell3_arrivals :
    iter 92 37423378 = 1 ∧ iter 141 336810401 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37423378 ↔ P 336810401 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37423378 ≠ iter k 336810401 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4060: u = 19 + 4060*32 = 129939, B = 74844946, arrivals 196/112. -/
theorem cell4_arrivals :
    iter 196 74844946 = 1 ∧ iter 112 673604513 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74844946 ↔ P 673604513 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 195, value 2. -/
theorem cell4_meet : iter 195 74844946 = iter 195 673604513 := by
  decide +kernel
/-- Cell 5 at j = 4060: u = 3 + 4060*64 = 259843, B = 149669650, arrivals 108/132. -/
theorem cell5_arrivals :
    iter 108 149669650 = 1 ∧ iter 132 1347026849 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149669650 ↔ P 1347026849 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 131, value 2. -/
theorem cell5_meet : iter 131 149669650 = iter 131 1347026849 := by
  decide +kernel
/-- Cell 6 at j = 4060: u = 99 + 4060*128 = 519779, B = 299392786, arrivals 125/109. -/
theorem cell6_arrivals :
    iter 125 299392786 = 1 ∧ iter 109 2694535073 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299392786 ↔ P 2694535073 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 124, value 2. -/
theorem cell6_meet : iter 124 299392786 = iter 124 2694535073 := by
  decide +kernel
/-- Cell 7 at j = 4060: u = 35 + 4060*256 = 1039395, B = 598691602, arrivals 199/199. -/
theorem cell7_arrivals :
    iter 199 598691602 = 1 ∧ iter 199 5388224417 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 598691602 ↔ P 5388224417 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 59936762. -/
theorem cell7_meet : iter 16 598691602 = iter 16 5388224417 := by
  decide +kernel
/-- Cell 8 at j = 4060: u = 419 + 4060*512 = 2079139, B = 1197584146, arrivals 127/127. -/
theorem cell8_arrivals :
    iter 127 1197584146 = 1 ∧ iter 127 10778257313 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1197584146 ↔ P 10778257313 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 98, value 911. -/
theorem cell8_meet : iter 98 1197584146 = iter 98 10778257313 := by
  decide +kernel
/-- Cell 9 at j = 4060: u = 675 + 4060*1024 = 4158115, B = 2395074322, arrivals 117/117. -/
theorem cell9_arrivals :
    iter 117 2395074322 = 1 ∧ iter 117 21555668897 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2395074322 ↔ P 21555668897 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 56900414. -/
theorem cell9_meet : iter 26 2395074322 = iter 26 21555668897 := by
  decide +kernel
/-- Cell 10 at j = 4060: u = 163 + 4060*2048 = 8315043, B = 4789464850, arrivals 137/202. -/
theorem cell10_arrivals :
    iter 137 4789464850 = 1 ∧ iter 202 43105183649 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4789464850 ↔ P 43105183649 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4789464850 ≠ iter k 43105183649 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4060: u = 1187 + 4060*4096 = 16630947, B = 9579425554, arrivals 203/203. -/
theorem cell11_arrivals :
    iter 203 9579425554 = 1 ∧ iter 203 86214829985 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9579425554 ↔ P 86214829985 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 110, value 3863. -/
theorem cell11_meet : iter 110 9579425554 = iter 110 86214829985 := by
  decide +kernel
/-- Cell 12 at j = 4060: u = 7331 + 4060*8192 = 33266851, B = 19161706258, arrivals 101/150. -/
theorem cell12_arrivals :
    iter 101 19161706258 = 1 ∧ iter 150 172455356321 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19161706258 ↔ P 172455356321 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19161706258 ≠ iter k 172455356321 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4060: u = 3235 + 4060*16384 = 66522275, B = 38316830482, arrivals 205/205. -/
theorem cell13_arrivals :
    iter 205 38316830482 = 1 ∧ iter 205 344851474337 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38316830482 ↔ P 344851474337 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 74, value 8220512. -/
theorem cell13_meet : iter 74 38316830482 = iter 74 344851474337 := by
  decide +kernel
/-- Cell 14 at j = 4060: u = 11427 + 4060*32768 = 133049507, B = 76636516114, arrivals 290/187. -/
theorem cell14_arrivals :
    iter 290 76636516114 = 1 ∧ iter 187 689728645025 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76636516114 ↔ P 689728645025 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 76636516114 ≠ iter k 689728645025 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4060: u = 27811 + 4060*131072 = 532180131, B = 306535755538, arrivals 135/219. -/
theorem cell16_arrivals :
    iter 135 306535755538 = 1 ∧ iter 219 2758821799841 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306535755538 ↔ P 2758821799841 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 218, value 2. -/
theorem cell16_meet : iter 218 306535755538 = iter 218 2758821799841 := by
  decide +kernel
/-- Cell 17 at j = 4060: u = 224419 + 4060*262144 = 1064529059, B = 613168738066, arrivals 136/209. -/
theorem cell17_arrivals :
    iter 136 613168738066 = 1 ∧ iter 209 5518518642593 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 613168738066 ↔ P 5518518642593 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 613168738066 ≠ iter k 5518518642593 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4060: u = 93347 + 4060*524288 = 2128702627, B = 1226132713234, arrivals 210/275. -/
theorem cell18_arrivals :
    iter 210 1226132713234 = 1 ∧ iter 275 11035194419105 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1226132713234 ↔ P 11035194419105 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1226132713234 ≠ iter k 11035194419105 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4060: u = 409824419 + 4060*452984832 = 1839528242339, B = 1059568267587346, arrivals 280/161. -/
theorem cell28_arrivals :
    iter 280 1059568267587346 = 1 ∧ iter 161 9536114408286113 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1059568267587346 ↔ P 9536114408286113 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1059568267587346 ≠ iter k 9536114408286113 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 4060: [0, 1, 3, 10, 12, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4677202 ≠ iter k 42094817 ∧
    iter k 9354898 ≠ iter k 84194081 ∧
    iter k 37423378 ≠ iter k 336810401 ∧
    iter k 4789464850 ≠ iter k 43105183649 ∧
    iter k 19161706258 ≠ iter k 172455356321 ∧
    iter k 76636516114 ≠ iter k 689728645025 ∧
    iter k 613168738066 ≠ iter k 5518518642593 ∧
    iter k 1226132713234 ≠ iter k 11035194419105 ∧
    iter k 1059568267587346 ≠ iter k 9536114408286113 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4060
