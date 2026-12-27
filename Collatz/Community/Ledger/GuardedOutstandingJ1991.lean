set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1991.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1991, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1991 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1991.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1991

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










/-- Cell 0 at j = 1991: u = 0 + 1991*2 = 3982, B = 2293714, arrivals 88/229. -/
theorem cell0_arrivals :
    iter 88 2293714 = 1 ∧ iter 229 20643425 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2293714 ↔ P 20643425 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2293714 ≠ iter k 20643425 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1991: u = 1 + 1991*4 = 7965, B = 4587922, arrivals 70/127. -/
theorem cell1_arrivals :
    iter 70 4587922 = 1 ∧ iter 127 41291297 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4587922 ↔ P 41291297 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4587922 ≠ iter k 41291297 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1991: u = 7 + 1991*8 = 15935, B = 9178642, arrivals 166/166. -/
theorem cell2_arrivals :
    iter 166 9178642 = 1 ∧ iter 166 82607777 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9178642 ↔ P 82607777 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 23, value 5233430. -/
theorem cell2_meet : iter 23 9178642 = iter 23 82607777 := by
  decide +kernel
/-- Cell 3 at j = 1991: u = 11 + 1991*16 = 31867, B = 18355474, arrivals 129/194. -/
theorem cell3_arrivals :
    iter 129 18355474 = 1 ∧ iter 194 165199265 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18355474 ↔ P 165199265 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18355474 ≠ iter k 165199265 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1991: u = 19 + 1991*32 = 63731, B = 36709138, arrivals 130/95. -/
theorem cell4_arrivals :
    iter 130 36709138 = 1 ∧ iter 95 330382241 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36709138 ↔ P 330382241 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 36709138 ≠ iter k 330382241 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1991: u = 3 + 1991*64 = 127427, B = 73398034, arrivals 61/85. -/
theorem cell5_arrivals :
    iter 61 73398034 = 1 ∧ iter 85 660582305 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73398034 ↔ P 660582305 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 84, value 2. -/
theorem cell5_meet : iter 84 73398034 = iter 84 660582305 := by
  decide +kernel
/-- Cell 6 at j = 1991: u = 99 + 1991*128 = 254947, B = 146849554, arrivals 151/132. -/
theorem cell6_arrivals :
    iter 151 146849554 = 1 ∧ iter 132 1321645985 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146849554 ↔ P 1321645985 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 146849554 ≠ iter k 1321645985 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1991: u = 35 + 1991*256 = 509731, B = 293605138, arrivals 98/98. -/
theorem cell7_arrivals :
    iter 98 293605138 = 1 ∧ iter 98 2642446241 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293605138 ↔ P 2642446241 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 27, value 3487628. -/
theorem cell7_meet : iter 27 293605138 = iter 27 2642446241 := by
  decide +kernel
/-- Cell 8 at j = 1991: u = 419 + 1991*512 = 1019811, B = 587411218, arrivals 96/96. -/
theorem cell8_arrivals :
    iter 96 587411218 = 1 ∧ iter 96 5286700961 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 587411218 ↔ P 5286700961 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 72, value 692. -/
theorem cell8_meet : iter 72 587411218 = iter 72 5286700961 := by
  decide +kernel
/-- Cell 9 at j = 1991: u = 675 + 1991*1024 = 2039459, B = 1174728466, arrivals 100/100. -/
theorem cell9_arrivals :
    iter 100 1174728466 = 1 ∧ iter 100 10572556193 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1174728466 ↔ P 10572556193 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 69, value 99569. -/
theorem cell9_meet : iter 69 1174728466 = iter 69 10572556193 := by
  decide +kernel
/-- Cell 10 at j = 1991: u = 163 + 1991*2048 = 4077731, B = 2348773138, arrivals 136/136. -/
theorem cell10_arrivals :
    iter 136 2348773138 = 1 ∧ iter 136 21138958241 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2348773138 ↔ P 21138958241 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 121, value 38. -/
theorem cell10_meet : iter 121 2348773138 = iter 121 21138958241 := by
  decide +kernel
/-- Cell 11 at j = 1991: u = 1187 + 1991*4096 = 8156323, B = 4698042130, arrivals 137/305. -/
theorem cell11_arrivals :
    iter 137 4698042130 = 1 ∧ iter 305 42282379169 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4698042130 ↔ P 42282379169 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 304, value 2. -/
theorem cell11_meet : iter 304 4698042130 = iter 304 42282379169 := by
  decide +kernel
/-- Cell 12 at j = 1991: u = 7331 + 1991*8192 = 16317603, B = 9398939410, arrivals 149/138. -/
theorem cell12_arrivals :
    iter 149 9398939410 = 1 ∧ iter 138 84590454689 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9398939410 ↔ P 84590454689 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9398939410 ≠ iter k 84590454689 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1991: u = 3235 + 1991*16384 = 32623779, B = 18791296786, arrivals 139/139. -/
theorem cell13_arrivals :
    iter 139 18791296786 = 1 ∧ iter 139 169121671073 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18791296786 ↔ P 169121671073 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 124, value 38. -/
theorem cell13_meet : iter 124 18791296786 = iter 124 169121671073 := by
  decide +kernel
/-- Cell 14 at j = 1991: u = 11427 + 1991*32768 = 65252515, B = 37585448722, arrivals 159/159. -/
theorem cell14_arrivals :
    iter 159 37585448722 = 1 ∧ iter 159 338269038497 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37585448722 ↔ P 338269038497 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 48, value 1396775. -/
theorem cell14_meet : iter 48 37585448722 = iter 48 338269038497 := by
  decide +kernel
/-- Cell 16 at j = 1991: u = 27811 + 1991*131072 = 260992163, B = 150331485970, arrivals 310/237. -/
theorem cell16_arrivals :
    iter 310 150331485970 = 1 ∧ iter 237 1352983373729 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150331485970 ↔ P 1352983373729 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 150331485970 ≠ iter k 1352983373729 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1991: u = 224419 + 1991*262144 = 522153123, B = 300760198930, arrivals 105/246. -/
theorem cell17_arrivals :
    iter 105 300760198930 = 1 ∧ iter 246 2706841790369 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300760198930 ↔ P 2706841790369 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 300760198930 ≠ iter k 2706841790369 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1991: u = 93347 + 1991*524288 = 1043950755, B = 601315634962, arrivals 163/201. -/
theorem cell18_arrivals :
    iter 163 601315634962 = 1 ∧ iter 201 5411840714657 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 601315634962 ↔ P 5411840714657 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 200, value 2. -/
theorem cell18_meet : iter 200 601315634962 = iter 200 5411840714657 := by
  decide +kernel
/-- Cell 28 at j = 1991: u = 409824419 + 1991*452984832 = 902302624931, B = 519726311960338, arrivals 252/233. -/
theorem cell28_arrivals :
    iter 252 519726311960338 = 1 ∧ iter 233 4677536807643041 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 519726311960338 ↔ P 4677536807643041 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 519726311960338 ≠ iter k 4677536807643041 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1991: [0, 1, 3, 4, 6, 12, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2293714 ≠ iter k 20643425 ∧
    iter k 4587922 ≠ iter k 41291297 ∧
    iter k 18355474 ≠ iter k 165199265 ∧
    iter k 36709138 ≠ iter k 330382241 ∧
    iter k 146849554 ≠ iter k 1321645985 ∧
    iter k 9398939410 ≠ iter k 84590454689 ∧
    iter k 150331485970 ≠ iter k 1352983373729 ∧
    iter k 300760198930 ≠ iter k 2706841790369 ∧
    iter k 519726311960338 ≠ iter k 4677536807643041 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1991
