set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3834.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3834, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3834 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3834.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3834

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










/-- Cell 0 at j = 3834: u = 0 + 3834*2 = 7668, B = 4416850, arrivals 65/100. -/
theorem cell0_arrivals :
    iter 65 4416850 = 1 ∧ iter 100 39751649 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4416850 ↔ P 39751649 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4416850 ≠ iter k 39751649 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3834: u = 1 + 3834*4 = 15337, B = 8834194, arrivals 185/185. -/
theorem cell1_arrivals :
    iter 185 8834194 = 1 ∧ iter 185 79507745 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8834194 ↔ P 79507745 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 19, value 994970. -/
theorem cell1_meet : iter 19 8834194 = iter 19 79507745 := by
  decide +kernel
/-- Cell 2 at j = 3834: u = 7 + 3834*8 = 30679, B = 17671186, arrivals 64/140. -/
theorem cell2_arrivals :
    iter 64 17671186 = 1 ∧ iter 140 159040673 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17671186 ↔ P 159040673 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 139, value 2. -/
theorem cell2_meet : iter 139 17671186 = iter 139 159040673 := by
  decide +kernel
/-- Cell 3 at j = 3834: u = 11 + 3834*16 = 61355, B = 35340562, arrivals 160/130. -/
theorem cell3_arrivals :
    iter 160 35340562 = 1 ∧ iter 130 318065057 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35340562 ↔ P 318065057 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 159, value 2. -/
theorem cell3_meet : iter 159 35340562 = iter 159 318065057 := by
  decide +kernel
/-- Cell 4 at j = 3834: u = 19 + 3834*32 = 122707, B = 70679314, arrivals 142/69. -/
theorem cell4_arrivals :
    iter 142 70679314 = 1 ∧ iter 69 636113825 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70679314 ↔ P 636113825 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 70679314 ≠ iter k 636113825 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3834: u = 3 + 3834*64 = 245379, B = 141338386, arrivals 105/132. -/
theorem cell5_arrivals :
    iter 105 141338386 = 1 ∧ iter 132 1272045473 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141338386 ↔ P 1272045473 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 141338386 ≠ iter k 1272045473 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3834: u = 99 + 3834*128 = 490851, B = 282730258, arrivals 133/133. -/
theorem cell6_arrivals :
    iter 133 282730258 = 1 ∧ iter 133 2544572321 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282730258 ↔ P 2544572321 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 96, value 7688. -/
theorem cell6_meet : iter 96 282730258 = iter 96 2544572321 := by
  decide +kernel
/-- Cell 7 at j = 3834: u = 35 + 3834*256 = 981539, B = 565366546, arrivals 107/107. -/
theorem cell7_arrivals :
    iter 107 565366546 = 1 ∧ iter 107 5088298913 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 565366546 ↔ P 5088298913 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 66, value 127784. -/
theorem cell7_meet : iter 66 565366546 = iter 66 5088298913 := by
  decide +kernel
/-- Cell 8 at j = 3834: u = 419 + 3834*512 = 1963427, B = 1130934034, arrivals 165/165. -/
theorem cell8_arrivals :
    iter 165 1130934034 = 1 ∧ iter 165 10178406305 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1130934034 ↔ P 10178406305 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 429886379. -/
theorem cell8_meet : iter 22 1130934034 = iter 22 10178406305 := by
  decide +kernel
/-- Cell 9 at j = 3834: u = 675 + 3834*1024 = 3926691, B = 2261774098, arrivals 166/166. -/
theorem cell9_arrivals :
    iter 166 2261774098 = 1 ∧ iter 166 20355966881 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2261774098 ↔ P 20355966881 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 42, value 48414815. -/
theorem cell9_meet : iter 42 2261774098 = iter 42 20355966881 := by
  decide +kernel
/-- Cell 10 at j = 3834: u = 163 + 3834*2048 = 7852195, B = 4522864402, arrivals 175/194. -/
theorem cell10_arrivals :
    iter 175 4522864402 = 1 ∧ iter 194 40705779617 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4522864402 ↔ P 40705779617 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4522864402 ≠ iter k 40705779617 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3834: u = 1187 + 3834*4096 = 15705251, B = 9046224658, arrivals 138/138. -/
theorem cell11_arrivals :
    iter 138 9046224658 = 1 ∧ iter 138 81416021921 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9046224658 ↔ P 81416021921 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 80592581. -/
theorem cell11_meet : iter 29 9046224658 = iter 29 81416021921 := by
  decide +kernel
/-- Cell 12 at j = 3834: u = 7331 + 3834*8192 = 31415459, B = 18095304466, arrivals 139/142. -/
theorem cell12_arrivals :
    iter 139 18095304466 = 1 ∧ iter 142 162857740193 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18095304466 ↔ P 162857740193 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18095304466 ≠ iter k 162857740193 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3834: u = 3235 + 3834*16384 = 62819491, B = 36184026898, arrivals 113/113. -/
theorem cell13_arrivals :
    iter 113 36184026898 = 1 ∧ iter 113 325656242081 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36184026898 ↔ P 325656242081 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 70, value 170381. -/
theorem cell13_meet : iter 70 36184026898 = iter 70 325656242081 := by
  decide +kernel
/-- Cell 14 at j = 3834: u = 11427 + 3834*32768 = 125643939, B = 72370908946, arrivals 141/217. -/
theorem cell14_arrivals :
    iter 141 72370908946 = 1 ∧ iter 217 651338180513 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72370908946 ↔ P 651338180513 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 216, value 2. -/
theorem cell14_meet : iter 216 72370908946 = iter 216 651338180513 := by
  decide +kernel
/-- Cell 16 at j = 3834: u = 27811 + 3834*131072 = 502557859, B = 289473326866, arrivals 162/143. -/
theorem cell16_arrivals :
    iter 162 289473326866 = 1 ∧ iter 143 2605259941793 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289473326866 ↔ P 2605259941793 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 289473326866 ≠ iter k 2605259941793 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3834: u = 224419 + 3834*262144 = 1005284515, B = 579043880722, arrivals 144/220. -/
theorem cell17_arrivals :
    iter 144 579043880722 = 1 ∧ iter 220 5211394926497 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 579043880722 ↔ P 5211394926497 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 219, value 2. -/
theorem cell17_meet : iter 219 579043880722 = iter 219 5211394926497 := by
  decide +kernel
/-- Cell 18 at j = 3834: u = 93347 + 3834*524288 = 2010213539, B = 1157882998546, arrivals 145/145. -/
theorem cell18_arrivals :
    iter 145 1157882998546 = 1 ∧ iter 145 10420946986913 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1157882998546 ↔ P 10420946986913 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 110, value 641. -/
theorem cell18_meet : iter 110 1157882998546 = iter 110 10420946986913 := by
  decide +kernel
/-- Cell 28 at j = 3834: u = 409824419 + 3834*452984832 = 1737153670307, B = 1000600514096914, arrivals 202/283. -/
theorem cell28_arrivals :
    iter 202 1000600514096914 = 1 ∧ iter 283 9005404626872225 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1000600514096914 ↔ P 9005404626872225 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1000600514096914 ≠ iter k 9005404626872225 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3834: [0, 4, 5, 10, 12, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4416850 ≠ iter k 39751649 ∧
    iter k 70679314 ≠ iter k 636113825 ∧
    iter k 141338386 ≠ iter k 1272045473 ∧
    iter k 4522864402 ≠ iter k 40705779617 ∧
    iter k 18095304466 ≠ iter k 162857740193 ∧
    iter k 289473326866 ≠ iter k 2605259941793 ∧
    iter k 1000600514096914 ≠ iter k 9005404626872225 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3834
