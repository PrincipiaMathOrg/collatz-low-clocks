set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1148.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1148, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1148 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1148.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1148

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










/-- Cell 0 at j = 1148: u = 0 + 1148*2 = 2296, B = 1322578, arrivals 206/114. -/
theorem cell0_arrivals :
    iter 206 1322578 = 1 ∧ iter 114 11903201 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1322578 ↔ P 11903201 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 205, value 2. -/
theorem cell0_meet : iter 205 1322578 = iter 205 11903201 := by
  decide +kernel
/-- Cell 1 at j = 1148: u = 1 + 1148*4 = 4593, B = 2645650, arrivals 112/99. -/
theorem cell1_arrivals :
    iter 112 2645650 = 1 ∧ iter 99 23810849 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2645650 ↔ P 23810849 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2645650 ≠ iter k 23810849 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1148: u = 7 + 1148*8 = 9191, B = 5294098, arrivals 113/189. -/
theorem cell2_arrivals :
    iter 113 5294098 = 1 ∧ iter 189 47646881 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5294098 ↔ P 47646881 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 188, value 2. -/
theorem cell2_meet : iter 188 5294098 = iter 188 47646881 := by
  decide +kernel
/-- Cell 3 at j = 1148: u = 11 + 1148*16 = 18379, B = 10586386, arrivals 117/136. -/
theorem cell3_arrivals :
    iter 117 10586386 = 1 ∧ iter 136 95277473 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10586386 ↔ P 95277473 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10586386 ≠ iter k 95277473 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1148: u = 19 + 1148*32 = 36755, B = 21170962, arrivals 172/115. -/
theorem cell4_arrivals :
    iter 172 21170962 = 1 ∧ iter 115 190538657 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21170962 ↔ P 190538657 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 21170962 ≠ iter k 190538657 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1148: u = 3 + 1148*64 = 73475, B = 42321682, arrivals 119/89. -/
theorem cell5_arrivals :
    iter 119 42321682 = 1 ∧ iter 89 380895137 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42321682 ↔ P 380895137 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 118, value 2. -/
theorem cell5_meet : iter 118 42321682 = iter 118 380895137 := by
  decide +kernel
/-- Cell 6 at j = 1148: u = 99 + 1148*128 = 147043, B = 84696850, arrivals 101/117. -/
theorem cell6_arrivals :
    iter 101 84696850 = 1 ∧ iter 117 762271649 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84696850 ↔ P 762271649 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 116, value 2. -/
theorem cell6_meet : iter 116 84696850 = iter 116 762271649 := by
  decide +kernel
/-- Cell 7 at j = 1148: u = 35 + 1148*256 = 293923, B = 169299730, arrivals 105/105. -/
theorem cell7_arrivals :
    iter 105 169299730 = 1 ∧ iter 105 1523697569 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169299730 ↔ P 1523697569 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 16949090. -/
theorem cell7_meet : iter 16 169299730 = iter 16 1523697569 := by
  decide +kernel
/-- Cell 8 at j = 1148: u = 419 + 1148*512 = 588195, B = 338800402, arrivals 149/176. -/
theorem cell8_arrivals :
    iter 149 338800402 = 1 ∧ iter 176 3049203617 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 338800402 ↔ P 3049203617 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 338800402 ≠ iter k 3049203617 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1148: u = 675 + 1148*1024 = 1176227, B = 677506834, arrivals 120/120. -/
theorem cell9_arrivals :
    iter 120 677506834 = 1 ∧ iter 120 6097561505 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 677506834 ↔ P 6097561505 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 42, value 537131. -/
theorem cell9_meet : iter 42 677506834 = iter 42 6097561505 := by
  decide +kernel
/-- Cell 10 at j = 1148: u = 163 + 1148*2048 = 2351267, B = 1354329874, arrivals 124/178. -/
theorem cell10_arrivals :
    iter 124 1354329874 = 1 ∧ iter 178 12188968865 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1354329874 ↔ P 12188968865 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 177, value 2. -/
theorem cell10_meet : iter 177 1354329874 = iter 177 12188968865 := by
  decide +kernel
/-- Cell 11 at j = 1148: u = 1187 + 1148*4096 = 4703395, B = 2709155602, arrivals 198/179. -/
theorem cell11_arrivals :
    iter 198 2709155602 = 1 ∧ iter 179 24382400417 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2709155602 ↔ P 24382400417 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2709155602 ≠ iter k 24382400417 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1148: u = 7331 + 1148*8192 = 9411747, B = 5421166354, arrivals 123/264. -/
theorem cell12_arrivals :
    iter 123 5421166354 = 1 ∧ iter 264 48790497185 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5421166354 ↔ P 48790497185 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5421166354 ≠ iter k 48790497185 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1148: u = 3235 + 1148*16384 = 18812067, B = 10835750674, arrivals 146/146. -/
theorem cell13_arrivals :
    iter 146 10835750674 = 1 ∧ iter 146 97521756065 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10835750674 ↔ P 97521756065 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 101, value 82844. -/
theorem cell13_meet : iter 101 10835750674 = iter 101 97521756065 := by
  decide +kernel
/-- Cell 14 at j = 1148: u = 11427 + 1148*32768 = 37629091, B = 21674356498, arrivals 82/147. -/
theorem cell14_arrivals :
    iter 82 21674356498 = 1 ∧ iter 147 195069208481 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21674356498 ↔ P 195069208481 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 21674356498 ≠ iter k 195069208481 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1148: u = 27811 + 1148*131072 = 150498467, B = 86687117074, arrivals 211/203. -/
theorem cell16_arrivals :
    iter 211 86687117074 = 1 ∧ iter 203 780184053665 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86687117074 ↔ P 780184053665 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 210, value 2. -/
theorem cell16_meet : iter 210 86687117074 = iter 210 780184053665 := by
  decide +kernel
/-- Cell 17 at j = 1148: u = 224419 + 1148*262144 = 301165731, B = 173471461138, arrivals 131/150. -/
theorem cell17_arrivals :
    iter 131 173471461138 = 1 ∧ iter 150 1561243150241 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173471461138 ↔ P 1561243150241 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 173471461138 ≠ iter k 1561243150241 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1148: u = 93347 + 1148*524288 = 601975971, B = 346738159378, arrivals 224/132. -/
theorem cell18_arrivals :
    iter 224 346738159378 = 1 ∧ iter 132 3120643434401 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 346738159378 ↔ P 3120643434401 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 223, value 2. -/
theorem cell18_meet : iter 223 346738159378 = iter 223 3120643434401 := by
  decide +kernel
/-- Cell 28 at j = 1148: u = 409824419 + 1148*452984832 = 520436411555, B = 299771373055762, arrivals 153/305. -/
theorem cell28_arrivals :
    iter 153 299771373055762 = 1 ∧ iter 305 2697942357501857 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299771373055762 ↔ P 2697942357501857 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 304, value 2. -/
theorem cell28_meet : iter 304 299771373055762 = iter 304 2697942357501857 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1148: [1, 3, 4, 8, 11, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2645650 ≠ iter k 23810849 ∧
    iter k 10586386 ≠ iter k 95277473 ∧
    iter k 21170962 ≠ iter k 190538657 ∧
    iter k 338800402 ≠ iter k 3049203617 ∧
    iter k 2709155602 ≠ iter k 24382400417 ∧
    iter k 5421166354 ≠ iter k 48790497185 ∧
    iter k 21674356498 ≠ iter k 195069208481 ∧
    iter k 173471461138 ≠ iter k 1561243150241 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1148
