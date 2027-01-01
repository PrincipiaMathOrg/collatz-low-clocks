set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3874.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3874, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3874 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3874.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3874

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










/-- Cell 0 at j = 3874: u = 0 + 3874*2 = 7748, B = 4462930, arrivals 138/184. -/
theorem cell0_arrivals :
    iter 138 4462930 = 1 ∧ iter 184 40166369 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4462930 ↔ P 40166369 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 183, value 2. -/
theorem cell0_meet : iter 183 4462930 = iter 183 40166369 := by
  decide +kernel
/-- Cell 1 at j = 3874: u = 1 + 3874*4 = 15497, B = 8926354, arrivals 93/82. -/
theorem cell1_arrivals :
    iter 93 8926354 = 1 ∧ iter 82 80337185 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8926354 ↔ P 80337185 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8926354 ≠ iter k 80337185 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3874: u = 7 + 3874*8 = 30999, B = 17855506, arrivals 97/113. -/
theorem cell2_arrivals :
    iter 97 17855506 = 1 ∧ iter 113 160699553 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17855506 ↔ P 160699553 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 112, value 2. -/
theorem cell2_meet : iter 112 17855506 = iter 112 160699553 := by
  decide +kernel
/-- Cell 3 at j = 3874: u = 11 + 3874*16 = 61995, B = 35709202, arrivals 68/68. -/
theorem cell3_arrivals :
    iter 68 35709202 = 1 ∧ iter 68 321382817 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35709202 ↔ P 321382817 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 22, value 13573649. -/
theorem cell3_meet : iter 22 35709202 = iter 22 321382817 := by
  decide +kernel
/-- Cell 4 at j = 3874: u = 19 + 3874*32 = 123987, B = 71416594, arrivals 69/134. -/
theorem cell4_arrivals :
    iter 69 71416594 = 1 ∧ iter 134 642749345 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71416594 ↔ P 642749345 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 71416594 ≠ iter k 642749345 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3874: u = 3 + 3874*64 = 247939, B = 142812946, arrivals 143/143. -/
theorem cell5_arrivals :
    iter 143 142812946 = 1 ∧ iter 143 1285316513 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142812946 ↔ P 1285316513 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 12063449. -/
theorem cell5_meet : iter 21 142812946 = iter 21 1285316513 := by
  decide +kernel
/-- Cell 6 at j = 3874: u = 99 + 3874*128 = 495971, B = 285679378, arrivals 117/133. -/
theorem cell6_arrivals :
    iter 117 285679378 = 1 ∧ iter 133 2571114401 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285679378 ↔ P 2571114401 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 132, value 2. -/
theorem cell6_meet : iter 132 285679378 = iter 132 2571114401 := by
  decide +kernel
/-- Cell 7 at j = 3874: u = 35 + 3874*256 = 991779, B = 571264786, arrivals 191/191. -/
theorem cell7_arrivals :
    iter 191 571264786 = 1 ∧ iter 191 5141383073 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 571264786 ↔ P 5141383073 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 73, value 27236. -/
theorem cell7_meet : iter 73 571264786 = iter 73 5141383073 := by
  decide +kernel
/-- Cell 8 at j = 3874: u = 419 + 3874*512 = 1983907, B = 1142730514, arrivals 135/119. -/
theorem cell8_arrivals :
    iter 135 1142730514 = 1 ∧ iter 119 10284574625 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1142730514 ↔ P 10284574625 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 134, value 2. -/
theorem cell8_meet : iter 134 1142730514 = iter 134 10284574625 := by
  decide +kernel
/-- Cell 9 at j = 3874: u = 675 + 3874*1024 = 3967651, B = 2285367058, arrivals 139/139. -/
theorem cell9_arrivals :
    iter 139 2285367058 = 1 ∧ iter 139 20568303521 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2285367058 ↔ P 20568303521 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 52, value 34826723. -/
theorem cell9_meet : iter 52 2285367058 = iter 52 20568303521 := by
  decide +kernel
/-- Cell 10 at j = 3874: u = 163 + 3874*2048 = 7934115, B = 4570050322, arrivals 148/175. -/
theorem cell10_arrivals :
    iter 148 4570050322 = 1 ∧ iter 175 41130452897 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4570050322 ↔ P 41130452897 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4570050322 ≠ iter k 41130452897 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3874: u = 1187 + 3874*4096 = 15869091, B = 9140596498, arrivals 122/122. -/
theorem cell11_arrivals :
    iter 122 9140596498 = 1 ∧ iter 122 82265368481 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9140596498 ↔ P 82265368481 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 81, value 1703. -/
theorem cell11_meet : iter 81 9140596498 = iter 81 82265368481 := by
  decide +kernel
/-- Cell 12 at j = 3874: u = 7331 + 3874*8192 = 31743139, B = 18284048146, arrivals 204/242. -/
theorem cell12_arrivals :
    iter 204 18284048146 = 1 ∧ iter 242 164556433313 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18284048146 ↔ P 164556433313 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 241, value 2. -/
theorem cell12_meet : iter 241 18284048146 = iter 241 164556433313 := by
  decide +kernel
/-- Cell 13 at j = 3874: u = 3235 + 3874*16384 = 63474851, B = 36561514258, arrivals 151/151. -/
theorem cell13_arrivals :
    iter 151 36561514258 = 1 ∧ iter 151 329053628321 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36561514258 ↔ P 329053628321 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 91, value 182. -/
theorem cell13_meet : iter 91 36561514258 = iter 91 329053628321 := by
  decide +kernel
/-- Cell 14 at j = 3874: u = 11427 + 3874*32768 = 126954659, B = 73125883666, arrivals 141/141. -/
theorem cell14_arrivals :
    iter 141 73125883666 = 1 ∧ iter 141 658132952993 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73125883666 ↔ P 658132952993 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 38, value 103065635. -/
theorem cell14_meet : iter 38 73125883666 = iter 38 658132952993 := by
  decide +kernel
/-- Cell 16 at j = 3874: u = 27811 + 3874*131072 = 507800739, B = 292493225746, arrivals 143/143. -/
theorem cell16_arrivals :
    iter 143 292493225746 = 1 ∧ iter 143 2632439031713 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292493225746 ↔ P 2632439031713 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 977180456. -/
theorem cell16_meet : iter 32 292493225746 = iter 32 2632439031713 := by
  decide +kernel
/-- Cell 17 at j = 3874: u = 224419 + 3874*262144 = 1015770275, B = 585083678482, arrivals 128/209. -/
theorem cell17_arrivals :
    iter 128 585083678482 = 1 ∧ iter 209 5265753106337 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 585083678482 ↔ P 5265753106337 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 585083678482 ≠ iter k 5265753106337 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3874: u = 93347 + 3874*524288 = 2031185059, B = 1169962594066, arrivals 145/248. -/
theorem cell18_arrivals :
    iter 145 1169962594066 = 1 ∧ iter 248 10529663346593 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1169962594066 ↔ P 10529663346593 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1169962594066 ≠ iter k 10529663346593 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3874: u = 409824419 + 3874*452984832 = 1755273063587, B = 1011037284626194, arrivals 215/215. -/
theorem cell28_arrivals :
    iter 215 1011037284626194 = 1 ∧ iter 215 9099335561635745 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1011037284626194 ↔ P 9099335561635745 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 163, value 12782. -/
theorem cell28_meet : iter 163 1011037284626194 = iter 163 9099335561635745 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3874: [1, 4, 10, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8926354 ≠ iter k 80337185 ∧
    iter k 71416594 ≠ iter k 642749345 ∧
    iter k 4570050322 ≠ iter k 41130452897 ∧
    iter k 585083678482 ≠ iter k 5265753106337 ∧
    iter k 1169962594066 ≠ iter k 10529663346593 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell10_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3874
