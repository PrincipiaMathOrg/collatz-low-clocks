set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2631.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2631, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2631 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2631.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2631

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










/-- Cell 0 at j = 2631: u = 0 + 2631*2 = 5262, B = 3030994, arrivals 139/93. -/
theorem cell0_arrivals :
    iter 139 3030994 = 1 ∧ iter 93 27278945 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3030994 ↔ P 27278945 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 138, value 2. -/
theorem cell0_meet : iter 138 3030994 = iter 138 27278945 := by
  decide +kernel
/-- Cell 1 at j = 2631: u = 1 + 2631*4 = 10525, B = 6062482, arrivals 75/91. -/
theorem cell1_arrivals :
    iter 75 6062482 = 1 ∧ iter 91 54562337 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6062482 ↔ P 54562337 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 90, value 2. -/
theorem cell1_meet : iter 90 6062482 = iter 90 54562337 := by
  decide +kernel
/-- Cell 2 at j = 2631: u = 7 + 2631*8 = 21055, B = 12127762, arrivals 144/122. -/
theorem cell2_arrivals :
    iter 144 12127762 = 1 ∧ iter 122 109149857 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12127762 ↔ P 109149857 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 143, value 2. -/
theorem cell2_meet : iter 143 12127762 = iter 143 109149857 := by
  decide +kernel
/-- Cell 3 at j = 2631: u = 11 + 2631*16 = 42107, B = 24253714, arrivals 142/145. -/
theorem cell3_arrivals :
    iter 142 24253714 = 1 ∧ iter 145 218283425 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24253714 ↔ P 218283425 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24253714 ≠ iter k 218283425 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2631: u = 19 + 2631*32 = 84211, B = 48505618, arrivals 170/230. -/
theorem cell4_arrivals :
    iter 170 48505618 = 1 ∧ iter 230 436550561 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48505618 ↔ P 436550561 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 229, value 2. -/
theorem cell4_meet : iter 229 48505618 = iter 229 436550561 := by
  decide +kernel
/-- Cell 5 at j = 2631: u = 3 + 2631*64 = 168387, B = 96990994, arrivals 152/152. -/
theorem cell5_arrivals :
    iter 152 96990994 = 1 ∧ iter 152 872918945 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96990994 ↔ P 872918945 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 31, value 17497829. -/
theorem cell5_meet : iter 31 96990994 = iter 31 872918945 := by
  decide +kernel
/-- Cell 6 at j = 2631: u = 99 + 2631*128 = 336867, B = 194035474, arrivals 153/153. -/
theorem cell6_arrivals :
    iter 153 194035474 = 1 ∧ iter 153 1746319265 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194035474 ↔ P 1746319265 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 43, value 692246. -/
theorem cell6_meet : iter 43 194035474 = iter 43 1746319265 := by
  decide +kernel
/-- Cell 7 at j = 2631: u = 35 + 2631*256 = 673571, B = 387976978, arrivals 149/146. -/
theorem cell7_arrivals :
    iter 149 387976978 = 1 ∧ iter 146 3491792801 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 387976978 ↔ P 3491792801 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 387976978 ≠ iter k 3491792801 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2631: u = 419 + 2631*512 = 1347491, B = 776154898, arrivals 155/90. -/
theorem cell8_arrivals :
    iter 155 776154898 = 1 ∧ iter 90 6985394081 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 776154898 ↔ P 6985394081 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 776154898 ≠ iter k 6985394081 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2631: u = 675 + 2631*1024 = 2694819, B = 1552215826, arrivals 151/151. -/
theorem cell9_arrivals :
    iter 151 1552215826 = 1 ∧ iter 151 13969942433 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1552215826 ↔ P 13969942433 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 118, value 5348. -/
theorem cell9_meet : iter 118 1552215826 = iter 118 13969942433 := by
  decide +kernel
/-- Cell 10 at j = 2631: u = 163 + 2631*2048 = 5388451, B = 3103747858, arrivals 149/176. -/
theorem cell10_arrivals :
    iter 149 3103747858 = 1 ∧ iter 176 27933730721 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3103747858 ↔ P 27933730721 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3103747858 ≠ iter k 27933730721 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2631: u = 1187 + 2631*4096 = 10777763, B = 6207991570, arrivals 131/196. -/
theorem cell11_arrivals :
    iter 131 6207991570 = 1 ∧ iter 196 55871924129 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6207991570 ↔ P 55871924129 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6207991570 ≠ iter k 55871924129 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2631: u = 7331 + 2631*8192 = 21560483, B = 12418838290, arrivals 170/197. -/
theorem cell12_arrivals :
    iter 170 12418838290 = 1 ∧ iter 197 111769544609 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12418838290 ↔ P 111769544609 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12418838290 ≠ iter k 111769544609 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2631: u = 3235 + 2631*16384 = 43109539, B = 24831094546, arrivals 133/244. -/
theorem cell13_arrivals :
    iter 133 24831094546 = 1 ∧ iter 244 223479850913 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24831094546 ↔ P 223479850913 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24831094546 ≠ iter k 223479850913 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2631: u = 11427 + 2631*32768 = 86224035, B = 49665044242, arrivals 199/199. -/
theorem cell14_arrivals :
    iter 199 49665044242 = 1 ∧ iter 199 446985398177 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49665044242 ↔ P 446985398177 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 84, value 10406. -/
theorem cell14_meet : iter 84 49665044242 = iter 84 446985398177 := by
  decide +kernel
/-- Cell 16 at j = 2631: u = 27811 + 2631*131072 = 344878243, B = 198649868050, arrivals 136/136. -/
theorem cell16_arrivals :
    iter 136 198649868050 = 1 ∧ iter 136 1787848812449 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198649868050 ↔ P 1787848812449 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 995493665. -/
theorem cell16_meet : iter 33 198649868050 = iter 33 1787848812449 := by
  decide +kernel
/-- Cell 17 at j = 2631: u = 224419 + 2631*262144 = 689925283, B = 397396963090, arrivals 159/202. -/
theorem cell17_arrivals :
    iter 159 397396963090 = 1 ∧ iter 202 3576572667809 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 397396963090 ↔ P 3576572667809 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 397396963090 ≠ iter k 3576572667809 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2631: u = 93347 + 2631*524288 = 1379495075, B = 794589163282, arrivals 222/138. -/
theorem cell18_arrivals :
    iter 222 794589163282 = 1 ∧ iter 138 7151302469537 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 794589163282 ↔ P 7151302469537 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 221, value 2. -/
theorem cell18_meet : iter 221 794589163282 = iter 221 7151302469537 := by
  decide +kernel
/-- Cell 28 at j = 2631: u = 409824419 + 2631*452984832 = 1192212917411, B = 686714640428818, arrivals 181/208. -/
theorem cell28_arrivals :
    iter 181 686714640428818 = 1 ∧ iter 208 6180431763859361 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 686714640428818 ↔ P 6180431763859361 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 686714640428818 ≠ iter k 6180431763859361 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2631: [3, 7, 8, 10, 11, 12, 13, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 24253714 ≠ iter k 218283425 ∧
    iter k 387976978 ≠ iter k 3491792801 ∧
    iter k 776154898 ≠ iter k 6985394081 ∧
    iter k 3103747858 ≠ iter k 27933730721 ∧
    iter k 6207991570 ≠ iter k 55871924129 ∧
    iter k 12418838290 ≠ iter k 111769544609 ∧
    iter k 24831094546 ≠ iter k 223479850913 ∧
    iter k 397396963090 ≠ iter k 3576572667809 ∧
    iter k 686714640428818 ≠ iter k 6180431763859361 :=
  ⟨cell3_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2631
