set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1626.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1626, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1626 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1626.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1626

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










/-- Cell 0 at j = 1626: u = 0 + 1626*2 = 3252, B = 1873234, arrivals 94/94. -/
theorem cell0_arrivals :
    iter 94 1873234 = 1 ∧ iter 94 16859105 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1873234 ↔ P 16859105 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 66, value 11432. -/
theorem cell0_meet : iter 66 1873234 = iter 66 16859105 := by
  decide +kernel
/-- Cell 1 at j = 1626: u = 1 + 1626*4 = 6505, B = 3746962, arrivals 95/76. -/
theorem cell1_arrivals :
    iter 95 3746962 = 1 ∧ iter 76 33722657 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3746962 ↔ P 33722657 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3746962 ≠ iter k 33722657 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1626: u = 7 + 1626*8 = 13015, B = 7496722, arrivals 88/80. -/
theorem cell2_arrivals :
    iter 88 7496722 = 1 ∧ iter 80 67470497 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7496722 ↔ P 67470497 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 87, value 2. -/
theorem cell2_meet : iter 87 7496722 = iter 87 67470497 := by
  decide +kernel
/-- Cell 3 at j = 1626: u = 11 + 1626*16 = 26027, B = 14991634, arrivals 200/208. -/
theorem cell3_arrivals :
    iter 200 14991634 = 1 ∧ iter 208 134924705 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14991634 ↔ P 134924705 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 207, value 2. -/
theorem cell3_meet : iter 207 14991634 = iter 207 134924705 := by
  decide +kernel
/-- Cell 4 at j = 1626: u = 19 + 1626*32 = 52051, B = 29981458, arrivals 79/79. -/
theorem cell4_arrivals :
    iter 79 29981458 = 1 ∧ iter 79 269833121 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29981458 ↔ P 269833121 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 54, value 4232. -/
theorem cell4_meet : iter 54 29981458 = iter 54 269833121 := by
  decide +kernel
/-- Cell 5 at j = 1626: u = 3 + 1626*64 = 104067, B = 59942674, arrivals 99/183. -/
theorem cell5_arrivals :
    iter 99 59942674 = 1 ∧ iter 183 539484065 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59942674 ↔ P 539484065 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 182, value 2. -/
theorem cell5_meet : iter 182 59942674 = iter 182 539484065 := by
  decide +kernel
/-- Cell 6 at j = 1626: u = 99 + 1626*128 = 208227, B = 119938834, arrivals 111/81. -/
theorem cell6_arrivals :
    iter 111 119938834 = 1 ∧ iter 81 1079449505 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119938834 ↔ P 1079449505 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 110, value 2. -/
theorem cell6_meet : iter 110 119938834 = iter 110 1079449505 := by
  decide +kernel
/-- Cell 7 at j = 1626: u = 35 + 1626*256 = 416291, B = 239783698, arrivals 112/112. -/
theorem cell7_arrivals :
    iter 112 239783698 = 1 ∧ iter 112 2158053281 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239783698 ↔ P 2158053281 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 83, value 911. -/
theorem cell7_meet : iter 83 239783698 = iter 83 2158053281 := by
  decide +kernel
/-- Cell 8 at j = 1626: u = 419 + 1626*512 = 832931, B = 479768338, arrivals 129/129. -/
theorem cell8_arrivals :
    iter 129 479768338 = 1 ∧ iter 129 4317915041 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 479768338 ↔ P 4317915041 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 273551600. -/
theorem cell8_meet : iter 23 479768338 = iter 23 4317915041 := by
  decide +kernel
/-- Cell 9 at j = 1626: u = 675 + 1626*1024 = 1665699, B = 959442706, arrivals 214/252. -/
theorem cell9_arrivals :
    iter 214 959442706 = 1 ∧ iter 252 8634984353 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 959442706 ↔ P 8634984353 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 251, value 2. -/
theorem cell9_meet : iter 251 959442706 = iter 251 8634984353 := by
  decide +kernel
/-- Cell 10 at j = 1626: u = 163 + 1626*2048 = 3330211, B = 1918201618, arrivals 99/188. -/
theorem cell10_arrivals :
    iter 99 1918201618 = 1 ∧ iter 188 17263814561 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1918201618 ↔ P 17263814561 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1918201618 ≠ iter k 17263814561 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1626: u = 1187 + 1626*4096 = 6661283, B = 3836899090, arrivals 135/116. -/
theorem cell11_arrivals :
    iter 135 3836899090 = 1 ∧ iter 116 34532091809 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3836899090 ↔ P 34532091809 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3836899090 ≠ iter k 34532091809 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1626: u = 7331 + 1626*8192 = 13327523, B = 7676653330, arrivals 190/133. -/
theorem cell12_arrivals :
    iter 190 7676653330 = 1 ∧ iter 133 69089879969 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7676653330 ↔ P 69089879969 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7676653330 ≠ iter k 69089879969 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1626: u = 3235 + 1626*16384 = 26643619, B = 15346724626, arrivals 186/218. -/
theorem cell13_arrivals :
    iter 186 15346724626 = 1 ∧ iter 218 138120521633 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15346724626 ↔ P 138120521633 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 217, value 2. -/
theorem cell13_meet : iter 217 15346724626 = iter 217 138120521633 := by
  decide +kernel
/-- Cell 14 at j = 1626: u = 11427 + 1626*32768 = 53292195, B = 30696304402, arrivals 230/165. -/
theorem cell14_arrivals :
    iter 230 30696304402 = 1 ∧ iter 165 276266739617 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30696304402 ↔ P 276266739617 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 30696304402 ≠ iter k 276266739617 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1626: u = 27811 + 1626*131072 = 213150883, B = 122774908690, arrivals 175/278. -/
theorem cell16_arrivals :
    iter 175 122774908690 = 1 ∧ iter 278 1104974178209 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122774908690 ↔ P 1104974178209 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 122774908690 ≠ iter k 1104974178209 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1626: u = 224419 + 1626*262144 = 426470563, B = 245647044370, arrivals 195/195. -/
theorem cell17_arrivals :
    iter 195 245647044370 = 1 ∧ iter 195 2210823399329 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245647044370 ↔ P 2210823399329 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 62, value 10967042. -/
theorem cell17_meet : iter 62 245647044370 = iter 62 2210823399329 := by
  decide +kernel
/-- Cell 18 at j = 1626: u = 93347 + 1626*524288 = 852585635, B = 491089325842, arrivals 169/158. -/
theorem cell18_arrivals :
    iter 169 491089325842 = 1 ∧ iter 158 4419803932577 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 491089325842 ↔ P 4419803932577 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 491089325842 ≠ iter k 4419803932577 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1626: u = 409824419 + 1626*452984832 = 736963161251, B = 424490780880658, arrivals 250/250. -/
theorem cell28_arrivals :
    iter 250 424490780880658 = 1 ∧ iter 250 3820417027925921 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 424490780880658 ↔ P 3820417027925921 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 73, value 2248653269. -/
theorem cell28_meet : iter 73 424490780880658 = iter 73 3820417027925921 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1626: [1, 10, 11, 12, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3746962 ≠ iter k 33722657 ∧
    iter k 1918201618 ≠ iter k 17263814561 ∧
    iter k 3836899090 ≠ iter k 34532091809 ∧
    iter k 7676653330 ≠ iter k 69089879969 ∧
    iter k 30696304402 ≠ iter k 276266739617 ∧
    iter k 122774908690 ≠ iter k 1104974178209 ∧
    iter k 491089325842 ≠ iter k 4419803932577 :=
  ⟨cell1_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1626
