set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1061.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1061, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1061 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1061.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1061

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










/-- Cell 0 at j = 1061: u = 0 + 1061*2 = 2122, B = 1222354, arrivals 76/125. -/
theorem cell0_arrivals :
    iter 76 1222354 = 1 ∧ iter 125 11001185 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1222354 ↔ P 11001185 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1222354 ≠ iter k 11001185 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1061: u = 1 + 1061*4 = 4245, B = 2445202, arrivals 153/96. -/
theorem cell1_arrivals :
    iter 153 2445202 = 1 ∧ iter 96 22006817 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2445202 ↔ P 22006817 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2445202 ≠ iter k 22006817 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1061: u = 7 + 1061*8 = 8495, B = 4893202, arrivals 135/97. -/
theorem cell2_arrivals :
    iter 135 4893202 = 1 ∧ iter 97 44038817 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4893202 ↔ P 44038817 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 134, value 2. -/
theorem cell2_meet : iter 134 4893202 = iter 134 44038817 := by
  decide +kernel
/-- Cell 3 at j = 1061: u = 11 + 1061*16 = 16987, B = 9784594, arrivals 71/71. -/
theorem cell3_arrivals :
    iter 71 9784594 = 1 ∧ iter 71 88061345 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9784594 ↔ P 88061345 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 21, value 826508. -/
theorem cell3_meet : iter 21 9784594 = iter 21 88061345 := by
  decide +kernel
/-- Cell 4 at j = 1061: u = 19 + 1061*32 = 33971, B = 19567378, arrivals 137/148. -/
theorem cell4_arrivals :
    iter 137 19567378 = 1 ∧ iter 148 176106401 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19567378 ↔ P 176106401 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 19567378 ≠ iter k 176106401 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1061: u = 3 + 1061*64 = 67907, B = 39114514, arrivals 81/81. -/
theorem cell5_arrivals :
    iter 81 39114514 = 1 ∧ iter 81 352030625 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39114514 ↔ P 352030625 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 29, value 28226090. -/
theorem cell5_meet : iter 29 39114514 = iter 29 352030625 := by
  decide +kernel
/-- Cell 6 at j = 1061: u = 99 + 1061*128 = 135907, B = 78282514, arrivals 101/120. -/
theorem cell6_arrivals :
    iter 101 78282514 = 1 ∧ iter 120 704542625 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78282514 ↔ P 704542625 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 78282514 ≠ iter k 704542625 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1061: u = 35 + 1061*256 = 271651, B = 156471058, arrivals 148/148. -/
theorem cell7_arrivals :
    iter 148 156471058 = 1 ∧ iter 148 1408239521 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156471058 ↔ P 1408239521 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 91, value 45380. -/
theorem cell7_meet : iter 91 156471058 = iter 91 1408239521 := by
  decide +kernel
/-- Cell 8 at j = 1061: u = 419 + 1061*512 = 543651, B = 313143058, arrivals 122/141. -/
theorem cell8_arrivals :
    iter 122 313143058 = 1 ∧ iter 141 2818287521 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 313143058 ↔ P 2818287521 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 313143058 ≠ iter k 2818287521 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1061: u = 675 + 1061*1024 = 1087139, B = 626192146, arrivals 123/153. -/
theorem cell9_arrivals :
    iter 123 626192146 = 1 ∧ iter 153 5635729313 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 626192146 ↔ P 5635729313 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 152, value 2. -/
theorem cell9_meet : iter 152 626192146 = iter 152 5635729313 := by
  decide +kernel
/-- Cell 10 at j = 1061: u = 163 + 1061*2048 = 2173091, B = 1251700498, arrivals 208/208. -/
theorem cell10_arrivals :
    iter 208 1251700498 = 1 ∧ iter 208 11265304481 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1251700498 ↔ P 11265304481 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 193, value 38. -/
theorem cell10_meet : iter 193 1251700498 = iter 193 11265304481 := by
  decide +kernel
/-- Cell 11 at j = 1061: u = 1187 + 1061*4096 = 4347043, B = 2503896850, arrivals 125/125. -/
theorem cell11_arrivals :
    iter 125 2503896850 = 1 ∧ iter 125 22535071649 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2503896850 ↔ P 22535071649 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 60, value 149051. -/
theorem cell11_meet : iter 60 2503896850 = iter 60 22535071649 := by
  decide +kernel
/-- Cell 12 at j = 1061: u = 7331 + 1061*8192 = 8699043, B = 5010648850, arrivals 126/156. -/
theorem cell12_arrivals :
    iter 126 5010648850 = 1 ∧ iter 156 45095839649 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5010648850 ↔ P 45095839649 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 155, value 2. -/
theorem cell12_meet : iter 155 5010648850 = iter 155 45095839649 := by
  decide +kernel
/-- Cell 13 at j = 1061: u = 3235 + 1061*16384 = 17386659, B = 10014715666, arrivals 127/165. -/
theorem cell13_arrivals :
    iter 127 10014715666 = 1 ∧ iter 165 90132440993 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10014715666 ↔ P 90132440993 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 164, value 2. -/
theorem cell13_meet : iter 164 10014715666 = iter 164 90132440993 := by
  decide +kernel
/-- Cell 14 at j = 1061: u = 11427 + 1061*32768 = 34778275, B = 20032286482, arrivals 128/158. -/
theorem cell14_arrivals :
    iter 128 20032286482 = 1 ∧ iter 158 180290578337 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20032286482 ↔ P 180290578337 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 157, value 2. -/
theorem cell14_meet : iter 157 20032286482 = iter 157 180290578337 := by
  decide +kernel
/-- Cell 16 at j = 1061: u = 27811 + 1061*131072 = 139095203, B = 80118837010, arrivals 157/157. -/
theorem cell16_arrivals :
    iter 157 80118837010 = 1 ∧ iter 157 721069533089 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80118837010 ↔ P 721069533089 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 115, value 1010. -/
theorem cell16_meet : iter 115 80118837010 = iter 115 721069533089 := by
  decide +kernel
/-- Cell 17 at j = 1061: u = 224419 + 1061*262144 = 278359203, B = 160334901010, arrivals 131/215. -/
theorem cell17_arrivals :
    iter 131 160334901010 = 1 ∧ iter 215 1443014109089 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160334901010 ↔ P 1443014109089 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 214, value 2. -/
theorem cell17_meet : iter 214 160334901010 = iter 214 1443014109089 := by
  decide +kernel
/-- Cell 18 at j = 1061: u = 93347 + 1061*524288 = 556362915, B = 320465039122, arrivals 159/170. -/
theorem cell18_arrivals :
    iter 159 320465039122 = 1 ∧ iter 170 2884185352097 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 320465039122 ↔ P 2884185352097 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 320465039122 ≠ iter k 2884185352097 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1061: u = 409824419 + 1061*452984832 = 481026731171, B = 277071397154578, arrivals 140/297. -/
theorem cell28_arrivals :
    iter 140 277071397154578 = 1 ∧ iter 297 2493642574391201 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277071397154578 ↔ P 2493642574391201 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 277071397154578 ≠ iter k 2493642574391201 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1061: [0, 1, 4, 6, 8, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1222354 ≠ iter k 11001185 ∧
    iter k 2445202 ≠ iter k 22006817 ∧
    iter k 19567378 ≠ iter k 176106401 ∧
    iter k 78282514 ≠ iter k 704542625 ∧
    iter k 313143058 ≠ iter k 2818287521 ∧
    iter k 320465039122 ≠ iter k 2884185352097 ∧
    iter k 277071397154578 ≠ iter k 2493642574391201 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1061
