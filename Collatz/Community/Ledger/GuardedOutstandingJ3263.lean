set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3263.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3263, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3263 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3263.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3263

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










/-- Cell 0 at j = 3263: u = 0 + 3263*2 = 6526, B = 3759058, arrivals 76/76. -/
theorem cell0_arrivals :
    iter 76 3759058 = 1 ∧ iter 76 33831521 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3759058 ↔ P 33831521 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 66, value 11. -/
theorem cell0_meet : iter 66 3759058 = iter 66 33831521 := by
  decide +kernel
/-- Cell 1 at j = 3263: u = 1 + 3263*4 = 13053, B = 7518610, arrivals 58/115. -/
theorem cell1_arrivals :
    iter 58 7518610 = 1 ∧ iter 115 67667489 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7518610 ↔ P 67667489 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7518610 ≠ iter k 67667489 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3263: u = 7 + 3263*8 = 26111, B = 15040018, arrivals 97/97. -/
theorem cell2_arrivals :
    iter 97 15040018 = 1 ∧ iter 97 135360161 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15040018 ↔ P 135360161 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 25, value 714620. -/
theorem cell2_meet : iter 25 15040018 = iter 25 135360161 := by
  decide +kernel
/-- Cell 3 at j = 3263: u = 11 + 3263*16 = 52219, B = 30078226, arrivals 98/79. -/
theorem cell3_arrivals :
    iter 98 30078226 = 1 ∧ iter 79 270704033 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30078226 ↔ P 270704033 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30078226 ≠ iter k 270704033 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3263: u = 19 + 3263*32 = 104435, B = 60154642, arrivals 107/126. -/
theorem cell4_arrivals :
    iter 107 60154642 = 1 ∧ iter 126 541391777 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60154642 ↔ P 541391777 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 60154642 ≠ iter k 541391777 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3263: u = 3 + 3263*64 = 208835, B = 120289042, arrivals 184/157. -/
theorem cell5_arrivals :
    iter 184 120289042 = 1 ∧ iter 157 1082601377 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120289042 ↔ P 1082601377 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 120289042 ≠ iter k 1082601377 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3263: u = 99 + 3263*128 = 417763, B = 240631570, arrivals 147/147. -/
theorem cell6_arrivals :
    iter 147 240631570 = 1 ∧ iter 147 2165684129 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240631570 ↔ P 2165684129 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 82, value 5447. -/
theorem cell6_meet : iter 82 240631570 = iter 82 2165684129 := by
  decide +kernel
/-- Cell 7 at j = 3263: u = 35 + 3263*256 = 835363, B = 481169170, arrivals 159/159. -/
theorem cell7_arrivals :
    iter 159 481169170 = 1 ∧ iter 159 4330522529 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 481169170 ↔ P 4330522529 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 108385310. -/
theorem cell7_meet : iter 18 481169170 = iter 18 4330522529 := by
  decide +kernel
/-- Cell 8 at j = 3263: u = 419 + 3263*512 = 1671075, B = 962539282, arrivals 103/149. -/
theorem cell8_arrivals :
    iter 103 962539282 = 1 ∧ iter 149 8662853537 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 962539282 ↔ P 8662853537 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 148, value 2. -/
theorem cell8_meet : iter 148 962539282 = iter 148 8662853537 := by
  decide +kernel
/-- Cell 9 at j = 3263: u = 675 + 3263*1024 = 3341987, B = 1924984594, arrivals 131/85. -/
theorem cell9_arrivals :
    iter 131 1924984594 = 1 ∧ iter 85 17324861345 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1924984594 ↔ P 17324861345 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 130, value 2. -/
theorem cell9_meet : iter 130 1924984594 = iter 130 17324861345 := by
  decide +kernel
/-- Cell 10 at j = 3263: u = 163 + 3263*2048 = 6682787, B = 3849285394, arrivals 181/197. -/
theorem cell10_arrivals :
    iter 181 3849285394 = 1 ∧ iter 197 34643568545 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3849285394 ↔ P 34643568545 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 196, value 2. -/
theorem cell10_meet : iter 196 3849285394 = iter 196 34643568545 := by
  decide +kernel
/-- Cell 11 at j = 3263: u = 1187 + 3263*4096 = 13366435, B = 7699066642, arrivals 152/152. -/
theorem cell11_arrivals :
    iter 152 7699066642 = 1 ∧ iter 152 69291599777 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7699066642 ↔ P 69291599777 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 58, value 67898. -/
theorem cell11_meet : iter 58 7699066642 = iter 58 69291599777 := by
  decide +kernel
/-- Cell 12 at j = 3263: u = 7331 + 3263*8192 = 26737827, B = 15400988434, arrivals 107/221. -/
theorem cell12_arrivals :
    iter 107 15400988434 = 1 ∧ iter 221 138608895905 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15400988434 ↔ P 138608895905 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 220, value 2. -/
theorem cell12_meet : iter 220 15400988434 = iter 220 138608895905 := by
  decide +kernel
/-- Cell 13 at j = 3263: u = 3235 + 3263*16384 = 53464227, B = 30795394834, arrivals 211/200. -/
theorem cell13_arrivals :
    iter 211 30795394834 = 1 ∧ iter 200 277158553505 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30795394834 ↔ P 277158553505 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 30795394834 ≠ iter k 277158553505 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3263: u = 11427 + 3263*32768 = 106933411, B = 61593644818, arrivals 166/201. -/
theorem cell14_arrivals :
    iter 166 61593644818 = 1 ∧ iter 201 554342803361 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61593644818 ↔ P 554342803361 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 61593644818 ≠ iter k 554342803361 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3263: u = 27811 + 3263*131072 = 427715747, B = 246364270354, arrivals 130/176. -/
theorem cell16_arrivals :
    iter 130 246364270354 = 1 ∧ iter 176 2217278433185 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246364270354 ↔ P 2217278433185 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 175, value 2. -/
theorem cell16_meet : iter 175 246364270354 = iter 175 2217278433185 := by
  decide +kernel
/-- Cell 17 at j = 3263: u = 224419 + 3263*262144 = 855600291, B = 492825767698, arrivals 158/158. -/
theorem cell17_arrivals :
    iter 158 492825767698 = 1 ∧ iter 158 4435431909281 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 492825767698 ↔ P 4435431909281 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 77, value 54389. -/
theorem cell17_meet : iter 77 492825767698 = iter 77 4435431909281 := by
  decide +kernel
/-- Cell 18 at j = 3263: u = 93347 + 3263*524288 = 1710845091, B = 985446772498, arrivals 132/300. -/
theorem cell18_arrivals :
    iter 132 985446772498 = 1 ∧ iter 300 8869020952481 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 985446772498 ↔ P 8869020952481 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 299, value 2. -/
theorem cell18_meet : iter 299 985446772498 = iter 299 8869020952481 := by
  decide +kernel
/-- Cell 28 at j = 3263: u = 409824419 + 3263*452984832 = 1478499331235, B = 851615614791442, arrivals 210/210. -/
theorem cell28_arrivals :
    iter 210 851615614791442 = 1 ∧ iter 210 7664540533122977 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 851615614791442 ↔ P 7664540533122977 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 165, value 2693. -/
theorem cell28_meet : iter 165 851615614791442 = iter 165 7664540533122977 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3263: [1, 3, 4, 5, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7518610 ≠ iter k 67667489 ∧
    iter k 30078226 ≠ iter k 270704033 ∧
    iter k 60154642 ≠ iter k 541391777 ∧
    iter k 120289042 ≠ iter k 1082601377 ∧
    iter k 30795394834 ≠ iter k 277158553505 ∧
    iter k 61593644818 ≠ iter k 554342803361 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3263
