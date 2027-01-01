set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3820.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3820, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3820 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3820.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3820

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










/-- Cell 0 at j = 3820: u = 0 + 3820*2 = 7640, B = 4400722, arrivals 100/165. -/
theorem cell0_arrivals :
    iter 100 4400722 = 1 ∧ iter 165 39606497 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4400722 ↔ P 39606497 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4400722 ≠ iter k 39606497 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3820: u = 1 + 3820*4 = 15281, B = 8801938, arrivals 85/66. -/
theorem cell1_arrivals :
    iter 85 8801938 = 1 ∧ iter 66 79217441 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8801938 ↔ P 79217441 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8801938 ≠ iter k 79217441 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3820: u = 7 + 3820*8 = 30567, B = 17606674, arrivals 64/197. -/
theorem cell2_arrivals :
    iter 64 17606674 = 1 ∧ iter 197 158460065 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17606674 ↔ P 158460065 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17606674 ≠ iter k 158460065 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3820: u = 11 + 3820*16 = 61131, B = 35211538, arrivals 149/149. -/
theorem cell3_arrivals :
    iter 149 35211538 = 1 ∧ iter 149 316903841 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35211538 ↔ P 316903841 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 37, value 8039756. -/
theorem cell3_meet : iter 37 35211538 = iter 37 316903841 := by
  decide +kernel
/-- Cell 4 at j = 3820: u = 19 + 3820*32 = 122259, B = 70421266, arrivals 104/134. -/
theorem cell4_arrivals :
    iter 104 70421266 = 1 ∧ iter 134 633791393 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70421266 ↔ P 633791393 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 133, value 2. -/
theorem cell4_meet : iter 133 70421266 = iter 133 633791393 := by
  decide +kernel
/-- Cell 5 at j = 3820: u = 3 + 3820*64 = 244483, B = 140822290, arrivals 132/162. -/
theorem cell5_arrivals :
    iter 132 140822290 = 1 ∧ iter 162 1267400609 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140822290 ↔ P 1267400609 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 161, value 2. -/
theorem cell5_meet : iter 161 140822290 = iter 161 1267400609 := by
  decide +kernel
/-- Cell 6 at j = 3820: u = 99 + 3820*128 = 489059, B = 281698066, arrivals 90/90. -/
theorem cell6_arrivals :
    iter 90 281698066 = 1 ∧ iter 90 2535282593 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281698066 ↔ P 2535282593 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 35692670. -/
theorem cell6_meet : iter 22 281698066 = iter 22 2535282593 := by
  decide +kernel
/-- Cell 7 at j = 3820: u = 35 + 3820*256 = 977955, B = 563302162, arrivals 153/153. -/
theorem cell7_arrivals :
    iter 153 563302162 = 1 ∧ iter 153 5069719457 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 563302162 ↔ P 5069719457 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 56393822. -/
theorem cell7_meet : iter 16 563302162 = iter 16 5069719457 := by
  decide +kernel
/-- Cell 8 at j = 3820: u = 419 + 3820*512 = 1956259, B = 1126805266, arrivals 108/203. -/
theorem cell8_arrivals :
    iter 108 1126805266 = 1 ∧ iter 203 10141247393 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1126805266 ↔ P 10141247393 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1126805266 ≠ iter k 10141247393 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3820: u = 675 + 3820*1024 = 3912355, B = 2253516562, arrivals 109/166. -/
theorem cell9_arrivals :
    iter 109 2253516562 = 1 ∧ iter 166 20281649057 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2253516562 ↔ P 20281649057 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2253516562 ≠ iter k 20281649057 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3820: u = 163 + 3820*2048 = 7823523, B = 4506349330, arrivals 137/213. -/
theorem cell10_arrivals :
    iter 137 4506349330 = 1 ∧ iter 213 40557143969 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4506349330 ↔ P 40557143969 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 212, value 2. -/
theorem cell10_meet : iter 212 4506349330 = iter 212 40557143969 := by
  decide +kernel
/-- Cell 11 at j = 3820: u = 1187 + 3820*4096 = 15647907, B = 9013194514, arrivals 157/157. -/
theorem cell11_arrivals :
    iter 157 9013194514 = 1 ∧ iter 157 81118750625 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9013194514 ↔ P 81118750625 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 32, value 30111869. -/
theorem cell11_meet : iter 32 9013194514 = iter 32 81118750625 := by
  decide +kernel
/-- Cell 12 at j = 3820: u = 7331 + 3820*8192 = 31300771, B = 18029244178, arrivals 112/207. -/
theorem cell12_arrivals :
    iter 112 18029244178 = 1 ∧ iter 207 162263197601 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18029244178 ↔ P 162263197601 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18029244178 ≠ iter k 162263197601 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3820: u = 3235 + 3820*16384 = 62590115, B = 36051906322, arrivals 170/208. -/
theorem cell13_arrivals :
    iter 170 36051906322 = 1 ∧ iter 208 324467156897 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36051906322 ↔ P 324467156897 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 207, value 2. -/
theorem cell13_meet : iter 207 36051906322 = iter 207 324467156897 := by
  decide +kernel
/-- Cell 14 at j = 3820: u = 11427 + 3820*32768 = 125185187, B = 72106667794, arrivals 171/141. -/
theorem cell14_arrivals :
    iter 171 72106667794 = 1 ∧ iter 141 648960010145 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72106667794 ↔ P 648960010145 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 170, value 2. -/
theorem cell14_meet : iter 170 72106667794 = iter 170 648960010145 := by
  decide +kernel
/-- Cell 16 at j = 3820: u = 27811 + 3820*131072 = 500722851, B = 288416362258, arrivals 146/162. -/
theorem cell16_arrivals :
    iter 146 288416362258 = 1 ∧ iter 162 2595747260321 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288416362258 ↔ P 2595747260321 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 161, value 2. -/
theorem cell16_meet : iter 161 288416362258 = iter 161 2595747260321 := by
  decide +kernel
/-- Cell 17 at j = 3820: u = 224419 + 3820*262144 = 1001614499, B = 576929951506, arrivals 239/166. -/
theorem cell17_arrivals :
    iter 239 576929951506 = 1 ∧ iter 166 5192369563553 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 576929951506 ↔ P 5192369563553 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 576929951506 ≠ iter k 5192369563553 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3820: u = 93347 + 3820*524288 = 2002873507, B = 1153655140114, arrivals 145/175. -/
theorem cell18_arrivals :
    iter 145 1153655140114 = 1 ∧ iter 175 10382896261025 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1153655140114 ↔ P 10382896261025 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 174, value 2. -/
theorem cell18_meet : iter 174 1153655140114 = iter 174 10382896261025 := by
  decide +kernel
/-- Cell 28 at j = 3820: u = 409824419 + 3820*452984832 = 1730811882659, B = 996947644411666, arrivals 245/218. -/
theorem cell28_arrivals :
    iter 245 996947644411666 = 1 ∧ iter 218 8972528799704993 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 996947644411666 ↔ P 8972528799704993 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 996947644411666 ≠ iter k 8972528799704993 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3820: [0, 1, 2, 8, 9, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4400722 ≠ iter k 39606497 ∧
    iter k 8801938 ≠ iter k 79217441 ∧
    iter k 17606674 ≠ iter k 158460065 ∧
    iter k 1126805266 ≠ iter k 10141247393 ∧
    iter k 2253516562 ≠ iter k 20281649057 ∧
    iter k 18029244178 ≠ iter k 162263197601 ∧
    iter k 576929951506 ≠ iter k 5192369563553 ∧
    iter k 996947644411666 ≠ iter k 8972528799704993 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3820
