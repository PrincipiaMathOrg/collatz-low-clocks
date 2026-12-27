set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 165.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 165, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 165 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 165.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ165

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










/-- Cell 0 at j = 165: u = 0 + 165*2 = 330, B = 190162, arrivals 208/54. -/
theorem cell0_arrivals :
    iter 208 190162 = 1 ∧ iter 54 1711457 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190162 ↔ P 1711457 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 207, value 2. -/
theorem cell0_meet : iter 207 190162 = iter 207 1711457 := by
  decide +kernel
/-- Cell 1 at j = 165: u = 1 + 165*4 = 661, B = 380818, arrivals 71/71. -/
theorem cell1_arrivals :
    iter 71 380818 = 1 ∧ iter 71 3427361 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 380818 ↔ P 3427361 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 25, value 6032. -/
theorem cell1_meet : iter 25 380818 = iter 25 3427361 := by
  decide +kernel
/-- Cell 2 at j = 165: u = 7 + 165*8 = 1327, B = 764434, arrivals 126/153. -/
theorem cell2_arrivals :
    iter 126 764434 = 1 ∧ iter 153 6879905 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 764434 ↔ P 6879905 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 764434 ≠ iter k 6879905 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 165: u = 11 + 165*16 = 2651, B = 1527058, arrivals 89/146. -/
theorem cell3_arrivals :
    iter 89 1527058 = 1 ∧ iter 146 13743521 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1527058 ↔ P 13743521 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1527058 ≠ iter k 13743521 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 165: u = 19 + 165*32 = 5299, B = 3052306, arrivals 128/147. -/
theorem cell4_arrivals :
    iter 128 3052306 = 1 ∧ iter 147 27470753 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3052306 ↔ P 27470753 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 3052306 ≠ iter k 27470753 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 165: u = 3 + 165*64 = 10563, B = 6084370, arrivals 64/64. -/
theorem cell5_arrivals :
    iter 64 6084370 = 1 ∧ iter 64 54759329 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6084370 ↔ P 54759329 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 31, value 365888. -/
theorem cell5_meet : iter 31 6084370 = iter 31 54759329 := by
  decide +kernel
/-- Cell 6 at j = 165: u = 99 + 165*128 = 21219, B = 12222226, arrivals 141/141. -/
theorem cell6_arrivals :
    iter 141 12222226 = 1 ∧ iter 141 110000033 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12222226 ↔ P 110000033 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 1548623. -/
theorem cell6_meet : iter 22 12222226 = iter 22 110000033 := by
  decide +kernel
/-- Cell 7 at j = 165: u = 35 + 165*256 = 42275, B = 24350482, arrivals 188/150. -/
theorem cell7_arrivals :
    iter 188 24350482 = 1 ∧ iter 150 219154337 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24350482 ↔ P 219154337 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 187, value 2. -/
theorem cell7_meet : iter 187 24350482 = iter 187 219154337 := by
  decide +kernel
/-- Cell 8 at j = 165: u = 419 + 165*512 = 84899, B = 48901906, arrivals 132/78. -/
theorem cell8_arrivals :
    iter 132 48901906 = 1 ∧ iter 78 440117153 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48901906 ↔ P 440117153 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 131, value 2. -/
theorem cell8_meet : iter 131 48901906 = iter 131 440117153 := by
  decide +kernel
/-- Cell 9 at j = 165: u = 675 + 165*1024 = 169635, B = 97709842, arrivals 68/68. -/
theorem cell9_arrivals :
    iter 68 97709842 = 1 ∧ iter 68 879388577 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97709842 ↔ P 879388577 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 1160660. -/
theorem cell9_meet : iter 27 97709842 = iter 27 879388577 := by
  decide +kernel
/-- Cell 10 at j = 165: u = 163 + 165*2048 = 338083, B = 194735890, arrivals 180/118. -/
theorem cell10_arrivals :
    iter 180 194735890 = 1 ∧ iter 118 1752623009 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194735890 ↔ P 1752623009 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 179, value 2. -/
theorem cell10_meet : iter 179 194735890 = iter 179 1752623009 := by
  decide +kernel
/-- Cell 11 at j = 165: u = 1187 + 165*4096 = 677027, B = 389967634, arrivals 65/173. -/
theorem cell11_arrivals :
    iter 65 389967634 = 1 ∧ iter 173 3509708705 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 389967634 ↔ P 3509708705 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 172, value 2. -/
theorem cell11_meet : iter 172 389967634 = iter 172 3509708705 := by
  decide +kernel
/-- Cell 12 at j = 165: u = 7331 + 165*8192 = 1359011, B = 782790418, arrivals 136/136. -/
theorem cell12_arrivals :
    iter 136 782790418 = 1 ∧ iter 136 7045113761 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 782790418 ↔ P 7045113761 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 118, value 101. -/
theorem cell12_meet : iter 118 782790418 = iter 118 7045113761 := by
  decide +kernel
/-- Cell 13 at j = 165: u = 3235 + 165*16384 = 2706595, B = 1558998802, arrivals 156/102. -/
theorem cell13_arrivals :
    iter 156 1558998802 = 1 ∧ iter 102 14030989217 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1558998802 ↔ P 14030989217 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 155, value 2. -/
theorem cell13_meet : iter 155 1558998802 = iter 155 14030989217 := by
  decide +kernel
/-- Cell 14 at j = 165: u = 11427 + 165*32768 = 5418147, B = 3120852754, arrivals 157/157. -/
theorem cell14_arrivals :
    iter 157 3120852754 = 1 ∧ iter 157 28087674785 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3120852754 ↔ P 28087674785 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 34, value 23459285. -/
theorem cell14_meet : iter 34 3120852754 = iter 34 28087674785 := by
  decide +kernel
/-- Cell 16 at j = 165: u = 27811 + 165*131072 = 21654691, B = 12473102098, arrivals 70/186. -/
theorem cell16_arrivals :
    iter 70 12473102098 = 1 ∧ iter 186 112257918881 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12473102098 ↔ P 112257918881 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 185, value 2. -/
theorem cell16_meet : iter 185 12473102098 = iter 185 112257918881 := by
  decide +kernel
/-- Cell 17 at j = 165: u = 224419 + 165*262144 = 43478179, B = 25043431186, arrivals 141/217. -/
theorem cell17_arrivals :
    iter 141 25043431186 = 1 ∧ iter 217 225390880673 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25043431186 ↔ P 225390880673 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 216, value 2. -/
theorem cell17_meet : iter 216 25043431186 = iter 216 225390880673 := by
  decide +kernel
/-- Cell 18 at j = 165: u = 93347 + 165*524288 = 86600867, B = 49882099474, arrivals 126/188. -/
theorem cell18_arrivals :
    iter 126 49882099474 = 1 ∧ iter 188 448938895265 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49882099474 ↔ P 448938895265 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 187, value 2. -/
theorem cell18_meet : iter 187 49882099474 = iter 187 448938895265 := by
  decide +kernel
/-- Cell 28 at j = 165: u = 409824419 + 165*452984832 = 75152321699, B = 43287737298706, arrivals 150/166. -/
theorem cell28_arrivals :
    iter 150 43287737298706 = 1 ∧ iter 166 389589635688353 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43287737298706 ↔ P 389589635688353 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 165, value 2. -/
theorem cell28_meet : iter 165 43287737298706 = iter 165 389589635688353 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 165: [2, 3, 4]. -/
theorem never_meet_cells (k : Nat) :
    iter k 764434 ≠ iter k 6879905 ∧
    iter k 1527058 ≠ iter k 13743521 ∧
    iter k 3052306 ≠ iter k 27470753 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k⟩

end GuardedOutstandingJ165
