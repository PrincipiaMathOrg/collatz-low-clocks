set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2565.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2565, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2565 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2565.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2565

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










/-- Cell 0 at j = 2565: u = 0 + 2565*2 = 5130, B = 2954962, arrivals 120/158. -/
theorem cell0_arrivals :
    iter 120 2954962 = 1 ∧ iter 158 26594657 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2954962 ↔ P 26594657 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 157, value 2. -/
theorem cell0_meet : iter 157 2954962 = iter 157 26594657 := by
  decide +kernel
/-- Cell 1 at j = 2565: u = 1 + 2565*4 = 10261, B = 5910418, arrivals 121/97. -/
theorem cell1_arrivals :
    iter 121 5910418 = 1 ∧ iter 97 53193761 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5910418 ↔ P 53193761 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 120, value 2. -/
theorem cell1_meet : iter 120 5910418 = iter 120 53193761 := by
  decide +kernel
/-- Cell 2 at j = 2565: u = 7 + 2565*8 = 20527, B = 11823634, arrivals 122/130. -/
theorem cell2_arrivals :
    iter 122 11823634 = 1 ∧ iter 130 106412705 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11823634 ↔ P 106412705 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 129, value 2. -/
theorem cell2_meet : iter 129 11823634 = iter 129 106412705 := by
  decide +kernel
/-- Cell 3 at j = 2565: u = 11 + 2565*16 = 41051, B = 23645458, arrivals 142/161. -/
theorem cell3_arrivals :
    iter 142 23645458 = 1 ∧ iter 161 212809121 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23645458 ↔ P 212809121 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23645458 ≠ iter k 212809121 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2565: u = 19 + 2565*32 = 82099, B = 47289106, arrivals 143/132. -/
theorem cell4_arrivals :
    iter 143 47289106 = 1 ∧ iter 132 425601953 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47289106 ↔ P 425601953 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 47289106 ≠ iter k 425601953 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2565: u = 3 + 2565*64 = 164163, B = 94557970, arrivals 101/144. -/
theorem cell5_arrivals :
    iter 101 94557970 = 1 ∧ iter 144 851021729 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94557970 ↔ P 851021729 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 94557970 ≠ iter k 851021729 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2565: u = 99 + 2565*128 = 328419, B = 189169426, arrivals 80/80. -/
theorem cell6_arrivals :
    iter 80 189169426 = 1 ∧ iter 80 1702524833 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189169426 ↔ P 1702524833 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 31, value 11375813. -/
theorem cell6_meet : iter 31 189169426 = iter 31 1702524833 := by
  decide +kernel
/-- Cell 7 at j = 2565: u = 35 + 2565*256 = 656675, B = 378244882, arrivals 203/127. -/
theorem cell7_arrivals :
    iter 203 378244882 = 1 ∧ iter 127 3404203937 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 378244882 ↔ P 3404203937 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 202, value 2. -/
theorem cell7_meet : iter 202 378244882 = iter 202 3404203937 := by
  decide +kernel
/-- Cell 8 at j = 2565: u = 419 + 2565*512 = 1313699, B = 756690706, arrivals 147/147. -/
theorem cell8_arrivals :
    iter 147 756690706 = 1 ∧ iter 147 6810216353 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 756690706 ↔ P 6810216353 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 36, value 1422002. -/
theorem cell8_meet : iter 36 756690706 = iter 36 6810216353 := by
  decide +kernel
/-- Cell 9 at j = 2565: u = 675 + 2565*1024 = 2627235, B = 1513287442, arrivals 175/189. -/
theorem cell9_arrivals :
    iter 175 1513287442 = 1 ∧ iter 189 13619586977 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1513287442 ↔ P 13619586977 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 188, value 2. -/
theorem cell9_meet : iter 188 1513287442 = iter 188 13619586977 := by
  decide +kernel
/-- Cell 10 at j = 2565: u = 163 + 2565*2048 = 5253283, B = 3025891090, arrivals 92/149. -/
theorem cell10_arrivals :
    iter 92 3025891090 = 1 ∧ iter 149 27233019809 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3025891090 ↔ P 27233019809 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3025891090 ≠ iter k 27233019809 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2565: u = 1187 + 2565*4096 = 10507427, B = 6052278034, arrivals 177/158. -/
theorem cell11_arrivals :
    iter 177 6052278034 = 1 ∧ iter 158 54470502305 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6052278034 ↔ P 54470502305 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6052278034 ≠ iter k 54470502305 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2565: u = 7331 + 2565*8192 = 21019811, B = 12107411218, arrivals 132/178. -/
theorem cell12_arrivals :
    iter 132 12107411218 = 1 ∧ iter 178 108966700961 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12107411218 ↔ P 108966700961 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 177, value 2. -/
theorem cell12_meet : iter 177 12107411218 = iter 177 108966700961 := by
  decide +kernel
/-- Cell 13 at j = 2565: u = 3235 + 2565*16384 = 42028195, B = 24208240402, arrivals 141/141. -/
theorem cell13_arrivals :
    iter 141 24208240402 = 1 ∧ iter 141 217874163617 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24208240402 ↔ P 217874163617 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 40, value 8529941. -/
theorem cell13_meet : iter 40 24208240402 = iter 40 217874163617 := by
  decide +kernel
/-- Cell 14 at j = 2565: u = 11427 + 2565*32768 = 84061347, B = 48419335954, arrivals 191/110. -/
theorem cell14_arrivals :
    iter 191 48419335954 = 1 ∧ iter 110 435774023585 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48419335954 ↔ P 435774023585 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 48419335954 ≠ iter k 435774023585 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2565: u = 27811 + 2565*131072 = 336227491, B = 193667034898, arrivals 112/193. -/
theorem cell16_arrivals :
    iter 112 193667034898 = 1 ∧ iter 193 1743003314081 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193667034898 ↔ P 1743003314081 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 193667034898 ≠ iter k 1743003314081 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2565: u = 224419 + 2565*262144 = 672623779, B = 387431296786, arrivals 156/148. -/
theorem cell17_arrivals :
    iter 156 387431296786 = 1 ∧ iter 148 3486881671073 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 387431296786 ↔ P 3486881671073 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 155, value 2. -/
theorem cell17_meet : iter 155 387431296786 = iter 155 3486881671073 := by
  decide +kernel
/-- Cell 18 at j = 2565: u = 93347 + 2565*524288 = 1344892067, B = 774657830674, arrivals 195/314. -/
theorem cell18_arrivals :
    iter 195 774657830674 = 1 ∧ iter 314 6971920476065 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 774657830674 ↔ P 6971920476065 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 774657830674 ≠ iter k 6971920476065 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2565: u = 409824419 + 2565*452984832 = 1162315918499, B = 669493969055506, arrivals 292/189. -/
theorem cell28_arrivals :
    iter 292 669493969055506 = 1 ∧ iter 189 6025445721499553 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 669493969055506 ↔ P 6025445721499553 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 669493969055506 ≠ iter k 6025445721499553 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2565: [3, 4, 5, 10, 11, 14, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 23645458 ≠ iter k 212809121 ∧
    iter k 47289106 ≠ iter k 425601953 ∧
    iter k 94557970 ≠ iter k 851021729 ∧
    iter k 3025891090 ≠ iter k 27233019809 ∧
    iter k 6052278034 ≠ iter k 54470502305 ∧
    iter k 48419335954 ≠ iter k 435774023585 ∧
    iter k 193667034898 ≠ iter k 1743003314081 ∧
    iter k 774657830674 ≠ iter k 6971920476065 ∧
    iter k 669493969055506 ≠ iter k 6025445721499553 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2565
