set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 234.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 234, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 234 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 234.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ234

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










/-- Cell 0 at j = 234: u = 0 + 234*2 = 468, B = 269650, arrivals 134/172. -/
theorem cell0_arrivals :
    iter 134 269650 = 1 ∧ iter 172 2426849 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269650 ↔ P 2426849 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 171, value 2. -/
theorem cell0_meet : iter 171 269650 = iter 171 2426849 := by
  decide +kernel
/-- Cell 1 at j = 234: u = 1 + 234*4 = 937, B = 539794, arrivals 62/154. -/
theorem cell1_arrivals :
    iter 62 539794 = 1 ∧ iter 154 4858145 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 539794 ↔ P 4858145 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 153, value 2. -/
theorem cell1_meet : iter 153 539794 = iter 153 4858145 := by
  decide +kernel
/-- Cell 2 at j = 234: u = 7 + 234*8 = 1879, B = 1082386, arrivals 136/98. -/
theorem cell2_arrivals :
    iter 136 1082386 = 1 ∧ iter 98 9741473 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1082386 ↔ P 9741473 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 135, value 2. -/
theorem cell2_meet : iter 135 1082386 = iter 135 9741473 := by
  decide +kernel
/-- Cell 3 at j = 234: u = 11 + 234*16 = 3755, B = 2162962, arrivals 110/83. -/
theorem cell3_arrivals :
    iter 110 2162962 = 1 ∧ iter 83 19466657 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2162962 ↔ P 19466657 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2162962 ≠ iter k 19466657 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 234: u = 19 + 234*32 = 7507, B = 4324114, arrivals 49/100. -/
theorem cell4_arrivals :
    iter 49 4324114 = 1 ∧ iter 100 38917025 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4324114 ↔ P 38917025 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 4324114 ≠ iter k 38917025 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 234: u = 3 + 234*64 = 14979, B = 8627986, arrivals 139/158. -/
theorem cell5_arrivals :
    iter 139 8627986 = 1 ∧ iter 158 77651873 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8627986 ↔ P 77651873 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 8627986 ≠ iter k 77651873 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 234: u = 99 + 234*128 = 30051, B = 17309458, arrivals 83/83. -/
theorem cell6_arrivals :
    iter 83 17309458 = 1 ∧ iter 83 155785121 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17309458 ↔ P 155785121 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 2193203. -/
theorem cell6_meet : iter 22 17309458 = iter 22 155785121 := by
  decide +kernel
/-- Cell 7 at j = 234: u = 35 + 234*256 = 59939, B = 34524946, arrivals 160/57. -/
theorem cell7_arrivals :
    iter 160 34524946 = 1 ∧ iter 57 310724513 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34524946 ↔ P 310724513 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 34524946 ≠ iter k 310724513 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 234: u = 419 + 234*512 = 120227, B = 69250834, arrivals 142/142. -/
theorem cell8_arrivals :
    iter 142 69250834 = 1 ∧ iter 142 623257505 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69250834 ↔ P 623257505 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 17548913. -/
theorem cell8_meet : iter 21 69250834 = iter 21 623257505 := by
  decide +kernel
/-- Cell 9 at j = 234: u = 675 + 234*1024 = 240291, B = 138407698, arrivals 227/143. -/
theorem cell9_arrivals :
    iter 227 138407698 = 1 ∧ iter 143 1245669281 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138407698 ↔ P 1245669281 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 226, value 2. -/
theorem cell9_meet : iter 226 138407698 = iter 226 1245669281 := by
  decide +kernel
/-- Cell 10 at j = 234: u = 163 + 234*2048 = 479395, B = 276131602, arrivals 87/125. -/
theorem cell10_arrivals :
    iter 87 276131602 = 1 ∧ iter 125 2485184417 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276131602 ↔ P 2485184417 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 124, value 2. -/
theorem cell10_meet : iter 124 276131602 = iter 124 2485184417 := by
  decide +kernel
/-- Cell 11 at j = 234: u = 1187 + 234*4096 = 959651, B = 552759058, arrivals 164/164. -/
theorem cell11_arrivals :
    iter 164 552759058 = 1 ∧ iter 164 4974831521 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 552759058 ↔ P 4974831521 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 66, value 41645. -/
theorem cell11_meet : iter 66 552759058 = iter 66 4974831521 := by
  decide +kernel
/-- Cell 12 at j = 234: u = 7331 + 234*8192 = 1924259, B = 1108373266, arrivals 89/127. -/
theorem cell12_arrivals :
    iter 89 1108373266 = 1 ∧ iter 127 9975359393 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1108373266 ↔ P 9975359393 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 126, value 2. -/
theorem cell12_meet : iter 126 1108373266 = iter 126 9975359393 := by
  decide +kernel
/-- Cell 13 at j = 234: u = 3235 + 234*16384 = 3837091, B = 2210164498, arrivals 147/158. -/
theorem cell13_arrivals :
    iter 147 2210164498 = 1 ∧ iter 158 19891480481 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2210164498 ↔ P 19891480481 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2210164498 ≠ iter k 19891480481 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 234: u = 11427 + 234*32768 = 7679139, B = 4423184146, arrivals 148/148. -/
theorem cell14_arrivals :
    iter 148 4423184146 = 1 ∧ iter 148 39808657313 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4423184146 ↔ P 39808657313 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 58, value 39008. -/
theorem cell14_meet : iter 58 4423184146 = iter 58 39808657313 := by
  decide +kernel
/-- Cell 16 at j = 234: u = 27811 + 234*131072 = 30698659, B = 17682427666, arrivals 150/169. -/
theorem cell16_arrivals :
    iter 150 17682427666 = 1 ∧ iter 169 159141848993 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17682427666 ↔ P 159141848993 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 17682427666 ≠ iter k 159141848993 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 234: u = 224419 + 234*262144 = 61566115, B = 35462082322, arrivals 94/132. -/
theorem cell17_arrivals :
    iter 94 35462082322 = 1 ∧ iter 132 319158740897 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35462082322 ↔ P 319158740897 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 131, value 2. -/
theorem cell17_meet : iter 131 35462082322 = iter 131 319158740897 := by
  decide +kernel
/-- Cell 18 at j = 234: u = 93347 + 234*524288 = 122776739, B = 70719401746, arrivals 263/147. -/
theorem cell18_arrivals :
    iter 263 70719401746 = 1 ∧ iter 147 636474615713 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70719401746 ↔ P 636474615713 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 262, value 2. -/
theorem cell18_meet : iter 262 70719401746 = iter 262 636474615713 := by
  decide +kernel
/-- Cell 28 at j = 234: u = 409824419 + 234*452984832 = 106408275107, B = 61291166461714, arrivals 214/214. -/
theorem cell28_arrivals :
    iter 214 61291166461714 = 1 ∧ iter 214 551620498155425 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61291166461714 ↔ P 551620498155425 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 104, value 175721987. -/
theorem cell28_meet : iter 104 61291166461714 = iter 104 551620498155425 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 234: [3, 4, 5, 7, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2162962 ≠ iter k 19466657 ∧
    iter k 4324114 ≠ iter k 38917025 ∧
    iter k 8627986 ≠ iter k 77651873 ∧
    iter k 34524946 ≠ iter k 310724513 ∧
    iter k 2210164498 ≠ iter k 19891480481 ∧
    iter k 17682427666 ≠ iter k 159141848993 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ234
