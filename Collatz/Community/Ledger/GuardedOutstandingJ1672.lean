set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1672.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1672, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1672 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1672.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1672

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










/-- Cell 0 at j = 1672: u = 0 + 1672*2 = 3344, B = 1926226, arrivals 262/167. -/
theorem cell0_arrivals :
    iter 262 1926226 = 1 ∧ iter 167 17336033 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1926226 ↔ P 17336033 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1926226 ≠ iter k 17336033 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1672: u = 1 + 1672*4 = 6689, B = 3852946, arrivals 103/141. -/
theorem cell1_arrivals :
    iter 103 3852946 = 1 ∧ iter 141 34676513 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3852946 ↔ P 34676513 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 140, value 2. -/
theorem cell1_meet : iter 140 3852946 = iter 140 34676513 := by
  decide +kernel
/-- Cell 2 at j = 1672: u = 7 + 1672*8 = 13383, B = 7708690, arrivals 77/161. -/
theorem cell2_arrivals :
    iter 77 7708690 = 1 ∧ iter 161 69378209 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7708690 ↔ P 69378209 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 160, value 2. -/
theorem cell2_meet : iter 160 7708690 = iter 160 69378209 := by
  decide +kernel
/-- Cell 3 at j = 1672: u = 11 + 1672*16 = 26763, B = 15415570, arrivals 227/105. -/
theorem cell3_arrivals :
    iter 227 15415570 = 1 ∧ iter 105 138740129 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15415570 ↔ P 138740129 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 226, value 2. -/
theorem cell3_meet : iter 226 15415570 = iter 226 138740129 := by
  decide +kernel
/-- Cell 4 at j = 1672: u = 19 + 1672*32 = 53523, B = 30829330, arrivals 87/87. -/
theorem cell4_arrivals :
    iter 87 30829330 = 1 ∧ iter 87 277463969 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30829330 ↔ P 277463969 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 31, value 205994. -/
theorem cell4_meet : iter 31 30829330 = iter 31 277463969 := by
  decide +kernel
/-- Cell 5 at j = 1672: u = 3 + 1672*64 = 107011, B = 61638418, arrivals 183/110. -/
theorem cell5_arrivals :
    iter 183 61638418 = 1 ∧ iter 110 554745761 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61638418 ↔ P 554745761 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 61638418 ≠ iter k 554745761 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1672: u = 99 + 1672*128 = 214115, B = 123330322, arrivals 108/57. -/
theorem cell6_arrivals :
    iter 108 123330322 = 1 ∧ iter 57 1109972897 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123330322 ↔ P 1109972897 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 123330322 ≠ iter k 1109972897 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1672: u = 35 + 1672*256 = 428067, B = 246566674, arrivals 185/185. -/
theorem cell7_arrivals :
    iter 185 246566674 = 1 ∧ iter 185 2219100065 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246566674 ↔ P 2219100065 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 24684509. -/
theorem cell7_meet : iter 16 246566674 = iter 16 2219100065 := by
  decide +kernel
/-- Cell 8 at j = 1672: u = 419 + 1672*512 = 856483, B = 493334290, arrivals 129/129. -/
theorem cell8_arrivals :
    iter 129 493334290 = 1 ∧ iter 129 4440008609 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 493334290 ↔ P 4440008609 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 37041851. -/
theorem cell8_meet : iter 18 493334290 = iter 18 4440008609 := by
  decide +kernel
/-- Cell 9 at j = 1672: u = 675 + 1672*1024 = 1712803, B = 986574610, arrivals 130/130. -/
theorem cell9_arrivals :
    iter 130 986574610 = 1 ∧ iter 130 8879171489 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 986574610 ↔ P 8879171489 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 20834057. -/
theorem cell9_meet : iter 23 986574610 = iter 23 8879171489 := by
  decide +kernel
/-- Cell 10 at j = 1672: u = 163 + 1672*2048 = 3424419, B = 1972465426, arrivals 93/215. -/
theorem cell10_arrivals :
    iter 93 1972465426 = 1 ∧ iter 215 17752188833 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1972465426 ↔ P 17752188833 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 214, value 2. -/
theorem cell10_meet : iter 214 1972465426 = iter 214 17752188833 := by
  decide +kernel
/-- Cell 11 at j = 1672: u = 1187 + 1672*4096 = 6849699, B = 3945426706, arrivals 113/151. -/
theorem cell11_arrivals :
    iter 113 3945426706 = 1 ∧ iter 151 35508840353 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3945426706 ↔ P 35508840353 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 150, value 2. -/
theorem cell11_meet : iter 150 3945426706 = iter 150 35508840353 := by
  decide +kernel
/-- Cell 12 at j = 1672: u = 7331 + 1672*8192 = 13704355, B = 7893708562, arrivals 95/171. -/
theorem cell12_arrivals :
    iter 95 7893708562 = 1 ∧ iter 171 71043377057 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7893708562 ↔ P 71043377057 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 170, value 2. -/
theorem cell12_meet : iter 170 7893708562 = iter 170 71043377057 := by
  decide +kernel
/-- Cell 13 at j = 1672: u = 3235 + 1672*16384 = 27397283, B = 15780835090, arrivals 145/164. -/
theorem cell13_arrivals :
    iter 145 15780835090 = 1 ∧ iter 164 142027515809 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15780835090 ↔ P 142027515809 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15780835090 ≠ iter k 142027515809 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1672: u = 11427 + 1672*32768 = 54799523, B = 31564525330, arrivals 165/165. -/
theorem cell14_arrivals :
    iter 165 31564525330 = 1 ∧ iter 165 284080727969 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31564525330 ↔ P 284080727969 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 32, value 316358480. -/
theorem cell14_meet : iter 32 31564525330 = iter 32 284080727969 := by
  decide +kernel
/-- Cell 16 at j = 1672: u = 27811 + 1672*131072 = 219180195, B = 126247792402, arrivals 221/251. -/
theorem cell16_arrivals :
    iter 221 126247792402 = 1 ∧ iter 251 1136230131617 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126247792402 ↔ P 1136230131617 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 250, value 2. -/
theorem cell16_meet : iter 250 126247792402 = iter 250 1136230131617 := by
  decide +kernel
/-- Cell 17 at j = 1672: u = 224419 + 1672*262144 = 438529187, B = 252592811794, arrivals 233/233. -/
theorem cell17_arrivals :
    iter 233 252592811794 = 1 ∧ iter 233 2273335306145 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252592811794 ↔ P 2273335306145 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 120, value 217505. -/
theorem cell17_meet : iter 120 252592811794 = iter 120 2273335306145 := by
  decide +kernel
/-- Cell 18 at j = 1672: u = 93347 + 1672*524288 = 876702883, B = 504980860690, arrivals 185/158. -/
theorem cell18_arrivals :
    iter 185 504980860690 = 1 ∧ iter 158 4544827746209 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 504980860690 ↔ P 4544827746209 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 504980860690 ≠ iter k 4544827746209 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1672: u = 409824419 + 1672*452984832 = 757800463523, B = 436493066989330, arrivals 239/144. -/
theorem cell28_arrivals :
    iter 239 436493066989330 = 1 ∧ iter 144 3928437602903969 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 436493066989330 ↔ P 3928437602903969 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 436493066989330 ≠ iter k 3928437602903969 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1672: [0, 5, 6, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1926226 ≠ iter k 17336033 ∧
    iter k 61638418 ≠ iter k 554745761 ∧
    iter k 123330322 ≠ iter k 1109972897 ∧
    iter k 15780835090 ≠ iter k 142027515809 ∧
    iter k 504980860690 ≠ iter k 4544827746209 ∧
    iter k 436493066989330 ≠ iter k 3928437602903969 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell6_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1672
