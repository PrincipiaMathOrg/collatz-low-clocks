set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 475.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 475, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 475 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 475.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ475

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










/-- Cell 0 at j = 475: u = 0 + 475*2 = 950, B = 547282, arrivals 116/200. -/
theorem cell0_arrivals :
    iter 116 547282 = 1 ∧ iter 200 4925537 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 547282 ↔ P 4925537 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 199, value 2. -/
theorem cell0_meet : iter 199 547282 = iter 199 4925537 := by
  decide +kernel
/-- Cell 1 at j = 475: u = 1 + 475*4 = 1901, B = 1095058, arrivals 44/182. -/
theorem cell1_arrivals :
    iter 44 1095058 = 1 ∧ iter 182 9855521 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1095058 ↔ P 9855521 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 181, value 2. -/
theorem cell1_meet : iter 181 1095058 = iter 181 9855521 := by
  decide +kernel
/-- Cell 2 at j = 475: u = 7 + 475*8 = 3807, B = 2192914, arrivals 99/64. -/
theorem cell2_arrivals :
    iter 99 2192914 = 1 ∧ iter 64 19736225 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2192914 ↔ P 19736225 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2192914 ≠ iter k 19736225 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 475: u = 11 + 475*16 = 7611, B = 4384018, arrivals 62/146. -/
theorem cell3_arrivals :
    iter 62 4384018 = 1 ∧ iter 146 39456161 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4384018 ↔ P 39456161 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 145, value 2. -/
theorem cell3_meet : iter 145 4384018 = iter 145 39456161 := by
  decide +kernel
/-- Cell 4 at j = 475: u = 19 + 475*32 = 15219, B = 8766226, arrivals 120/131. -/
theorem cell4_arrivals :
    iter 120 8766226 = 1 ∧ iter 131 78896033 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8766226 ↔ P 78896033 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 8766226 ≠ iter k 78896033 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 475: u = 3 + 475*64 = 30403, B = 17512210, arrivals 159/205. -/
theorem cell5_arrivals :
    iter 159 17512210 = 1 ∧ iter 205 157609889 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17512210 ↔ P 157609889 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 204, value 2. -/
theorem cell5_meet : iter 204 17512210 = iter 204 157609889 := by
  decide +kernel
/-- Cell 6 at j = 475: u = 99 + 475*128 = 60899, B = 35077906, arrivals 133/122. -/
theorem cell6_arrivals :
    iter 133 35077906 = 1 ∧ iter 122 315701153 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35077906 ↔ P 315701153 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 35077906 ≠ iter k 315701153 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 475: u = 35 + 475*256 = 121635, B = 70061842, arrivals 118/118. -/
theorem cell7_arrivals :
    iter 118 70061842 = 1 ∧ iter 118 630556577 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70061842 ↔ P 630556577 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 22, value 79894937. -/
theorem cell7_meet : iter 22 70061842 = iter 22 630556577 := by
  decide +kernel
/-- Cell 8 at j = 475: u = 419 + 475*512 = 243619, B = 140324626, arrivals 162/119. -/
theorem cell8_arrivals :
    iter 162 140324626 = 1 ∧ iter 119 1262921633 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140324626 ↔ P 1262921633 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 140324626 ≠ iter k 1262921633 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 475: u = 675 + 475*1024 = 487075, B = 280555282, arrivals 136/209. -/
theorem cell9_arrivals :
    iter 136 280555282 = 1 ∧ iter 209 2524997537 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280555282 ↔ P 2524997537 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 280555282 ≠ iter k 2524997537 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 475: u = 163 + 475*2048 = 972963, B = 560426770, arrivals 137/118. -/
theorem cell10_arrivals :
    iter 137 560426770 = 1 ∧ iter 118 5043840929 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 560426770 ↔ P 5043840929 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 560426770 ≠ iter k 5043840929 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 475: u = 1187 + 475*4096 = 1946787, B = 1121349394, arrivals 138/192. -/
theorem cell11_arrivals :
    iter 138 1121349394 = 1 ∧ iter 192 10092144545 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1121349394 ↔ P 10092144545 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 191, value 2. -/
theorem cell11_meet : iter 191 1121349394 = iter 191 10092144545 := by
  decide +kernel
/-- Cell 12 at j = 475: u = 7331 + 475*8192 = 3898531, B = 2245553938, arrivals 174/177. -/
theorem cell12_arrivals :
    iter 174 2245553938 = 1 ∧ iter 177 20209985441 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2245553938 ↔ P 20209985441 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2245553938 ≠ iter k 20209985441 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 475: u = 3235 + 475*16384 = 7785635, B = 4484525842, arrivals 124/124. -/
theorem cell13_arrivals :
    iter 124 4484525842 = 1 ∧ iter 124 40360732577 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4484525842 ↔ P 40360732577 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 54, value 210926. -/
theorem cell13_meet : iter 54 4484525842 = iter 54 40360732577 := by
  decide +kernel
/-- Cell 14 at j = 475: u = 11427 + 475*32768 = 15576227, B = 8971906834, arrivals 111/206. -/
theorem cell14_arrivals :
    iter 111 8971906834 = 1 ∧ iter 206 80747161505 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8971906834 ↔ P 80747161505 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 8971906834 ≠ iter k 80747161505 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 475: u = 27811 + 475*131072 = 62287011, B = 35877318418, arrivals 159/159. -/
theorem cell16_arrivals :
    iter 159 35877318418 = 1 ∧ iter 159 322895865761 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35877318418 ↔ P 322895865761 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 71028911. -/
theorem cell16_meet : iter 28 35877318418 = iter 28 322895865761 := by
  decide +kernel
/-- Cell 17 at j = 475: u = 224419 + 475*262144 = 124742819, B = 71851863826, arrivals 179/171. -/
theorem cell17_arrivals :
    iter 179 71851863826 = 1 ∧ iter 171 646666774433 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71851863826 ↔ P 646666774433 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 178, value 2. -/
theorem cell17_meet : iter 178 71851863826 = iter 178 646666774433 := by
  decide +kernel
/-- Cell 18 at j = 475: u = 93347 + 475*524288 = 249130147, B = 143498964754, arrivals 129/129. -/
theorem cell18_arrivals :
    iter 129 143498964754 = 1 ∧ iter 129 1291490682785 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143498964754 ↔ P 1291490682785 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 46, value 2370134. -/
theorem cell18_meet : iter 46 143498964754 = iter 46 1291490682785 := by
  decide +kernel
/-- Cell 28 at j = 475: u = 409824419 + 475*452984832 = 215577619619, B = 124172708900626, arrivals 185/204. -/
theorem cell28_arrivals :
    iter 185 124172708900626 = 1 ∧ iter 204 1117554380105633 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124172708900626 ↔ P 1117554380105633 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 124172708900626 ≠ iter k 1117554380105633 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 475: [2, 4, 6, 8, 9, 10, 12, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2192914 ≠ iter k 19736225 ∧
    iter k 8766226 ≠ iter k 78896033 ∧
    iter k 35077906 ≠ iter k 315701153 ∧
    iter k 140324626 ≠ iter k 1262921633 ∧
    iter k 280555282 ≠ iter k 2524997537 ∧
    iter k 560426770 ≠ iter k 5043840929 ∧
    iter k 2245553938 ≠ iter k 20209985441 ∧
    iter k 8971906834 ≠ iter k 80747161505 ∧
    iter k 124172708900626 ≠ iter k 1117554380105633 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ475
