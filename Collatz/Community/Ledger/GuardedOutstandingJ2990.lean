set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2990.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2990, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2990 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2990.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2990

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










/-- Cell 0 at j = 2990: u = 0 + 2990*2 = 5980, B = 3444562, arrivals 79/79. -/
theorem cell0_arrivals :
    iter 79 3444562 = 1 ∧ iter 79 31001057 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3444562 ↔ P 31001057 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 27, value 1104752. -/
theorem cell0_meet : iter 27 3444562 = iter 27 31001057 := by
  decide +kernel
/-- Cell 1 at j = 2990: u = 1 + 2990*4 = 11961, B = 6889618, arrivals 118/118. -/
theorem cell1_arrivals :
    iter 118 6889618 = 1 ∧ iter 118 62006561 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6889618 ↔ P 62006561 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 55, value 1460. -/
theorem cell1_meet : iter 55 6889618 = iter 55 62006561 := by
  decide +kernel
/-- Cell 2 at j = 2990: u = 7 + 2990*8 = 23927, B = 13782034, arrivals 230/92. -/
theorem cell2_arrivals :
    iter 230 13782034 = 1 ∧ iter 92 124038305 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13782034 ↔ P 124038305 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 229, value 2. -/
theorem cell2_meet : iter 229 13782034 = iter 229 124038305 := by
  decide +kernel
/-- Cell 3 at j = 2990: u = 11 + 2990*16 = 47851, B = 27562258, arrivals 128/93. -/
theorem cell3_arrivals :
    iter 128 27562258 = 1 ∧ iter 93 248060321 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27562258 ↔ P 248060321 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 27562258 ≠ iter k 248060321 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2990: u = 19 + 2990*32 = 95699, B = 55122706, arrivals 75/110. -/
theorem cell4_arrivals :
    iter 75 55122706 = 1 ∧ iter 110 496104353 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55122706 ↔ P 496104353 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 55122706 ≠ iter k 496104353 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2990: u = 3 + 2990*64 = 191363, B = 110225170, arrivals 206/95. -/
theorem cell5_arrivals :
    iter 206 110225170 = 1 ∧ iter 95 992026529 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110225170 ↔ P 992026529 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 110225170 ≠ iter k 992026529 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2990: u = 99 + 2990*128 = 382819, B = 220503826, arrivals 96/96. -/
theorem cell6_arrivals :
    iter 96 220503826 = 1 ∧ iter 96 1984534433 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220503826 ↔ P 1984534433 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 65, value 99677. -/
theorem cell6_meet : iter 65 220503826 = iter 65 1984534433 := by
  decide +kernel
/-- Cell 7 at j = 2990: u = 35 + 2990*256 = 765475, B = 440913682, arrivals 124/124. -/
theorem cell7_arrivals :
    iter 124 440913682 = 1 ∧ iter 124 3968223137 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 440913682 ↔ P 3968223137 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 24, value 4655513. -/
theorem cell7_meet : iter 24 440913682 = iter 24 3968223137 := by
  decide +kernel
/-- Cell 8 at j = 2990: u = 419 + 2990*512 = 1531299, B = 882028306, arrivals 87/87. -/
theorem cell8_arrivals :
    iter 87 882028306 = 1 ∧ iter 87 7938254753 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 882028306 ↔ P 7938254753 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 99340229. -/
theorem cell8_meet : iter 19 882028306 = iter 19 7938254753 := by
  decide +kernel
/-- Cell 9 at j = 2990: u = 675 + 2990*1024 = 3062435, B = 1763962642, arrivals 153/115. -/
theorem cell9_arrivals :
    iter 153 1763962642 = 1 ∧ iter 115 15875663777 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1763962642 ↔ P 15875663777 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 152, value 2. -/
theorem cell9_meet : iter 152 1763962642 = iter 152 15875663777 := by
  decide +kernel
/-- Cell 10 at j = 2990: u = 163 + 2990*2048 = 6123683, B = 3527241490, arrivals 89/230. -/
theorem cell10_arrivals :
    iter 89 3527241490 = 1 ∧ iter 230 31745173409 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3527241490 ↔ P 31745173409 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3527241490 ≠ iter k 31745173409 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2990: u = 1187 + 2990*4096 = 12248227, B = 7054978834, arrivals 155/90. -/
theorem cell11_arrivals :
    iter 155 7054978834 = 1 ∧ iter 90 63494809505 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7054978834 ↔ P 63494809505 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7054978834 ≠ iter k 63494809505 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2990: u = 7331 + 2990*8192 = 24501411, B = 14112812818, arrivals 194/240. -/
theorem cell12_arrivals :
    iter 194 14112812818 = 1 ∧ iter 240 127015315361 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14112812818 ↔ P 127015315361 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 239, value 2. -/
theorem cell12_meet : iter 239 14112812818 = iter 239 127015315361 := by
  decide +kernel
/-- Cell 13 at j = 2990: u = 3235 + 2990*16384 = 48991395, B = 28219043602, arrivals 157/157. -/
theorem cell13_arrivals :
    iter 157 28219043602 = 1 ∧ iter 157 253971392417 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28219043602 ↔ P 253971392417 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 31, value 188552045. -/
theorem cell13_meet : iter 31 28219043602 = iter 31 253971392417 := by
  decide +kernel
/-- Cell 14 at j = 2990: u = 11427 + 2990*32768 = 97987747, B = 56440942354, arrivals 158/196. -/
theorem cell14_arrivals :
    iter 158 56440942354 = 1 ∧ iter 196 507968481185 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56440942354 ↔ P 507968481185 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 195, value 2. -/
theorem cell14_meet : iter 195 56440942354 = iter 195 507968481185 := by
  decide +kernel
/-- Cell 16 at j = 2990: u = 27811 + 2990*131072 = 391933091, B = 225753460498, arrivals 160/160. -/
theorem cell16_arrivals :
    iter 160 225753460498 = 1 ∧ iter 160 2031781144481 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225753460498 ↔ P 2031781144481 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 56, value 7963562. -/
theorem cell16_meet : iter 56 225753460498 = iter 56 2031781144481 := by
  decide +kernel
/-- Cell 17 at j = 2990: u = 224419 + 2990*262144 = 784034979, B = 451604147986, arrivals 142/199. -/
theorem cell17_arrivals :
    iter 142 451604147986 = 1 ∧ iter 199 4064437331873 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 451604147986 ↔ P 4064437331873 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 451604147986 ≠ iter k 4064437331873 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2990: u = 93347 + 2990*524288 = 1567714467, B = 903003533074, arrivals 200/227. -/
theorem cell18_arrivals :
    iter 200 903003533074 = 1 ∧ iter 227 8127031797665 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 903003533074 ↔ P 8127031797665 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 903003533074 ≠ iter k 8127031797665 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2990: u = 409824419 + 2990*452984832 = 1354834472099, B = 780384655929106, arrivals 354/354. -/
theorem cell28_arrivals :
    iter 354 780384655929106 = 1 ∧ iter 354 7023461903361953 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 780384655929106 ↔ P 7023461903361953 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 70, value 11023809149. -/
theorem cell28_meet : iter 70 780384655929106 = iter 70 7023461903361953 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2990: [3, 4, 5, 10, 11, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 27562258 ≠ iter k 248060321 ∧
    iter k 55122706 ≠ iter k 496104353 ∧
    iter k 110225170 ≠ iter k 992026529 ∧
    iter k 3527241490 ≠ iter k 31745173409 ∧
    iter k 7054978834 ≠ iter k 63494809505 ∧
    iter k 451604147986 ≠ iter k 4064437331873 ∧
    iter k 903003533074 ≠ iter k 8127031797665 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2990
