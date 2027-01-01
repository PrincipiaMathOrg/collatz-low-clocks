set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2746.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2746, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2746 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2746.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2746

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










/-- Cell 0 at j = 2746: u = 0 + 2746*2 = 5492, B = 3163474, arrivals 74/139. -/
theorem cell0_arrivals :
    iter 74 3163474 = 1 ∧ iter 139 28471265 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3163474 ↔ P 28471265 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3163474 ≠ iter k 28471265 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2746: u = 1 + 2746*4 = 10985, B = 6327442, arrivals 175/72. -/
theorem cell1_arrivals :
    iter 175 6327442 = 1 ∧ iter 72 56946977 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6327442 ↔ P 56946977 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6327442 ≠ iter k 56946977 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2746: u = 7 + 2746*8 = 21975, B = 12657682, arrivals 84/214. -/
theorem cell2_arrivals :
    iter 84 12657682 = 1 ∧ iter 214 113919137 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12657682 ↔ P 113919137 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 213, value 2. -/
theorem cell2_meet : iter 213 12657682 = iter 213 113919137 := by
  decide +kernel
/-- Cell 3 at j = 2746: u = 11 + 2746*16 = 43947, B = 25313554, arrivals 139/215. -/
theorem cell3_arrivals :
    iter 139 25313554 = 1 ∧ iter 215 227821985 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25313554 ↔ P 227821985 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 214, value 2. -/
theorem cell3_meet : iter 214 25313554 = iter 214 227821985 := by
  decide +kernel
/-- Cell 4 at j = 2746: u = 19 + 2746*32 = 87891, B = 50625298, arrivals 105/216. -/
theorem cell4_arrivals :
    iter 105 50625298 = 1 ∧ iter 216 455627681 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50625298 ↔ P 455627681 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 50625298 ≠ iter k 455627681 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2746: u = 3 + 2746*64 = 175747, B = 101230354, arrivals 217/76. -/
theorem cell5_arrivals :
    iter 217 101230354 = 1 ∧ iter 76 911073185 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101230354 ↔ P 911073185 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 101230354 ≠ iter k 911073185 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2746: u = 99 + 2746*128 = 351587, B = 202514194, arrivals 123/123. -/
theorem cell6_arrivals :
    iter 123 202514194 = 1 ∧ iter 123 1822627745 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202514194 ↔ P 1822627745 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 69, value 17165. -/
theorem cell6_meet : iter 69 202514194 = iter 69 1822627745 := by
  decide +kernel
/-- Cell 7 at j = 2746: u = 35 + 2746*256 = 703011, B = 404934418, arrivals 124/124. -/
theorem cell7_arrivals :
    iter 124 404934418 = 1 ∧ iter 124 3644409761 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 404934418 ↔ P 3644409761 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 46, value 14627081. -/
theorem cell7_meet : iter 46 404934418 = iter 46 3644409761 := by
  decide +kernel
/-- Cell 8 at j = 2746: u = 419 + 2746*512 = 1406371, B = 810069778, arrivals 109/147. -/
theorem cell8_arrivals :
    iter 109 810069778 = 1 ∧ iter 147 7290628001 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 810069778 ↔ P 7290628001 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 146, value 2. -/
theorem cell8_meet : iter 146 810069778 = iter 146 7290628001 := by
  decide +kernel
/-- Cell 9 at j = 2746: u = 675 + 2746*1024 = 2812579, B = 1620045586, arrivals 145/164. -/
theorem cell9_arrivals :
    iter 145 1620045586 = 1 ∧ iter 164 14580410273 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1620045586 ↔ P 14580410273 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1620045586 ≠ iter k 14580410273 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2746: u = 163 + 2746*2048 = 5623971, B = 3239407378, arrivals 84/184. -/
theorem cell10_arrivals :
    iter 84 3239407378 = 1 ∧ iter 184 29154666401 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3239407378 ↔ P 29154666401 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 183, value 2. -/
theorem cell10_meet : iter 183 3239407378 = iter 183 29154666401 := by
  decide +kernel
/-- Cell 11 at j = 2746: u = 1187 + 2746*4096 = 11248803, B = 6479310610, arrivals 82/82. -/
theorem cell11_arrivals :
    iter 82 6479310610 = 1 ∧ iter 82 58313795489 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6479310610 ↔ P 58313795489 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 76965347. -/
theorem cell11_meet : iter 27 6479310610 = iter 27 58313795489 := by
  decide +kernel
/-- Cell 12 at j = 2746: u = 7331 + 2746*8192 = 22502563, B = 12961476370, arrivals 186/224. -/
theorem cell12_arrivals :
    iter 186 12961476370 = 1 ∧ iter 224 116653287329 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12961476370 ↔ P 116653287329 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 223, value 2. -/
theorem cell12_meet : iter 223 12961476370 = iter 223 116653287329 := by
  decide +kernel
/-- Cell 13 at j = 2746: u = 3235 + 2746*16384 = 44993699, B = 25916370706, arrivals 114/187. -/
theorem cell13_arrivals :
    iter 114 25916370706 = 1 ∧ iter 187 233247336353 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25916370706 ↔ P 233247336353 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25916370706 ≠ iter k 233247336353 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2746: u = 11427 + 2746*32768 = 89992355, B = 51835596562, arrivals 188/153. -/
theorem cell14_arrivals :
    iter 188 51835596562 = 1 ∧ iter 153 466520369057 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51835596562 ↔ P 466520369057 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 51835596562 ≠ iter k 466520369057 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2746: u = 27811 + 2746*131072 = 359951523, B = 207332077330, arrivals 133/190. -/
theorem cell16_arrivals :
    iter 133 207332077330 = 1 ∧ iter 190 1865988695969 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207332077330 ↔ P 1865988695969 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 207332077330 ≠ iter k 1865988695969 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2746: u = 224419 + 2746*262144 = 720071843, B = 414761381650, arrivals 191/210. -/
theorem cell17_arrivals :
    iter 191 414761381650 = 1 ∧ iter 210 3732852434849 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 414761381650 ↔ P 3732852434849 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 414761381650 ≠ iter k 3732852434849 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2746: u = 93347 + 2746*524288 = 1439788195, B = 829318000402, arrivals 192/135. -/
theorem cell18_arrivals :
    iter 192 829318000402 = 1 ∧ iter 135 7463862003617 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 829318000402 ↔ P 7463862003617 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 829318000402 ≠ iter k 7463862003617 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2746: u = 409824419 + 2746*452984832 = 1244306173091, B = 716720355700498, arrivals 197/208. -/
theorem cell28_arrivals :
    iter 197 716720355700498 = 1 ∧ iter 208 6450483201304481 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 716720355700498 ↔ P 6450483201304481 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 716720355700498 ≠ iter k 6450483201304481 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 2746: [0, 1, 4, 5, 9, 13, 14, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3163474 ≠ iter k 28471265 ∧
    iter k 6327442 ≠ iter k 56946977 ∧
    iter k 50625298 ≠ iter k 455627681 ∧
    iter k 101230354 ≠ iter k 911073185 ∧
    iter k 1620045586 ≠ iter k 14580410273 ∧
    iter k 25916370706 ≠ iter k 233247336353 ∧
    iter k 51835596562 ≠ iter k 466520369057 ∧
    iter k 207332077330 ≠ iter k 1865988695969 ∧
    iter k 414761381650 ≠ iter k 3732852434849 ∧
    iter k 829318000402 ≠ iter k 7463862003617 ∧
    iter k 716720355700498 ≠ iter k 6450483201304481 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2746
