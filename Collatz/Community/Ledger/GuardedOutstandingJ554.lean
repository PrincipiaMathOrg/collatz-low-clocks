set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 554.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 554, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 554 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 554.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ554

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










/-- Cell 0 at j = 554: u = 0 + 554*2 = 1108, B = 638290, arrivals 151/75. -/
theorem cell0_arrivals :
    iter 151 638290 = 1 ∧ iter 75 5744609 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 638290 ↔ P 5744609 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 150, value 2. -/
theorem cell0_meet : iter 150 638290 = iter 150 5744609 := by
  decide +kernel
/-- Cell 1 at j = 554: u = 1 + 554*4 = 2217, B = 1277074, arrivals 114/141. -/
theorem cell1_arrivals :
    iter 114 1277074 = 1 ∧ iter 141 11493665 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1277074 ↔ P 11493665 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1277074 ≠ iter k 11493665 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 554: u = 7 + 554*8 = 4439, B = 2556946, arrivals 142/180. -/
theorem cell2_arrivals :
    iter 142 2556946 = 1 ∧ iter 180 23012513 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2556946 ↔ P 23012513 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 179, value 2. -/
theorem cell2_meet : iter 179 2556946 = iter 179 23012513 := by
  decide +kernel
/-- Cell 3 at j = 554: u = 11 + 554*16 = 8875, B = 5112082, arrivals 124/143. -/
theorem cell3_arrivals :
    iter 124 5112082 = 1 ∧ iter 143 46008737 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5112082 ↔ P 46008737 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5112082 ≠ iter k 46008737 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 554: u = 19 + 554*32 = 17747, B = 10222354, arrivals 60/90. -/
theorem cell4_arrivals :
    iter 60 10222354 = 1 ∧ iter 90 92001185 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10222354 ↔ P 92001185 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 89, value 2. -/
theorem cell4_meet : iter 89 10222354 = iter 89 92001185 := by
  decide +kernel
/-- Cell 5 at j = 554: u = 3 + 554*64 = 35459, B = 20424466, arrivals 88/118. -/
theorem cell5_arrivals :
    iter 88 20424466 = 1 ∧ iter 118 183820193 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20424466 ↔ P 183820193 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 117, value 2. -/
theorem cell5_meet : iter 117 20424466 = iter 117 183820193 := by
  decide +kernel
/-- Cell 6 at j = 554: u = 99 + 554*128 = 71011, B = 40902418, arrivals 146/146. -/
theorem cell6_arrivals :
    iter 146 40902418 = 1 ∧ iter 146 368121761 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40902418 ↔ P 368121761 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 3455039. -/
theorem cell6_meet : iter 21 40902418 = iter 21 368121761 := by
  decide +kernel
/-- Cell 7 at j = 554: u = 35 + 554*256 = 141859, B = 81710866, arrivals 147/90. -/
theorem cell7_arrivals :
    iter 147 81710866 = 1 ∧ iter 90 735397793 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81710866 ↔ P 735397793 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 81710866 ≠ iter k 735397793 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 554: u = 419 + 554*512 = 284067, B = 163622674, arrivals 91/91. -/
theorem cell8_arrivals :
    iter 91 163622674 = 1 ∧ iter 91 1472604065 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163622674 ↔ P 1472604065 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 41463758. -/
theorem cell8_meet : iter 21 163622674 = iter 21 1472604065 := by
  decide +kernel
/-- Cell 9 at j = 554: u = 675 + 554*1024 = 567971, B = 327151378, arrivals 130/130. -/
theorem cell9_arrivals :
    iter 130 327151378 = 1 ∧ iter 130 2944362401 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 327151378 ↔ P 2944362401 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 58, value 25967. -/
theorem cell9_meet : iter 58 327151378 = iter 58 2944362401 := by
  decide +kernel
/-- Cell 10 at j = 554: u = 163 + 554*2048 = 1134755, B = 653618962, arrivals 131/145. -/
theorem cell10_arrivals :
    iter 131 653618962 = 1 ∧ iter 145 5882570657 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 653618962 ↔ P 5882570657 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 144, value 2. -/
theorem cell10_meet : iter 144 653618962 = iter 144 5882570657 := by
  decide +kernel
/-- Cell 11 at j = 554: u = 1187 + 554*4096 = 2270371, B = 1307733778, arrivals 151/132. -/
theorem cell11_arrivals :
    iter 151 1307733778 = 1 ∧ iter 132 11769604001 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1307733778 ↔ P 11769604001 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1307733778 ≠ iter k 11769604001 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 554: u = 7331 + 554*8192 = 4545699, B = 2618322706, arrivals 95/190. -/
theorem cell12_arrivals :
    iter 95 2618322706 = 1 ∧ iter 190 23564904353 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2618322706 ↔ P 23564904353 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2618322706 ≠ iter k 23564904353 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 554: u = 3235 + 554*16384 = 9079971, B = 5230063378, arrivals 99/210. -/
theorem cell13_arrivals :
    iter 99 5230063378 = 1 ∧ iter 210 47070570401 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5230063378 ↔ P 47070570401 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5230063378 ≠ iter k 47070570401 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 554: u = 11427 + 554*32768 = 18164899, B = 10462981906, arrivals 149/173. -/
theorem cell14_arrivals :
    iter 149 10462981906 = 1 ∧ iter 173 94166837153 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10462981906 ↔ P 94166837153 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 172, value 2. -/
theorem cell14_meet : iter 172 10462981906 = iter 172 94166837153 := by
  decide +kernel
/-- Cell 16 at j = 554: u = 27811 + 554*131072 = 72641699, B = 41841618706, arrivals 102/129. -/
theorem cell16_arrivals :
    iter 102 41841618706 = 1 ∧ iter 129 376574568353 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41841618706 ↔ P 376574568353 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 41841618706 ≠ iter k 376574568353 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 554: u = 224419 + 554*262144 = 145452195, B = 83780464402, arrivals 103/176. -/
theorem cell17_arrivals :
    iter 103 83780464402 = 1 ∧ iter 176 754024179617 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83780464402 ↔ P 754024179617 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 83780464402 ≠ iter k 754024179617 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 554: u = 93347 + 554*524288 = 290548899, B = 167356165906, arrivals 261/261. -/
theorem cell18_arrivals :
    iter 261 167356165906 = 1 ∧ iter 261 1506205493153 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167356165906 ↔ P 1506205493153 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 117, value 384284. -/
theorem cell18_meet : iter 117 167356165906 = iter 117 1506205493153 := by
  decide +kernel
/-- Cell 28 at j = 554: u = 409824419 + 554*452984832 = 251363421347, B = 144785330695954, arrivals 228/190. -/
theorem cell28_arrivals :
    iter 228 144785330695954 = 1 ∧ iter 190 1303067976263585 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144785330695954 ↔ P 1303067976263585 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 227, value 2. -/
theorem cell28_meet : iter 227 144785330695954 = iter 227 1303067976263585 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 554: [1, 3, 7, 11, 12, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1277074 ≠ iter k 11493665 ∧
    iter k 5112082 ≠ iter k 46008737 ∧
    iter k 81710866 ≠ iter k 735397793 ∧
    iter k 1307733778 ≠ iter k 11769604001 ∧
    iter k 2618322706 ≠ iter k 23564904353 ∧
    iter k 5230063378 ≠ iter k 47070570401 ∧
    iter k 41841618706 ≠ iter k 376574568353 ∧
    iter k 83780464402 ≠ iter k 754024179617 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell7_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ554
