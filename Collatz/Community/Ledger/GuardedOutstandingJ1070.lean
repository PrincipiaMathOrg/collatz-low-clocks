set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1070.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1070, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1070 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1070.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1070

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










/-- Cell 0 at j = 1070: u = 0 + 1070*2 = 2140, B = 1232722, arrivals 106/106. -/
theorem cell0_arrivals :
    iter 106 1232722 = 1 ∧ iter 106 11094497 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1232722 ↔ P 11094497 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 45, value 1100. -/
theorem cell0_meet : iter 45 1232722 = iter 45 11094497 := by
  decide +kernel
/-- Cell 1 at j = 1070: u = 1 + 1070*4 = 4281, B = 2465938, arrivals 61/134. -/
theorem cell1_arrivals :
    iter 61 2465938 = 1 ∧ iter 134 22193441 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2465938 ↔ P 22193441 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2465938 ≠ iter k 22193441 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1070: u = 7 + 1070*8 = 8567, B = 4934674, arrivals 135/135. -/
theorem cell2_arrivals :
    iter 135 4934674 = 1 ∧ iter 135 44412065 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4934674 ↔ P 44412065 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 52, value 929. -/
theorem cell2_meet : iter 52 4934674 = iter 52 44412065 := by
  decide +kernel
/-- Cell 3 at j = 1070: u = 11 + 1070*16 = 17131, B = 9867538, arrivals 144/112. -/
theorem cell3_arrivals :
    iter 144 9867538 = 1 ∧ iter 112 88807841 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9867538 ↔ P 88807841 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 143, value 2. -/
theorem cell3_meet : iter 143 9867538 = iter 143 88807841 := by
  decide +kernel
/-- Cell 4 at j = 1070: u = 19 + 1070*32 = 34259, B = 19733266, arrivals 80/137. -/
theorem cell4_arrivals :
    iter 80 19733266 = 1 ∧ iter 137 177599393 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19733266 ↔ P 177599393 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 19733266 ≠ iter k 177599393 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1070: u = 3 + 1070*64 = 68483, B = 39446290, arrivals 130/130. -/
theorem cell5_arrivals :
    iter 130 39446290 = 1 ∧ iter 130 355016609 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39446290 ↔ P 355016609 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 26, value 8434226. -/
theorem cell5_meet : iter 26 39446290 = iter 26 355016609 := by
  decide +kernel
/-- Cell 6 at j = 1070: u = 99 + 1070*128 = 137059, B = 78946066, arrivals 66/115. -/
theorem cell6_arrivals :
    iter 66 78946066 = 1 ∧ iter 115 710514593 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78946066 ↔ P 710514593 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 78946066 ≠ iter k 710514593 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1070: u = 35 + 1070*256 = 273955, B = 157798162, arrivals 105/75. -/
theorem cell7_arrivals :
    iter 105 157798162 = 1 ∧ iter 75 1420183457 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157798162 ↔ P 1420183457 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 104, value 2. -/
theorem cell7_meet : iter 104 157798162 = iter 104 1420183457 := by
  decide +kernel
/-- Cell 8 at j = 1070: u = 419 + 1070*512 = 548259, B = 315797266, arrivals 252/252. -/
theorem cell8_arrivals :
    iter 252 315797266 = 1 ∧ iter 252 2842175393 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315797266 ↔ P 2842175393 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 35567309. -/
theorem cell8_meet : iter 19 315797266 = iter 19 2842175393 := by
  decide +kernel
/-- Cell 9 at j = 1070: u = 675 + 1070*1024 = 1096355, B = 631500562, arrivals 107/142. -/
theorem cell9_arrivals :
    iter 107 631500562 = 1 ∧ iter 142 5683505057 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 631500562 ↔ P 5683505057 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 631500562 ≠ iter k 5683505057 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1070: u = 163 + 1070*2048 = 2191523, B = 1262317330, arrivals 70/173. -/
theorem cell10_arrivals :
    iter 70 1262317330 = 1 ∧ iter 173 11360855969 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1262317330 ↔ P 11360855969 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1262317330 ≠ iter k 11360855969 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1070: u = 1187 + 1070*4096 = 4383907, B = 2525130514, arrivals 136/152. -/
theorem cell11_arrivals :
    iter 136 2525130514 = 1 ∧ iter 152 22726174625 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2525130514 ↔ P 22726174625 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 151, value 2. -/
theorem cell11_meet : iter 151 2525130514 = iter 151 22726174625 := by
  decide +kernel
/-- Cell 12 at j = 1070: u = 7331 + 1070*8192 = 8772771, B = 5053116178, arrivals 145/175. -/
theorem cell12_arrivals :
    iter 145 5053116178 = 1 ∧ iter 175 45478045601 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5053116178 ↔ P 45478045601 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 174, value 2. -/
theorem cell12_meet : iter 174 5053116178 = iter 174 45478045601 := by
  decide +kernel
/-- Cell 13 at j = 1070: u = 3235 + 1070*16384 = 17534115, B = 10099650322, arrivals 138/108. -/
theorem cell13_arrivals :
    iter 138 10099650322 = 1 ∧ iter 108 90896852897 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10099650322 ↔ P 90896852897 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 137, value 2. -/
theorem cell13_meet : iter 137 10099650322 = iter 137 90896852897 := by
  decide +kernel
/-- Cell 14 at j = 1070: u = 11427 + 1070*32768 = 35073187, B = 20202155794, arrivals 123/109. -/
theorem cell14_arrivals :
    iter 123 20202155794 = 1 ∧ iter 109 181819402145 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20202155794 ↔ P 181819402145 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 122, value 2. -/
theorem cell14_meet : iter 122 20202155794 = iter 122 181819402145 := by
  decide +kernel
/-- Cell 16 at j = 1070: u = 27811 + 1070*131072 = 140274851, B = 80798314258, arrivals 114/114. -/
theorem cell16_arrivals :
    iter 114 80798314258 = 1 ∧ iter 114 727184828321 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80798314258 ↔ P 727184828321 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 57, value 4275299. -/
theorem cell16_meet : iter 57 80798314258 = iter 57 727184828321 := by
  decide +kernel
/-- Cell 17 at j = 1070: u = 224419 + 1070*262144 = 280718499, B = 161693855506, arrivals 150/177. -/
theorem cell17_arrivals :
    iter 150 161693855506 = 1 ∧ iter 177 1455244699553 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161693855506 ↔ P 1455244699553 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 161693855506 ≠ iter k 1455244699553 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1070: u = 93347 + 1070*524288 = 561081507, B = 323182948114, arrivals 143/197. -/
theorem cell18_arrivals :
    iter 143 323182948114 = 1 ∧ iter 197 2908646533025 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 323182948114 ↔ P 2908646533025 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 196, value 2. -/
theorem cell18_meet : iter 196 323182948114 = iter 196 2908646533025 := by
  decide +kernel
/-- Cell 28 at j = 1070: u = 409824419 + 1070*452984832 = 485103594659, B = 279419670523666, arrivals 240/240. -/
theorem cell28_arrivals :
    iter 240 279419670523666 = 1 ∧ iter 240 2514777034712993 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279419670523666 ↔ P 2514777034712993 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 156, value 50240. -/
theorem cell28_meet : iter 156 279419670523666 = iter 156 2514777034712993 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1070: [1, 4, 6, 9, 10, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2465938 ≠ iter k 22193441 ∧
    iter k 19733266 ≠ iter k 177599393 ∧
    iter k 78946066 ≠ iter k 710514593 ∧
    iter k 631500562 ≠ iter k 5683505057 ∧
    iter k 1262317330 ≠ iter k 11360855969 ∧
    iter k 161693855506 ≠ iter k 1455244699553 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1070
