set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 0.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 0, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 0 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 0.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ0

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

/-- Cell 0 at j = 0: u = 0, B = 82, arrivals 70/89. -/
theorem cell0_arrivals :
    iter 70 82 = 1 ∧ iter 89 737 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82 ↔ P 737 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2


theorem cell0_never_meet (k : Nat) :
    iter k 82 ≠ iter k 737 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k

/-- Cell 1 at j = 0: u = 1, B = 658, arrivals 35/119. -/
theorem cell1_arrivals :
    iter 35 658 = 1 ∧ iter 119 5921 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 658 ↔ P 5921 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2

/-- Cell 2 at j = 0: u = 7, B = 4114, arrivals 74/101. -/
theorem cell2_arrivals :
    iter 74 4114 = 1 ∧ iter 101 37025 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4114 ↔ P 37025 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2


theorem cell2_never_meet (k : Nat) :
    iter k 4114 ≠ iter k 37025 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k

/-- Cell 3 at j = 0: u = 11, B = 6418, arrivals 51/51. -/
theorem cell3_arrivals :
    iter 51 6418 = 1 ∧ iter 51 57761 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6418 ↔ P 57761 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2

/-- Cell 4 at j = 0: u = 19, B = 11026, arrivals 66/93. -/
theorem cell4_arrivals :
    iter 66 11026 = 1 ∧ iter 93 99233 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11026 ↔ P 99233 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2


theorem cell4_never_meet (k : Nat) :
    iter k 11026 ≠ iter k 99233 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k

/-- Cell 5 at j = 0: u = 3, B = 1810, arrivals 46/30. -/
theorem cell5_arrivals :
    iter 46 1810 = 1 ∧ iter 30 16289 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1810 ↔ P 16289 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2

/-- Cell 6 at j = 0: u = 99, B = 57106, arrivals 62/165. -/
theorem cell6_arrivals :
    iter 62 57106 = 1 ∧ iter 165 513953 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57106 ↔ P 513953 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2


theorem cell6_never_meet (k : Nat) :
    iter k 57106 ≠ iter k 513953 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k

/-- Cell 7 at j = 0: u = 35, B = 20242, arrivals 116/116. -/
theorem cell7_arrivals :
    iter 116 20242 = 1 ∧ iter 116 182177 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20242 ↔ P 182177 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2

/-- Cell 8 at j = 0: u = 419, B = 241426, arrivals 64/64. -/
theorem cell8_arrivals :
    iter 64 241426 = 1 ∧ iter 64 2172833 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241426 ↔ P 2172833 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2

/-- Cell 9 at j = 0: u = 675, B = 388882, arrivals 52/125. -/
theorem cell9_arrivals :
    iter 52 388882 = 1 ∧ iter 125 3499937 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 388882 ↔ P 3499937 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2


theorem cell9_never_meet (k : Nat) :
    iter k 388882 ≠ iter k 3499937 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k

/-- Cell 10 at j = 0: u = 163, B = 93970, arrivals 39/72. -/
theorem cell10_arrivals :
    iter 39 93970 = 1 ∧ iter 72 845729 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93970 ↔ P 845729 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2


theorem cell10_never_meet (k : Nat) :
    iter k 93970 ≠ iter k 845729 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k

/-- Cell 11 at j = 0: u = 1187, B = 683794, arrivals 72/72. -/
theorem cell11_arrivals :
    iter 72 683794 = 1 ∧ iter 72 6154145 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 683794 ↔ P 6154145 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2

/-- Cell 12 at j = 0: u = 7331, B = 4222738, arrivals 73/119. -/
theorem cell12_arrivals :
    iter 73 4222738 = 1 ∧ iter 119 38004641 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4222738 ↔ P 38004641 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2

/-- Cell 13 at j = 0: u = 3235, B = 1863442, arrivals 178/121. -/
theorem cell13_arrivals :
    iter 178 1863442 = 1 ∧ iter 121 16770977 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1863442 ↔ P 16770977 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2


theorem cell13_never_meet (k : Nat) :
    iter k 1863442 ≠ iter k 16770977 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k

/-- Cell 14 at j = 0: u = 11427, B = 6582034, arrivals 80/113. -/
theorem cell14_arrivals :
    iter 80 6582034 = 1 ∧ iter 113 59238305 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6582034 ↔ P 59238305 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2


theorem cell14_never_meet (k : Nat) :
    iter k 6582034 ≠ iter k 59238305 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k

/-- Cell 16 at j = 0: u = 27811, B = 16019218, arrivals 170/67. -/
theorem cell16_arrivals :
    iter 170 16019218 = 1 ∧ iter 67 144172961 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16019218 ↔ P 144172961 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2


theorem cell16_never_meet (k : Nat) :
    iter k 16019218 ≠ iter k 144172961 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k

/-- Cell 17 at j = 0: u = 224419, B = 129265426, arrivals 70/127. -/
theorem cell17_arrivals :
    iter 70 129265426 = 1 ∧ iter 127 1163388833 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129265426 ↔ P 1163388833 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2


theorem cell17_never_meet (k : Nat) :
    iter k 129265426 ≠ iter k 1163388833 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k

/-- Cell 18 at j = 0: u = 93347, B = 53767954, arrivals 186/83. -/
theorem cell18_arrivals :
    iter 186 53767954 = 1 ∧ iter 83 483911585 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53767954 ↔ P 483911585 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2


theorem cell18_never_meet (k : Nat) :
    iter k 53767954 ≠ iter k 483911585 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k

/-- Cell 28 at j = 0: u = 409824419, B = 236058865426, arrivals 95/149. -/
theorem cell28_arrivals :
    iter 95 236058865426 = 1 ∧ iter 149 2124529788833 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236058865426 ↔ P 2124529788833 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2

/-- The 11 opposite-parity cells: [0, 2, 4, 6, 9, 10, 13, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 82 ≠ iter k 737 ∧
    iter k 4114 ≠ iter k 37025 ∧
    iter k 11026 ≠ iter k 99233 ∧
    iter k 57106 ≠ iter k 513953 ∧
    iter k 388882 ≠ iter k 3499937 ∧
    iter k 93970 ≠ iter k 845729 ∧
    iter k 1863442 ≠ iter k 16770977 ∧
    iter k 6582034 ≠ iter k 59238305 ∧
    iter k 16019218 ≠ iter k 144172961 ∧
    iter k 129265426 ≠ iter k 1163388833 ∧
    iter k 53767954 ≠ iter k 483911585 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k,
   cell6_never_meet k, cell9_never_meet k, cell10_never_meet k,
   cell13_never_meet k, cell14_never_meet k, cell16_never_meet k,
   cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ0
