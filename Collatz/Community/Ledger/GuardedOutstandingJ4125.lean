set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4125.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4125, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4125 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4125.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4125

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










/-- Cell 0 at j = 4125: u = 0 + 4125*2 = 8250, B = 4752082, arrivals 127/181. -/
theorem cell0_arrivals :
    iter 127 4752082 = 1 ∧ iter 181 42768737 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4752082 ↔ P 42768737 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 180, value 2. -/
theorem cell0_meet : iter 180 4752082 = iter 180 42768737 := by
  decide +kernel
/-- Cell 1 at j = 4125: u = 1 + 4125*4 = 16501, B = 9504658, arrivals 147/85. -/
theorem cell1_arrivals :
    iter 147 9504658 = 1 ∧ iter 85 85541921 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9504658 ↔ P 85541921 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 146, value 2. -/
theorem cell1_meet : iter 146 9504658 = iter 146 85541921 := by
  decide +kernel
/-- Cell 2 at j = 4125: u = 7 + 4125*8 = 33007, B = 19012114, arrivals 118/186. -/
theorem cell2_arrivals :
    iter 118 19012114 = 1 ∧ iter 186 171109025 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19012114 ↔ P 171109025 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 185, value 2. -/
theorem cell2_meet : iter 185 19012114 = iter 185 171109025 := by
  decide +kernel
/-- Cell 3 at j = 4125: u = 11 + 4125*16 = 66011, B = 38022418, arrivals 87/87. -/
theorem cell3_arrivals :
    iter 87 38022418 = 1 ∧ iter 87 342201761 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38022418 ↔ P 342201761 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 52, value 193142. -/
theorem cell3_meet : iter 52 38022418 = iter 52 342201761 := by
  decide +kernel
/-- Cell 4 at j = 4125: u = 19 + 4125*32 = 132019, B = 76043026, arrivals 74/120. -/
theorem cell4_arrivals :
    iter 74 76043026 = 1 ∧ iter 120 684387233 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76043026 ↔ P 684387233 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 119, value 2. -/
theorem cell4_meet : iter 119 76043026 = iter 119 684387233 := by
  decide +kernel
/-- Cell 5 at j = 4125: u = 3 + 4125*64 = 264003, B = 152065810, arrivals 121/89. -/
theorem cell5_arrivals :
    iter 121 152065810 = 1 ∧ iter 89 1368592289 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152065810 ↔ P 1368592289 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 120, value 2. -/
theorem cell5_meet : iter 120 152065810 = iter 120 1368592289 := by
  decide +kernel
/-- Cell 6 at j = 4125: u = 99 + 4125*128 = 528099, B = 304185106, arrivals 106/190. -/
theorem cell6_arrivals :
    iter 106 304185106 = 1 ∧ iter 190 2737665953 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304185106 ↔ P 2737665953 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 189, value 2. -/
theorem cell6_meet : iter 189 304185106 = iter 189 2737665953 := by
  decide +kernel
/-- Cell 7 at j = 4125: u = 35 + 4125*256 = 1056035, B = 608276242, arrivals 91/107. -/
theorem cell7_arrivals :
    iter 91 608276242 = 1 ∧ iter 107 5474486177 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 608276242 ↔ P 5474486177 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 106, value 2. -/
theorem cell7_meet : iter 106 608276242 = iter 106 5474486177 := by
  decide +kernel
/-- Cell 8 at j = 4125: u = 419 + 4125*512 = 2112419, B = 1216753426, arrivals 92/92. -/
theorem cell8_arrivals :
    iter 92 1216753426 = 1 ∧ iter 92 10950780833 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1216753426 ↔ P 10950780833 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 53, value 38153. -/
theorem cell8_meet : iter 53 1216753426 = iter 53 10950780833 := by
  decide +kernel
/-- Cell 9 at j = 4125: u = 675 + 4125*1024 = 4224675, B = 2433412882, arrivals 201/201. -/
theorem cell9_arrivals :
    iter 201 2433412882 = 1 ∧ iter 201 21900715937 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2433412882 ↔ P 21900715937 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 43, value 26044436. -/
theorem cell9_meet : iter 43 2433412882 = iter 43 21900715937 := by
  decide +kernel
/-- Cell 10 at j = 4125: u = 163 + 4125*2048 = 8448163, B = 4866141970, arrivals 267/94. -/
theorem cell10_arrivals :
    iter 267 4866141970 = 1 ∧ iter 94 43795277729 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4866141970 ↔ P 43795277729 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4866141970 ≠ iter k 43795277729 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4125: u = 1187 + 4125*4096 = 16897187, B = 9732779794, arrivals 268/130. -/
theorem cell11_arrivals :
    iter 268 9732779794 = 1 ∧ iter 130 87595018145 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9732779794 ↔ P 87595018145 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 267, value 2. -/
theorem cell11_meet : iter 267 9732779794 = iter 267 87595018145 := by
  decide +kernel
/-- Cell 12 at j = 4125: u = 7331 + 4125*8192 = 33799331, B = 19468414738, arrivals 128/185. -/
theorem cell12_arrivals :
    iter 128 19468414738 = 1 ∧ iter 185 175215732641 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19468414738 ↔ P 175215732641 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19468414738 ≠ iter k 175215732641 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4125: u = 3235 + 4125*16384 = 67587235, B = 38930247442, arrivals 97/129. -/
theorem cell13_arrivals :
    iter 97 38930247442 = 1 ∧ iter 129 350372226977 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38930247442 ↔ P 350372226977 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 128, value 2. -/
theorem cell13_meet : iter 128 38930247442 = iter 128 350372226977 := by
  decide +kernel
/-- Cell 14 at j = 4125: u = 11427 + 4125*32768 = 135179427, B = 77863350034, arrivals 98/98. -/
theorem cell14_arrivals :
    iter 98 77863350034 = 1 ∧ iter 98 700770150305 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77863350034 ↔ P 700770150305 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 34, value 585294662. -/
theorem cell14_meet : iter 34 77863350034 = iter 34 700770150305 := by
  decide +kernel
/-- Cell 16 at j = 4125: u = 27811 + 4125*131072 = 540699811, B = 311443091218, arrivals 273/273. -/
theorem cell16_arrivals :
    iter 273 311443091218 = 1 ∧ iter 273 2802987820961 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 311443091218 ↔ P 2802987820961 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 75, value 33408578. -/
theorem cell16_meet : iter 75 311443091218 = iter 75 2802987820961 := by
  decide +kernel
/-- Cell 17 at j = 4125: u = 224419 + 4125*262144 = 1081568419, B = 622983409426, arrivals 201/155. -/
theorem cell17_arrivals :
    iter 201 622983409426 = 1 ∧ iter 155 5606850684833 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 622983409426 ↔ P 5606850684833 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 200, value 2. -/
theorem cell17_meet : iter 200 622983409426 = iter 200 5606850684833 := by
  decide +kernel
/-- Cell 18 at j = 4125: u = 93347 + 4125*524288 = 2162781347, B = 1245762055954, arrivals 102/199. -/
theorem cell18_arrivals :
    iter 102 1245762055954 = 1 ∧ iter 199 11211858503585 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1245762055954 ↔ P 11211858503585 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1245762055954 ≠ iter k 11211858503585 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4125: u = 409824419 + 4125*452984832 = 1868972256419, B = 1076528019697426, arrivals 215/207. -/
theorem cell28_arrivals :
    iter 215 1076528019697426 = 1 ∧ iter 207 9688752177276833 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1076528019697426 ↔ P 9688752177276833 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 214, value 2. -/
theorem cell28_meet : iter 214 1076528019697426 = iter 214 9688752177276833 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 4125: [10, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4866141970 ≠ iter k 43795277729 ∧
    iter k 19468414738 ≠ iter k 175215732641 ∧
    iter k 1245762055954 ≠ iter k 11211858503585 :=
  ⟨cell10_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4125
