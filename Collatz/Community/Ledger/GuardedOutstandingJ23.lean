set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 23.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 23, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 23 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 23.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ23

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










/-- Cell 0 at j = 23: u = 0 + 23*2 = 46, B = 26578, arrivals 53/80. -/
theorem cell0_arrivals :
    iter 53 26578 = 1 ∧ iter 80 239201 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26578 ↔ P 239201 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 26578 ≠ iter k 239201 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 23: u = 1 + 23*4 = 93, B = 53650, arrivals 92/65. -/
theorem cell1_arrivals :
    iter 92 53650 = 1 ∧ iter 65 482849 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53650 ↔ P 482849 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 53650 ≠ iter k 482849 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 23: u = 7 + 23*8 = 191, B = 110098, arrivals 109/109. -/
theorem cell2_arrivals :
    iter 109 110098 = 1 ∧ iter 109 990881 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110098 ↔ P 990881 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 40, value 3143. -/
theorem cell2_meet : iter 40 110098 = iter 40 990881 := by
  decide +kernel
/-- Cell 3 at j = 23: u = 11 + 23*16 = 379, B = 218386, arrivals 113/83. -/
theorem cell3_arrivals :
    iter 113 218386 = 1 ∧ iter 83 1965473 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218386 ↔ P 1965473 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 112, value 2. -/
theorem cell3_meet : iter 112 218386 = iter 112 1965473 := by
  decide +kernel
/-- Cell 4 at j = 23: u = 19 + 23*32 = 755, B = 434962, arrivals 65/141. -/
theorem cell4_arrivals :
    iter 65 434962 = 1 ∧ iter 141 3914657 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 434962 ↔ P 3914657 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 140, value 2. -/
theorem cell4_meet : iter 140 434962 = iter 140 3914657 := by
  decide +kernel
/-- Cell 5 at j = 23: u = 3 + 23*64 = 1475, B = 849682, arrivals 88/115. -/
theorem cell5_arrivals :
    iter 88 849682 = 1 ∧ iter 115 7647137 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 849682 ↔ P 7647137 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 849682 ≠ iter k 7647137 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 23: u = 99 + 23*128 = 3043, B = 1752850, arrivals 116/124. -/
theorem cell6_arrivals :
    iter 116 1752850 = 1 ∧ iter 124 15775649 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1752850 ↔ P 15775649 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 123, value 2. -/
theorem cell6_meet : iter 123 1752850 = iter 123 15775649 := by
  decide +kernel
/-- Cell 7 at j = 23: u = 35 + 23*256 = 5923, B = 3411730, arrivals 71/125. -/
theorem cell7_arrivals :
    iter 71 3411730 = 1 ∧ iter 125 30705569 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3411730 ↔ P 30705569 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 124, value 2. -/
theorem cell7_meet : iter 124 3411730 = iter 124 30705569 := by
  decide +kernel
/-- Cell 8 at j = 23: u = 419 + 23*512 = 12195, B = 7024402, arrivals 88/88. -/
theorem cell8_arrivals :
    iter 88 7024402 = 1 ∧ iter 88 63219617 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7024402 ↔ P 63219617 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 27, value 83441. -/
theorem cell8_meet : iter 27 7024402 = iter 27 63219617 := by
  decide +kernel
/-- Cell 9 at j = 23: u = 675 + 23*1024 = 24227, B = 13954834, arrivals 70/108. -/
theorem cell9_arrivals :
    iter 70 13954834 = 1 ∧ iter 108 125593505 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13954834 ↔ P 125593505 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 107, value 2. -/
theorem cell9_meet : iter 107 13954834 = iter 107 125593505 := by
  decide +kernel
/-- Cell 10 at j = 23: u = 163 + 23*2048 = 47267, B = 27225874, arrivals 147/128. -/
theorem cell10_arrivals :
    iter 147 27225874 = 1 ∧ iter 128 245032865 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27225874 ↔ P 245032865 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 27225874 ≠ iter k 245032865 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 23: u = 1187 + 23*4096 = 95395, B = 54947602, arrivals 156/159. -/
theorem cell11_arrivals :
    iter 156 54947602 = 1 ∧ iter 159 494528417 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54947602 ↔ P 494528417 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 54947602 ≠ iter k 494528417 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 23: u = 7331 + 23*8192 = 195747, B = 112750354, arrivals 130/195. -/
theorem cell12_arrivals :
    iter 130 112750354 = 1 ∧ iter 195 1014753185 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112750354 ↔ P 1014753185 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 112750354 ≠ iter k 1014753185 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 23: u = 3235 + 23*16384 = 380067, B = 218918674, arrivals 112/77. -/
theorem cell13_arrivals :
    iter 112 218918674 = 1 ∧ iter 77 1970268065 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218918674 ↔ P 1970268065 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 218918674 ≠ iter k 1970268065 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 23: u = 11427 + 23*32768 = 765091, B = 440692498, arrivals 132/132. -/
theorem cell14_arrivals :
    iter 132 440692498 = 1 ∧ iter 132 3966232481 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 440692498 ↔ P 3966232481 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 114, value 101. -/
theorem cell14_meet : iter 114 440692498 = iter 114 3966232481 := by
  decide +kernel
/-- Cell 16 at j = 23: u = 27811 + 23*131072 = 3042467, B = 1752461074, arrivals 126/191. -/
theorem cell16_arrivals :
    iter 126 1752461074 = 1 ∧ iter 191 15772149665 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1752461074 ↔ P 15772149665 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 1752461074 ≠ iter k 15772149665 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 23: u = 224419 + 23*262144 = 6253731, B = 3602149138, arrivals 135/97. -/
theorem cell17_arrivals :
    iter 135 3602149138 = 1 ∧ iter 97 32419342241 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3602149138 ↔ P 32419342241 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 134, value 2. -/
theorem cell17_meet : iter 134 3602149138 = iter 134 32419342241 := by
  decide +kernel
/-- Cell 18 at j = 23: u = 93347 + 23*524288 = 12151971, B = 6999535378, arrivals 117/150. -/
theorem cell18_arrivals :
    iter 117 6999535378 = 1 ∧ iter 150 62995818401 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6999535378 ↔ P 62995818401 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 6999535378 ≠ iter k 62995818401 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 23: u = 409824419 + 23*452984832 = 10828475555, B = 6237201919762, arrivals 133/133. -/
theorem cell28_arrivals :
    iter 133 6237201919762 = 1 ∧ iter 133 56134817277857 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6237201919762 ↔ P 56134817277857 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 976764899. -/
theorem cell28_meet : iter 38 6237201919762 = iter 38 56134817277857 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 23: [0, 1, 5, 10, 11, 12, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 26578 ≠ iter k 239201 ∧
    iter k 53650 ≠ iter k 482849 ∧
    iter k 849682 ≠ iter k 7647137 ∧
    iter k 27225874 ≠ iter k 245032865 ∧
    iter k 54947602 ≠ iter k 494528417 ∧
    iter k 112750354 ≠ iter k 1014753185 ∧
    iter k 218918674 ≠ iter k 1970268065 ∧
    iter k 1752461074 ≠ iter k 15772149665 ∧
    iter k 6999535378 ≠ iter k 62995818401 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ23
