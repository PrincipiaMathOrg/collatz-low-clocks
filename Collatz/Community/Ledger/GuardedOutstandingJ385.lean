set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 385.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 385, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 385 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 385.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ385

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










/-- Cell 0 at j = 385: u = 0 + 385*2 = 770, B = 443602, arrivals 95/95. -/
theorem cell0_arrivals :
    iter 95 443602 = 1 ∧ iter 95 3992417 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 443602 ↔ P 3992417 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 33, value 60023. -/
theorem cell0_meet : iter 33 443602 = iter 33 3992417 := by
  decide +kernel
/-- Cell 1 at j = 385: u = 1 + 385*4 = 1541, B = 887698, arrivals 104/58. -/
theorem cell1_arrivals :
    iter 104 887698 = 1 ∧ iter 58 7989281 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 887698 ↔ P 7989281 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 103, value 2. -/
theorem cell1_meet : iter 103 887698 = iter 103 7989281 := by
  decide +kernel
/-- Cell 2 at j = 385: u = 7 + 385*8 = 3087, B = 1778194, arrivals 97/170. -/
theorem cell2_arrivals :
    iter 97 1778194 = 1 ∧ iter 170 16003745 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1778194 ↔ P 16003745 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1778194 ≠ iter k 16003745 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 385: u = 11 + 385*16 = 6171, B = 3554578, arrivals 171/171. -/
theorem cell3_arrivals :
    iter 171 3554578 = 1 ∧ iter 171 31991201 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3554578 ↔ P 31991201 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 32, value 320636. -/
theorem cell3_meet : iter 32 3554578 = iter 32 31991201 := by
  decide +kernel
/-- Cell 4 at j = 385: u = 19 + 385*32 = 12339, B = 7107346, arrivals 99/99. -/
theorem cell4_arrivals :
    iter 99 7107346 = 1 ∧ iter 99 63966113 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7107346 ↔ P 63966113 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 93, value 20. -/
theorem cell4_meet : iter 93 7107346 = iter 93 63966113 := by
  decide +kernel
/-- Cell 5 at j = 385: u = 3 + 385*64 = 24643, B = 14194450, arrivals 108/100. -/
theorem cell5_arrivals :
    iter 108 14194450 = 1 ∧ iter 100 127750049 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14194450 ↔ P 127750049 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 107, value 2. -/
theorem cell5_meet : iter 107 14194450 = iter 107 127750049 := by
  decide +kernel
/-- Cell 6 at j = 385: u = 99 + 385*128 = 49379, B = 28442386, arrivals 101/101. -/
theorem cell6_arrivals :
    iter 101 28442386 = 1 ∧ iter 101 255981473 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28442386 ↔ P 255981473 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 38, value 40088. -/
theorem cell6_meet : iter 38 28442386 = iter 38 255981473 := by
  decide +kernel
/-- Cell 7 at j = 385: u = 35 + 385*256 = 98595, B = 56790802, arrivals 156/156. -/
theorem cell7_arrivals :
    iter 156 56790802 = 1 ∧ iter 156 511117217 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56790802 ↔ P 511117217 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 8528240. -/
theorem cell7_meet : iter 17 56790802 = iter 17 511117217 := by
  decide +kernel
/-- Cell 8 at j = 385: u = 419 + 385*512 = 197539, B = 113782546, arrivals 87/176. -/
theorem cell8_arrivals :
    iter 87 113782546 = 1 ∧ iter 176 1024042913 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113782546 ↔ P 1024042913 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 113782546 ≠ iter k 1024042913 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 385: u = 675 + 385*1024 = 394915, B = 227471122, arrivals 177/88. -/
theorem cell9_arrivals :
    iter 177 227471122 = 1 ∧ iter 88 2047240097 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227471122 ↔ P 2047240097 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 227471122 ≠ iter k 2047240097 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 385: u = 163 + 385*2048 = 788643, B = 454258450, arrivals 67/170. -/
theorem cell10_arrivals :
    iter 67 454258450 = 1 ∧ iter 170 4088326049 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 454258450 ↔ P 4088326049 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 454258450 ≠ iter k 4088326049 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 385: u = 1187 + 385*4096 = 1578147, B = 909012754, arrivals 290/290. -/
theorem cell11_arrivals :
    iter 290 909012754 = 1 ∧ iter 290 8181114785 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 909012754 ↔ P 8181114785 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 42, value 6486014. -/
theorem cell11_meet : iter 42 909012754 = iter 42 8181114785 := by
  decide +kernel
/-- Cell 12 at j = 385: u = 7331 + 385*8192 = 3161251, B = 1820880658, arrivals 180/245. -/
theorem cell12_arrivals :
    iter 180 1820880658 = 1 ∧ iter 245 16387925921 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1820880658 ↔ P 16387925921 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1820880658 ≠ iter k 16387925921 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 385: u = 3235 + 385*16384 = 6311075, B = 3635179282, arrivals 143/135. -/
theorem cell13_arrivals :
    iter 143 3635179282 = 1 ∧ iter 135 32716613537 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3635179282 ↔ P 32716613537 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 142, value 2. -/
theorem cell13_meet : iter 142 3635179282 = iter 142 32716613537 := by
  decide +kernel
/-- Cell 14 at j = 385: u = 11427 + 385*32768 = 12627107, B = 7273213714, arrivals 125/125. -/
theorem cell14_arrivals :
    iter 125 7273213714 = 1 ∧ iter 125 65458923425 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7273213714 ↔ P 65458923425 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 35, value 9112061. -/
theorem cell14_meet : iter 35 7273213714 = iter 35 65458923425 := by
  decide +kernel
/-- Cell 16 at j = 385: u = 27811 + 385*131072 = 50490531, B = 29082545938, arrivals 146/176. -/
theorem cell16_arrivals :
    iter 146 29082545938 = 1 ∧ iter 176 261742913441 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29082545938 ↔ P 261742913441 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 175, value 2. -/
theorem cell16_meet : iter 175 29082545938 = iter 175 261742913441 := by
  decide +kernel
/-- Cell 17 at j = 385: u = 224419 + 385*262144 = 101149859, B = 58262318866, arrivals 131/147. -/
theorem cell17_arrivals :
    iter 131 58262318866 = 1 ∧ iter 147 524360869793 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58262318866 ↔ P 524360869793 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 146, value 2. -/
theorem cell17_meet : iter 146 58262318866 = iter 146 524360869793 := by
  decide +kernel
/-- Cell 18 at j = 385: u = 93347 + 385*524288 = 201944227, B = 116319874834, arrivals 129/197. -/
theorem cell18_arrivals :
    iter 129 116319874834 = 1 ∧ iter 197 1046878873505 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116319874834 ↔ P 1046878873505 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 196, value 2. -/
theorem cell18_meet : iter 196 116319874834 = iter 196 1046878873505 := by
  decide +kernel
/-- Cell 28 at j = 385: u = 409824419 + 385*452984832 = 174808984739, B = 100689975209746, arrivals 256/256. -/
theorem cell28_arrivals :
    iter 256 100689975209746 = 1 ∧ iter 256 906209776887713 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100689975209746 ↔ P 906209776887713 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 195, value 27902. -/
theorem cell28_meet : iter 195 100689975209746 = iter 195 906209776887713 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 385: [2, 8, 9, 10, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1778194 ≠ iter k 16003745 ∧
    iter k 113782546 ≠ iter k 1024042913 ∧
    iter k 227471122 ≠ iter k 2047240097 ∧
    iter k 454258450 ≠ iter k 4088326049 ∧
    iter k 1820880658 ≠ iter k 16387925921 :=
  ⟨cell2_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ385
