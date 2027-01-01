set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3815.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3815, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3815 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3815.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3815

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










/-- Cell 0 at j = 3815: u = 0 + 3815*2 = 7630, B = 4394962, arrivals 81/81. -/
theorem cell0_arrivals :
    iter 81 4394962 = 1 ∧ iter 81 39554657 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4394962 ↔ P 39554657 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 18, value 989984. -/
theorem cell0_meet : iter 18 4394962 = iter 18 39554657 := by
  decide +kernel
/-- Cell 1 at j = 3815: u = 1 + 3815*4 = 15261, B = 8790418, arrivals 82/101. -/
theorem cell1_arrivals :
    iter 82 8790418 = 1 ∧ iter 101 79113761 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8790418 ↔ P 79113761 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8790418 ≠ iter k 79113761 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3815: u = 7 + 3815*8 = 30527, B = 17583634, arrivals 86/86. -/
theorem cell2_arrivals :
    iter 86 17583634 = 1 ∧ iter 86 158252705 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17583634 ↔ P 158252705 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 52, value 29774. -/
theorem cell2_meet : iter 52 17583634 = iter 52 158252705 := by
  decide +kernel
/-- Cell 3 at j = 3815: u = 11 + 3815*16 = 61051, B = 35165458, arrivals 130/141. -/
theorem cell3_arrivals :
    iter 130 35165458 = 1 ∧ iter 141 316489121 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35165458 ↔ P 316489121 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 35165458 ≠ iter k 316489121 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3815: u = 19 + 3815*32 = 122099, B = 70329106, arrivals 161/169. -/
theorem cell4_arrivals :
    iter 161 70329106 = 1 ∧ iter 169 632961953 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70329106 ↔ P 632961953 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 168, value 2. -/
theorem cell4_meet : iter 168 70329106 = iter 168 632961953 := by
  decide +kernel
/-- Cell 5 at j = 3815: u = 3 + 3815*64 = 244163, B = 140637970, arrivals 70/151. -/
theorem cell5_arrivals :
    iter 70 140637970 = 1 ∧ iter 151 1265741729 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140637970 ↔ P 1265741729 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 140637970 ≠ iter k 1265741729 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3815: u = 99 + 3815*128 = 488419, B = 281329426, arrivals 106/163. -/
theorem cell6_arrivals :
    iter 106 281329426 = 1 ∧ iter 163 2531964833 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281329426 ↔ P 2531964833 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 281329426 ≠ iter k 2531964833 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3815: u = 35 + 3815*256 = 976675, B = 562564882, arrivals 153/88. -/
theorem cell7_arrivals :
    iter 153 562564882 = 1 ∧ iter 88 5063083937 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 562564882 ↔ P 5063083937 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 562564882 ≠ iter k 5063083937 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3815: u = 419 + 3815*512 = 1953699, B = 1125330706, arrivals 92/108. -/
theorem cell8_arrivals :
    iter 92 1125330706 = 1 ∧ iter 108 10127976353 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1125330706 ↔ P 10127976353 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 107, value 2. -/
theorem cell8_meet : iter 107 1125330706 = iter 107 10127976353 := by
  decide +kernel
/-- Cell 9 at j = 3815: u = 675 + 3815*1024 = 3907235, B = 2250567442, arrivals 166/174. -/
theorem cell9_arrivals :
    iter 166 2250567442 = 1 ∧ iter 174 20255106977 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2250567442 ↔ P 20255106977 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 173, value 2. -/
theorem cell9_meet : iter 173 2250567442 = iter 173 20255106977 := by
  decide +kernel
/-- Cell 10 at j = 3815: u = 163 + 3815*2048 = 7813283, B = 4500451090, arrivals 167/194. -/
theorem cell10_arrivals :
    iter 167 4500451090 = 1 ∧ iter 194 40504059809 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4500451090 ↔ P 40504059809 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4500451090 ≠ iter k 40504059809 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3815: u = 1187 + 3815*4096 = 15627427, B = 9001398034, arrivals 111/187. -/
theorem cell11_arrivals :
    iter 111 9001398034 = 1 ∧ iter 187 81012582305 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9001398034 ↔ P 81012582305 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 186, value 2. -/
theorem cell11_meet : iter 186 9001398034 = iter 186 81012582305 := by
  decide +kernel
/-- Cell 12 at j = 3815: u = 7331 + 3815*8192 = 31259811, B = 18005651218, arrivals 93/223. -/
theorem cell12_arrivals :
    iter 93 18005651218 = 1 ∧ iter 223 162050860961 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18005651218 ↔ P 162050860961 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 222, value 2. -/
theorem cell12_meet : iter 222 18005651218 = iter 222 162050860961 := by
  decide +kernel
/-- Cell 13 at j = 3815: u = 3235 + 3815*16384 = 62508195, B = 36004720402, arrivals 140/97. -/
theorem cell13_arrivals :
    iter 140 36004720402 = 1 ∧ iter 97 324042483617 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36004720402 ↔ P 324042483617 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 36004720402 ≠ iter k 324042483617 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3815: u = 11427 + 3815*32768 = 125021347, B = 72012295954, arrivals 217/160. -/
theorem cell14_arrivals :
    iter 217 72012295954 = 1 ∧ iter 160 648110663585 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72012295954 ↔ P 648110663585 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 72012295954 ≠ iter k 648110663585 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3815: u = 27811 + 3815*131072 = 500067491, B = 288038874898, arrivals 227/116. -/
theorem cell16_arrivals :
    iter 227 288038874898 = 1 ∧ iter 116 2592349874081 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288038874898 ↔ P 2592349874081 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 288038874898 ≠ iter k 2592349874081 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3815: u = 224419 + 3815*262144 = 1000303779, B = 576174976786, arrivals 239/117. -/
theorem cell17_arrivals :
    iter 239 576174976786 = 1 ∧ iter 117 5185574791073 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 576174976786 ↔ P 5185574791073 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 238, value 2. -/
theorem cell17_meet : iter 238 576174976786 = iter 238 5185574791073 := by
  decide +kernel
/-- Cell 18 at j = 3815: u = 93347 + 3815*524288 = 2000252067, B = 1152145190674, arrivals 102/102. -/
theorem cell18_arrivals :
    iter 102 1152145190674 = 1 ∧ iter 102 10369306716065 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1152145190674 ↔ P 10369306716065 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 45, value 12686447. -/
theorem cell18_meet : iter 45 1152145190674 = iter 45 10369306716065 := by
  decide +kernel
/-- Cell 28 at j = 3815: u = 409824419 + 3815*452984832 = 1728546958499, B = 995643048095506, arrivals 169/169. -/
theorem cell28_arrivals :
    iter 169 995643048095506 = 1 ∧ iter 169 8960787432859553 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 995643048095506 ↔ P 8960787432859553 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 45, value 296005792601. -/
theorem cell28_meet : iter 45 995643048095506 = iter 45 8960787432859553 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3815: [1, 3, 5, 6, 7, 10, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8790418 ≠ iter k 79113761 ∧
    iter k 35165458 ≠ iter k 316489121 ∧
    iter k 140637970 ≠ iter k 1265741729 ∧
    iter k 281329426 ≠ iter k 2531964833 ∧
    iter k 562564882 ≠ iter k 5063083937 ∧
    iter k 4500451090 ≠ iter k 40504059809 ∧
    iter k 36004720402 ≠ iter k 324042483617 ∧
    iter k 72012295954 ≠ iter k 648110663585 ∧
    iter k 288038874898 ≠ iter k 2592349874081 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3815
