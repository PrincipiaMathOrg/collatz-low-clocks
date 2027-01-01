set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 251.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 251, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 251 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 251.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ251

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










/-- Cell 0 at j = 251: u = 0 + 251*2 = 502, B = 289234, arrivals 50/150. -/
theorem cell0_arrivals :
    iter 50 289234 = 1 ∧ iter 150 2603105 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289234 ↔ P 2603105 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 149, value 2. -/
theorem cell0_meet : iter 149 289234 = iter 149 2603105 := by
  decide +kernel
/-- Cell 1 at j = 251: u = 1 + 251*4 = 1005, B = 578962, arrivals 97/143. -/
theorem cell1_arrivals :
    iter 97 578962 = 1 ∧ iter 143 5210657 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 578962 ↔ P 5210657 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 142, value 2. -/
theorem cell1_meet : iter 142 578962 = iter 142 5210657 := by
  decide +kernel
/-- Cell 2 at j = 251: u = 7 + 251*8 = 2015, B = 1160722, arrivals 106/182. -/
theorem cell2_arrivals :
    iter 106 1160722 = 1 ∧ iter 182 10446497 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1160722 ↔ P 10446497 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 181, value 2. -/
theorem cell2_meet : iter 181 1160722 = iter 181 10446497 := by
  decide +kernel
/-- Cell 3 at j = 251: u = 11 + 251*16 = 4027, B = 2319634, arrivals 145/126. -/
theorem cell3_arrivals :
    iter 145 2319634 = 1 ∧ iter 126 20876705 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2319634 ↔ P 20876705 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2319634 ≠ iter k 20876705 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 251: u = 19 + 251*32 = 8051, B = 4637458, arrivals 146/70. -/
theorem cell4_arrivals :
    iter 146 4637458 = 1 ∧ iter 70 41737121 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4637458 ↔ P 41737121 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 145, value 2. -/
theorem cell4_meet : iter 145 4637458 = iter 145 41737121 := by
  decide +kernel
/-- Cell 5 at j = 251: u = 3 + 251*64 = 16067, B = 9254674, arrivals 155/128. -/
theorem cell5_arrivals :
    iter 155 9254674 = 1 ∧ iter 128 83292065 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9254674 ↔ P 83292065 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 9254674 ≠ iter k 83292065 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 251: u = 99 + 251*128 = 32227, B = 18562834, arrivals 159/110. -/
theorem cell6_arrivals :
    iter 159 18562834 = 1 ∧ iter 110 167065505 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18562834 ↔ P 167065505 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 18562834 ≠ iter k 167065505 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 251: u = 35 + 251*256 = 64291, B = 37031698, arrivals 168/168. -/
theorem cell7_arrivals :
    iter 168 37031698 = 1 ∧ iter 168 333285281 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37031698 ↔ P 333285281 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 21, value 28152704. -/
theorem cell7_meet : iter 21 37031698 = iter 21 333285281 := by
  decide +kernel
/-- Cell 8 at j = 251: u = 419 + 251*512 = 128931, B = 74264338, arrivals 131/150. -/
theorem cell8_arrivals :
    iter 131 74264338 = 1 ∧ iter 150 668379041 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74264338 ↔ P 668379041 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 74264338 ≠ iter k 668379041 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 251: u = 675 + 251*1024 = 257699, B = 148434706, arrivals 124/75. -/
theorem cell9_arrivals :
    iter 124 148434706 = 1 ∧ iter 75 1335912353 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148434706 ↔ P 1335912353 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 148434706 ≠ iter k 1335912353 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 251: u = 163 + 251*2048 = 514211, B = 296185618, arrivals 171/171. -/
theorem cell10_arrivals :
    iter 171 296185618 = 1 ∧ iter 171 2665670561 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296185618 ↔ P 2665670561 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 41, value 52184. -/
theorem cell10_meet : iter 41 296185618 = iter 41 2665670561 := by
  decide +kernel
/-- Cell 11 at j = 251: u = 1187 + 251*4096 = 1029283, B = 592867090, arrivals 180/96. -/
theorem cell11_arrivals :
    iter 180 592867090 = 1 ∧ iter 96 5335803809 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 592867090 ↔ P 5335803809 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 179, value 2. -/
theorem cell11_meet : iter 179 592867090 = iter 179 5335803809 := by
  decide +kernel
/-- Cell 12 at j = 251: u = 7331 + 251*8192 = 2063523, B = 1188589330, arrivals 116/116. -/
theorem cell12_arrivals :
    iter 116 1188589330 = 1 ∧ iter 116 10697303969 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1188589330 ↔ P 10697303969 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 54, value 13584692. -/
theorem cell12_meet : iter 54 1188589330 = iter 54 10697303969 := by
  decide +kernel
/-- Cell 13 at j = 251: u = 3235 + 251*16384 = 4115619, B = 2370596626, arrivals 147/201. -/
theorem cell13_arrivals :
    iter 147 2370596626 = 1 ∧ iter 201 21335369633 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2370596626 ↔ P 21335369633 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 200, value 2. -/
theorem cell13_meet : iter 200 2370596626 = iter 200 21335369633 := by
  decide +kernel
/-- Cell 14 at j = 251: u = 11427 + 251*32768 = 8236195, B = 4744048402, arrivals 175/183. -/
theorem cell14_arrivals :
    iter 175 4744048402 = 1 ∧ iter 183 42696435617 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4744048402 ↔ P 42696435617 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 182, value 2. -/
theorem cell14_meet : iter 182 4744048402 = iter 182 42696435617 := by
  decide +kernel
/-- Cell 16 at j = 251: u = 27811 + 251*131072 = 32926883, B = 18965884690, arrivals 139/139. -/
theorem cell16_arrivals :
    iter 139 18965884690 = 1 ∧ iter 139 170692962209 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18965884690 ↔ P 170692962209 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 37548128. -/
theorem cell16_meet : iter 28 18965884690 = iter 28 170692962209 := by
  decide +kernel
/-- Cell 17 at j = 251: u = 224419 + 251*262144 = 66022563, B = 38028996370, arrivals 289/148. -/
theorem cell17_arrivals :
    iter 289 38028996370 = 1 ∧ iter 148 342260967329 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38028996370 ↔ P 342260967329 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 38028996370 ≠ iter k 342260967329 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 251: u = 93347 + 251*524288 = 131689635, B = 75853229842, arrivals 141/225. -/
theorem cell18_arrivals :
    iter 141 75853229842 = 1 ∧ iter 225 682679068577 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75853229842 ↔ P 682679068577 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 224, value 2. -/
theorem cell18_meet : iter 224 75853229842 = iter 224 682679068577 := by
  decide +kernel
/-- Cell 28 at j = 251: u = 409824419 + 251*452984832 = 114109017251, B = 65726793936658, arrivals 211/230. -/
theorem cell28_arrivals :
    iter 211 65726793936658 = 1 ∧ iter 230 591541145429921 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65726793936658 ↔ P 591541145429921 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 65726793936658 ≠ iter k 591541145429921 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 251: [3, 5, 6, 8, 9, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2319634 ≠ iter k 20876705 ∧
    iter k 9254674 ≠ iter k 83292065 ∧
    iter k 18562834 ≠ iter k 167065505 ∧
    iter k 74264338 ≠ iter k 668379041 ∧
    iter k 148434706 ≠ iter k 1335912353 ∧
    iter k 38028996370 ≠ iter k 342260967329 ∧
    iter k 65726793936658 ≠ iter k 591541145429921 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ251
