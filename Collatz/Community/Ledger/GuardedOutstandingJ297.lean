set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 297.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 297, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 297 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 297.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ297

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










/-- Cell 0 at j = 297: u = 0 + 297*2 = 594, B = 342226, arrivals 109/109. -/
theorem cell0_arrivals :
    iter 109 342226 = 1 ∧ iter 109 3080033 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 342226 ↔ P 3080033 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 75, value 8930. -/
theorem cell0_meet : iter 75 342226 = iter 75 3080033 := by
  decide +kernel
/-- Cell 1 at j = 297: u = 1 + 297*4 = 1189, B = 684946, arrivals 129/156. -/
theorem cell1_arrivals :
    iter 129 684946 = 1 ∧ iter 156 6164513 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 684946 ↔ P 6164513 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 684946 ≠ iter k 6164513 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 297: u = 7 + 297*8 = 2383, B = 1372690, arrivals 130/168. -/
theorem cell2_arrivals :
    iter 130 1372690 = 1 ∧ iter 168 12354209 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1372690 ↔ P 12354209 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 167, value 2. -/
theorem cell2_meet : iter 167 1372690 = iter 167 12354209 := by
  decide +kernel
/-- Cell 3 at j = 297: u = 11 + 297*16 = 4763, B = 2743570, arrivals 93/112. -/
theorem cell3_arrivals :
    iter 93 2743570 = 1 ∧ iter 112 24692129 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2743570 ↔ P 24692129 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2743570 ≠ iter k 24692129 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 297: u = 19 + 297*32 = 9523, B = 5485330, arrivals 132/132. -/
theorem cell4_arrivals :
    iter 132 5485330 = 1 ∧ iter 132 49367969 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5485330 ↔ P 49367969 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 25, value 2345699. -/
theorem cell4_meet : iter 25 5485330 = iter 25 49367969 := by
  decide +kernel
/-- Cell 5 at j = 297: u = 3 + 297*64 = 19011, B = 10950418, arrivals 152/217. -/
theorem cell5_arrivals :
    iter 152 10950418 = 1 ∧ iter 217 98553761 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10950418 ↔ P 98553761 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 10950418 ≠ iter k 98553761 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 297: u = 99 + 297*128 = 38115, B = 21954322, arrivals 96/61. -/
theorem cell6_arrivals :
    iter 96 21954322 = 1 ∧ iter 61 197588897 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21954322 ↔ P 197588897 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 21954322 ≠ iter k 197588897 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 297: u = 35 + 297*256 = 76067, B = 43814674, arrivals 130/130. -/
theorem cell7_arrivals :
    iter 130 43814674 = 1 ∧ iter 130 394332065 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43814674 ↔ P 394332065 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 6579623. -/
theorem cell7_meet : iter 17 43814674 = iter 17 394332065 := by
  decide +kernel
/-- Cell 8 at j = 297: u = 419 + 297*512 = 152483, B = 87830290, arrivals 155/155. -/
theorem cell8_arrivals :
    iter 155 87830290 = 1 ∧ iter 155 790472609 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87830290 ↔ P 790472609 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 4946033. -/
theorem cell8_meet : iter 20 87830290 = iter 20 790472609 := by
  decide +kernel
/-- Cell 9 at j = 297: u = 675 + 297*1024 = 304803, B = 175566610, arrivals 102/102. -/
theorem cell9_arrivals :
    iter 102 175566610 = 1 ∧ iter 102 1580099489 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175566610 ↔ P 1580099489 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 4943387. -/
theorem cell9_meet : iter 21 175566610 = iter 21 1580099489 := by
  decide +kernel
/-- Cell 10 at j = 297: u = 163 + 297*2048 = 608419, B = 350449426, arrivals 81/133. -/
theorem cell10_arrivals :
    iter 81 350449426 = 1 ∧ iter 133 3154044833 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 350449426 ↔ P 3154044833 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 132, value 2. -/
theorem cell10_meet : iter 132 350449426 = iter 132 3154044833 := by
  decide +kernel
/-- Cell 11 at j = 297: u = 1187 + 297*4096 = 1217699, B = 701394706, arrivals 120/150. -/
theorem cell11_arrivals :
    iter 120 701394706 = 1 ∧ iter 150 6312552353 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 701394706 ↔ P 6312552353 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 149, value 2. -/
theorem cell11_meet : iter 149 701394706 = iter 149 6312552353 := by
  decide +kernel
/-- Cell 12 at j = 297: u = 7331 + 297*8192 = 2440355, B = 1405644562, arrivals 178/178. -/
theorem cell12_arrivals :
    iter 178 1405644562 = 1 ∧ iter 178 12650801057 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1405644562 ↔ P 12650801057 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 64, value 141203. -/
theorem cell12_meet : iter 64 1405644562 = iter 64 12650801057 := by
  decide +kernel
/-- Cell 13 at j = 297: u = 3235 + 297*16384 = 4869283, B = 2804707090, arrivals 103/198. -/
theorem cell13_arrivals :
    iter 103 2804707090 = 1 ∧ iter 198 25242363809 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2804707090 ↔ P 25242363809 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2804707090 ≠ iter k 25242363809 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 297: u = 11427 + 297*32768 = 9743523, B = 5612269330, arrivals 104/169. -/
theorem cell14_arrivals :
    iter 104 5612269330 = 1 ∧ iter 169 50510423969 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5612269330 ↔ P 50510423969 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 5612269330 ≠ iter k 50510423969 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 297: u = 27811 + 297*131072 = 38956195, B = 22438768402, arrivals 155/171. -/
theorem cell16_arrivals :
    iter 155 22438768402 = 1 ∧ iter 171 201948915617 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22438768402 ↔ P 201948915617 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 170, value 2. -/
theorem cell16_meet : iter 170 22438768402 = iter 170 201948915617 := by
  decide +kernel
/-- Cell 17 at j = 297: u = 224419 + 297*262144 = 78081187, B = 44974763794, arrivals 164/164. -/
theorem cell17_arrivals :
    iter 164 44974763794 = 1 ∧ iter 164 404772874145 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44974763794 ↔ P 404772874145 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 95, value 125. -/
theorem cell17_meet : iter 95 44974763794 = iter 95 404772874145 := by
  decide +kernel
/-- Cell 18 at j = 297: u = 93347 + 297*524288 = 155806883, B = 89744764690, arrivals 165/157. -/
theorem cell18_arrivals :
    iter 165 89744764690 = 1 ∧ iter 157 807702882209 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89744764690 ↔ P 807702882209 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 164, value 2. -/
theorem cell18_meet : iter 164 89744764690 = iter 164 807702882209 := by
  decide +kernel
/-- Cell 28 at j = 297: u = 409824419 + 297*452984832 = 134946319523, B = 77729080045330, arrivals 216/216. -/
theorem cell28_arrivals :
    iter 216 77729080045330 = 1 ∧ iter 216 699561720407969 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77729080045330 ↔ P 699561720407969 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 24345223373. -/
theorem cell28_meet : iter 37 77729080045330 = iter 37 699561720407969 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 297: [1, 3, 5, 6, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 684946 ≠ iter k 6164513 ∧
    iter k 2743570 ≠ iter k 24692129 ∧
    iter k 10950418 ≠ iter k 98553761 ∧
    iter k 21954322 ≠ iter k 197588897 ∧
    iter k 2804707090 ≠ iter k 25242363809 ∧
    iter k 5612269330 ≠ iter k 50510423969 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ297
