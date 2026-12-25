set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 997.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 997, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 997 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 997.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ997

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










/-- Cell 0 at j = 997: u = 0 + 997*2 = 1994, B = 1148626, arrivals 144/144. -/
theorem cell0_arrivals :
    iter 144 1148626 = 1 ∧ iter 144 10337633 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1148626 ↔ P 10337633 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 22, value 145538. -/
theorem cell0_meet : iter 22 1148626 = iter 22 10337633 := by
  decide +kernel
/-- Cell 1 at j = 997: u = 1 + 997*4 = 3989, B = 2297746, arrivals 107/107. -/
theorem cell1_arrivals :
    iter 107 2297746 = 1 ∧ iter 107 20679713 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2297746 ↔ P 20679713 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 34, value 17273. -/
theorem cell1_meet : iter 34 2297746 = iter 34 20679713 := by
  decide +kernel
/-- Cell 2 at j = 997: u = 7 + 997*8 = 7983, B = 4598290, arrivals 146/184. -/
theorem cell2_arrivals :
    iter 146 4598290 = 1 ∧ iter 184 41384609 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4598290 ↔ P 41384609 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 183, value 2. -/
theorem cell2_meet : iter 183 4598290 = iter 183 41384609 := by
  decide +kernel
/-- Cell 3 at j = 997: u = 11 + 997*16 = 15963, B = 9194770, arrivals 185/185. -/
theorem cell3_arrivals :
    iter 185 9194770 = 1 ∧ iter 185 82752929 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9194770 ↔ P 82752929 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 27, value 327665. -/
theorem cell3_meet : iter 27 9194770 = iter 27 82752929 := by
  decide +kernel
/-- Cell 4 at j = 997: u = 19 + 997*32 = 31923, B = 18387730, arrivals 140/140. -/
theorem cell4_arrivals :
    iter 140 18387730 = 1 ∧ iter 140 165489569 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18387730 ↔ P 165489569 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 44, value 295202. -/
theorem cell4_meet : iter 44 18387730 = iter 44 165489569 := by
  decide +kernel
/-- Cell 5 at j = 997: u = 3 + 997*64 = 63811, B = 36755218, arrivals 122/187. -/
theorem cell5_arrivals :
    iter 122 36755218 = 1 ∧ iter 187 330796961 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36755218 ↔ P 330796961 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 36755218 ≠ iter k 330796961 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 997: u = 99 + 997*128 = 127715, B = 73563922, arrivals 196/196. -/
theorem cell6_arrivals :
    iter 196 73563922 = 1 ∧ iter 196 662075297 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73563922 ↔ P 662075297 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 41, value 349931. -/
theorem cell6_meet : iter 41 73563922 = iter 41 662075297 := by
  decide +kernel
/-- Cell 7 at j = 997: u = 35 + 997*256 = 255267, B = 147033874, arrivals 151/113. -/
theorem cell7_arrivals :
    iter 151 147033874 = 1 ∧ iter 113 1323304865 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147033874 ↔ P 1323304865 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 150, value 2. -/
theorem cell7_meet : iter 150 147033874 = iter 150 1323304865 := by
  decide +kernel
/-- Cell 8 at j = 997: u = 419 + 997*512 = 510883, B = 294268690, arrivals 190/198. -/
theorem cell8_arrivals :
    iter 190 294268690 = 1 ∧ iter 198 2648418209 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294268690 ↔ P 2648418209 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 197, value 2. -/
theorem cell8_meet : iter 197 294268690 = iter 197 2648418209 := by
  decide +kernel
/-- Cell 9 at j = 997: u = 675 + 997*1024 = 1021603, B = 588443410, arrivals 172/172. -/
theorem cell9_arrivals :
    iter 172 588443410 = 1 ∧ iter 172 5295990689 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 588443410 ↔ P 5295990689 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 9319871. -/
theorem cell9_meet : iter 25 588443410 = iter 25 5295990689 := by
  decide +kernel
/-- Cell 10 at j = 997: u = 163 + 997*2048 = 2042019, B = 1176203026, arrivals 192/100. -/
theorem cell10_arrivals :
    iter 192 1176203026 = 1 ∧ iter 100 10585827233 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1176203026 ↔ P 10585827233 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 191, value 2. -/
theorem cell10_meet : iter 191 1176203026 = iter 191 10585827233 := by
  decide +kernel
/-- Cell 11 at j = 997: u = 1187 + 997*4096 = 4084899, B = 2352901906, arrivals 136/136. -/
theorem cell11_arrivals :
    iter 136 2352901906 = 1 ∧ iter 136 21176117153 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2352901906 ↔ P 21176117153 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 43, value 2798084. -/
theorem cell11_meet : iter 43 2352901906 = iter 43 21176117153 := by
  decide +kernel
/-- Cell 12 at j = 997: u = 7331 + 997*8192 = 8174755, B = 4708658962, arrivals 194/194. -/
theorem cell12_arrivals :
    iter 194 4708658962 = 1 ∧ iter 194 42377930657 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4708658962 ↔ P 42377930657 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 65, value 2128484. -/
theorem cell12_meet : iter 65 4708658962 = iter 65 42377930657 := by
  decide +kernel
/-- Cell 13 at j = 997: u = 3235 + 997*16384 = 16338083, B = 9410735890, arrivals 119/138. -/
theorem cell13_arrivals :
    iter 119 9410735890 = 1 ∧ iter 138 84696623009 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9410735890 ↔ P 84696623009 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 9410735890 ≠ iter k 84696623009 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 997: u = 11427 + 997*32768 = 32681123, B = 18824326930, arrivals 158/139. -/
theorem cell14_arrivals :
    iter 158 18824326930 = 1 ∧ iter 139 169418942369 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18824326930 ↔ P 169418942369 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 18824326930 ≠ iter k 169418942369 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 997: u = 27811 + 997*131072 = 130706595, B = 75286998802, arrivals 122/122. -/
theorem cell16_arrivals :
    iter 122 75286998802 = 1 ∧ iter 122 677582989217 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75286998802 ↔ P 677582989217 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 95, value 209. -/
theorem cell16_meet : iter 95 75286998802 = iter 95 677582989217 := by
  decide +kernel
/-- Cell 17 at j = 997: u = 224419 + 997*262144 = 261581987, B = 150671224594, arrivals 199/253. -/
theorem cell17_arrivals :
    iter 199 150671224594 = 1 ∧ iter 253 1356041021345 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150671224594 ↔ P 1356041021345 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 252, value 2. -/
theorem cell17_meet : iter 252 150671224594 = iter 252 1356041021345 := by
  decide +kernel
/-- Cell 18 at j = 997: u = 93347 + 997*524288 = 522808483, B = 301137686290, arrivals 200/227. -/
theorem cell18_arrivals :
    iter 200 301137686290 = 1 ∧ iter 227 2710239176609 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301137686290 ↔ P 2710239176609 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 301137686290 ≠ iter k 2710239176609 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 997: u = 409824419 + 997*452984832 = 452035701923, B = 260372564307730, arrivals 232/232. -/
theorem cell28_arrivals :
    iter 232 260372564307730 = 1 ∧ iter 232 2343353078769569 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260372564307730 ↔ P 2343353078769569 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 47, value 19352263700. -/
theorem cell28_meet : iter 47 260372564307730 = iter 47 2343353078769569 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 997: [5, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 36755218 ≠ iter k 330796961 ∧
    iter k 9410735890 ≠ iter k 84696623009 ∧
    iter k 18824326930 ≠ iter k 169418942369 ∧
    iter k 301137686290 ≠ iter k 2710239176609 :=
  ⟨cell5_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ997
