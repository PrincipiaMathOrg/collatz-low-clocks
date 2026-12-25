set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2556.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2556, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2556 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2556.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2556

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










/-- Cell 0 at j = 2556: u = 0 + 2556*2 = 5112, B = 2944594, arrivals 139/185. -/
theorem cell0_arrivals :
    iter 139 2944594 = 1 ∧ iter 185 26501345 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2944594 ↔ P 26501345 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 184, value 2. -/
theorem cell0_meet : iter 184 2944594 = iter 184 26501345 := by
  decide +kernel
/-- Cell 1 at j = 2556: u = 1 + 2556*4 = 10225, B = 5889682, arrivals 67/186. -/
theorem cell1_arrivals :
    iter 67 5889682 = 1 ∧ iter 186 53007137 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5889682 ↔ P 53007137 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5889682 ≠ iter k 53007137 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2556: u = 7 + 2556*8 = 20455, B = 11782162, arrivals 103/206. -/
theorem cell2_arrivals :
    iter 103 11782162 = 1 ∧ iter 206 106039457 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11782162 ↔ P 106039457 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11782162 ≠ iter k 106039457 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2556: u = 11 + 2556*16 = 40907, B = 23562514, arrivals 142/161. -/
theorem cell3_arrivals :
    iter 142 23562514 = 1 ∧ iter 161 212062625 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23562514 ↔ P 212062625 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23562514 ≠ iter k 212062625 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2556: u = 19 + 2556*32 = 81811, B = 47123218, arrivals 105/132. -/
theorem cell4_arrivals :
    iter 105 47123218 = 1 ∧ iter 132 424108961 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47123218 ↔ P 424108961 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 47123218 ≠ iter k 424108961 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2556: u = 3 + 2556*64 = 163587, B = 94226194, arrivals 106/71. -/
theorem cell5_arrivals :
    iter 106 94226194 = 1 ∧ iter 71 848035745 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94226194 ↔ P 848035745 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 94226194 ≠ iter k 848035745 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2556: u = 99 + 2556*128 = 327267, B = 188505874, arrivals 145/164. -/
theorem cell6_arrivals :
    iter 145 188505874 = 1 ∧ iter 164 1696552865 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188505874 ↔ P 1696552865 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 188505874 ≠ iter k 1696552865 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2556: u = 35 + 2556*256 = 654371, B = 376917778, arrivals 211/211. -/
theorem cell7_arrivals :
    iter 211 376917778 = 1 ∧ iter 211 3392260001 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 376917778 ↔ P 3392260001 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 37734338. -/
theorem cell7_meet : iter 16 376917778 = iter 16 3392260001 := by
  decide +kernel
/-- Cell 8 at j = 2556: u = 419 + 2556*512 = 1309091, B = 754036498, arrivals 166/136. -/
theorem cell8_arrivals :
    iter 166 754036498 = 1 ∧ iter 136 6786328481 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 754036498 ↔ P 6786328481 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 165, value 2. -/
theorem cell8_meet : iter 165 754036498 = iter 165 6786328481 := by
  decide +kernel
/-- Cell 9 at j = 2556: u = 675 + 2556*1024 = 2618019, B = 1507979026, arrivals 137/194. -/
theorem cell9_arrivals :
    iter 137 1507979026 = 1 ∧ iter 194 13571811233 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1507979026 ↔ P 13571811233 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1507979026 ≠ iter k 13571811233 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2556: u = 163 + 2556*2048 = 5234851, B = 3015274258, arrivals 76/214. -/
theorem cell10_arrivals :
    iter 76 3015274258 = 1 ∧ iter 214 27137468321 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3015274258 ↔ P 27137468321 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 213, value 2. -/
theorem cell10_meet : iter 213 3015274258 = iter 213 27137468321 := by
  decide +kernel
/-- Cell 11 at j = 2556: u = 1187 + 2556*4096 = 10470563, B = 6031044370, arrivals 112/112. -/
theorem cell11_arrivals :
    iter 112 6031044370 = 1 ∧ iter 112 54279399329 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6031044370 ↔ P 54279399329 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 241786883. -/
theorem cell11_meet : iter 30 6031044370 = iter 30 54279399329 := by
  decide +kernel
/-- Cell 12 at j = 2556: u = 7331 + 2556*8192 = 20946083, B = 12064943890, arrivals 113/178. -/
theorem cell12_arrivals :
    iter 113 12064943890 = 1 ∧ iter 178 108584495009 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12064943890 ↔ P 108584495009 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12064943890 ≠ iter k 108584495009 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2556: u = 3235 + 2556*16384 = 41880739, B = 24123305746, arrivals 217/144. -/
theorem cell13_arrivals :
    iter 217 24123305746 = 1 ∧ iter 144 217109751713 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24123305746 ↔ P 217109751713 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24123305746 ≠ iter k 217109751713 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2556: u = 11427 + 2556*32768 = 83766435, B = 48249466642, arrivals 142/278. -/
theorem cell14_arrivals :
    iter 142 48249466642 = 1 ∧ iter 278 434245199777 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48249466642 ↔ P 434245199777 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 277, value 2. -/
theorem cell14_meet : iter 277 48249466642 = iter 277 434245199777 := by
  decide +kernel
/-- Cell 16 at j = 2556: u = 27811 + 2556*131072 = 335047843, B = 192987557650, arrivals 136/136. -/
theorem cell16_arrivals :
    iter 136 192987557650 = 1 ∧ iter 136 1736888018849 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192987557650 ↔ P 1736888018849 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 72, value 75728. -/
theorem cell16_meet : iter 72 192987557650 = iter 72 1736888018849 := by
  decide +kernel
/-- Cell 17 at j = 2556: u = 224419 + 2556*262144 = 670264483, B = 386072342290, arrivals 118/202. -/
theorem cell17_arrivals :
    iter 118 386072342290 = 1 ∧ iter 202 3474651080609 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 386072342290 ↔ P 3474651080609 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 201, value 2. -/
theorem cell17_meet : iter 201 386072342290 = iter 201 3474651080609 := by
  decide +kernel
/-- Cell 18 at j = 2556: u = 93347 + 2556*524288 = 1340173475, B = 771939921682, arrivals 146/149. -/
theorem cell18_arrivals :
    iter 146 771939921682 = 1 ∧ iter 149 6947459295137 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 771939921682 ↔ P 6947459295137 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 771939921682 ≠ iter k 6947459295137 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2556: u = 409824419 + 2556*452984832 = 1158239055011, B = 667145695686418, arrivals 238/227. -/
theorem cell28_arrivals :
    iter 238 667145695686418 = 1 ∧ iter 227 6004311261177761 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 667145695686418 ↔ P 6004311261177761 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 667145695686418 ≠ iter k 6004311261177761 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 2556: [1, 2, 3, 4, 5, 6, 9, 12, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5889682 ≠ iter k 53007137 ∧
    iter k 11782162 ≠ iter k 106039457 ∧
    iter k 23562514 ≠ iter k 212062625 ∧
    iter k 47123218 ≠ iter k 424108961 ∧
    iter k 94226194 ≠ iter k 848035745 ∧
    iter k 188505874 ≠ iter k 1696552865 ∧
    iter k 1507979026 ≠ iter k 13571811233 ∧
    iter k 12064943890 ≠ iter k 108584495009 ∧
    iter k 24123305746 ≠ iter k 217109751713 ∧
    iter k 771939921682 ≠ iter k 6947459295137 ∧
    iter k 667145695686418 ≠ iter k 6004311261177761 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2556
