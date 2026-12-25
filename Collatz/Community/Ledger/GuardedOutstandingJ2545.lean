set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2545.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2545, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2545 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2545.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2545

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










/-- Cell 0 at j = 2545: u = 0 + 2545*2 = 5090, B = 2931922, arrivals 139/101. -/
theorem cell0_arrivals :
    iter 139 2931922 = 1 ∧ iter 101 26387297 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2931922 ↔ P 26387297 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 138, value 2. -/
theorem cell0_meet : iter 138 2931922 = iter 138 26387297 := by
  decide +kernel
/-- Cell 1 at j = 2545: u = 1 + 2545*4 = 10181, B = 5864338, arrivals 121/140. -/
theorem cell1_arrivals :
    iter 121 5864338 = 1 ∧ iter 140 52779041 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5864338 ↔ P 52779041 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5864338 ≠ iter k 52779041 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2545: u = 7 + 2545*8 = 20367, B = 11731474, arrivals 130/130. -/
theorem cell2_arrivals :
    iter 130 11731474 = 1 ∧ iter 130 105583265 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11731474 ↔ P 105583265 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 79, value 2126. -/
theorem cell2_meet : iter 79 11731474 = iter 79 105583265 := by
  decide +kernel
/-- Cell 3 at j = 2545: u = 11 + 2545*16 = 40731, B = 23461138, arrivals 131/150. -/
theorem cell3_arrivals :
    iter 131 23461138 = 1 ∧ iter 150 211150241 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23461138 ↔ P 211150241 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23461138 ≠ iter k 211150241 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2545: u = 19 + 2545*32 = 81459, B = 46920466, arrivals 151/162. -/
theorem cell4_arrivals :
    iter 151 46920466 = 1 ∧ iter 162 422284193 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46920466 ↔ P 422284193 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 46920466 ≠ iter k 422284193 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2545: u = 3 + 2545*64 = 162883, B = 93820690, arrivals 144/209. -/
theorem cell5_arrivals :
    iter 144 93820690 = 1 ∧ iter 209 844386209 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93820690 ↔ P 844386209 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 93820690 ≠ iter k 844386209 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2545: u = 99 + 2545*128 = 325859, B = 187694866, arrivals 153/134. -/
theorem cell6_arrivals :
    iter 153 187694866 = 1 ∧ iter 134 1689253793 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187694866 ↔ P 1689253793 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 187694866 ≠ iter k 1689253793 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2545: u = 35 + 2545*256 = 651555, B = 375295762, arrivals 165/165. -/
theorem cell7_arrivals :
    iter 165 375295762 = 1 ∧ iter 165 3377661857 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 375295762 ↔ P 3377661857 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 56357930. -/
theorem cell7_meet : iter 17 375295762 = iter 17 3377661857 := by
  decide +kernel
/-- Cell 8 at j = 2545: u = 419 + 2545*512 = 1303459, B = 750792466, arrivals 212/212. -/
theorem cell8_arrivals :
    iter 212 750792466 = 1 ∧ iter 212 6757132193 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 750792466 ↔ P 6757132193 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 63419645. -/
theorem cell8_meet : iter 21 750792466 = iter 21 6757132193 := by
  decide +kernel
/-- Cell 9 at j = 2545: u = 675 + 2545*1024 = 2606755, B = 1501490962, arrivals 137/137. -/
theorem cell9_arrivals :
    iter 137 1501490962 = 1 ∧ iter 137 13513418657 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1501490962 ↔ P 13513418657 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 63415676. -/
theorem cell9_meet : iter 22 1501490962 = iter 22 13513418657 := by
  decide +kernel
/-- Cell 10 at j = 2545: u = 163 + 2545*2048 = 5212323, B = 3002298130, arrivals 157/214. -/
theorem cell10_arrivals :
    iter 157 3002298130 = 1 ∧ iter 214 27020683169 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3002298130 ↔ P 27020683169 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3002298130 ≠ iter k 27020683169 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2545: u = 1187 + 2545*4096 = 10425507, B = 6005092114, arrivals 150/215. -/
theorem cell11_arrivals :
    iter 150 6005092114 = 1 ∧ iter 215 54045829025 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6005092114 ↔ P 54045829025 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6005092114 ≠ iter k 54045829025 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2545: u = 7331 + 2545*8192 = 20855971, B = 12013039378, arrivals 132/140. -/
theorem cell12_arrivals :
    iter 132 12013039378 = 1 ∧ iter 140 108117354401 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12013039378 ↔ P 108117354401 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 139, value 2. -/
theorem cell12_meet : iter 139 12013039378 = iter 139 108117354401 := by
  decide +kernel
/-- Cell 13 at j = 2545: u = 3235 + 2545*16384 = 41700515, B = 24019496722, arrivals 160/160. -/
theorem cell13_arrivals :
    iter 160 24019496722 = 1 ∧ iter 160 216175470497 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24019496722 ↔ P 216175470497 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 123, value 7757. -/
theorem cell13_meet : iter 123 24019496722 = iter 123 216175470497 := by
  decide +kernel
/-- Cell 14 at j = 2545: u = 11427 + 2545*32768 = 83405987, B = 48041848594, arrivals 161/129. -/
theorem cell14_arrivals :
    iter 161 48041848594 = 1 ∧ iter 129 432376637345 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48041848594 ↔ P 432376637345 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 160, value 2. -/
theorem cell14_meet : iter 160 48041848594 = iter 160 432376637345 := by
  decide +kernel
/-- Cell 16 at j = 2545: u = 27811 + 2545*131072 = 333606051, B = 192157085458, arrivals 163/163. -/
theorem cell16_arrivals :
    iter 163 192157085458 = 1 ∧ iter 163 1729413769121 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192157085458 ↔ P 1729413769121 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 96, value 7166. -/
theorem cell16_meet : iter 96 192157085458 = iter 96 1729413769121 := by
  decide +kernel
/-- Cell 17 at j = 2545: u = 224419 + 2545*262144 = 667380899, B = 384411397906, arrivals 99/99. -/
theorem cell17_arrivals :
    iter 99 384411397906 = 1 ∧ iter 99 3459702581153 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 384411397906 ↔ P 3459702581153 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 59, value 565013. -/
theorem cell17_meet : iter 59 384411397906 = iter 59 3459702581153 := by
  decide +kernel
/-- Cell 18 at j = 2545: u = 93347 + 2545*524288 = 1334406307, B = 768618032914, arrivals 138/165. -/
theorem cell18_arrivals :
    iter 138 768618032914 = 1 ∧ iter 165 6917562296225 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 768618032914 ↔ P 6917562296225 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 768618032914 ≠ iter k 6917562296225 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2545: u = 409824419 + 2545*452984832 = 1153256221859, B = 664275583790866, arrivals 189/189. -/
theorem cell28_arrivals :
    iter 189 664275583790866 = 1 ∧ iter 189 5978480254117793 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 664275583790866 ↔ P 5978480254117793 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 112, value 826598. -/
theorem cell28_meet : iter 112 664275583790866 = iter 112 5978480254117793 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2545: [1, 3, 4, 5, 6, 10, 11, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5864338 ≠ iter k 52779041 ∧
    iter k 23461138 ≠ iter k 211150241 ∧
    iter k 46920466 ≠ iter k 422284193 ∧
    iter k 93820690 ≠ iter k 844386209 ∧
    iter k 187694866 ≠ iter k 1689253793 ∧
    iter k 3002298130 ≠ iter k 27020683169 ∧
    iter k 6005092114 ≠ iter k 54045829025 ∧
    iter k 768618032914 ≠ iter k 6917562296225 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2545
