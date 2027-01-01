set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2170.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2170, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2170 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2170.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2170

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










/-- Cell 0 at j = 2170: u = 0 + 2170*2 = 4340, B = 2499922, arrivals 172/207. -/
theorem cell0_arrivals :
    iter 172 2499922 = 1 ∧ iter 207 22499297 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2499922 ↔ P 22499297 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2499922 ≠ iter k 22499297 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2170: u = 1 + 2170*4 = 8681, B = 5000338, arrivals 116/116. -/
theorem cell1_arrivals :
    iter 116 5000338 = 1 ∧ iter 116 45003041 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5000338 ↔ P 45003041 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 21, value 422381. -/
theorem cell1_meet : iter 21 5000338 = iter 21 45003041 := by
  decide +kernel
/-- Cell 2 at j = 2170: u = 7 + 2170*8 = 17367, B = 10003474, arrivals 79/109. -/
theorem cell2_arrivals :
    iter 79 10003474 = 1 ∧ iter 109 90031265 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10003474 ↔ P 90031265 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 108, value 2. -/
theorem cell2_meet : iter 108 10003474 = iter 108 90031265 := by
  decide +kernel
/-- Cell 3 at j = 2170: u = 11 + 2170*16 = 34731, B = 20005138, arrivals 145/129. -/
theorem cell3_arrivals :
    iter 145 20005138 = 1 ∧ iter 129 180046241 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20005138 ↔ P 180046241 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 144, value 2. -/
theorem cell3_meet : iter 144 20005138 = iter 144 180046241 := by
  decide +kernel
/-- Cell 4 at j = 2170: u = 19 + 2170*32 = 69459, B = 40008466, arrivals 184/127. -/
theorem cell4_arrivals :
    iter 184 40008466 = 1 ∧ iter 127 360076193 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40008466 ↔ P 360076193 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 40008466 ≠ iter k 360076193 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2170: u = 3 + 2170*64 = 138883, B = 79996690, arrivals 82/128. -/
theorem cell5_arrivals :
    iter 82 79996690 = 1 ∧ iter 128 719970209 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79996690 ↔ P 719970209 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 127, value 2. -/
theorem cell5_meet : iter 127 79996690 = iter 127 719970209 := by
  decide +kernel
/-- Cell 6 at j = 2170: u = 99 + 2170*128 = 277859, B = 160046866, arrivals 148/148. -/
theorem cell6_arrivals :
    iter 148 160046866 = 1 ∧ iter 148 1440421793 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160046866 ↔ P 1440421793 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 97, value 6527. -/
theorem cell6_meet : iter 97 160046866 = iter 97 1440421793 := by
  decide +kernel
/-- Cell 7 at j = 2170: u = 35 + 2170*256 = 555555, B = 319999762, arrivals 149/84. -/
theorem cell7_arrivals :
    iter 149 319999762 = 1 ∧ iter 84 2879997857 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 319999762 ↔ P 2879997857 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 319999762 ≠ iter k 2879997857 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2170: u = 419 + 2170*512 = 1111459, B = 640200466, arrivals 131/131. -/
theorem cell8_arrivals :
    iter 131 640200466 = 1 ∧ iter 131 5761804193 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 640200466 ↔ P 5761804193 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 243350588. -/
theorem cell8_meet : iter 22 640200466 = iter 22 5761804193 := by
  decide +kernel
/-- Cell 9 at j = 2170: u = 675 + 2170*1024 = 2222755, B = 1280306962, arrivals 189/216. -/
theorem cell9_arrivals :
    iter 189 1280306962 = 1 ∧ iter 216 11522762657 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1280306962 ↔ P 11522762657 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1280306962 ≠ iter k 11522762657 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2170: u = 163 + 2170*2048 = 4444323, B = 2559930130, arrivals 182/182. -/
theorem cell10_arrivals :
    iter 182 2559930130 = 1 ∧ iter 182 23039371169 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2559930130 ↔ P 23039371169 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 88, value 219935. -/
theorem cell10_meet : iter 88 2559930130 = iter 88 23039371169 := by
  decide +kernel
/-- Cell 11 at j = 2170: u = 1187 + 2170*4096 = 8889507, B = 5120356114, arrivals 118/202. -/
theorem cell11_arrivals :
    iter 118 5120356114 = 1 ∧ iter 202 46083205025 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5120356114 ↔ P 46083205025 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 201, value 2. -/
theorem cell11_meet : iter 201 5120356114 = iter 201 46083205025 := by
  decide +kernel
/-- Cell 12 at j = 2170: u = 7331 + 2170*8192 = 17783971, B = 10243567378, arrivals 154/230. -/
theorem cell12_arrivals :
    iter 154 10243567378 = 1 ∧ iter 230 92192106401 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10243567378 ↔ P 92192106401 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 229, value 2. -/
theorem cell12_meet : iter 229 10243567378 = iter 229 92192106401 := by
  decide +kernel
/-- Cell 13 at j = 2170: u = 3235 + 2170*16384 = 35556515, B = 20480552722, arrivals 155/185. -/
theorem cell13_arrivals :
    iter 155 20480552722 = 1 ∧ iter 185 184324974497 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20480552722 ↔ P 184324974497 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 184, value 2. -/
theorem cell13_meet : iter 184 20480552722 = iter 184 184324974497 := by
  decide +kernel
/-- Cell 14 at j = 2170: u = 11427 + 2170*32768 = 71117987, B = 40963960594, arrivals 121/194. -/
theorem cell14_arrivals :
    iter 121 40963960594 = 1 ∧ iter 194 368675645345 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40963960594 ↔ P 368675645345 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 40963960594 ≠ iter k 368675645345 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2170: u = 27811 + 2170*131072 = 284454051, B = 163845533458, arrivals 196/215. -/
theorem cell16_arrivals :
    iter 196 163845533458 = 1 ∧ iter 215 1474609801121 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163845533458 ↔ P 1474609801121 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 163845533458 ≠ iter k 1474609801121 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2170: u = 224419 + 2170*262144 = 569076899, B = 327788293906, arrivals 235/140. -/
theorem cell17_arrivals :
    iter 235 327788293906 = 1 ∧ iter 140 2950094645153 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 327788293906 ↔ P 2950094645153 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 327788293906 ≠ iter k 2950094645153 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2170: u = 93347 + 2170*524288 = 1137798307, B = 655371824914, arrivals 95/209. -/
theorem cell18_arrivals :
    iter 95 655371824914 = 1 ∧ iter 209 5898346424225 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 655371824914 ↔ P 5898346424225 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 208, value 2. -/
theorem cell18_meet : iter 208 655371824914 = iter 208 5898346424225 := by
  decide +kernel
/-- Cell 28 at j = 2170: u = 409824419 + 2170*452984832 = 983386909859, B = 566430860078866, arrivals 371/198. -/
theorem cell28_arrivals :
    iter 371 566430860078866 = 1 ∧ iter 198 5097877740709793 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 566430860078866 ↔ P 5097877740709793 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 566430860078866 ≠ iter k 5097877740709793 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2170: [0, 4, 7, 9, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2499922 ≠ iter k 22499297 ∧
    iter k 40008466 ≠ iter k 360076193 ∧
    iter k 319999762 ≠ iter k 2879997857 ∧
    iter k 1280306962 ≠ iter k 11522762657 ∧
    iter k 40963960594 ≠ iter k 368675645345 ∧
    iter k 163845533458 ≠ iter k 1474609801121 ∧
    iter k 327788293906 ≠ iter k 2950094645153 ∧
    iter k 566430860078866 ≠ iter k 5097877740709793 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell7_never_meet k, cell9_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2170
