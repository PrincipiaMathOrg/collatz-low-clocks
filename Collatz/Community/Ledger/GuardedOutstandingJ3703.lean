set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3703.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3703, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3703 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3703.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3703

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










/-- Cell 0 at j = 3703: u = 0 + 3703*2 = 7406, B = 4265938, arrivals 157/130. -/
theorem cell0_arrivals :
    iter 157 4265938 = 1 ∧ iter 130 38393441 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4265938 ↔ P 38393441 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4265938 ≠ iter k 38393441 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3703: u = 1 + 3703*4 = 14813, B = 8532370, arrivals 139/69. -/
theorem cell1_arrivals :
    iter 139 8532370 = 1 ∧ iter 69 76791329 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8532370 ↔ P 76791329 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 138, value 2. -/
theorem cell1_meet : iter 138 8532370 = iter 138 76791329 := by
  decide +kernel
/-- Cell 2 at j = 3703: u = 7 + 3703*8 = 29631, B = 17067538, arrivals 159/140. -/
theorem cell2_arrivals :
    iter 159 17067538 = 1 ∧ iter 140 153607841 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17067538 ↔ P 153607841 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17067538 ≠ iter k 153607841 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3703: u = 11 + 3703*16 = 59259, B = 34133266, arrivals 155/133. -/
theorem cell3_arrivals :
    iter 155 34133266 = 1 ∧ iter 133 307199393 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34133266 ↔ P 307199393 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 154, value 2. -/
theorem cell3_meet : iter 154 34133266 = iter 154 307199393 := by
  decide +kernel
/-- Cell 4 at j = 3703: u = 19 + 3703*32 = 118515, B = 68264722, arrivals 142/156. -/
theorem cell4_arrivals :
    iter 142 68264722 = 1 ∧ iter 156 614382497 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68264722 ↔ P 614382497 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 155, value 2. -/
theorem cell4_meet : iter 155 68264722 = iter 155 614382497 := by
  decide +kernel
/-- Cell 5 at j = 3703: u = 3 + 3703*64 = 236995, B = 136509202, arrivals 124/73. -/
theorem cell5_arrivals :
    iter 124 136509202 = 1 ∧ iter 73 1228582817 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136509202 ↔ P 1228582817 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 136509202 ≠ iter k 1228582817 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3703: u = 99 + 3703*128 = 474083, B = 273071890, arrivals 136/136. -/
theorem cell6_arrivals :
    iter 136 273071890 = 1 ∧ iter 136 2457647009 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273071890 ↔ P 2457647009 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 25949765. -/
theorem cell6_meet : iter 24 273071890 = iter 24 2457647009 := by
  decide +kernel
/-- Cell 7 at j = 3703: u = 35 + 3703*256 = 948003, B = 546049810, arrivals 75/75. -/
theorem cell7_arrivals :
    iter 75 546049810 = 1 ∧ iter 75 4914448289 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 546049810 ↔ P 4914448289 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 63, value 452. -/
theorem cell7_meet : iter 63 546049810 = iter 63 4914448289 := by
  decide +kernel
/-- Cell 8 at j = 3703: u = 419 + 3703*512 = 1896355, B = 1092300562, arrivals 119/119. -/
theorem cell8_arrivals :
    iter 119 1092300562 = 1 ∧ iter 119 9830705057 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1092300562 ↔ P 9830705057 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 23066732. -/
theorem cell8_meet : iter 23 1092300562 = iter 23 9830705057 := by
  decide +kernel
/-- Cell 9 at j = 3703: u = 675 + 3703*1024 = 3792547, B = 2184507154, arrivals 185/185. -/
theorem cell9_arrivals :
    iter 185 2184507154 = 1 ∧ iter 185 19660564385 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2184507154 ↔ P 19660564385 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 80, value 21971. -/
theorem cell9_meet : iter 80 2184507154 = iter 80 19660564385 := by
  decide +kernel
/-- Cell 10 at j = 3703: u = 163 + 3703*2048 = 7583907, B = 4368330514, arrivals 151/121. -/
theorem cell10_arrivals :
    iter 151 4368330514 = 1 ∧ iter 121 39314974625 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4368330514 ↔ P 39314974625 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 150, value 2. -/
theorem cell10_meet : iter 150 4368330514 = iter 150 39314974625 := by
  decide +kernel
/-- Cell 11 at j = 3703: u = 1187 + 3703*4096 = 15168675, B = 8737156882, arrivals 168/279. -/
theorem cell11_arrivals :
    iter 168 8737156882 = 1 ∧ iter 279 78634411937 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8737156882 ↔ P 78634411937 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8737156882 ≠ iter k 78634411937 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3703: u = 7331 + 3703*8192 = 30342307, B = 17477168914, arrivals 142/180. -/
theorem cell12_arrivals :
    iter 142 17477168914 = 1 ∧ iter 180 157294520225 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17477168914 ↔ P 157294520225 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 179, value 2. -/
theorem cell12_meet : iter 179 17477168914 = iter 179 157294520225 := by
  decide +kernel
/-- Cell 13 at j = 3703: u = 3235 + 3703*16384 = 60673187, B = 34947755794, arrivals 113/124. -/
theorem cell13_arrivals :
    iter 113 34947755794 = 1 ∧ iter 124 314529802145 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34947755794 ↔ P 314529802145 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 34947755794 ≠ iter k 314529802145 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3703: u = 11427 + 3703*32768 = 121351331, B = 69898366738, arrivals 171/163. -/
theorem cell14_arrivals :
    iter 171 69898366738 = 1 ∧ iter 163 629085300641 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69898366738 ↔ P 629085300641 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 170, value 2. -/
theorem cell14_meet : iter 170 69898366738 = iter 170 629085300641 := by
  decide +kernel
/-- Cell 16 at j = 3703: u = 27811 + 3703*131072 = 485387427, B = 279583158034, arrivals 127/119. -/
theorem cell16_arrivals :
    iter 127 279583158034 = 1 ∧ iter 119 2516248422305 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279583158034 ↔ P 2516248422305 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 126, value 2. -/
theorem cell16_meet : iter 126 279583158034 = iter 126 2516248422305 := by
  decide +kernel
/-- Cell 17 at j = 3703: u = 224419 + 3703*262144 = 970943651, B = 559263543058, arrivals 169/158. -/
theorem cell17_arrivals :
    iter 169 559263543058 = 1 ∧ iter 158 5033371887521 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 559263543058 ↔ P 5033371887521 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 559263543058 ≠ iter k 5033371887521 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3703: u = 93347 + 3703*524288 = 1941531811, B = 1118322323218, arrivals 137/159. -/
theorem cell18_arrivals :
    iter 137 1118322323218 = 1 ∧ iter 159 10064900908961 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1118322323218 ↔ P 10064900908961 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 158, value 2. -/
theorem cell18_meet : iter 158 1118322323218 = iter 158 10064900908961 := by
  decide +kernel
/-- Cell 28 at j = 3703: u = 409824419 + 3703*452984832 = 1677812657315, B = 966420090613522, arrivals 175/175. -/
theorem cell28_arrivals :
    iter 175 966420090613522 = 1 ∧ iter 175 8697780815521697 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 966420090613522 ↔ P 8697780815521697 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 102, value 20855. -/
theorem cell28_meet : iter 102 966420090613522 = iter 102 8697780815521697 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3703: [0, 2, 5, 11, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4265938 ≠ iter k 38393441 ∧
    iter k 17067538 ≠ iter k 153607841 ∧
    iter k 136509202 ≠ iter k 1228582817 ∧
    iter k 8737156882 ≠ iter k 78634411937 ∧
    iter k 34947755794 ≠ iter k 314529802145 ∧
    iter k 559263543058 ≠ iter k 5033371887521 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3703
