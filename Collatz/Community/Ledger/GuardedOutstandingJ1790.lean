set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1790.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1790, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1790 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1790.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1790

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










/-- Cell 0 at j = 1790: u = 0 + 1790*2 = 3580, B = 2062162, arrivals 159/110. -/
theorem cell0_arrivals :
    iter 159 2062162 = 1 ∧ iter 110 18559457 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2062162 ↔ P 18559457 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2062162 ≠ iter k 18559457 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1790: u = 1 + 1790*4 = 7161, B = 4124818, arrivals 122/130. -/
theorem cell1_arrivals :
    iter 122 4124818 = 1 ∧ iter 130 37123361 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4124818 ↔ P 37123361 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 129, value 2. -/
theorem cell1_meet : iter 129 4124818 = iter 129 37123361 := by
  decide +kernel
/-- Cell 2 at j = 1790: u = 7 + 1790*8 = 14327, B = 8252434, arrivals 93/150. -/
theorem cell2_arrivals :
    iter 93 8252434 = 1 ∧ iter 150 74271905 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8252434 ↔ P 74271905 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8252434 ≠ iter k 74271905 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1790: u = 11 + 1790*16 = 28651, B = 16503058, arrivals 132/140. -/
theorem cell3_arrivals :
    iter 132 16503058 = 1 ∧ iter 140 148527521 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16503058 ↔ P 148527521 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 139, value 2. -/
theorem cell3_meet : iter 139 16503058 = iter 139 148527521 := by
  decide +kernel
/-- Cell 4 at j = 1790: u = 19 + 1790*32 = 57299, B = 33004306, arrivals 141/141. -/
theorem cell4_arrivals :
    iter 141 33004306 = 1 ∧ iter 141 297038753 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33004306 ↔ P 297038753 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 55, value 62876. -/
theorem cell4_meet : iter 55 33004306 = iter 55 297038753 := by
  decide +kernel
/-- Cell 5 at j = 1790: u = 3 + 1790*64 = 114563, B = 65988370, arrivals 145/129. -/
theorem cell5_arrivals :
    iter 145 65988370 = 1 ∧ iter 129 593895329 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65988370 ↔ P 593895329 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 144, value 2. -/
theorem cell5_meet : iter 144 65988370 = iter 144 593895329 := by
  decide +kernel
/-- Cell 6 at j = 1790: u = 99 + 1790*128 = 229219, B = 132030226, arrivals 116/116. -/
theorem cell6_arrivals :
    iter 116 132030226 = 1 ∧ iter 116 1188272033 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132030226 ↔ P 1188272033 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 37, value 1116524. -/
theorem cell6_meet : iter 37 132030226 = iter 37 1188272033 := by
  decide +kernel
/-- Cell 7 at j = 1790: u = 35 + 1790*256 = 458275, B = 263966482, arrivals 144/155. -/
theorem cell7_arrivals :
    iter 144 263966482 = 1 ∧ iter 155 2375698337 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263966482 ↔ P 2375698337 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 263966482 ≠ iter k 2375698337 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1790: u = 419 + 1790*512 = 916899, B = 528133906, arrivals 156/156. -/
theorem cell8_arrivals :
    iter 156 528133906 = 1 ∧ iter 156 4753205153 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 528133906 ↔ P 4753205153 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 59482154. -/
theorem cell8_meet : iter 19 528133906 = iter 19 4753205153 := by
  decide +kernel
/-- Cell 9 at j = 1790: u = 675 + 1790*1024 = 1833635, B = 1056173842, arrivals 352/157. -/
theorem cell9_arrivals :
    iter 352 1056173842 = 1 ∧ iter 157 9505564577 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1056173842 ↔ P 9505564577 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1056173842 ≠ iter k 9505564577 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1790: u = 163 + 1790*2048 = 3666083, B = 2111663890, arrivals 147/147. -/
theorem cell10_arrivals :
    iter 147 2111663890 = 1 ∧ iter 147 19004975009 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2111663890 ↔ P 19004975009 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 78, value 28316. -/
theorem cell10_meet : iter 78 2111663890 = iter 78 19004975009 := by
  decide +kernel
/-- Cell 11 at j = 1790: u = 1187 + 1790*4096 = 7333027, B = 4223823634, arrivals 132/132. -/
theorem cell11_arrivals :
    iter 132 4223823634 = 1 ∧ iter 132 38014412705 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4223823634 ↔ P 38014412705 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 72, value 1658. -/
theorem cell11_meet : iter 72 4223823634 = iter 72 38014412705 := by
  decide +kernel
/-- Cell 12 at j = 1790: u = 7331 + 1790*8192 = 14671011, B = 8450502418, arrivals 160/168. -/
theorem cell12_arrivals :
    iter 160 8450502418 = 1 ∧ iter 168 76054521761 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8450502418 ↔ P 76054521761 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 167, value 2. -/
theorem cell12_meet : iter 167 8450502418 = iter 167 76054521761 := by
  decide +kernel
/-- Cell 13 at j = 1790: u = 3235 + 1790*16384 = 29330595, B = 16894422802, arrivals 150/150. -/
theorem cell13_arrivals :
    iter 150 16894422802 = 1 ∧ iter 150 152049805217 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16894422802 ↔ P 152049805217 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 36, value 95245859. -/
theorem cell13_meet : iter 36 16894422802 = iter 36 152049805217 := by
  decide +kernel
/-- Cell 14 at j = 1790: u = 11427 + 1790*32768 = 58666147, B = 33791700754, arrivals 124/235. -/
theorem cell14_arrivals :
    iter 124 33791700754 = 1 ∧ iter 235 304125306785 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33791700754 ↔ P 304125306785 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 33791700754 ≠ iter k 304125306785 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1790: u = 27811 + 1790*131072 = 234646691, B = 135156494098, arrivals 145/229. -/
theorem cell16_arrivals :
    iter 145 135156494098 = 1 ∧ iter 229 1216408446881 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135156494098 ↔ P 1216408446881 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 228, value 2. -/
theorem cell16_meet : iter 228 135156494098 = iter 228 1216408446881 := by
  decide +kernel
/-- Cell 17 at j = 1790: u = 224419 + 1790*262144 = 469462179, B = 270410215186, arrivals 146/211. -/
theorem cell17_arrivals :
    iter 146 270410215186 = 1 ∧ iter 211 2433691936673 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270410215186 ↔ P 2433691936673 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 270410215186 ≠ iter k 2433691936673 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1790: u = 93347 + 1790*524288 = 938568867, B = 540615667474, arrivals 155/155. -/
theorem cell18_arrivals :
    iter 155 540615667474 = 1 ∧ iter 155 4865541007265 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 540615667474 ↔ P 4865541007265 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 93, value 17921. -/
theorem cell18_meet : iter 93 540615667474 = iter 93 4865541007265 := by
  decide +kernel
/-- Cell 28 at j = 1790: u = 409824419 + 1790*452984832 = 811252673699, B = 467281540050706, arrivals 179/404. -/
theorem cell28_arrivals :
    iter 179 467281540050706 = 1 ∧ iter 404 4205533860456353 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 467281540050706 ↔ P 4205533860456353 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 467281540050706 ≠ iter k 4205533860456353 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1790: [0, 2, 7, 9, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2062162 ≠ iter k 18559457 ∧
    iter k 8252434 ≠ iter k 74271905 ∧
    iter k 263966482 ≠ iter k 2375698337 ∧
    iter k 1056173842 ≠ iter k 9505564577 ∧
    iter k 33791700754 ≠ iter k 304125306785 ∧
    iter k 270410215186 ≠ iter k 2433691936673 ∧
    iter k 467281540050706 ≠ iter k 4205533860456353 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell7_never_meet k, cell9_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1790
