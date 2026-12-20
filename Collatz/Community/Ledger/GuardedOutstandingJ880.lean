set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 880.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 880, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 880 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 880.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ880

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










/-- Cell 0 at j = 880: u = 0 + 880*2 = 1760, B = 1013842, arrivals 63/63. -/
theorem cell0_arrivals :
    iter 63 1013842 = 1 ∧ iter 63 9124577 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1013842 ↔ P 9124577 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 39, value 2144. -/
theorem cell0_meet : iter 39 1013842 = iter 39 9124577 := by
  decide +kernel
/-- Cell 1 at j = 880: u = 1 + 880*4 = 3521, B = 2028178, arrivals 75/121. -/
theorem cell1_arrivals :
    iter 75 2028178 = 1 ∧ iter 121 18253601 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2028178 ↔ P 18253601 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 120, value 2. -/
theorem cell1_meet : iter 120 2028178 = iter 120 18253601 := by
  decide +kernel
/-- Cell 2 at j = 880: u = 7 + 880*8 = 7047, B = 4059154, arrivals 149/168. -/
theorem cell2_arrivals :
    iter 149 4059154 = 1 ∧ iter 168 36532385 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4059154 ↔ P 36532385 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4059154 ≠ iter k 36532385 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 880: u = 11 + 880*16 = 14091, B = 8116498, arrivals 61/112. -/
theorem cell3_arrivals :
    iter 61 8116498 = 1 ∧ iter 112 73048481 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8116498 ↔ P 73048481 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8116498 ≠ iter k 73048481 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 880: u = 19 + 880*32 = 28179, B = 16231186, arrivals 151/86. -/
theorem cell4_arrivals :
    iter 151 16231186 = 1 ∧ iter 86 146080673 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16231186 ↔ P 146080673 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 16231186 ≠ iter k 146080673 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 880: u = 3 + 880*64 = 56323, B = 32442130, arrivals 133/152. -/
theorem cell5_arrivals :
    iter 133 32442130 = 1 ∧ iter 152 291979169 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32442130 ↔ P 291979169 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 32442130 ≠ iter k 291979169 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 880: u = 99 + 880*128 = 112739, B = 64937746, arrivals 134/153. -/
theorem cell6_arrivals :
    iter 134 64937746 = 1 ∧ iter 153 584439713 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64937746 ↔ P 584439713 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 64937746 ≠ iter k 584439713 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 880: u = 35 + 880*256 = 225315, B = 129781522, arrivals 127/127. -/
theorem cell7_arrivals :
    iter 127 129781522 = 1 ∧ iter 127 1168033697 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129781522 ↔ P 1168033697 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 12992807. -/
theorem cell7_meet : iter 16 129781522 = iter 16 1168033697 := by
  decide +kernel
/-- Cell 8 at j = 880: u = 419 + 880*512 = 450979, B = 259763986, arrivals 98/98. -/
theorem cell8_arrivals :
    iter 98 259763986 = 1 ∧ iter 98 2337875873 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259763986 ↔ P 2337875873 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 19504298. -/
theorem cell8_meet : iter 18 259763986 = iter 18 2337875873 := by
  decide +kernel
/-- Cell 9 at j = 880: u = 675 + 880*1024 = 901795, B = 519434002, arrivals 83/183. -/
theorem cell9_arrivals :
    iter 83 519434002 = 1 ∧ iter 183 4674906017 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 519434002 ↔ P 4674906017 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 182, value 2. -/
theorem cell9_meet : iter 182 519434002 = iter 182 4674906017 := by
  decide +kernel
/-- Cell 10 at j = 880: u = 163 + 880*2048 = 1802403, B = 1038184210, arrivals 73/241. -/
theorem cell10_arrivals :
    iter 73 1038184210 = 1 ∧ iter 241 9343657889 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1038184210 ↔ P 9343657889 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 240, value 2. -/
theorem cell10_meet : iter 240 1038184210 = iter 240 9343657889 := by
  decide +kernel
/-- Cell 11 at j = 880: u = 1187 + 880*4096 = 3605667, B = 2076864274, arrivals 123/123. -/
theorem cell11_arrivals :
    iter 123 2076864274 = 1 ∧ iter 123 18691778465 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2076864274 ↔ P 18691778465 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 85, value 17624. -/
theorem cell11_meet : iter 85 2076864274 = iter 85 18691778465 := by
  decide +kernel
/-- Cell 12 at j = 880: u = 7331 + 880*8192 = 7216291, B = 4156583698, arrivals 151/197. -/
theorem cell12_arrivals :
    iter 151 4156583698 = 1 ∧ iter 197 37409253281 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4156583698 ↔ P 37409253281 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 196, value 2. -/
theorem cell12_meet : iter 196 4156583698 = iter 196 37409253281 := by
  decide +kernel
/-- Cell 13 at j = 880: u = 3235 + 880*16384 = 14421155, B = 8306585362, arrivals 187/187. -/
theorem cell13_arrivals :
    iter 187 8306585362 = 1 ∧ iter 187 74759268257 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8306585362 ↔ P 74759268257 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 46, value 100017065. -/
theorem cell13_meet : iter 46 8306585362 = iter 46 74759268257 := by
  decide +kernel
/-- Cell 14 at j = 880: u = 11427 + 880*32768 = 28847267, B = 16616025874, arrivals 126/156. -/
theorem cell14_arrivals :
    iter 126 16616025874 = 1 ∧ iter 156 149544232865 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16616025874 ↔ P 149544232865 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 155, value 2. -/
theorem cell14_meet : iter 155 16616025874 = iter 155 149544232865 := by
  decide +kernel
/-- Cell 16 at j = 880: u = 27811 + 880*131072 = 115371171, B = 66453794578, arrivals 158/158. -/
theorem cell16_arrivals :
    iter 158 66453794578 = 1 ∧ iter 158 598084151201 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66453794578 ↔ P 598084151201 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 76, value 3564263. -/
theorem cell16_meet : iter 76 66453794578 = iter 76 598084151201 := by
  decide +kernel
/-- Cell 17 at j = 880: u = 224419 + 880*262144 = 230911139, B = 133004816146, arrivals 156/156. -/
theorem cell17_arrivals :
    iter 156 133004816146 = 1 ∧ iter 156 1197043345313 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133004816146 ↔ P 1197043345313 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 46, value 6590414. -/
theorem cell17_meet : iter 46 133004816146 = iter 46 1197043345313 := by
  decide +kernel
/-- Cell 18 at j = 880: u = 93347 + 880*524288 = 461466787, B = 265804869394, arrivals 138/203. -/
theorem cell18_arrivals :
    iter 138 265804869394 = 1 ∧ iter 203 2392243824545 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265804869394 ↔ P 2392243824545 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 265804869394 ≠ iter k 2392243824545 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 880: u = 409824419 + 880*452984832 = 399036476579, B = 229845010509586, arrivals 246/246. -/
theorem cell28_arrivals :
    iter 246 229845010509586 = 1 ∧ iter 246 2068605094586273 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229845010509586 ↔ P 2068605094586273 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 90, value 1645557977. -/
theorem cell28_meet : iter 90 229845010509586 = iter 90 2068605094586273 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 880: [2, 3, 4, 5, 6, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4059154 ≠ iter k 36532385 ∧
    iter k 8116498 ≠ iter k 73048481 ∧
    iter k 16231186 ≠ iter k 146080673 ∧
    iter k 32442130 ≠ iter k 291979169 ∧
    iter k 64937746 ≠ iter k 584439713 ∧
    iter k 265804869394 ≠ iter k 2392243824545 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ880
