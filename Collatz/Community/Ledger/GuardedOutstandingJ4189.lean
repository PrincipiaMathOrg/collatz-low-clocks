set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4189.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4189, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4189 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4189.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4189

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










/-- Cell 0 at j = 4189: u = 0 + 4189*2 = 8378, B = 4825810, arrivals 154/116. -/
theorem cell0_arrivals :
    iter 154 4825810 = 1 ∧ iter 116 43432289 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4825810 ↔ P 43432289 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 153, value 2. -/
theorem cell0_meet : iter 153 4825810 = iter 153 43432289 := by
  decide +kernel
/-- Cell 1 at j = 4189: u = 1 + 4189*4 = 16757, B = 9652114, arrivals 155/155. -/
theorem cell1_arrivals :
    iter 155 9652114 = 1 ∧ iter 155 86869025 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9652114 ↔ P 86869025 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 63, value 17453. -/
theorem cell1_meet : iter 63 9652114 = iter 63 86869025 := by
  decide +kernel
/-- Cell 2 at j = 4189: u = 7 + 4189*8 = 33519, B = 19307026, arrivals 99/99. -/
theorem cell2_arrivals :
    iter 99 19307026 = 1 ∧ iter 99 173763233 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19307026 ↔ P 173763233 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 56, value 2045. -/
theorem cell2_meet : iter 56 19307026 = iter 56 173763233 := by
  decide +kernel
/-- Cell 3 at j = 4189: u = 11 + 4189*16 = 67035, B = 38612242, arrivals 184/100. -/
theorem cell3_arrivals :
    iter 184 38612242 = 1 ∧ iter 100 347510177 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38612242 ↔ P 347510177 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 183, value 2. -/
theorem cell3_meet : iter 183 38612242 = iter 183 347510177 := by
  decide +kernel
/-- Cell 4 at j = 4189: u = 19 + 4189*32 = 134067, B = 77222674, arrivals 101/150. -/
theorem cell4_arrivals :
    iter 101 77222674 = 1 ∧ iter 150 695004065 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77222674 ↔ P 695004065 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 77222674 ≠ iter k 695004065 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4189: u = 3 + 4189*64 = 268099, B = 154425106, arrivals 140/159. -/
theorem cell5_arrivals :
    iter 140 154425106 = 1 ∧ iter 159 1389825953 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154425106 ↔ P 1389825953 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 154425106 ≠ iter k 1389825953 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4189: u = 99 + 4189*128 = 536291, B = 308903698, arrivals 160/160. -/
theorem cell6_arrivals :
    iter 160 308903698 = 1 ∧ iter 160 2780133281 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308903698 ↔ P 2780133281 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 83, value 389. -/
theorem cell6_meet : iter 83 308903698 = iter 83 2780133281 := by
  decide +kernel
/-- Cell 7 at j = 4189: u = 35 + 4189*256 = 1072419, B = 617713426, arrivals 161/161. -/
theorem cell7_arrivals :
    iter 161 617713426 = 1 ∧ iter 161 5559420833 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 617713426 ↔ P 5559420833 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 84, value 389. -/
theorem cell7_meet : iter 84 617713426 = iter 84 5559420833 := by
  decide +kernel
/-- Cell 8 at j = 4189: u = 419 + 4189*512 = 2145187, B = 1235627794, arrivals 181/105. -/
theorem cell8_arrivals :
    iter 181 1235627794 = 1 ∧ iter 105 11120650145 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1235627794 ↔ P 11120650145 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 180, value 2. -/
theorem cell8_meet : iter 180 1235627794 = iter 180 11120650145 := by
  decide +kernel
/-- Cell 9 at j = 4189: u = 675 + 4189*1024 = 4290211, B = 2471161618, arrivals 255/163. -/
theorem cell9_arrivals :
    iter 255 2471161618 = 1 ∧ iter 163 22240454561 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2471161618 ↔ P 22240454561 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 254, value 2. -/
theorem cell9_meet : iter 254 2471161618 = iter 254 22240454561 := by
  decide +kernel
/-- Cell 10 at j = 4189: u = 163 + 4189*2048 = 8579235, B = 4941639442, arrivals 164/107. -/
theorem cell10_arrivals :
    iter 164 4941639442 = 1 ∧ iter 107 44474754977 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4941639442 ↔ P 44474754977 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4941639442 ≠ iter k 44474754977 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4189: u = 1187 + 4189*4096 = 17159331, B = 9883774738, arrivals 165/165. -/
theorem cell11_arrivals :
    iter 165 9883774738 = 1 ∧ iter 165 88953972641 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9883774738 ↔ P 88953972641 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 37, value 83582786. -/
theorem cell11_meet : iter 37 9883774738 = iter 37 88953972641 := by
  decide +kernel
/-- Cell 12 at j = 4189: u = 7331 + 4189*8192 = 34323619, B = 19770404626, arrivals 109/231. -/
theorem cell12_arrivals :
    iter 109 19770404626 = 1 ∧ iter 231 177933641633 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19770404626 ↔ P 177933641633 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 230, value 2. -/
theorem cell12_meet : iter 230 19770404626 = iter 230 177933641633 := by
  decide +kernel
/-- Cell 13 at j = 4189: u = 3235 + 4189*16384 = 68635811, B = 39534227218, arrivals 232/167. -/
theorem cell13_arrivals :
    iter 232 39534227218 = 1 ∧ iter 167 355808044961 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39534227218 ↔ P 355808044961 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 39534227218 ≠ iter k 355808044961 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4189: u = 11427 + 4189*32768 = 137276579, B = 79071309586, arrivals 149/260. -/
theorem cell14_arrivals :
    iter 149 79071309586 = 1 ∧ iter 260 711641786273 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79071309586 ↔ P 711641786273 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 79071309586 ≠ iter k 711641786273 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4189: u = 27811 + 4189*131072 = 549088419, B = 316274929426, arrivals 132/170. -/
theorem cell16_arrivals :
    iter 132 316274929426 = 1 ∧ iter 170 2846474364833 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316274929426 ↔ P 2846474364833 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 169, value 2. -/
theorem cell16_meet : iter 169 316274929426 = iter 169 2846474364833 := by
  decide +kernel
/-- Cell 17 at j = 4189: u = 224419 + 4189*262144 = 1098345635, B = 632647085842, arrivals 274/152. -/
theorem cell17_arrivals :
    iter 274 632647085842 = 1 ∧ iter 152 5693823772577 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 632647085842 ↔ P 5693823772577 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 273, value 2. -/
theorem cell17_meet : iter 273 632647085842 = iter 273 5693823772577 := by
  decide +kernel
/-- Cell 18 at j = 4189: u = 93347 + 4189*524288 = 2196335779, B = 1265089408786, arrivals 115/264. -/
theorem cell18_arrivals :
    iter 115 1265089408786 = 1 ∧ iter 264 11385804679073 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1265089408786 ↔ P 11385804679073 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1265089408786 ≠ iter k 11385804679073 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4189: u = 409824419 + 4189*452984832 = 1897963285667, B = 1093226852544274, arrivals 188/261. -/
theorem cell28_arrivals :
    iter 188 1093226852544274 = 1 ∧ iter 261 9839041672898465 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1093226852544274 ↔ P 9839041672898465 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1093226852544274 ≠ iter k 9839041672898465 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 4189: [4, 5, 10, 13, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 77222674 ≠ iter k 695004065 ∧
    iter k 154425106 ≠ iter k 1389825953 ∧
    iter k 4941639442 ≠ iter k 44474754977 ∧
    iter k 39534227218 ≠ iter k 355808044961 ∧
    iter k 79071309586 ≠ iter k 711641786273 ∧
    iter k 1265089408786 ≠ iter k 11385804679073 ∧
    iter k 1093226852544274 ≠ iter k 9839041672898465 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4189
