set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1293.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1293, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1293 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1293.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1293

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










/-- Cell 0 at j = 1293: u = 0 + 1293*2 = 2586, B = 1489618, arrivals 81/138. -/
theorem cell0_arrivals :
    iter 81 1489618 = 1 ∧ iter 138 13406561 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1489618 ↔ P 13406561 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1489618 ≠ iter k 13406561 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1293: u = 1 + 1293*4 = 5173, B = 2979730, arrivals 85/120. -/
theorem cell1_arrivals :
    iter 85 2979730 = 1 ∧ iter 120 26817569 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2979730 ↔ P 26817569 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2979730 ≠ iter k 26817569 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1293: u = 7 + 1293*8 = 10351, B = 5962258, arrivals 83/159. -/
theorem cell2_arrivals :
    iter 83 5962258 = 1 ∧ iter 159 53660321 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5962258 ↔ P 53660321 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 158, value 2. -/
theorem cell2_meet : iter 158 5962258 = iter 158 53660321 := by
  decide +kernel
/-- Cell 3 at j = 1293: u = 11 + 1293*16 = 20699, B = 11922706, arrivals 84/141. -/
theorem cell3_arrivals :
    iter 84 11922706 = 1 ∧ iter 141 107304353 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11922706 ↔ P 107304353 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 11922706 ≠ iter k 107304353 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1293: u = 19 + 1293*32 = 41395, B = 23843602, arrivals 112/112. -/
theorem cell4_arrivals :
    iter 112 23843602 = 1 ∧ iter 112 214592417 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23843602 ↔ P 214592417 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 64, value 21557. -/
theorem cell4_meet : iter 64 23843602 = iter 64 214592417 := by
  decide +kernel
/-- Cell 5 at j = 1293: u = 3 + 1293*64 = 82755, B = 47666962, arrivals 162/135. -/
theorem cell5_arrivals :
    iter 162 47666962 = 1 ∧ iter 135 429002657 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47666962 ↔ P 429002657 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 47666962 ≠ iter k 429002657 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1293: u = 99 + 1293*128 = 165603, B = 95387410, arrivals 163/274. -/
theorem cell6_arrivals :
    iter 163 95387410 = 1 ∧ iter 274 858486689 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95387410 ↔ P 858486689 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 95387410 ≠ iter k 858486689 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1293: u = 35 + 1293*256 = 331043, B = 190680850, arrivals 88/126. -/
theorem cell7_arrivals :
    iter 88 190680850 = 1 ∧ iter 126 1716127649 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190680850 ↔ P 1716127649 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 125, value 2. -/
theorem cell7_meet : iter 125 190680850 = iter 125 1716127649 := by
  decide +kernel
/-- Cell 8 at j = 1293: u = 419 + 1293*512 = 662435, B = 381562642, arrivals 89/92. -/
theorem cell8_arrivals :
    iter 89 381562642 = 1 ∧ iter 92 3434063777 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 381562642 ↔ P 3434063777 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 381562642 ≠ iter k 3434063777 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1293: u = 675 + 1293*1024 = 1324707, B = 763031314, arrivals 147/120. -/
theorem cell9_arrivals :
    iter 147 763031314 = 1 ∧ iter 120 6867281825 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 763031314 ↔ P 6867281825 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 763031314 ≠ iter k 6867281825 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1293: u = 163 + 1293*2048 = 2648227, B = 1525378834, arrivals 167/194. -/
theorem cell10_arrivals :
    iter 167 1525378834 = 1 ∧ iter 194 13728409505 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1525378834 ↔ P 13728409505 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1525378834 ≠ iter k 13728409505 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1293: u = 1187 + 1293*4096 = 5297315, B = 3051253522, arrivals 92/203. -/
theorem cell11_arrivals :
    iter 92 3051253522 = 1 ∧ iter 203 27461281697 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3051253522 ↔ P 27461281697 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3051253522 ≠ iter k 27461281697 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1293: u = 7331 + 1293*8192 = 10599587, B = 6105362194, arrivals 93/169. -/
theorem cell12_arrivals :
    iter 93 6105362194 = 1 ∧ iter 169 54948259745 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6105362194 ↔ P 54948259745 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 168, value 2. -/
theorem cell12_meet : iter 168 6105362194 = iter 168 54948259745 := by
  decide +kernel
/-- Cell 13 at j = 1293: u = 3235 + 1293*16384 = 21187747, B = 12204142354, arrivals 94/170. -/
theorem cell13_arrivals :
    iter 94 12204142354 = 1 ∧ iter 170 109837281185 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12204142354 ↔ P 109837281185 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 169, value 2. -/
theorem cell13_meet : iter 169 12204142354 = iter 169 109837281185 := by
  decide +kernel
/-- Cell 14 at j = 1293: u = 11427 + 1293*32768 = 42380451, B = 24411139858, arrivals 133/255. -/
theorem cell14_arrivals :
    iter 133 24411139858 = 1 ∧ iter 255 219700258721 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24411139858 ↔ P 219700258721 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 254, value 2. -/
theorem cell14_meet : iter 254 24411139858 = iter 254 219700258721 := by
  decide +kernel
/-- Cell 16 at j = 1293: u = 27811 + 1293*131072 = 169503907, B = 97634250514, arrivals 208/111. -/
theorem cell16_arrivals :
    iter 208 97634250514 = 1 ∧ iter 111 878708254625 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97634250514 ↔ P 878708254625 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 97634250514 ≠ iter k 878708254625 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1293: u = 224419 + 1293*262144 = 339176611, B = 195365728018, arrivals 125/266. -/
theorem cell17_arrivals :
    iter 125 195365728018 = 1 ∧ iter 266 1758291552161 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195365728018 ↔ P 1758291552161 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 195365728018 ≠ iter k 1758291552161 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1293: u = 93347 + 1293*524288 = 677997731, B = 390526693138, arrivals 175/248. -/
theorem cell18_arrivals :
    iter 175 390526693138 = 1 ∧ iter 248 3514740238241 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 390526693138 ↔ P 3514740238241 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 390526693138 ≠ iter k 3514740238241 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1293: u = 409824419 + 1293*452984832 = 586119212195, B = 337604666224402, arrivals 245/207. -/
theorem cell28_arrivals :
    iter 245 337604666224402 = 1 ∧ iter 207 3038441996019617 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 337604666224402 ↔ P 3038441996019617 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 244, value 2. -/
theorem cell28_meet : iter 244 337604666224402 = iter 244 3038441996019617 := by
  decide +kernel
/-- The 12 opposite-parity cells at j = 1293: [0, 1, 3, 5, 6, 8, 9, 10, 11, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1489618 ≠ iter k 13406561 ∧
    iter k 2979730 ≠ iter k 26817569 ∧
    iter k 11922706 ≠ iter k 107304353 ∧
    iter k 47666962 ≠ iter k 429002657 ∧
    iter k 95387410 ≠ iter k 858486689 ∧
    iter k 381562642 ≠ iter k 3434063777 ∧
    iter k 763031314 ≠ iter k 6867281825 ∧
    iter k 1525378834 ≠ iter k 13728409505 ∧
    iter k 3051253522 ≠ iter k 27461281697 ∧
    iter k 97634250514 ≠ iter k 878708254625 ∧
    iter k 195365728018 ≠ iter k 1758291552161 ∧
    iter k 390526693138 ≠ iter k 3514740238241 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1293
