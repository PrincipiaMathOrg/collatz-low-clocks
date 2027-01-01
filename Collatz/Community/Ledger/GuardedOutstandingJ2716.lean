set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2716.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2716, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2716 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2716.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2716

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










/-- Cell 0 at j = 2716: u = 0 + 2716*2 = 5432, B = 3128914, arrivals 71/136. -/
theorem cell0_arrivals :
    iter 71 3128914 = 1 ∧ iter 136 28160225 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3128914 ↔ P 28160225 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3128914 ≠ iter k 28160225 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2716: u = 1 + 2716*4 = 10865, B = 6258322, arrivals 72/129. -/
theorem cell1_arrivals :
    iter 72 6258322 = 1 ∧ iter 129 56324897 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6258322 ↔ P 56324897 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6258322 ≠ iter k 56324897 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2716: u = 7 + 2716*8 = 21735, B = 12519442, arrivals 92/92. -/
theorem cell2_arrivals :
    iter 92 12519442 = 1 ∧ iter 92 112674977 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12519442 ↔ P 112674977 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 82, value 11. -/
theorem cell2_meet : iter 82 12519442 = iter 82 112674977 := by
  decide +kernel
/-- Cell 3 at j = 2716: u = 11 + 2716*16 = 43467, B = 25037074, arrivals 188/188. -/
theorem cell3_arrivals :
    iter 188 25037074 = 1 ∧ iter 188 225333665 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25037074 ↔ P 225333665 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 80, value 1651979. -/
theorem cell3_meet : iter 80 25037074 = iter 80 225333665 := by
  decide +kernel
/-- Cell 4 at j = 2716: u = 19 + 2716*32 = 86931, B = 50072338, arrivals 140/121. -/
theorem cell4_arrivals :
    iter 140 50072338 = 1 ∧ iter 121 450651041 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50072338 ↔ P 450651041 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 50072338 ≠ iter k 450651041 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2716: u = 3 + 2716*64 = 173827, B = 100124434, arrivals 141/141. -/
theorem cell5_arrivals :
    iter 141 100124434 = 1 ∧ iter 141 901119905 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100124434 ↔ P 901119905 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 60, value 482780. -/
theorem cell5_meet : iter 60 100124434 = iter 60 901119905 := by
  decide +kernel
/-- Cell 6 at j = 2716: u = 99 + 2716*128 = 347747, B = 200302354, arrivals 80/123. -/
theorem cell6_arrivals :
    iter 80 200302354 = 1 ∧ iter 123 1802721185 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200302354 ↔ P 1802721185 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 200302354 ≠ iter k 1802721185 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2716: u = 35 + 2716*256 = 695331, B = 400510738, arrivals 135/135. -/
theorem cell7_arrivals :
    iter 135 400510738 = 1 ∧ iter 135 3604596641 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 400510738 ↔ P 3604596641 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 40096298. -/
theorem cell7_meet : iter 16 400510738 = iter 16 3604596641 := by
  decide +kernel
/-- Cell 8 at j = 2716: u = 419 + 2716*512 = 1391011, B = 801222418, arrivals 117/79. -/
theorem cell8_arrivals :
    iter 117 801222418 = 1 ∧ iter 79 7211001761 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 801222418 ↔ P 7211001761 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 116, value 2. -/
theorem cell8_meet : iter 116 801222418 = iter 116 7211001761 := by
  decide +kernel
/-- Cell 9 at j = 2716: u = 675 + 2716*1024 = 2781859, B = 1602350866, arrivals 80/232. -/
theorem cell9_arrivals :
    iter 80 1602350866 = 1 ∧ iter 232 14421157793 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1602350866 ↔ P 14421157793 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 231, value 2. -/
theorem cell9_meet : iter 231 1602350866 = iter 231 14421157793 := by
  decide +kernel
/-- Cell 10 at j = 2716: u = 163 + 2716*2048 = 5562531, B = 3204017938, arrivals 146/146. -/
theorem cell10_arrivals :
    iter 146 3204017938 = 1 ∧ iter 146 28836161441 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3204017938 ↔ P 28836161441 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 75, value 38189. -/
theorem cell10_meet : iter 75 3204017938 = iter 75 28836161441 := by
  decide +kernel
/-- Cell 11 at j = 2716: u = 1187 + 2716*4096 = 11125923, B = 6408531730, arrivals 147/147. -/
theorem cell11_arrivals :
    iter 147 6408531730 = 1 ∧ iter 147 57676785569 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6408531730 ↔ P 57676785569 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 33, value 289035560. -/
theorem cell11_meet : iter 33 6408531730 = iter 33 57676785569 := by
  decide +kernel
/-- Cell 12 at j = 2716: u = 7331 + 2716*8192 = 22256803, B = 12819918610, arrivals 83/186. -/
theorem cell12_arrivals :
    iter 83 12819918610 = 1 ∧ iter 186 115379267489 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12819918610 ↔ P 115379267489 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12819918610 ≠ iter k 115379267489 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2716: u = 3235 + 2716*16384 = 44502179, B = 25633255186, arrivals 206/206. -/
theorem cell13_arrivals :
    iter 206 25633255186 = 1 ∧ iter 206 230699296673 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25633255186 ↔ P 230699296673 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 105, value 12251. -/
theorem cell13_meet : iter 105 25633255186 = iter 105 230699296673 := by
  decide +kernel
/-- Cell 14 at j = 2716: u = 11427 + 2716*32768 = 89009315, B = 51269365522, arrivals 199/131. -/
theorem cell14_arrivals :
    iter 199 51269365522 = 1 ∧ iter 131 461424289697 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51269365522 ↔ P 461424289697 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 198, value 2. -/
theorem cell14_meet : iter 198 51269365522 = iter 198 461424289697 := by
  decide +kernel
/-- Cell 16 at j = 2716: u = 27811 + 2716*131072 = 356019363, B = 205067153170, arrivals 106/201. -/
theorem cell16_arrivals :
    iter 106 205067153170 = 1 ∧ iter 201 1845604378529 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205067153170 ↔ P 1845604378529 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 205067153170 ≠ iter k 1845604378529 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2716: u = 224419 + 2716*262144 = 712207523, B = 410231533330, arrivals 145/218. -/
theorem cell17_arrivals :
    iter 145 410231533330 = 1 ∧ iter 218 3692083799969 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 410231533330 ↔ P 3692083799969 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 410231533330 ≠ iter k 3692083799969 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2716: u = 93347 + 2716*524288 = 1424059555, B = 820258303762, arrivals 192/219. -/
theorem cell18_arrivals :
    iter 192 820258303762 = 1 ∧ iter 219 7382324733857 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 820258303762 ↔ P 7382324733857 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 820258303762 ≠ iter k 7382324733857 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2716: u = 409824419 + 2716*452984832 = 1230716628131, B = 708892777803538, arrivals 224/216. -/
theorem cell28_arrivals :
    iter 224 708892777803538 = 1 ∧ iter 216 6380035000231841 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 708892777803538 ↔ P 6380035000231841 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 223, value 2. -/
theorem cell28_meet : iter 223 708892777803538 = iter 223 6380035000231841 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2716: [0, 1, 4, 6, 12, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3128914 ≠ iter k 28160225 ∧
    iter k 6258322 ≠ iter k 56324897 ∧
    iter k 50072338 ≠ iter k 450651041 ∧
    iter k 200302354 ≠ iter k 1802721185 ∧
    iter k 12819918610 ≠ iter k 115379267489 ∧
    iter k 205067153170 ≠ iter k 1845604378529 ∧
    iter k 410231533330 ≠ iter k 3692083799969 ∧
    iter k 820258303762 ≠ iter k 7382324733857 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2716
