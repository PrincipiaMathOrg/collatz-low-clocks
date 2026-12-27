set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2435.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2435, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2435 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2435.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2435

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










/-- Cell 0 at j = 2435: u = 0 + 2435*2 = 4870, B = 2805202, arrivals 139/123. -/
theorem cell0_arrivals :
    iter 139 2805202 = 1 ∧ iter 123 25246817 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2805202 ↔ P 25246817 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 138, value 2. -/
theorem cell0_meet : iter 138 2805202 = iter 138 25246817 := by
  decide +kernel
/-- Cell 1 at j = 2435: u = 1 + 2435*4 = 9741, B = 5610898, arrivals 132/132. -/
theorem cell1_arrivals :
    iter 132 5610898 = 1 ∧ iter 132 50498081 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5610898 ↔ P 50498081 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 29, value 49988. -/
theorem cell1_meet : iter 29 5610898 = iter 29 50498081 := by
  decide +kernel
/-- Cell 2 at j = 2435: u = 7 + 2435*8 = 19487, B = 11224594, arrivals 179/174. -/
theorem cell2_arrivals :
    iter 179 11224594 = 1 ∧ iter 174 101021345 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11224594 ↔ P 101021345 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11224594 ≠ iter k 101021345 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2435: u = 11 + 2435*16 = 38971, B = 22447378, arrivals 161/161. -/
theorem cell3_arrivals :
    iter 161 22447378 = 1 ∧ iter 161 202026401 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22447378 ↔ P 202026401 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 135, value 314. -/
theorem cell3_meet : iter 135 22447378 = iter 135 202026401 := by
  decide +kernel
/-- Cell 4 at j = 2435: u = 19 + 2435*32 = 77939, B = 44892946, arrivals 116/303. -/
theorem cell4_arrivals :
    iter 116 44892946 = 1 ∧ iter 303 404036513 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44892946 ↔ P 404036513 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 44892946 ≠ iter k 404036513 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2435: u = 3 + 2435*64 = 155843, B = 89765650, arrivals 125/125. -/
theorem cell5_arrivals :
    iter 125 89765650 = 1 ∧ iter 125 807890849 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89765650 ↔ P 807890849 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 62, value 324620. -/
theorem cell5_meet : iter 62 89765650 = iter 62 807890849 := by
  decide +kernel
/-- Cell 6 at j = 2435: u = 99 + 2435*128 = 311779, B = 179584786, arrivals 94/118. -/
theorem cell6_arrivals :
    iter 94 179584786 = 1 ∧ iter 118 1616263073 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179584786 ↔ P 1616263073 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 117, value 2. -/
theorem cell6_meet : iter 117 179584786 = iter 117 1616263073 := by
  decide +kernel
/-- Cell 7 at j = 2435: u = 35 + 2435*256 = 623395, B = 359075602, arrivals 146/127. -/
theorem cell7_arrivals :
    iter 146 359075602 = 1 ∧ iter 127 3231680417 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 359075602 ↔ P 3231680417 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 359075602 ≠ iter k 3231680417 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2435: u = 419 + 2435*512 = 1247139, B = 718352146, arrivals 96/166. -/
theorem cell8_arrivals :
    iter 96 718352146 = 1 ∧ iter 166 6465169313 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 718352146 ↔ P 6465169313 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 165, value 2. -/
theorem cell8_meet : iter 165 718352146 = iter 165 6465169313 := by
  decide +kernel
/-- Cell 9 at j = 2435: u = 675 + 2435*1024 = 2494115, B = 1436610322, arrivals 167/167. -/
theorem cell9_arrivals :
    iter 167 1436610322 = 1 ∧ iter 167 12929492897 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1436610322 ↔ P 12929492897 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 157, value 11. -/
theorem cell9_meet : iter 157 1436610322 = iter 157 12929492897 := by
  decide +kernel
/-- Cell 10 at j = 2435: u = 163 + 2435*2048 = 4987043, B = 2872536850, arrivals 133/130. -/
theorem cell10_arrivals :
    iter 133 2872536850 = 1 ∧ iter 130 25852831649 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2872536850 ↔ P 25852831649 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2872536850 ≠ iter k 25852831649 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2435: u = 1187 + 2435*4096 = 9974947, B = 5745569554, arrivals 183/169. -/
theorem cell11_arrivals :
    iter 183 5745569554 = 1 ∧ iter 169 51710125985 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5745569554 ↔ P 51710125985 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 182, value 2. -/
theorem cell11_meet : iter 182 5745569554 = iter 182 51710125985 := by
  decide +kernel
/-- Cell 12 at j = 2435: u = 7331 + 2435*8192 = 19954851, B = 11493994258, arrivals 162/208. -/
theorem cell12_arrivals :
    iter 162 11493994258 = 1 ∧ iter 208 103445948321 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11493994258 ↔ P 103445948321 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 207, value 2. -/
theorem cell12_meet : iter 207 11493994258 = iter 207 103445948321 := by
  decide +kernel
/-- Cell 13 at j = 2435: u = 3235 + 2435*16384 = 39898275, B = 22981406482, arrivals 255/274. -/
theorem cell13_arrivals :
    iter 255 22981406482 = 1 ∧ iter 274 206832658337 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22981406482 ↔ P 206832658337 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22981406482 ≠ iter k 206832658337 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2435: u = 11427 + 2435*32768 = 79801507, B = 45965668114, arrivals 172/186. -/
theorem cell14_arrivals :
    iter 172 45965668114 = 1 ∧ iter 186 413691013025 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45965668114 ↔ P 413691013025 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 185, value 2. -/
theorem cell14_meet : iter 185 45965668114 = iter 185 413691013025 := by
  decide +kernel
/-- Cell 16 at j = 2435: u = 27811 + 2435*131072 = 319188131, B = 183852363538, arrivals 204/155. -/
theorem cell16_arrivals :
    iter 204 183852363538 = 1 ∧ iter 155 1654671271841 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183852363538 ↔ P 1654671271841 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 183852363538 ≠ iter k 1654671271841 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2435: u = 224419 + 2435*262144 = 638545059, B = 367801954066, arrivals 175/186. -/
theorem cell17_arrivals :
    iter 175 367801954066 = 1 ∧ iter 186 3310217586593 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 367801954066 ↔ P 3310217586593 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 367801954066 ≠ iter k 3310217586593 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2435: u = 93347 + 2435*524288 = 1276734627, B = 735399145234, arrivals 138/157. -/
theorem cell18_arrivals :
    iter 138 735399145234 = 1 ∧ iter 157 6618592307105 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 735399145234 ↔ P 6618592307105 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 735399145234 ≠ iter k 6618592307105 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2435: u = 409824419 + 2435*452984832 = 1103427890339, B = 635574464835346, arrivals 284/162. -/
theorem cell28_arrivals :
    iter 284 635574464835346 = 1 ∧ iter 162 5720170183518113 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 635574464835346 ↔ P 5720170183518113 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 283, value 2. -/
theorem cell28_meet : iter 283 635574464835346 = iter 283 5720170183518113 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2435: [2, 4, 7, 10, 13, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11224594 ≠ iter k 101021345 ∧
    iter k 44892946 ≠ iter k 404036513 ∧
    iter k 359075602 ≠ iter k 3231680417 ∧
    iter k 2872536850 ≠ iter k 25852831649 ∧
    iter k 22981406482 ≠ iter k 206832658337 ∧
    iter k 183852363538 ≠ iter k 1654671271841 ∧
    iter k 367801954066 ≠ iter k 3310217586593 ∧
    iter k 735399145234 ≠ iter k 6618592307105 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell7_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2435
