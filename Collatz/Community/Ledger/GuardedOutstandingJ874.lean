set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 874.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 874, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 874 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 874.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ874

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










/-- Cell 0 at j = 874: u = 0 + 874*2 = 1748, B = 1006930, arrivals 101/139. -/
theorem cell0_arrivals :
    iter 101 1006930 = 1 ∧ iter 139 9062369 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1006930 ↔ P 9062369 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 138, value 2. -/
theorem cell0_meet : iter 138 1006930 = iter 138 9062369 := by
  decide +kernel
/-- Cell 1 at j = 874: u = 1 + 874*4 = 3497, B = 2014354, arrivals 121/94. -/
theorem cell1_arrivals :
    iter 121 2014354 = 1 ∧ iter 94 18129185 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2014354 ↔ P 18129185 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2014354 ≠ iter k 18129185 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 874: u = 7 + 874*8 = 6999, B = 4031506, arrivals 65/206. -/
theorem cell2_arrivals :
    iter 65 4031506 = 1 ∧ iter 206 36283553 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4031506 ↔ P 36283553 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4031506 ≠ iter k 36283553 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 874: u = 11 + 874*16 = 13995, B = 8061202, arrivals 131/131. -/
theorem cell3_arrivals :
    iter 131 8061202 = 1 ∧ iter 131 72550817 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8061202 ↔ P 72550817 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 104, value 209. -/
theorem cell3_meet : iter 104 8061202 = iter 104 72550817 := by
  decide +kernel
/-- Cell 4 at j = 874: u = 19 + 874*32 = 27987, B = 16120594, arrivals 67/151. -/
theorem cell4_arrivals :
    iter 67 16120594 = 1 ∧ iter 151 145085345 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16120594 ↔ P 145085345 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 150, value 2. -/
theorem cell4_meet : iter 150 16120594 = iter 150 145085345 := by
  decide +kernel
/-- Cell 5 at j = 874: u = 3 + 874*64 = 55939, B = 32220946, arrivals 144/144. -/
theorem cell5_arrivals :
    iter 144 32220946 = 1 ∧ iter 144 289988513 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32220946 ↔ P 289988513 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 81, value 1460. -/
theorem cell5_meet : iter 81 32220946 = iter 81 289988513 := by
  decide +kernel
/-- Cell 6 at j = 874: u = 99 + 874*128 = 111971, B = 64495378, arrivals 134/134. -/
theorem cell6_arrivals :
    iter 134 64495378 = 1 ∧ iter 134 580458401 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64495378 ↔ P 580458401 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 107, value 209. -/
theorem cell6_meet : iter 107 64495378 = iter 107 580458401 := by
  decide +kernel
/-- Cell 7 at j = 874: u = 35 + 874*256 = 223779, B = 128896786, arrivals 100/146. -/
theorem cell7_arrivals :
    iter 100 128896786 = 1 ∧ iter 146 1160071073 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128896786 ↔ P 1160071073 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 145, value 2. -/
theorem cell7_meet : iter 145 128896786 = iter 145 1160071073 := by
  decide +kernel
/-- Cell 8 at j = 874: u = 419 + 874*512 = 447907, B = 257994514, arrivals 166/166. -/
theorem cell8_arrivals :
    iter 166 257994514 = 1 ∧ iter 166 2321950625 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257994514 ↔ P 2321950625 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 65378603. -/
theorem cell8_meet : iter 21 257994514 = iter 21 2321950625 := by
  decide +kernel
/-- Cell 9 at j = 874: u = 675 + 874*1024 = 895651, B = 515895058, arrivals 72/137. -/
theorem cell9_arrivals :
    iter 72 515895058 = 1 ∧ iter 137 4643055521 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 515895058 ↔ P 4643055521 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 515895058 ≠ iter k 4643055521 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 874: u = 163 + 874*2048 = 1790115, B = 1031106322, arrivals 111/111. -/
theorem cell10_arrivals :
    iter 111 1031106322 = 1 ∧ iter 111 9279956897 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1031106322 ↔ P 9279956897 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 57, value 491033. -/
theorem cell10_meet : iter 57 1031106322 = iter 57 9279956897 := by
  decide +kernel
/-- Cell 11 at j = 874: u = 1187 + 874*4096 = 3581091, B = 2062708498, arrivals 261/139. -/
theorem cell11_arrivals :
    iter 261 2062708498 = 1 ∧ iter 139 18564376481 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2062708498 ↔ P 18564376481 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 260, value 2. -/
theorem cell11_meet : iter 260 2062708498 = iter 260 18564376481 := by
  decide +kernel
/-- Cell 12 at j = 874: u = 7331 + 874*8192 = 7167139, B = 4128272146, arrivals 132/216. -/
theorem cell12_arrivals :
    iter 132 4128272146 = 1 ∧ iter 216 37154449313 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4128272146 ↔ P 37154449313 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 215, value 2. -/
theorem cell12_meet : iter 215 4128272146 = iter 215 37154449313 := by
  decide +kernel
/-- Cell 13 at j = 874: u = 3235 + 874*16384 = 14322851, B = 8249962258, arrivals 114/179. -/
theorem cell13_arrivals :
    iter 114 8249962258 = 1 ∧ iter 179 74249660321 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8249962258 ↔ P 74249660321 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 8249962258 ≠ iter k 74249660321 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 874: u = 11427 + 874*32768 = 28650659, B = 16502779666, arrivals 199/180. -/
theorem cell14_arrivals :
    iter 199 16502779666 = 1 ∧ iter 180 148525016993 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16502779666 ↔ P 148525016993 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 16502779666 ≠ iter k 148525016993 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 874: u = 27811 + 874*131072 = 114584739, B = 66000809746, arrivals 109/155. -/
theorem cell16_arrivals :
    iter 109 66000809746 = 1 ∧ iter 155 594007287713 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66000809746 ↔ P 594007287713 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 154, value 2. -/
theorem cell16_meet : iter 154 66000809746 = iter 154 594007287713 := by
  decide +kernel
/-- Cell 17 at j = 874: u = 224419 + 874*262144 = 229338275, B = 132098846482, arrivals 221/175. -/
theorem cell17_arrivals :
    iter 221 132098846482 = 1 ∧ iter 175 1188889618337 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132098846482 ↔ P 1188889618337 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 220, value 2. -/
theorem cell17_meet : iter 220 132098846482 = iter 220 1188889618337 := by
  decide +kernel
/-- Cell 18 at j = 874: u = 93347 + 874*524288 = 458321059, B = 263992930066, arrivals 268/268. -/
theorem cell18_arrivals :
    iter 268 263992930066 = 1 ∧ iter 268 2375936370593 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263992930066 ↔ P 2375936370593 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 109, value 212870. -/
theorem cell18_meet : iter 109 263992930066 = iter 109 2375936370593 := by
  decide +kernel
/-- Cell 28 at j = 874: u = 409824419 + 874*452984832 = 396318567587, B = 228279494930194, arrivals 181/330. -/
theorem cell28_arrivals :
    iter 181 228279494930194 = 1 ∧ iter 330 2054515454371745 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228279494930194 ↔ P 2054515454371745 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 228279494930194 ≠ iter k 2054515454371745 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 874: [1, 2, 9, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2014354 ≠ iter k 18129185 ∧
    iter k 4031506 ≠ iter k 36283553 ∧
    iter k 515895058 ≠ iter k 4643055521 ∧
    iter k 8249962258 ≠ iter k 74249660321 ∧
    iter k 16502779666 ≠ iter k 148525016993 ∧
    iter k 228279494930194 ≠ iter k 2054515454371745 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ874
