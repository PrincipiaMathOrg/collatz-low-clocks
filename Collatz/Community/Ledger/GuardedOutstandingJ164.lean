set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 164.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 164, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 164 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 164.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ164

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










/-- Cell 0 at j = 164: u = 0 + 164*2 = 328, B = 189010, arrivals 86/162. -/
theorem cell0_arrivals :
    iter 86 189010 = 1 ∧ iter 162 1701089 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189010 ↔ P 1701089 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 161, value 2. -/
theorem cell0_meet : iter 161 189010 = iter 161 1701089 := by
  decide +kernel
/-- Cell 1 at j = 164: u = 1 + 164*4 = 657, B = 378514, arrivals 98/79. -/
theorem cell1_arrivals :
    iter 98 378514 = 1 ∧ iter 79 3406625 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 378514 ↔ P 3406625 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 378514 ≠ iter k 3406625 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 164: u = 7 + 164*8 = 1319, B = 759826, arrivals 145/72. -/
theorem cell2_arrivals :
    iter 145 759826 = 1 ∧ iter 72 6838433 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 759826 ↔ P 6838433 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 759826 ≠ iter k 6838433 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 164: u = 11 + 164*16 = 2635, B = 1517842, arrivals 127/89. -/
theorem cell3_arrivals :
    iter 127 1517842 = 1 ∧ iter 89 13660577 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1517842 ↔ P 13660577 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 126, value 2. -/
theorem cell3_meet : iter 126 1517842 = iter 126 13660577 := by
  decide +kernel
/-- Cell 4 at j = 164: u = 19 + 164*32 = 5267, B = 3033874, arrivals 139/139. -/
theorem cell4_arrivals :
    iter 139 3033874 = 1 ∧ iter 139 27304865 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3033874 ↔ P 27304865 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 20, value 170849. -/
theorem cell4_meet : iter 20 3033874 = iter 20 27304865 := by
  decide +kernel
/-- Cell 5 at j = 164: u = 3 + 164*64 = 10499, B = 6047506, arrivals 232/91. -/
theorem cell5_arrivals :
    iter 232 6047506 = 1 ∧ iter 91 54427553 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6047506 ↔ P 54427553 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 6047506 ≠ iter k 54427553 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 164: u = 99 + 164*128 = 21091, B = 12148498, arrivals 271/271. -/
theorem cell6_arrivals :
    iter 271 12148498 = 1 ∧ iter 271 109336481 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12148498 ↔ P 109336481 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 31, value 730559. -/
theorem cell6_meet : iter 31 12148498 = iter 31 109336481 := by
  decide +kernel
/-- Cell 7 at j = 164: u = 35 + 164*256 = 42019, B = 24203026, arrivals 169/169. -/
theorem cell7_arrivals :
    iter 169 24203026 = 1 ∧ iter 169 217827233 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24203026 ↔ P 217827233 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 2423036. -/
theorem cell7_meet : iter 16 24203026 = iter 16 217827233 := by
  decide +kernel
/-- Cell 8 at j = 164: u = 419 + 164*512 = 84387, B = 48606994, arrivals 124/132. -/
theorem cell8_arrivals :
    iter 124 48606994 = 1 ∧ iter 132 437462945 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48606994 ↔ P 437462945 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 131, value 2. -/
theorem cell8_meet : iter 131 48606994 = iter 131 437462945 := by
  decide +kernel
/-- Cell 9 at j = 164: u = 675 + 164*1024 = 168611, B = 97120018, arrivals 152/133. -/
theorem cell9_arrivals :
    iter 152 97120018 = 1 ∧ iter 133 874080161 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97120018 ↔ P 874080161 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 97120018 ≠ iter k 874080161 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 164: u = 163 + 164*2048 = 336035, B = 193556242, arrivals 69/210. -/
theorem cell10_arrivals :
    iter 69 193556242 = 1 ∧ iter 210 1742006177 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193556242 ↔ P 1742006177 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 193556242 ≠ iter k 1742006177 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 164: u = 1187 + 164*4096 = 672931, B = 387608338, arrivals 135/135. -/
theorem cell11_arrivals :
    iter 135 387608338 = 1 ∧ iter 135 3488475041 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 387608338 ↔ P 3488475041 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 6139010. -/
theorem cell11_meet : iter 25 387608338 = iter 25 3488475041 := by
  decide +kernel
/-- Cell 12 at j = 164: u = 7331 + 164*8192 = 1350819, B = 778071826, arrivals 174/150. -/
theorem cell12_arrivals :
    iter 174 778071826 = 1 ∧ iter 150 7002646433 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 778071826 ↔ P 7002646433 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 173, value 2. -/
theorem cell12_meet : iter 173 778071826 = iter 173 7002646433 := by
  decide +kernel
/-- Cell 13 at j = 164: u = 3235 + 164*16384 = 2690211, B = 1549561618, arrivals 148/148. -/
theorem cell13_arrivals :
    iter 148 1549561618 = 1 ∧ iter 148 13946054561 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1549561618 ↔ P 13946054561 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 80, value 5195. -/
theorem cell13_meet : iter 80 1549561618 = iter 80 13946054561 := by
  decide +kernel
/-- Cell 14 at j = 164: u = 11427 + 164*32768 = 5385379, B = 3101978386, arrivals 176/214. -/
theorem cell14_arrivals :
    iter 176 3101978386 = 1 ∧ iter 214 27917805473 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3101978386 ↔ P 27917805473 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 213, value 2. -/
theorem cell14_meet : iter 213 3101978386 = iter 213 27917805473 := by
  decide +kernel
/-- Cell 16 at j = 164: u = 27811 + 164*131072 = 21523619, B = 12397604626, arrivals 140/140. -/
theorem cell16_arrivals :
    iter 140 12397604626 = 1 ∧ iter 140 111578441633 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12397604626 ↔ P 111578441633 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 64, value 3736109. -/
theorem cell16_meet : iter 64 12397604626 = iter 64 111578441633 := by
  decide +kernel
/-- Cell 17 at j = 164: u = 224419 + 164*262144 = 43216035, B = 24892436242, arrivals 141/206. -/
theorem cell17_arrivals :
    iter 141 24892436242 = 1 ∧ iter 206 224031926177 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24892436242 ↔ P 224031926177 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 24892436242 ≠ iter k 224031926177 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 164: u = 93347 + 164*524288 = 86076579, B = 49580109586, arrivals 134/156. -/
theorem cell18_arrivals :
    iter 134 49580109586 = 1 ∧ iter 156 446220986273 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49580109586 ↔ P 446220986273 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 155, value 2. -/
theorem cell18_meet : iter 155 49580109586 = iter 155 446220986273 := by
  decide +kernel
/-- Cell 28 at j = 164: u = 409824419 + 164*452984832 = 74699336867, B = 43026818035474, arrivals 215/161. -/
theorem cell28_arrivals :
    iter 215 43026818035474 = 1 ∧ iter 161 387241362319265 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43026818035474 ↔ P 387241362319265 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 214, value 2. -/
theorem cell28_meet : iter 214 43026818035474 = iter 214 387241362319265 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 164: [1, 2, 5, 9, 10, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 378514 ≠ iter k 3406625 ∧
    iter k 759826 ≠ iter k 6838433 ∧
    iter k 6047506 ≠ iter k 54427553 ∧
    iter k 97120018 ≠ iter k 874080161 ∧
    iter k 193556242 ≠ iter k 1742006177 ∧
    iter k 24892436242 ≠ iter k 224031926177 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ164
