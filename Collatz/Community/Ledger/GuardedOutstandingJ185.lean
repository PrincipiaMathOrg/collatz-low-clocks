set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 185.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 185, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 185 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 185.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ185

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










/-- Cell 0 at j = 185: u = 0 + 185*2 = 370, B = 213202, arrivals 56/140. -/
theorem cell0_arrivals :
    iter 56 213202 = 1 ∧ iter 140 1918817 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213202 ↔ P 1918817 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 139, value 2. -/
theorem cell0_meet : iter 139 213202 = iter 139 1918817 := by
  decide +kernel
/-- Cell 1 at j = 185: u = 1 + 185*4 = 741, B = 426898, arrivals 52/84. -/
theorem cell1_arrivals :
    iter 52 426898 = 1 ∧ iter 84 3842081 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 426898 ↔ P 3842081 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 83, value 2. -/
theorem cell1_meet : iter 83 426898 = iter 83 3842081 := by
  decide +kernel
/-- Cell 2 at j = 185: u = 7 + 185*8 = 1487, B = 856594, arrivals 69/180. -/
theorem cell2_arrivals :
    iter 69 856594 = 1 ∧ iter 180 7709345 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 856594 ↔ P 7709345 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 856594 ≠ iter k 7709345 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 185: u = 11 + 185*16 = 2971, B = 1711378, arrivals 78/116. -/
theorem cell3_arrivals :
    iter 78 1711378 = 1 ∧ iter 116 15402401 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1711378 ↔ P 15402401 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 115, value 2. -/
theorem cell3_meet : iter 115 1711378 = iter 115 15402401 := by
  decide +kernel
/-- Cell 4 at j = 185: u = 19 + 185*32 = 5939, B = 3420946, arrivals 144/144. -/
theorem cell4_arrivals :
    iter 144 3420946 = 1 ∧ iter 144 30788513 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3420946 ↔ P 30788513 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 78, value 47. -/
theorem cell4_meet : iter 78 3420946 = iter 78 30788513 := by
  decide +kernel
/-- Cell 5 at j = 185: u = 3 + 185*64 = 11843, B = 6821650, arrivals 137/80. -/
theorem cell5_arrivals :
    iter 137 6821650 = 1 ∧ iter 80 61394849 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6821650 ↔ P 61394849 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 6821650 ≠ iter k 61394849 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 185: u = 99 + 185*128 = 23779, B = 13696786, arrivals 184/184. -/
theorem cell6_arrivals :
    iter 184 13696786 = 1 ∧ iter 184 123271073 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13696786 ↔ P 123271073 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 1542629. -/
theorem cell6_meet : iter 19 13696786 = iter 19 123271073 := by
  decide +kernel
/-- Cell 7 at j = 185: u = 35 + 185*256 = 47395, B = 27299602, arrivals 139/139. -/
theorem cell7_arrivals :
    iter 139 27299602 = 1 ∧ iter 139 245696417 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27299602 ↔ P 245696417 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 4099565. -/
theorem cell7_meet : iter 17 27299602 = iter 17 245696417 := by
  decide +kernel
/-- Cell 8 at j = 185: u = 419 + 185*512 = 95139, B = 54800146, arrivals 110/110. -/
theorem cell8_arrivals :
    iter 110 54800146 = 1 ∧ iter 110 493201313 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54800146 ↔ P 493201313 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 32, value 1647722. -/
theorem cell8_meet : iter 32 54800146 = iter 32 493201313 := by
  decide +kernel
/-- Cell 9 at j = 185: u = 675 + 185*1024 = 190115, B = 109506322, arrivals 141/65. -/
theorem cell9_arrivals :
    iter 141 109506322 = 1 ∧ iter 65 985556897 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109506322 ↔ P 985556897 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 140, value 2. -/
theorem cell9_meet : iter 140 109506322 = iter 140 985556897 := by
  decide +kernel
/-- Cell 10 at j = 185: u = 163 + 185*2048 = 379043, B = 218328850, arrivals 123/150. -/
theorem cell10_arrivals :
    iter 123 218328850 = 1 ∧ iter 150 1964959649 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218328850 ↔ P 1964959649 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 218328850 ≠ iter k 1964959649 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 185: u = 1187 + 185*4096 = 758947, B = 437153554, arrivals 94/94. -/
theorem cell11_arrivals :
    iter 94 437153554 = 1 ∧ iter 94 3934381985 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 437153554 ↔ P 3934381985 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 71, value 344. -/
theorem cell11_meet : iter 71 437153554 = iter 71 3934381985 := by
  decide +kernel
/-- Cell 12 at j = 185: u = 7331 + 185*8192 = 1522851, B = 877162258, arrivals 152/236. -/
theorem cell12_arrivals :
    iter 152 877162258 = 1 ∧ iter 236 7894460321 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 877162258 ↔ P 7894460321 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 235, value 2. -/
theorem cell12_meet : iter 235 877162258 = iter 235 7894460321 := by
  decide +kernel
/-- Cell 13 at j = 185: u = 3235 + 185*16384 = 3034275, B = 1747742482, arrivals 107/237. -/
theorem cell13_arrivals :
    iter 107 1747742482 = 1 ∧ iter 237 15729682337 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1747742482 ↔ P 15729682337 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 236, value 2. -/
theorem cell13_meet : iter 236 1747742482 = iter 236 15729682337 := by
  decide +kernel
/-- Cell 14 at j = 185: u = 11427 + 185*32768 = 6073507, B = 3498340114, arrivals 149/165. -/
theorem cell14_arrivals :
    iter 149 3498340114 = 1 ∧ iter 165 31485061025 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3498340114 ↔ P 31485061025 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 164, value 2. -/
theorem cell14_meet : iter 164 3498340114 = iter 164 31485061025 := by
  decide +kernel
/-- Cell 16 at j = 185: u = 27811 + 185*131072 = 24276131, B = 13983051538, arrivals 240/240. -/
theorem cell16_arrivals :
    iter 240 13983051538 = 1 ∧ iter 240 125847463841 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13983051538 ↔ P 125847463841 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 23357747. -/
theorem cell16_meet : iter 33 13983051538 = iter 33 125847463841 := by
  decide +kernel
/-- Cell 17 at j = 185: u = 224419 + 185*262144 = 48721059, B = 28063330066, arrivals 119/260. -/
theorem cell17_arrivals :
    iter 119 28063330066 = 1 ∧ iter 260 252569970593 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28063330066 ↔ P 252569970593 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 28063330066 ≠ iter k 252569970593 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 185: u = 93347 + 185*524288 = 97086627, B = 55921897234, arrivals 101/242. -/
theorem cell18_arrivals :
    iter 101 55921897234 = 1 ∧ iter 242 503297075105 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55921897234 ↔ P 503297075105 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 55921897234 ≠ iter k 503297075105 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 185: u = 409824419 + 185*452984832 = 84212018339, B = 48506122563346, arrivals 190/144. -/
theorem cell28_arrivals :
    iter 190 48506122563346 = 1 ∧ iter 144 436555103070113 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48506122563346 ↔ P 436555103070113 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 189, value 2. -/
theorem cell28_meet : iter 189 48506122563346 = iter 189 436555103070113 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 185: [2, 5, 10, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 856594 ≠ iter k 7709345 ∧
    iter k 6821650 ≠ iter k 61394849 ∧
    iter k 218328850 ≠ iter k 1964959649 ∧
    iter k 28063330066 ≠ iter k 252569970593 ∧
    iter k 55921897234 ≠ iter k 503297075105 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell10_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ185
