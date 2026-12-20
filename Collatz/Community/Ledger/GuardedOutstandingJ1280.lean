set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1280.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1280, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1280 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1280.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1280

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










/-- Cell 0 at j = 1280: u = 0 + 1280*2 = 2560, B = 1474642, arrivals 165/222. -/
theorem cell0_arrivals :
    iter 165 1474642 = 1 ∧ iter 222 13271777 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1474642 ↔ P 13271777 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1474642 ≠ iter k 13271777 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1280: u = 1 + 1280*4 = 5121, B = 2949778, arrivals 74/204. -/
theorem cell1_arrivals :
    iter 74 2949778 = 1 ∧ iter 204 26548001 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2949778 ↔ P 26548001 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 203, value 2. -/
theorem cell1_meet : iter 203 2949778 = iter 203 26548001 := by
  decide +kernel
/-- Cell 2 at j = 1280: u = 7 + 1280*8 = 10247, B = 5902354, arrivals 64/97. -/
theorem cell2_arrivals :
    iter 64 5902354 = 1 ∧ iter 97 53121185 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5902354 ↔ P 53121185 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5902354 ≠ iter k 53121185 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1280: u = 11 + 1280*16 = 20491, B = 11802898, arrivals 168/114. -/
theorem cell3_arrivals :
    iter 168 11802898 = 1 ∧ iter 114 106226081 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11802898 ↔ P 106226081 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 167, value 2. -/
theorem cell3_meet : iter 167 11802898 = iter 167 106226081 := by
  decide +kernel
/-- Cell 4 at j = 1280: u = 19 + 1280*32 = 40979, B = 23603986, arrivals 77/161. -/
theorem cell4_arrivals :
    iter 77 23603986 = 1 ∧ iter 161 212435873 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23603986 ↔ P 212435873 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 160, value 2. -/
theorem cell4_meet : iter 160 23603986 = iter 160 212435873 := by
  decide +kernel
/-- Cell 5 at j = 1280: u = 3 + 1280*64 = 81923, B = 47187730, arrivals 189/162. -/
theorem cell5_arrivals :
    iter 189 47187730 = 1 ∧ iter 162 424689569 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47187730 ↔ P 424689569 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 47187730 ≠ iter k 424689569 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1280: u = 99 + 1280*128 = 163939, B = 94428946, arrivals 228/163. -/
theorem cell6_arrivals :
    iter 228 94428946 = 1 ∧ iter 163 849860513 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94428946 ↔ P 849860513 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 94428946 ≠ iter k 849860513 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1280: u = 35 + 1280*256 = 327715, B = 188763922, arrivals 164/164. -/
theorem cell7_arrivals :
    iter 164 188763922 = 1 ∧ iter 164 1698875297 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188763922 ↔ P 1698875297 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 18897707. -/
theorem cell7_meet : iter 16 188763922 = iter 16 1698875297 := by
  decide +kernel
/-- Cell 8 at j = 1280: u = 419 + 1280*512 = 655779, B = 377728786, arrivals 108/108. -/
theorem cell8_arrivals :
    iter 108 377728786 = 1 ∧ iter 108 3399559073 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 377728786 ↔ P 3399559073 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 28361648. -/
theorem cell8_meet : iter 18 377728786 = iter 18 3399559073 := by
  decide +kernel
/-- Cell 9 at j = 1280: u = 675 + 1280*1024 = 1311395, B = 755363602, arrivals 120/120. -/
theorem cell9_arrivals :
    iter 120 755363602 = 1 ∧ iter 120 6798272417 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 755363602 ↔ P 6798272417 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 50, value 63161. -/
theorem cell9_meet : iter 50 755363602 = iter 50 6798272417 := by
  decide +kernel
/-- Cell 10 at j = 1280: u = 163 + 1280*2048 = 2621603, B = 1510043410, arrivals 148/137. -/
theorem cell10_arrivals :
    iter 148 1510043410 = 1 ∧ iter 137 13590390689 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1510043410 ↔ P 13590390689 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1510043410 ≠ iter k 13590390689 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1280: u = 1187 + 1280*4096 = 5244067, B = 3020582674, arrivals 168/141. -/
theorem cell11_arrivals :
    iter 168 3020582674 = 1 ∧ iter 141 27185244065 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3020582674 ↔ P 27185244065 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3020582674 ≠ iter k 27185244065 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1280: u = 7331 + 1280*8192 = 10493091, B = 6044020498, arrivals 112/107. -/
theorem cell12_arrivals :
    iter 112 6044020498 = 1 ∧ iter 107 54396184481 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6044020498 ↔ P 54396184481 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6044020498 ≠ iter k 54396184481 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1280: u = 3235 + 1280*16384 = 20974755, B = 12081458962, arrivals 170/140. -/
theorem cell13_arrivals :
    iter 170 12081458962 = 1 ∧ iter 140 108733130657 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12081458962 ↔ P 108733130657 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 169, value 2. -/
theorem cell13_meet : iter 169 12081458962 = iter 169 108733130657 := by
  decide +kernel
/-- Cell 14 at j = 1280: u = 11427 + 1280*32768 = 41954467, B = 24165773074, arrivals 255/171. -/
theorem cell14_arrivals :
    iter 255 24165773074 = 1 ∧ iter 171 217491957665 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24165773074 ↔ P 217491957665 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 254, value 2. -/
theorem cell14_meet : iter 254 24165773074 = iter 254 217491957665 := by
  decide +kernel
/-- Cell 16 at j = 1280: u = 27811 + 1280*131072 = 167799971, B = 96652783378, arrivals 200/143. -/
theorem cell16_arrivals :
    iter 200 96652783378 = 1 ∧ iter 143 869875050401 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96652783378 ↔ P 869875050401 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 96652783378 ≠ iter k 869875050401 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1280: u = 224419 + 1280*262144 = 335768739, B = 193402793746, arrivals 182/174. -/
theorem cell17_arrivals :
    iter 182 193402793746 = 1 ∧ iter 174 1740625143713 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193402793746 ↔ P 1740625143713 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 181, value 2. -/
theorem cell17_meet : iter 181 193402793746 = iter 181 1740625143713 := by
  decide +kernel
/-- Cell 18 at j = 1280: u = 93347 + 1280*524288 = 671181987, B = 386600824594, arrivals 129/145. -/
theorem cell18_arrivals :
    iter 129 386600824594 = 1 ∧ iter 145 3479407421345 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 386600824594 ↔ P 3479407421345 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 144, value 2. -/
theorem cell18_meet : iter 144 386600824594 = iter 144 3479407421345 := by
  decide +kernel
/-- Cell 28 at j = 1280: u = 409824419 + 1280*452984832 = 580230409379, B = 334212715802386, arrivals 202/202. -/
theorem cell28_arrivals :
    iter 202 334212715802386 = 1 ∧ iter 202 3007914442221473 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 334212715802386 ↔ P 3007914442221473 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 85, value 315097373. -/
theorem cell28_meet : iter 85 334212715802386 = iter 85 3007914442221473 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1280: [0, 2, 5, 6, 10, 11, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1474642 ≠ iter k 13271777 ∧
    iter k 5902354 ≠ iter k 53121185 ∧
    iter k 47187730 ≠ iter k 424689569 ∧
    iter k 94428946 ≠ iter k 849860513 ∧
    iter k 1510043410 ≠ iter k 13590390689 ∧
    iter k 3020582674 ≠ iter k 27185244065 ∧
    iter k 6044020498 ≠ iter k 54396184481 ∧
    iter k 96652783378 ≠ iter k 869875050401 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1280
