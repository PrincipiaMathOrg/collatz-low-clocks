set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3812.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3812, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3812 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3812.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3812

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










/-- Cell 0 at j = 3812: u = 0 + 3812*2 = 7624, B = 4391506, arrivals 130/84. -/
theorem cell0_arrivals :
    iter 130 4391506 = 1 ∧ iter 84 39523553 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4391506 ↔ P 39523553 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 129, value 2. -/
theorem cell0_meet : iter 129 4391506 = iter 129 39523553 := by
  decide +kernel
/-- Cell 1 at j = 3812: u = 1 + 3812*4 = 15249, B = 8783506, arrivals 85/131. -/
theorem cell1_arrivals :
    iter 85 8783506 = 1 ∧ iter 131 79051553 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8783506 ↔ P 79051553 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 130, value 2. -/
theorem cell1_meet : iter 130 8783506 = iter 130 79051553 := by
  decide +kernel
/-- Cell 2 at j = 3812: u = 7 + 3812*8 = 30503, B = 17569810, arrivals 132/148. -/
theorem cell2_arrivals :
    iter 132 17569810 = 1 ∧ iter 148 158128289 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17569810 ↔ P 158128289 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 147, value 2. -/
theorem cell2_meet : iter 147 17569810 = iter 147 158128289 := by
  decide +kernel
/-- Cell 3 at j = 3812: u = 11 + 3812*16 = 61003, B = 35137810, arrivals 206/206. -/
theorem cell3_arrivals :
    iter 206 35137810 = 1 ∧ iter 206 316240289 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35137810 ↔ P 316240289 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 39, value 18051572. -/
theorem cell3_meet : iter 39 35137810 = iter 39 316240289 := by
  decide +kernel
/-- Cell 4 at j = 3812: u = 19 + 3812*32 = 122003, B = 70273810, arrivals 150/150. -/
theorem cell4_arrivals :
    iter 150 70273810 = 1 ∧ iter 150 632464289 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70273810 ↔ P 632464289 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 19, value 2638244. -/
theorem cell4_meet : iter 19 70273810 = iter 19 632464289 := by
  decide +kernel
/-- Cell 5 at j = 3812: u = 3 + 3812*64 = 243971, B = 140527378, arrivals 119/143. -/
theorem cell5_arrivals :
    iter 119 140527378 = 1 ∧ iter 143 1264746401 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140527378 ↔ P 1264746401 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 142, value 2. -/
theorem cell5_meet : iter 142 140527378 = iter 142 1264746401 := by
  decide +kernel
/-- Cell 6 at j = 3812: u = 99 + 3812*128 = 488035, B = 281108242, arrivals 152/152. -/
theorem cell6_arrivals :
    iter 152 281108242 = 1 ∧ iter 152 2529974177 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281108242 ↔ P 2529974177 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 27, value 3339182. -/
theorem cell6_meet : iter 27 281108242 = iter 27 2529974177 := by
  decide +kernel
/-- Cell 7 at j = 3812: u = 35 + 3812*256 = 975907, B = 562122514, arrivals 69/69. -/
theorem cell7_arrivals :
    iter 69 562122514 = 1 ∧ iter 69 5059102625 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 562122514 ↔ P 5059102625 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 56275724. -/
theorem cell7_meet : iter 16 562122514 = iter 16 5059102625 := by
  decide +kernel
/-- Cell 8 at j = 3812: u = 419 + 3812*512 = 1952163, B = 1124445970, arrivals 146/146. -/
theorem cell8_arrivals :
    iter 146 1124445970 = 1 ∧ iter 146 10120013729 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1124445970 ↔ P 10120013729 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 38, value 4754477. -/
theorem cell8_meet : iter 38 1124445970 = iter 38 10120013729 := by
  decide +kernel
/-- Cell 9 at j = 3812: u = 675 + 3812*1024 = 3904163, B = 2248797970, arrivals 93/123. -/
theorem cell9_arrivals :
    iter 93 2248797970 = 1 ∧ iter 123 20239181729 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2248797970 ↔ P 20239181729 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 122, value 2. -/
theorem cell9_meet : iter 122 2248797970 = iter 122 20239181729 := by
  decide +kernel
/-- Cell 10 at j = 3812: u = 163 + 3812*2048 = 7807139, B = 4496912146, arrivals 140/140. -/
theorem cell10_arrivals :
    iter 140 4496912146 = 1 ∧ iter 140 40472209313 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4496912146 ↔ P 40472209313 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 75, value 160796. -/
theorem cell10_meet : iter 75 4496912146 = iter 75 40472209313 := by
  decide +kernel
/-- Cell 11 at j = 3812: u = 1187 + 3812*4096 = 15615139, B = 8994320146, arrivals 195/195. -/
theorem cell11_arrivals :
    iter 195 8994320146 = 1 ∧ iter 195 80948881313 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8994320146 ↔ P 80948881313 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 34, value 67609829. -/
theorem cell11_meet : iter 34 8994320146 = iter 34 80948881313 := by
  decide +kernel
/-- Cell 12 at j = 3812: u = 7331 + 3812*8192 = 31235235, B = 17991495442, arrivals 96/158. -/
theorem cell12_arrivals :
    iter 96 17991495442 = 1 ∧ iter 158 161923458977 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17991495442 ↔ P 161923458977 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 157, value 2. -/
theorem cell12_meet : iter 157 17991495442 = iter 157 161923458977 := by
  decide +kernel
/-- Cell 13 at j = 3812: u = 3235 + 3812*16384 = 62459043, B = 35976408850, arrivals 262/113. -/
theorem cell13_arrivals :
    iter 262 35976408850 = 1 ∧ iter 113 323787679649 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35976408850 ↔ P 323787679649 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 35976408850 ≠ iter k 323787679649 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3812: u = 11427 + 3812*32768 = 124923043, B = 71955672850, arrivals 98/128. -/
theorem cell14_arrivals :
    iter 98 71955672850 = 1 ∧ iter 128 647601055649 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71955672850 ↔ P 647601055649 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 127, value 2. -/
theorem cell14_meet : iter 127 71955672850 = iter 127 647601055649 := by
  decide +kernel
/-- Cell 16 at j = 3812: u = 27811 + 3812*131072 = 499674275, B = 287812382482, arrivals 130/219. -/
theorem cell16_arrivals :
    iter 130 287812382482 = 1 ∧ iter 219 2590311442337 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287812382482 ↔ P 2590311442337 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 287812382482 ≠ iter k 2590311442337 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3812: u = 224419 + 3812*262144 = 999517347, B = 575721991954, arrivals 163/163. -/
theorem cell17_arrivals :
    iter 163 575721991954 = 1 ∧ iter 163 5181497927585 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 575721991954 ↔ P 5181497927585 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 141, value 173. -/
theorem cell17_meet : iter 141 575721991954 = iter 141 5181497927585 := by
  decide +kernel
/-- Cell 18 at j = 3812: u = 93347 + 3812*524288 = 1998679203, B = 1151239221010, arrivals 118/164. -/
theorem cell18_arrivals :
    iter 118 1151239221010 = 1 ∧ iter 164 10361152989089 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1151239221010 ↔ P 10361152989089 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 163, value 2. -/
theorem cell18_meet : iter 163 1151239221010 = iter 163 10361152989089 := by
  decide +kernel
/-- Cell 28 at j = 3812: u = 409824419 + 3812*452984832 = 1727188004003, B = 994860290305810, arrivals 191/226. -/
theorem cell28_arrivals :
    iter 191 994860290305810 = 1 ∧ iter 226 8953742612752289 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 994860290305810 ↔ P 8953742612752289 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 994860290305810 ≠ iter k 8953742612752289 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 3 opposite-parity cells at j = 3812: [13, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 35976408850 ≠ iter k 323787679649 ∧
    iter k 287812382482 ≠ iter k 2590311442337 ∧
    iter k 994860290305810 ≠ iter k 8953742612752289 :=
  ⟨cell13_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3812
