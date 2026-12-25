set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 123.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 123, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 123 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 123.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ123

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










/-- Cell 0 at j = 123: u = 0 + 123*2 = 246, B = 141778, arrivals 57/114. -/
theorem cell0_arrivals :
    iter 57 141778 = 1 ∧ iter 114 1276001 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141778 ↔ P 1276001 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 141778 ≠ iter k 1276001 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 123: u = 1 + 123*4 = 493, B = 284050, arrivals 69/142. -/
theorem cell1_arrivals :
    iter 69 284050 = 1 ∧ iter 142 2556449 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284050 ↔ P 2556449 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 284050 ≠ iter k 2556449 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 123: u = 7 + 123*8 = 991, B = 570898, arrivals 86/170. -/
theorem cell2_arrivals :
    iter 86 570898 = 1 ∧ iter 170 5138081 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 570898 ↔ P 5138081 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 169, value 2. -/
theorem cell2_meet : iter 169 570898 = iter 169 5138081 := by
  decide +kernel
/-- Cell 3 at j = 123: u = 11 + 123*16 = 1979, B = 1139986, arrivals 87/106. -/
theorem cell3_arrivals :
    iter 87 1139986 = 1 ∧ iter 106 10259873 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1139986 ↔ P 10259873 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1139986 ≠ iter k 10259873 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 123: u = 19 + 123*32 = 3955, B = 2278162, arrivals 126/256. -/
theorem cell4_arrivals :
    iter 126 2278162 = 1 ∧ iter 256 20503457 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2278162 ↔ P 20503457 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 255, value 2. -/
theorem cell4_meet : iter 255 2278162 = iter 255 20503457 := by
  decide +kernel
/-- Cell 5 at j = 123: u = 3 + 123*64 = 7875, B = 4536082, arrivals 165/203. -/
theorem cell5_arrivals :
    iter 165 4536082 = 1 ∧ iter 203 40824737 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4536082 ↔ P 40824737 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 202, value 2. -/
theorem cell5_meet : iter 202 4536082 = iter 202 40824737 := by
  decide +kernel
/-- Cell 6 at j = 123: u = 99 + 123*128 = 15843, B = 9125650, arrivals 142/242. -/
theorem cell6_arrivals :
    iter 142 9125650 = 1 ∧ iter 242 82130849 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9125650 ↔ P 82130849 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 241, value 2. -/
theorem cell6_meet : iter 241 9125650 = iter 241 82130849 := by
  decide +kernel
/-- Cell 7 at j = 123: u = 35 + 123*256 = 31523, B = 18157330, arrivals 148/148. -/
theorem cell7_arrivals :
    iter 148 18157330 = 1 ∧ iter 148 163415969 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18157330 ↔ P 163415969 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 21, value 13803797. -/
theorem cell7_meet : iter 21 18157330 = iter 21 163415969 := by
  decide +kernel
/-- Cell 8 at j = 123: u = 419 + 123*512 = 63395, B = 36515602, arrivals 92/149. -/
theorem cell8_arrivals :
    iter 92 36515602 = 1 ∧ iter 149 328640417 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36515602 ↔ P 328640417 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 36515602 ≠ iter k 328640417 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 123: u = 675 + 123*1024 = 126627, B = 72937234, arrivals 123/112. -/
theorem cell9_arrivals :
    iter 123 72937234 = 1 ∧ iter 112 656435105 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72937234 ↔ P 656435105 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 72937234 ≠ iter k 656435105 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 123: u = 163 + 123*2048 = 252067, B = 145190674, arrivals 124/151. -/
theorem cell10_arrivals :
    iter 124 145190674 = 1 ∧ iter 151 1306716065 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145190674 ↔ P 1306716065 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 145190674 ≠ iter k 1306716065 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 123: u = 1187 + 123*4096 = 504995, B = 290877202, arrivals 171/171. -/
theorem cell11_arrivals :
    iter 171 290877202 = 1 ∧ iter 171 2617894817 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290877202 ↔ P 2617894817 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 94, value 1172. -/
theorem cell11_meet : iter 94 290877202 = iter 94 2617894817 := by
  decide +kernel
/-- Cell 12 at j = 123: u = 7331 + 123*8192 = 1014947, B = 584609554, arrivals 191/172. -/
theorem cell12_arrivals :
    iter 191 584609554 = 1 ∧ iter 172 5261485985 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 584609554 ↔ P 5261485985 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 584609554 ≠ iter k 5261485985 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 123: u = 3235 + 123*16384 = 2018467, B = 1162637074, arrivals 135/173. -/
theorem cell13_arrivals :
    iter 135 1162637074 = 1 ∧ iter 173 10463733665 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1162637074 ↔ P 10463733665 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 172, value 2. -/
theorem cell13_meet : iter 172 1162637074 = iter 172 10463733665 := by
  decide +kernel
/-- Cell 14 at j = 123: u = 11427 + 123*32768 = 4041891, B = 2328129298, arrivals 101/239. -/
theorem cell14_arrivals :
    iter 101 2328129298 = 1 ∧ iter 239 20953163681 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2328129298 ↔ P 20953163681 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 238, value 2. -/
theorem cell14_meet : iter 238 2328129298 = iter 238 20953163681 := by
  decide +kernel
/-- Cell 16 at j = 123: u = 27811 + 123*131072 = 16149667, B = 9302208274, arrivals 214/214. -/
theorem cell16_arrivals :
    iter 214 9302208274 = 1 ∧ iter 214 83719874465 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9302208274 ↔ P 83719874465 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 18416252. -/
theorem cell16_meet : iter 28 9302208274 = iter 28 83719874465 := by
  decide +kernel
/-- Cell 17 at j = 123: u = 224419 + 123*262144 = 32468131, B = 18701643538, arrivals 177/123. -/
theorem cell17_arrivals :
    iter 177 18701643538 = 1 ∧ iter 123 168314791841 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18701643538 ↔ P 168314791841 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 176, value 2. -/
theorem cell17_meet : iter 176 18701643538 = iter 176 168314791841 := by
  decide +kernel
/-- Cell 18 at j = 123: u = 93347 + 123*524288 = 64580771, B = 37198524178, arrivals 140/132. -/
theorem cell18_arrivals :
    iter 140 37198524178 = 1 ∧ iter 132 334786717601 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37198524178 ↔ P 334786717601 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 139, value 2. -/
theorem cell18_meet : iter 139 37198524178 = iter 139 334786717601 := by
  decide +kernel
/-- Cell 28 at j = 123: u = 409824419 + 123*452984832 = 56126958755, B = 32329128242962, arrivals 286/267. -/
theorem cell28_arrivals :
    iter 286 32329128242962 = 1 ∧ iter 267 290962154186657 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32329128242962 ↔ P 290962154186657 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 32329128242962 ≠ iter k 290962154186657 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 123: [0, 1, 3, 8, 9, 10, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 141778 ≠ iter k 1276001 ∧
    iter k 284050 ≠ iter k 2556449 ∧
    iter k 1139986 ≠ iter k 10259873 ∧
    iter k 36515602 ≠ iter k 328640417 ∧
    iter k 72937234 ≠ iter k 656435105 ∧
    iter k 145190674 ≠ iter k 1306716065 ∧
    iter k 584609554 ≠ iter k 5261485985 ∧
    iter k 32329128242962 ≠ iter k 290962154186657 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ123
