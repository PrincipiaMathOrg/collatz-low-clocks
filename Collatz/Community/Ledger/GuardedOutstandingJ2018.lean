set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2018.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2018, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2018 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2018.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2018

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










/-- Cell 0 at j = 2018: u = 0 + 2018*2 = 4036, B = 2324818, arrivals 134/110. -/
theorem cell0_arrivals :
    iter 134 2324818 = 1 ∧ iter 110 20923361 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2324818 ↔ P 20923361 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 133, value 2. -/
theorem cell0_meet : iter 133 2324818 = iter 133 20923361 := by
  decide +kernel
/-- Cell 1 at j = 2018: u = 1 + 2018*4 = 8073, B = 4650130, arrivals 146/62. -/
theorem cell1_arrivals :
    iter 146 4650130 = 1 ∧ iter 62 41851169 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4650130 ↔ P 41851169 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 145, value 2. -/
theorem cell1_meet : iter 145 4650130 = iter 145 41851169 := by
  decide +kernel
/-- Cell 2 at j = 2018: u = 7 + 2018*8 = 16151, B = 9303058, arrivals 109/174. -/
theorem cell2_arrivals :
    iter 109 9303058 = 1 ∧ iter 174 83727521 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9303058 ↔ P 83727521 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9303058 ≠ iter k 83727521 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2018: u = 11 + 2018*16 = 32299, B = 18604306, arrivals 110/75. -/
theorem cell3_arrivals :
    iter 110 18604306 = 1 ∧ iter 75 167438753 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18604306 ↔ P 167438753 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18604306 ≠ iter k 167438753 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2018: u = 19 + 2018*32 = 64595, B = 37206802, arrivals 76/111. -/
theorem cell4_arrivals :
    iter 76 37206802 = 1 ∧ iter 111 334861217 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37206802 ↔ P 334861217 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 37206802 ≠ iter k 334861217 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2018: u = 3 + 2018*64 = 129155, B = 74393362, arrivals 66/115. -/
theorem cell5_arrivals :
    iter 66 74393362 = 1 ∧ iter 115 669540257 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74393362 ↔ P 669540257 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 74393362 ≠ iter k 669540257 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2018: u = 99 + 2018*128 = 258403, B = 148840210, arrivals 113/216. -/
theorem cell6_arrivals :
    iter 113 148840210 = 1 ∧ iter 216 1339561889 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148840210 ↔ P 1339561889 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 148840210 ≠ iter k 1339561889 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2018: u = 35 + 2018*256 = 516643, B = 297586450, arrivals 179/79. -/
theorem cell7_arrivals :
    iter 179 297586450 = 1 ∧ iter 79 2678278049 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297586450 ↔ P 2678278049 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 178, value 2. -/
theorem cell7_meet : iter 178 297586450 = iter 178 2678278049 := by
  decide +kernel
/-- Cell 8 at j = 2018: u = 419 + 2018*512 = 1033635, B = 595373842, arrivals 142/115. -/
theorem cell8_arrivals :
    iter 142 595373842 = 1 ∧ iter 115 5358364577 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 595373842 ↔ P 5358364577 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 595373842 ≠ iter k 5358364577 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2018: u = 675 + 2018*1024 = 2067107, B = 1190653714, arrivals 116/135. -/
theorem cell9_arrivals :
    iter 116 1190653714 = 1 ∧ iter 135 10715883425 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1190653714 ↔ P 10715883425 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1190653714 ≠ iter k 10715883425 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2018: u = 163 + 2018*2048 = 4133027, B = 2380623634, arrivals 144/136. -/
theorem cell10_arrivals :
    iter 144 2380623634 = 1 ∧ iter 136 21425612705 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2380623634 ↔ P 21425612705 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 143, value 2. -/
theorem cell10_meet : iter 143 2380623634 = iter 143 21425612705 := by
  decide +kernel
/-- Cell 11 at j = 2018: u = 1187 + 2018*4096 = 8266915, B = 4761743122, arrivals 118/156. -/
theorem cell11_arrivals :
    iter 118 4761743122 = 1 ∧ iter 156 42855688097 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4761743122 ↔ P 42855688097 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 155, value 2. -/
theorem cell11_meet : iter 155 4761743122 = iter 155 42855688097 := by
  decide +kernel
/-- Cell 12 at j = 2018: u = 7331 + 2018*8192 = 16538787, B = 9526341394, arrivals 84/260. -/
theorem cell12_arrivals :
    iter 84 9526341394 = 1 ∧ iter 260 85737072545 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9526341394 ↔ P 85737072545 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 259, value 2. -/
theorem cell12_meet : iter 259 9526341394 = iter 259 85737072545 := by
  decide +kernel
/-- Cell 13 at j = 2018: u = 3235 + 2018*16384 = 33066147, B = 19046100754, arrivals 139/139. -/
theorem cell13_arrivals :
    iter 139 19046100754 = 1 ∧ iter 139 171414906785 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19046100754 ↔ P 171414906785 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 79, value 1577. -/
theorem cell13_meet : iter 79 19046100754 = iter 79 171414906785 := by
  decide +kernel
/-- Cell 14 at j = 2018: u = 11427 + 2018*32768 = 66137251, B = 38095056658, arrivals 121/148. -/
theorem cell14_arrivals :
    iter 121 38095056658 = 1 ∧ iter 148 342855509921 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38095056658 ↔ P 342855509921 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 38095056658 ≠ iter k 342855509921 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2018: u = 27811 + 2018*131072 = 264531107, B = 152369917714, arrivals 226/226. -/
theorem cell16_arrivals :
    iter 226 152369917714 = 1 ∧ iter 226 1371329259425 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152369917714 ↔ P 1371329259425 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 339364910. -/
theorem cell16_meet : iter 31 152369917714 = iter 31 1371329259425 := by
  decide +kernel
/-- Cell 17 at j = 2018: u = 224419 + 2018*262144 = 529231011, B = 304837062418, arrivals 124/181. -/
theorem cell17_arrivals :
    iter 124 304837062418 = 1 ∧ iter 181 2743533561761 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304837062418 ↔ P 2743533561761 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 304837062418 ≠ iter k 2743533561761 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2018: u = 93347 + 2018*524288 = 1058106531, B = 609469361938, arrivals 190/190. -/
theorem cell18_arrivals :
    iter 190 609469361938 = 1 ∧ iter 190 5485224257441 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 609469361938 ↔ P 5485224257441 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 163, value 209. -/
theorem cell18_meet : iter 163 609469361938 = iter 163 5485224257441 := by
  decide +kernel
/-- Cell 28 at j = 2018: u = 409824419 + 2018*452984832 = 914533215395, B = 526771132067602, arrivals 317/233. -/
theorem cell28_arrivals :
    iter 317 526771132067602 = 1 ∧ iter 233 4740940188608417 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 526771132067602 ↔ P 4740940188608417 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 316, value 2. -/
theorem cell28_meet : iter 316 526771132067602 = iter 316 4740940188608417 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2018: [2, 3, 4, 5, 6, 8, 9, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9303058 ≠ iter k 83727521 ∧
    iter k 18604306 ≠ iter k 167438753 ∧
    iter k 37206802 ≠ iter k 334861217 ∧
    iter k 74393362 ≠ iter k 669540257 ∧
    iter k 148840210 ≠ iter k 1339561889 ∧
    iter k 595373842 ≠ iter k 5358364577 ∧
    iter k 1190653714 ≠ iter k 10715883425 ∧
    iter k 38095056658 ≠ iter k 342855509921 ∧
    iter k 304837062418 ≠ iter k 2743533561761 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2018
