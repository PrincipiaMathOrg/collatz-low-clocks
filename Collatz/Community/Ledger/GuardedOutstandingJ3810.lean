set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3810.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3810, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3810 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3810.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3810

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










/-- Cell 0 at j = 3810: u = 0 + 3810*2 = 7620, B = 4389202, arrivals 130/114. -/
theorem cell0_arrivals :
    iter 130 4389202 = 1 ∧ iter 114 39502817 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4389202 ↔ P 39502817 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 129, value 2. -/
theorem cell0_meet : iter 129 4389202 = iter 129 39502817 := by
  decide +kernel
/-- Cell 1 at j = 3810: u = 1 + 3810*4 = 15241, B = 8778898, arrivals 82/82. -/
theorem cell1_arrivals :
    iter 82 8778898 = 1 ∧ iter 82 79010081 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8778898 ↔ P 79010081 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 29, value 78212. -/
theorem cell1_meet : iter 29 8778898 = iter 29 79010081 := by
  decide +kernel
/-- Cell 2 at j = 3810: u = 7 + 3810*8 = 30487, B = 17560594, arrivals 67/159. -/
theorem cell2_arrivals :
    iter 67 17560594 = 1 ∧ iter 159 158045345 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17560594 ↔ P 158045345 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 158, value 2. -/
theorem cell2_meet : iter 158 17560594 = iter 158 158045345 := by
  decide +kernel
/-- Cell 3 at j = 3810: u = 11 + 3810*16 = 60971, B = 35119378, arrivals 206/117. -/
theorem cell3_arrivals :
    iter 206 35119378 = 1 ∧ iter 117 316074401 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35119378 ↔ P 316074401 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 35119378 ≠ iter k 316074401 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3810: u = 19 + 3810*32 = 121939, B = 70236946, arrivals 69/85. -/
theorem cell4_arrivals :
    iter 69 70236946 = 1 ∧ iter 85 632132513 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70236946 ↔ P 632132513 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 84, value 2. -/
theorem cell4_meet : iter 84 70236946 = iter 84 632132513 := by
  decide +kernel
/-- Cell 5 at j = 3810: u = 3 + 3810*64 = 243843, B = 140453650, arrivals 119/235. -/
theorem cell5_arrivals :
    iter 119 140453650 = 1 ∧ iter 235 1264082849 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140453650 ↔ P 1264082849 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 234, value 2. -/
theorem cell5_meet : iter 234 140453650 = iter 234 1264082849 := by
  decide +kernel
/-- Cell 6 at j = 3810: u = 99 + 3810*128 = 487779, B = 280960786, arrivals 190/120. -/
theorem cell6_arrivals :
    iter 190 280960786 = 1 ∧ iter 120 2528647073 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280960786 ↔ P 2528647073 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 189, value 2. -/
theorem cell6_meet : iter 189 280960786 = iter 189 2528647073 := by
  decide +kernel
/-- Cell 7 at j = 3810: u = 35 + 3810*256 = 975395, B = 561827602, arrivals 137/107. -/
theorem cell7_arrivals :
    iter 137 561827602 = 1 ∧ iter 107 5056448417 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 561827602 ↔ P 5056448417 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 136, value 2. -/
theorem cell7_meet : iter 136 561827602 = iter 136 5056448417 := by
  decide +kernel
/-- Cell 8 at j = 3810: u = 419 + 3810*512 = 1951139, B = 1123856146, arrivals 138/122. -/
theorem cell8_arrivals :
    iter 138 1123856146 = 1 ∧ iter 122 10114705313 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1123856146 ↔ P 10114705313 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 137, value 2. -/
theorem cell8_meet : iter 137 1123856146 = iter 137 10114705313 := by
  decide +kernel
/-- Cell 9 at j = 3810: u = 675 + 3810*1024 = 3902115, B = 2247618322, arrivals 212/212. -/
theorem cell9_arrivals :
    iter 212 2247618322 = 1 ∧ iter 212 20228564897 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2247618322 ↔ P 20228564897 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 134, value 776. -/
theorem cell9_meet : iter 134 2247618322 = iter 134 20228564897 := by
  decide +kernel
/-- Cell 10 at j = 3810: u = 163 + 3810*2048 = 7803043, B = 4494552850, arrivals 156/194. -/
theorem cell10_arrivals :
    iter 156 4494552850 = 1 ∧ iter 194 40450975649 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4494552850 ↔ P 40450975649 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 193, value 2. -/
theorem cell10_meet : iter 193 4494552850 = iter 193 40450975649 := by
  decide +kernel
/-- Cell 11 at j = 3810: u = 1187 + 3810*4096 = 15606947, B = 8989601554, arrivals 141/241. -/
theorem cell11_arrivals :
    iter 141 8989601554 = 1 ∧ iter 241 80906413985 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8989601554 ↔ P 80906413985 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 240, value 2. -/
theorem cell11_meet : iter 240 8989601554 = iter 240 80906413985 := by
  decide +kernel
/-- Cell 12 at j = 3810: u = 7331 + 3810*8192 = 31218851, B = 17982058258, arrivals 126/253. -/
theorem cell12_arrivals :
    iter 126 17982058258 = 1 ∧ iter 253 161838524321 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17982058258 ↔ P 161838524321 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17982058258 ≠ iter k 161838524321 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3810: u = 3235 + 3810*16384 = 62426275, B = 35957534482, arrivals 143/159. -/
theorem cell13_arrivals :
    iter 143 35957534482 = 1 ∧ iter 159 323617810337 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35957534482 ↔ P 323617810337 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 158, value 2. -/
theorem cell13_meet : iter 158 35957534482 = iter 158 323617810337 := by
  decide +kernel
/-- Cell 14 at j = 3810: u = 11427 + 3810*32768 = 124857507, B = 71917924114, arrivals 263/244. -/
theorem cell14_arrivals :
    iter 263 71917924114 = 1 ∧ iter 244 647261317025 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71917924114 ↔ P 647261317025 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 71917924114 ≠ iter k 647261317025 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3810: u = 27811 + 3810*131072 = 499412131, B = 287661387538, arrivals 146/146. -/
theorem cell16_arrivals :
    iter 146 287661387538 = 1 ∧ iter 146 2588952487841 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287661387538 ↔ P 2588952487841 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 640691957. -/
theorem cell16_meet : iter 31 287661387538 = iter 31 2588952487841 := by
  decide +kernel
/-- Cell 17 at j = 3810: u = 224419 + 3810*262144 = 998993059, B = 575420002066, arrivals 220/163. -/
theorem cell17_arrivals :
    iter 220 575420002066 = 1 ∧ iter 163 5178780018593 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 575420002066 ↔ P 5178780018593 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 575420002066 ≠ iter k 5178780018593 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3810: u = 93347 + 3810*524288 = 1997630627, B = 1150635241234, arrivals 148/216. -/
theorem cell18_arrivals :
    iter 148 1150635241234 = 1 ∧ iter 216 10355717171105 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1150635241234 ↔ P 10355717171105 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 215, value 2. -/
theorem cell18_meet : iter 215 1150635241234 = iter 215 10355717171105 := by
  decide +kernel
/-- Cell 28 at j = 3810: u = 409824419 + 3810*452984832 = 1726282034339, B = 994338451779346, arrivals 245/234. -/
theorem cell28_arrivals :
    iter 245 994338451779346 = 1 ∧ iter 234 8949046066014113 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 994338451779346 ↔ P 8949046066014113 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 994338451779346 ≠ iter k 8949046066014113 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 3810: [3, 12, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 35119378 ≠ iter k 316074401 ∧
    iter k 17982058258 ≠ iter k 161838524321 ∧
    iter k 71917924114 ≠ iter k 647261317025 ∧
    iter k 575420002066 ≠ iter k 5178780018593 ∧
    iter k 994338451779346 ≠ iter k 8949046066014113 :=
  ⟨cell3_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3810
