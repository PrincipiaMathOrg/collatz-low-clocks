set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3272.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3272, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3272 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3272.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3272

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










/-- Cell 0 at j = 3272: u = 0 + 3272*2 = 6544, B = 3769426, arrivals 160/152. -/
theorem cell0_arrivals :
    iter 160 3769426 = 1 ∧ iter 152 33924833 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3769426 ↔ P 33924833 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 159, value 2. -/
theorem cell0_meet : iter 159 3769426 = iter 159 33924833 := by
  decide +kernel
/-- Cell 1 at j = 3272: u = 1 + 3272*4 = 13089, B = 7539346, arrivals 77/77. -/
theorem cell1_arrivals :
    iter 77 7539346 = 1 ∧ iter 77 67854113 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7539346 ↔ P 67854113 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 20, value 424568. -/
theorem cell1_meet : iter 20 7539346 = iter 20 67854113 := by
  decide +kernel
/-- Cell 2 at j = 3272: u = 7 + 3272*8 = 26183, B = 15081490, arrivals 78/162. -/
theorem cell2_arrivals :
    iter 78 15081490 = 1 ∧ iter 162 135733409 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15081490 ↔ P 135733409 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 161, value 2. -/
theorem cell2_meet : iter 161 15081490 = iter 161 135733409 := by
  decide +kernel
/-- Cell 3 at j = 3272: u = 11 + 3272*16 = 52363, B = 30161170, arrivals 182/220. -/
theorem cell3_arrivals :
    iter 182 30161170 = 1 ∧ iter 220 271450529 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30161170 ↔ P 271450529 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 219, value 2. -/
theorem cell3_meet : iter 219 30161170 = iter 219 271450529 := by
  decide +kernel
/-- Cell 4 at j = 3272: u = 19 + 3272*32 = 104723, B = 60320530, arrivals 156/110. -/
theorem cell4_arrivals :
    iter 156 60320530 = 1 ∧ iter 110 542884769 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60320530 ↔ P 542884769 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 155, value 2. -/
theorem cell4_meet : iter 155 60320530 = iter 155 542884769 := by
  decide +kernel
/-- Cell 5 at j = 3272: u = 3 + 3272*64 = 209411, B = 120620818, arrivals 184/130. -/
theorem cell5_arrivals :
    iter 184 120620818 = 1 ∧ iter 130 1085587361 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120620818 ↔ P 1085587361 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 183, value 2. -/
theorem cell5_meet : iter 183 120620818 = iter 183 1085587361 := by
  decide +kernel
/-- Cell 6 at j = 3272: u = 99 + 3272*128 = 418915, B = 241295122, arrivals 112/82. -/
theorem cell6_arrivals :
    iter 112 241295122 = 1 ∧ iter 82 2171656097 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241295122 ↔ P 2171656097 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 111, value 2. -/
theorem cell6_meet : iter 111 241295122 = iter 111 2171656097 := by
  decide +kernel
/-- Cell 7 at j = 3272: u = 35 + 3272*256 = 837667, B = 482496274, arrivals 167/167. -/
theorem cell7_arrivals :
    iter 167 482496274 = 1 ∧ iter 167 4342466465 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 482496274 ↔ P 4342466465 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 48304109. -/
theorem cell7_meet : iter 16 482496274 = iter 16 4342466465 := by
  decide +kernel
/-- Cell 8 at j = 3272: u = 419 + 3272*512 = 1675683, B = 965193490, arrivals 187/187. -/
theorem cell8_arrivals :
    iter 187 965193490 = 1 ∧ iter 187 8686741409 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 965193490 ↔ P 8686741409 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 72471251. -/
theorem cell8_meet : iter 18 965193490 = iter 18 8686741409 := by
  decide +kernel
/-- Cell 9 at j = 3272: u = 675 + 3272*1024 = 3351203, B = 1930293010, arrivals 161/161. -/
theorem cell9_arrivals :
    iter 161 1930293010 = 1 ∧ iter 161 17372637089 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1930293010 ↔ P 17372637089 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 41, value 3060686. -/
theorem cell9_meet : iter 41 1930293010 = iter 41 17372637089 := by
  decide +kernel
/-- Cell 10 at j = 3272: u = 163 + 3272*2048 = 6701219, B = 3859902226, arrivals 162/189. -/
theorem cell10_arrivals :
    iter 162 3859902226 = 1 ∧ iter 189 34739120033 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3859902226 ↔ P 34739120033 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3859902226 ≠ iter k 34739120033 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3272: u = 1187 + 3272*4096 = 13403299, B = 7720300306, arrivals 163/136. -/
theorem cell11_arrivals :
    iter 163 7720300306 = 1 ∧ iter 136 69482702753 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7720300306 ↔ P 69482702753 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7720300306 ≠ iter k 69482702753 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3272: u = 7331 + 3272*8192 = 26811555, B = 15443455762, arrivals 191/191. -/
theorem cell12_arrivals :
    iter 191 15443455762 = 1 ∧ iter 191 138991101857 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15443455762 ↔ P 138991101857 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 38, value 7255478. -/
theorem cell12_meet : iter 38 15443455762 = iter 38 138991101857 := by
  decide +kernel
/-- Cell 13 at j = 3272: u = 3235 + 3272*16384 = 53611683, B = 30880329490, arrivals 173/257. -/
theorem cell13_arrivals :
    iter 173 30880329490 = 1 ∧ iter 257 277922965409 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30880329490 ↔ P 277922965409 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 256, value 2. -/
theorem cell13_meet : iter 256 30880329490 = iter 256 277922965409 := by
  decide +kernel
/-- Cell 14 at j = 3272: u = 11427 + 3272*32768 = 107228323, B = 61763514130, arrivals 212/120. -/
theorem cell14_arrivals :
    iter 212 61763514130 = 1 ∧ iter 120 555871627169 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61763514130 ↔ P 555871627169 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 211, value 2. -/
theorem cell14_meet : iter 211 61763514130 = iter 211 555871627169 := by
  decide +kernel
/-- Cell 16 at j = 3272: u = 27811 + 3272*131072 = 428895395, B = 247043747602, arrivals 141/176. -/
theorem cell16_arrivals :
    iter 141 247043747602 = 1 ∧ iter 176 2223393728417 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247043747602 ↔ P 2223393728417 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 247043747602 ≠ iter k 2223393728417 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3272: u = 224419 + 3272*262144 = 857959587, B = 494184722194, arrivals 204/204. -/
theorem cell17_arrivals :
    iter 204 494184722194 = 1 ∧ iter 204 4447662499745 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 494184722194 ↔ P 4447662499745 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 110, value 5379527. -/
theorem cell17_meet : iter 110 494184722194 = iter 110 4447662499745 := by
  decide +kernel
/-- Cell 18 at j = 3272: u = 93347 + 3272*524288 = 1715563683, B = 988164681490, arrivals 178/178. -/
theorem cell18_arrivals :
    iter 178 988164681490 = 1 ∧ iter 178 8893482133409 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 988164681490 ↔ P 8893482133409 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 76, value 5888927. -/
theorem cell18_meet : iter 76 988164681490 = iter 76 8893482133409 := by
  decide +kernel
/-- Cell 28 at j = 3272: u = 409824419 + 3272*452984832 = 1482576194723, B = 853963888160530, arrivals 210/210. -/
theorem cell28_arrivals :
    iter 210 853963888160530 = 1 ∧ iter 210 7685674993444769 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 853963888160530 ↔ P 7685674993444769 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 267466713833. -/
theorem cell28_meet : iter 37 853963888160530 = iter 37 7685674993444769 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3272: [10, 11, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3859902226 ≠ iter k 34739120033 ∧
    iter k 7720300306 ≠ iter k 69482702753 ∧
    iter k 247043747602 ≠ iter k 2223393728417 :=
  ⟨cell10_never_meet k, cell11_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3272
