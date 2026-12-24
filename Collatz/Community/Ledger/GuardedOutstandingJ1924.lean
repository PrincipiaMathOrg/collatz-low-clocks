set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1924.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1924, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1924 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1924.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1924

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










/-- Cell 0 at j = 1924: u = 0 + 1924*2 = 3848, B = 2216530, arrivals 94/94. -/
theorem cell0_arrivals :
    iter 94 2216530 = 1 ∧ iter 94 19948769 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2216530 ↔ P 19948769 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 56, value 19001. -/
theorem cell0_meet : iter 56 2216530 = iter 56 19948769 := by
  decide +kernel
/-- Cell 1 at j = 1924: u = 1 + 1924*4 = 7697, B = 4433554, arrivals 119/73. -/
theorem cell1_arrivals :
    iter 119 4433554 = 1 ∧ iter 73 39901985 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4433554 ↔ P 39901985 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 118, value 2. -/
theorem cell1_meet : iter 118 4433554 = iter 118 39901985 := by
  decide +kernel
/-- Cell 2 at j = 1924: u = 7 + 1924*8 = 15399, B = 8869906, arrivals 120/96. -/
theorem cell2_arrivals :
    iter 120 8869906 = 1 ∧ iter 96 79829153 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8869906 ↔ P 79829153 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 119, value 2. -/
theorem cell2_meet : iter 119 8869906 = iter 119 79829153 := by
  decide +kernel
/-- Cell 3 at j = 1924: u = 11 + 1924*16 = 30795, B = 17738002, arrivals 197/186. -/
theorem cell3_arrivals :
    iter 197 17738002 = 1 ∧ iter 186 159642017 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17738002 ↔ P 159642017 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 17738002 ≠ iter k 159642017 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1924: u = 19 + 1924*32 = 61587, B = 35474194, arrivals 98/98. -/
theorem cell4_arrivals :
    iter 98 35474194 = 1 ∧ iter 98 319267745 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35474194 ↔ P 319267745 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 26, value 842771. -/
theorem cell4_meet : iter 26 35474194 = iter 26 319267745 := by
  decide +kernel
/-- Cell 5 at j = 1924: u = 3 + 1924*64 = 123139, B = 70928146, arrivals 99/161. -/
theorem cell5_arrivals :
    iter 99 70928146 = 1 ∧ iter 161 638353313 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70928146 ↔ P 638353313 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 160, value 2. -/
theorem cell5_meet : iter 160 70928146 = iter 160 638353313 := by
  decide +kernel
/-- Cell 6 at j = 1924: u = 99 + 1924*128 = 246371, B = 141909778, arrivals 189/78. -/
theorem cell6_arrivals :
    iter 189 141909778 = 1 ∧ iter 78 1277188001 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141909778 ↔ P 1277188001 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 141909778 ≠ iter k 1277188001 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1924: u = 35 + 1924*256 = 492579, B = 283725586, arrivals 79/79. -/
theorem cell7_arrivals :
    iter 79 283725586 = 1 ∧ iter 79 2553530273 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283725586 ↔ P 2553530273 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 28404596. -/
theorem cell7_meet : iter 16 283725586 = iter 16 2553530273 := by
  decide +kernel
/-- Cell 8 at j = 1924: u = 419 + 1924*512 = 985507, B = 567652114, arrivals 80/80. -/
theorem cell8_arrivals :
    iter 80 567652114 = 1 ∧ iter 80 5108869025 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 567652114 ↔ P 5108869025 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 35, value 2133506. -/
theorem cell8_meet : iter 35 567652114 = iter 35 5108869025 := by
  decide +kernel
/-- Cell 9 at j = 1924: u = 675 + 1924*1024 = 1970851, B = 1135210258, arrivals 187/187. -/
theorem cell9_arrivals :
    iter 187 1135210258 = 1 ∧ iter 187 10216892321 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1135210258 ↔ P 10216892321 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 61, value 304094. -/
theorem cell9_meet : iter 61 1135210258 = iter 61 10216892321 := by
  decide +kernel
/-- Cell 10 at j = 1924: u = 163 + 1924*2048 = 3940515, B = 2269736722, arrivals 185/212. -/
theorem cell10_arrivals :
    iter 185 2269736722 = 1 ∧ iter 212 20427630497 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2269736722 ↔ P 20427630497 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2269736722 ≠ iter k 20427630497 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1924: u = 1187 + 1924*4096 = 7881891, B = 4539969298, arrivals 83/167. -/
theorem cell11_arrivals :
    iter 83 4539969298 = 1 ∧ iter 167 40859723681 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4539969298 ↔ P 40859723681 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 166, value 2. -/
theorem cell11_meet : iter 166 4539969298 = iter 166 40859723681 := by
  decide +kernel
/-- Cell 12 at j = 1924: u = 7331 + 1924*8192 = 15768739, B = 9082793746, arrivals 122/222. -/
theorem cell12_arrivals :
    iter 122 9082793746 = 1 ∧ iter 222 81745143713 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9082793746 ↔ P 81745143713 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 221, value 2. -/
theorem cell12_meet : iter 221 9082793746 = iter 221 81745143713 := by
  decide +kernel
/-- Cell 13 at j = 1924: u = 3235 + 1924*16384 = 31526051, B = 18159005458, arrivals 177/207. -/
theorem cell13_arrivals :
    iter 177 18159005458 = 1 ∧ iter 207 163431049121 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18159005458 ↔ P 163431049121 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 206, value 2. -/
theorem cell13_meet : iter 206 18159005458 = iter 206 163431049121 := by
  decide +kernel
/-- Cell 14 at j = 1924: u = 11427 + 1924*32768 = 63057059, B = 36320866066, arrivals 140/140. -/
theorem cell14_arrivals :
    iter 140 36320866066 = 1 ∧ iter 140 326887794593 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36320866066 ↔ P 326887794593 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 45, value 97184108. -/
theorem cell14_meet : iter 45 36320866066 = iter 45 326887794593 := by
  decide +kernel
/-- Cell 16 at j = 1924: u = 27811 + 1924*131072 = 252210339, B = 145273155346, arrivals 180/194. -/
theorem cell16_arrivals :
    iter 180 145273155346 = 1 ∧ iter 194 1307458398113 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145273155346 ↔ P 1307458398113 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 193, value 2. -/
theorem cell16_meet : iter 193 145273155346 = iter 193 1307458398113 := by
  decide +kernel
/-- Cell 17 at j = 1924: u = 224419 + 1924*262144 = 504589475, B = 290643537682, arrivals 246/246. -/
theorem cell17_arrivals :
    iter 246 290643537682 = 1 ∧ iter 246 2615791839137 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290643537682 ↔ P 2615791839137 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 39, value 22757834. -/
theorem cell17_meet : iter 39 290643537682 = iter 39 2615791839137 := by
  decide +kernel
/-- Cell 18 at j = 1924: u = 93347 + 1924*524288 = 1008823459, B = 581082312466, arrivals 144/174. -/
theorem cell18_arrivals :
    iter 144 581082312466 = 1 ∧ iter 174 5229740812193 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 581082312466 ↔ P 5229740812193 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 173, value 2. -/
theorem cell18_meet : iter 173 581082312466 = iter 173 5229740812193 := by
  decide +kernel
/-- Cell 28 at j = 1924: u = 409824419 + 1924*452984832 = 871952641187, B = 502244721323794, arrivals 328/282. -/
theorem cell28_arrivals :
    iter 328 502244721323794 = 1 ∧ iter 282 4520202491914145 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 502244721323794 ↔ P 4520202491914145 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 327, value 2. -/
theorem cell28_meet : iter 327 502244721323794 = iter 327 4520202491914145 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 1924: [3, 6, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17738002 ≠ iter k 159642017 ∧
    iter k 141909778 ≠ iter k 1277188001 ∧
    iter k 2269736722 ≠ iter k 20427630497 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ1924
