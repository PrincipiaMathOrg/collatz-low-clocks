set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3372.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3372, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3372 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3372.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3372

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










/-- Cell 0 at j = 3372: u = 0 + 3372*2 = 6744, B = 3884626, arrivals 68/206. -/
theorem cell0_arrivals :
    iter 68 3884626 = 1 ∧ iter 206 34961633 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3884626 ↔ P 34961633 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 205, value 2. -/
theorem cell0_meet : iter 205 3884626 = iter 205 34961633 := by
  decide +kernel
/-- Cell 1 at j = 3372: u = 1 + 3372*4 = 13489, B = 7769746, arrivals 142/104. -/
theorem cell1_arrivals :
    iter 142 7769746 = 1 ∧ iter 104 69927713 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7769746 ↔ P 69927713 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 141, value 2. -/
theorem cell1_meet : iter 141 7769746 = iter 141 69927713 := by
  decide +kernel
/-- Cell 2 at j = 3372: u = 7 + 3372*8 = 26983, B = 15542290, arrivals 143/189. -/
theorem cell2_arrivals :
    iter 143 15542290 = 1 ∧ iter 189 139880609 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15542290 ↔ P 139880609 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 188, value 2. -/
theorem cell2_meet : iter 188 15542290 = iter 188 139880609 := by
  decide +kernel
/-- Cell 3 at j = 3372: u = 11 + 3372*16 = 53963, B = 31082770, arrivals 71/106. -/
theorem cell3_arrivals :
    iter 71 31082770 = 1 ∧ iter 106 279744929 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31082770 ↔ P 279744929 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31082770 ≠ iter k 279744929 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3372: u = 19 + 3372*32 = 107923, B = 62163730, arrivals 121/107. -/
theorem cell4_arrivals :
    iter 121 62163730 = 1 ∧ iter 107 559473569 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62163730 ↔ P 559473569 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 120, value 2. -/
theorem cell4_meet : iter 120 62163730 = iter 120 559473569 := by
  decide +kernel
/-- Cell 5 at j = 3372: u = 3 + 3372*64 = 215811, B = 124307218, arrivals 122/70. -/
theorem cell5_arrivals :
    iter 122 124307218 = 1 ∧ iter 70 1118764961 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124307218 ↔ P 1118764961 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 121, value 2. -/
theorem cell5_meet : iter 121 124307218 = iter 121 1118764961 := by
  decide +kernel
/-- Cell 6 at j = 3372: u = 99 + 3372*128 = 431715, B = 248667922, arrivals 128/128. -/
theorem cell6_arrivals :
    iter 128 248667922 = 1 ∧ iter 128 2238011297 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248667922 ↔ P 2238011297 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 21005048. -/
theorem cell6_meet : iter 21 248667922 = iter 21 2238011297 := by
  decide +kernel
/-- Cell 7 at j = 3372: u = 35 + 3372*256 = 863267, B = 497241874, arrivals 167/167. -/
theorem cell7_arrivals :
    iter 167 497241874 = 1 ∧ iter 167 4475176865 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 497241874 ↔ P 4475176865 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 49780334. -/
theorem cell7_meet : iter 16 497241874 = iter 16 4475176865 := by
  decide +kernel
/-- Cell 8 at j = 3372: u = 419 + 3372*512 = 1726883, B = 994684690, arrivals 187/187. -/
theorem cell8_arrivals :
    iter 187 994684690 = 1 ∧ iter 187 8952162209 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 994684690 ↔ P 8952162209 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 90, value 21365. -/
theorem cell8_meet : iter 90 994684690 = iter 90 8952162209 := by
  decide +kernel
/-- Cell 9 at j = 3372: u = 675 + 3372*1024 = 3453603, B = 1989275410, arrivals 142/150. -/
theorem cell9_arrivals :
    iter 142 1989275410 = 1 ∧ iter 150 17903478689 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1989275410 ↔ P 17903478689 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 149, value 2. -/
theorem cell9_meet : iter 149 1989275410 = iter 149 17903478689 := by
  decide +kernel
/-- Cell 10 at j = 3372: u = 163 + 3372*2048 = 6906019, B = 3977867026, arrivals 113/113. -/
theorem cell10_arrivals :
    iter 113 3977867026 = 1 ∧ iter 113 35800803233 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3977867026 ↔ P 35800803233 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 73, value 2342. -/
theorem cell10_meet : iter 73 3977867026 = iter 73 35800803233 := by
  decide +kernel
/-- Cell 11 at j = 3372: u = 1187 + 3372*4096 = 13812899, B = 7956229906, arrivals 114/114. -/
theorem cell11_arrivals :
    iter 114 7956229906 = 1 ∧ iter 114 71606069153 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7956229906 ↔ P 71606069153 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 31, value 17720462. -/
theorem cell11_meet : iter 31 7956229906 = iter 31 71606069153 := by
  decide +kernel
/-- Cell 12 at j = 3372: u = 7331 + 3372*8192 = 27630755, B = 15915314962, arrivals 145/218. -/
theorem cell12_arrivals :
    iter 145 15915314962 = 1 ∧ iter 218 143237834657 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15915314962 ↔ P 143237834657 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15915314962 ≠ iter k 143237834657 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3372: u = 3235 + 3372*16384 = 55250083, B = 31824047890, arrivals 81/173. -/
theorem cell13_arrivals :
    iter 81 31824047890 = 1 ∧ iter 173 286416431009 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31824047890 ↔ P 286416431009 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 172, value 2. -/
theorem cell13_meet : iter 172 31824047890 = iter 172 286416431009 := by
  decide +kernel
/-- Cell 14 at j = 3372: u = 11427 + 3372*32768 = 110505123, B = 63650950930, arrivals 174/239. -/
theorem cell14_arrivals :
    iter 174 63650950930 = 1 ∧ iter 239 572858558369 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63650950930 ↔ P 572858558369 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 63650950930 ≠ iter k 572858558369 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3372: u = 27811 + 3372*131072 = 442002595, B = 254593494802, arrivals 176/176. -/
theorem cell16_arrivals :
    iter 176 254593494802 = 1 ∧ iter 176 2291341453217 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254593494802 ↔ P 2291341453217 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 76, value 122896379. -/
theorem cell16_meet : iter 76 254593494802 = iter 76 2291341453217 := by
  decide +kernel
/-- Cell 17 at j = 3372: u = 224419 + 3372*262144 = 884173987, B = 509284216594, arrivals 85/139. -/
theorem cell17_arrivals :
    iter 85 509284216594 = 1 ∧ iter 139 4583557949345 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 509284216594 ↔ P 4583557949345 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 138, value 2. -/
theorem cell17_meet : iter 138 509284216594 = iter 138 4583557949345 := by
  decide +kernel
/-- Cell 18 at j = 3372: u = 93347 + 3372*524288 = 1767992483, B = 1018363670290, arrivals 178/178. -/
theorem cell18_arrivals :
    iter 178 1018363670290 = 1 ∧ iter 178 9165273032609 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1018363670290 ↔ P 9165273032609 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 154, value 2198. -/
theorem cell18_meet : iter 154 1018363670290 = iter 154 9165273032609 := by
  decide +kernel
/-- Cell 28 at j = 3372: u = 409824419 + 3372*452984832 = 1527874677923, B = 880055814483730, arrivals 210/164. -/
theorem cell28_arrivals :
    iter 210 880055814483730 = 1 ∧ iter 164 7920502330353569 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 880055814483730 ↔ P 7920502330353569 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 209, value 2. -/
theorem cell28_meet : iter 209 880055814483730 = iter 209 7920502330353569 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3372: [3, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 31082770 ≠ iter k 279744929 ∧
    iter k 15915314962 ≠ iter k 143237834657 ∧
    iter k 63650950930 ≠ iter k 572858558369 :=
  ⟨cell3_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3372
