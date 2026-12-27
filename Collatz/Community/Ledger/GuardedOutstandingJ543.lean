set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 543.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 543, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 543 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 543.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ543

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










/-- Cell 0 at j = 543: u = 0 + 543*2 = 1086, B = 625618, arrivals 105/75. -/
theorem cell0_arrivals :
    iter 105 625618 = 1 ∧ iter 75 5630561 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 625618 ↔ P 5630561 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 104, value 2. -/
theorem cell0_meet : iter 104 625618 = iter 104 5630561 := by
  decide +kernel
/-- Cell 1 at j = 543: u = 1 + 543*4 = 2173, B = 1251730, arrivals 57/198. -/
theorem cell1_arrivals :
    iter 57 1251730 = 1 ∧ iter 198 11265569 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1251730 ↔ P 11265569 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1251730 ≠ iter k 11265569 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 543: u = 7 + 543*8 = 4351, B = 2506258, arrivals 115/115. -/
theorem cell2_arrivals :
    iter 115 2506258 = 1 ∧ iter 115 22556321 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2506258 ↔ P 22556321 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 31, value 50240. -/
theorem cell2_meet : iter 31 2506258 = iter 31 22556321 := by
  decide +kernel
/-- Cell 3 at j = 543: u = 11 + 543*16 = 8699, B = 5010706, arrivals 105/105. -/
theorem cell3_arrivals :
    iter 105 5010706 = 1 ∧ iter 105 45096353 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5010706 ↔ P 45096353 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 28, value 89282. -/
theorem cell3_meet : iter 28 5010706 = iter 28 45096353 := by
  decide +kernel
/-- Cell 4 at j = 543: u = 19 + 543*32 = 17395, B = 10019602, arrivals 63/125. -/
theorem cell4_arrivals :
    iter 63 10019602 = 1 ∧ iter 125 90176417 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10019602 ↔ P 90176417 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 124, value 2. -/
theorem cell4_meet : iter 124 10019602 = iter 124 90176417 := by
  decide +kernel
/-- Cell 5 at j = 543: u = 3 + 543*64 = 34755, B = 20018962, arrivals 194/94. -/
theorem cell5_arrivals :
    iter 194 20018962 = 1 ∧ iter 94 180170657 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20018962 ↔ P 180170657 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 193, value 2. -/
theorem cell5_meet : iter 193 20018962 = iter 193 180170657 := by
  decide +kernel
/-- Cell 6 at j = 543: u = 99 + 543*128 = 69603, B = 40091410, arrivals 184/119. -/
theorem cell6_arrivals :
    iter 184 40091410 = 1 ∧ iter 119 360822689 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40091410 ↔ P 360822689 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 40091410 ≠ iter k 360822689 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 543: u = 35 + 543*256 = 139043, B = 80088850, arrivals 82/82. -/
theorem cell7_arrivals :
    iter 82 80088850 = 1 ∧ iter 82 720799649 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80088850 ↔ P 720799649 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 18040340. -/
theorem cell7_meet : iter 18 80088850 = iter 18 720799649 := by
  decide +kernel
/-- Cell 8 at j = 543: u = 419 + 543*512 = 278435, B = 160378642, arrivals 129/129. -/
theorem cell8_arrivals :
    iter 129 160378642 = 1 ∧ iter 129 1443407777 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160378642 ↔ P 1443407777 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 105, value 692. -/
theorem cell8_meet : iter 105 160378642 = iter 105 1443407777 := by
  decide +kernel
/-- Cell 9 at j = 543: u = 675 + 543*1024 = 556707, B = 320663314, arrivals 68/114. -/
theorem cell9_arrivals :
    iter 68 320663314 = 1 ∧ iter 114 2885969825 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 320663314 ↔ P 2885969825 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 113, value 2. -/
theorem cell9_meet : iter 113 320663314 = iter 113 2885969825 := by
  decide +kernel
/-- Cell 10 at j = 543: u = 163 + 543*2048 = 1112227, B = 640642834, arrivals 226/188. -/
theorem cell10_arrivals :
    iter 226 640642834 = 1 ∧ iter 188 5765785505 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 640642834 ↔ P 5765785505 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 225, value 2. -/
theorem cell10_meet : iter 225 640642834 = iter 225 5765785505 := by
  decide +kernel
/-- Cell 11 at j = 543: u = 1187 + 543*4096 = 2225315, B = 1281781522, arrivals 216/100. -/
theorem cell11_arrivals :
    iter 216 1281781522 = 1 ∧ iter 100 11536033697 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1281781522 ↔ P 11536033697 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 215, value 2. -/
theorem cell11_meet : iter 215 1281781522 = iter 215 11536033697 := by
  decide +kernel
/-- Cell 12 at j = 543: u = 7331 + 543*8192 = 4455587, B = 2566418194, arrivals 144/217. -/
theorem cell12_arrivals :
    iter 144 2566418194 = 1 ∧ iter 217 23097763745 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2566418194 ↔ P 23097763745 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2566418194 ≠ iter k 23097763745 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 543: u = 3235 + 543*16384 = 8899747, B = 5126254354, arrivals 134/134. -/
theorem cell13_arrivals :
    iter 134 5126254354 = 1 ∧ iter 134 46136289185 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5126254354 ↔ P 46136289185 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 77, value 137477. -/
theorem cell13_meet : iter 77 5126254354 = iter 77 46136289185 := by
  decide +kernel
/-- Cell 14 at j = 543: u = 11427 + 543*32768 = 17804451, B = 10255363858, arrivals 103/203. -/
theorem cell14_arrivals :
    iter 103 10255363858 = 1 ∧ iter 203 92298274721 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10255363858 ↔ P 92298274721 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 202, value 2. -/
theorem cell14_meet : iter 202 10255363858 = iter 202 92298274721 := by
  decide +kernel
/-- Cell 16 at j = 543: u = 27811 + 543*131072 = 71199907, B = 41011146514, arrivals 105/202. -/
theorem cell16_arrivals :
    iter 105 41011146514 = 1 ∧ iter 202 369100318625 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41011146514 ↔ P 369100318625 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 41011146514 ≠ iter k 369100318625 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 543: u = 224419 + 543*262144 = 142568611, B = 82119520018, arrivals 195/195. -/
theorem cell17_arrivals :
    iter 195 82119520018 = 1 ∧ iter 195 739075680161 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82119520018 ↔ P 739075680161 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 68, value 57287. -/
theorem cell17_meet : iter 68 82119520018 = iter 68 739075680161 := by
  decide +kernel
/-- Cell 18 at j = 543: u = 93347 + 543*524288 = 284781731, B = 164034277138, arrivals 123/139. -/
theorem cell18_arrivals :
    iter 123 164034277138 = 1 ∧ iter 139 1476308494241 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164034277138 ↔ P 1476308494241 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 138, value 2. -/
theorem cell18_meet : iter 138 164034277138 = iter 138 1476308494241 := by
  decide +kernel
/-- Cell 28 at j = 543: u = 409824419 + 543*452984832 = 246380588195, B = 141915218800402, arrivals 220/323. -/
theorem cell28_arrivals :
    iter 220 141915218800402 = 1 ∧ iter 323 1277236969203617 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141915218800402 ↔ P 1277236969203617 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 141915218800402 ≠ iter k 1277236969203617 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 543: [1, 6, 12, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1251730 ≠ iter k 11265569 ∧
    iter k 40091410 ≠ iter k 360822689 ∧
    iter k 2566418194 ≠ iter k 23097763745 ∧
    iter k 41011146514 ≠ iter k 369100318625 ∧
    iter k 141915218800402 ≠ iter k 1277236969203617 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell12_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ543
