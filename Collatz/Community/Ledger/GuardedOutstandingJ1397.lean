set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1397.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1397, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1397 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1397.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1397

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










/-- Cell 0 at j = 1397: u = 0 + 1397*2 = 2794, B = 1609426, arrivals 108/81. -/
theorem cell0_arrivals :
    iter 108 1609426 = 1 ∧ iter 81 14484833 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1609426 ↔ P 14484833 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1609426 ≠ iter k 14484833 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1397: u = 1 + 1397*4 = 5589, B = 3219346, arrivals 90/101. -/
theorem cell1_arrivals :
    iter 90 3219346 = 1 ∧ iter 101 28974113 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3219346 ↔ P 28974113 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3219346 ≠ iter k 28974113 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1397: u = 7 + 1397*8 = 11183, B = 6441490, arrivals 137/156. -/
theorem cell2_arrivals :
    iter 137 6441490 = 1 ∧ iter 156 57973409 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6441490 ↔ P 57973409 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6441490 ≠ iter k 57973409 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1397: u = 11 + 1397*16 = 22363, B = 12881170, arrivals 92/157. -/
theorem cell3_arrivals :
    iter 92 12881170 = 1 ∧ iter 157 115930529 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12881170 ↔ P 115930529 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12881170 ≠ iter k 115930529 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1397: u = 19 + 1397*32 = 44723, B = 25760530, arrivals 139/223. -/
theorem cell4_arrivals :
    iter 139 25760530 = 1 ∧ iter 223 231844769 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25760530 ↔ P 231844769 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 222, value 2. -/
theorem cell4_meet : iter 222 25760530 = iter 222 231844769 := by
  decide +kernel
/-- Cell 5 at j = 1397: u = 3 + 1397*64 = 89411, B = 51500818, arrivals 151/102. -/
theorem cell5_arrivals :
    iter 151 51500818 = 1 ∧ iter 102 463507361 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51500818 ↔ P 463507361 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 51500818 ≠ iter k 463507361 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1397: u = 99 + 1397*128 = 178915, B = 103055122, arrivals 309/160. -/
theorem cell6_arrivals :
    iter 309 103055122 = 1 ∧ iter 160 927496097 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103055122 ↔ P 927496097 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 103055122 ≠ iter k 927496097 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1397: u = 35 + 1397*256 = 357667, B = 206016274, arrivals 180/104. -/
theorem cell7_arrivals :
    iter 180 206016274 = 1 ∧ iter 104 1854146465 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206016274 ↔ P 1854146465 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 179, value 2. -/
theorem cell7_meet : iter 179 206016274 = iter 179 1854146465 := by
  decide +kernel
/-- Cell 8 at j = 1397: u = 419 + 1397*512 = 715683, B = 412233490, arrivals 162/162. -/
theorem cell8_arrivals :
    iter 162 412233490 = 1 ∧ iter 162 3710101409 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 412233490 ↔ P 3710101409 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 96, value 47. -/
theorem cell8_meet : iter 96 412233490 = iter 96 3710101409 := by
  decide +kernel
/-- Cell 9 at j = 1397: u = 675 + 1397*1024 = 1431203, B = 824373010, arrivals 209/163. -/
theorem cell9_arrivals :
    iter 209 824373010 = 1 ∧ iter 163 7419357089 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 824373010 ↔ P 7419357089 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 208, value 2. -/
theorem cell9_meet : iter 208 824373010 = iter 208 7419357089 := by
  decide +kernel
/-- Cell 10 at j = 1397: u = 163 + 1397*2048 = 2861219, B = 1648062226, arrivals 156/202. -/
theorem cell10_arrivals :
    iter 156 1648062226 = 1 ∧ iter 202 14832560033 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1648062226 ↔ P 14832560033 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 201, value 2. -/
theorem cell10_meet : iter 201 1648062226 = iter 201 14832560033 := by
  decide +kernel
/-- Cell 11 at j = 1397: u = 1187 + 1397*4096 = 5723299, B = 3296620306, arrivals 127/111. -/
theorem cell11_arrivals :
    iter 127 3296620306 = 1 ∧ iter 111 29669582753 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3296620306 ↔ P 29669582753 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 126, value 2. -/
theorem cell11_meet : iter 126 3296620306 = iter 126 29669582753 := by
  decide +kernel
/-- Cell 12 at j = 1397: u = 7331 + 1397*8192 = 11451555, B = 6596095762, arrivals 174/212. -/
theorem cell12_arrivals :
    iter 174 6596095762 = 1 ∧ iter 212 59364861857 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6596095762 ↔ P 59364861857 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 211, value 2. -/
theorem cell12_meet : iter 211 6596095762 = iter 211 59364861857 := by
  decide +kernel
/-- Cell 13 at j = 1397: u = 3235 + 1397*16384 = 22891683, B = 13185609490, arrivals 110/110. -/
theorem cell13_arrivals :
    iter 110 13185609490 = 1 ∧ iter 110 118670485409 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13185609490 ↔ P 118670485409 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 67, value 2045. -/
theorem cell13_meet : iter 67 13185609490 = iter 67 118670485409 := by
  decide +kernel
/-- Cell 14 at j = 1397: u = 11427 + 1397*32768 = 45788323, B = 26374074130, arrivals 206/206. -/
theorem cell14_arrivals :
    iter 206 26374074130 = 1 ∧ iter 206 237366667169 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26374074130 ↔ P 237366667169 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 68, value 1490258. -/
theorem cell14_meet : iter 68 26374074130 = iter 68 237366667169 := by
  decide +kernel
/-- Cell 16 at j = 1397: u = 27811 + 1397*131072 = 183135395, B = 105485987602, arrivals 162/181. -/
theorem cell16_arrivals :
    iter 162 105485987602 = 1 ∧ iter 181 949373888417 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105485987602 ↔ P 949373888417 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 105485987602 ≠ iter k 949373888417 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1397: u = 224419 + 1397*262144 = 366439587, B = 211069202194, arrivals 209/217. -/
theorem cell17_arrivals :
    iter 209 211069202194 = 1 ∧ iter 217 1899622819745 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211069202194 ↔ P 1899622819745 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 216, value 2. -/
theorem cell17_meet : iter 216 211069202194 = iter 216 1899622819745 := by
  decide +kernel
/-- Cell 18 at j = 1397: u = 93347 + 1397*524288 = 732523683, B = 421933641490, arrivals 134/210. -/
theorem cell18_arrivals :
    iter 134 421933641490 = 1 ∧ iter 210 3797402773409 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 421933641490 ↔ P 3797402773409 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 209, value 2. -/
theorem cell18_meet : iter 209 421933641490 = iter 209 3797402773409 := by
  decide +kernel
/-- Cell 28 at j = 1397: u = 409824419 + 1397*452984832 = 633229634723, B = 364740269600530, arrivals 185/161. -/
theorem cell28_arrivals :
    iter 185 364740269600530 = 1 ∧ iter 161 3282662426404769 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 364740269600530 ↔ P 3282662426404769 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 184, value 2. -/
theorem cell28_meet : iter 184 364740269600530 = iter 184 3282662426404769 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1397: [0, 1, 2, 3, 5, 6, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1609426 ≠ iter k 14484833 ∧
    iter k 3219346 ≠ iter k 28974113 ∧
    iter k 6441490 ≠ iter k 57973409 ∧
    iter k 12881170 ≠ iter k 115930529 ∧
    iter k 51500818 ≠ iter k 463507361 ∧
    iter k 103055122 ≠ iter k 927496097 ∧
    iter k 105485987602 ≠ iter k 949373888417 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1397
