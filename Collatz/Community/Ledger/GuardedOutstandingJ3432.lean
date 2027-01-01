set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3432.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3432, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3432 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3432.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3432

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










/-- Cell 0 at j = 3432: u = 0 + 3432*2 = 6864, B = 3953746, arrivals 114/98. -/
theorem cell0_arrivals :
    iter 114 3953746 = 1 ∧ iter 98 35583713 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3953746 ↔ P 35583713 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 113, value 2. -/
theorem cell0_meet : iter 113 3953746 = iter 113 35583713 := by
  decide +kernel
/-- Cell 1 at j = 3432: u = 1 + 3432*4 = 13729, B = 7907986, arrivals 123/123. -/
theorem cell1_arrivals :
    iter 123 7907986 = 1 ∧ iter 123 71171873 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7907986 ↔ P 71171873 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 26, value 563618. -/
theorem cell1_meet : iter 26 7907986 = iter 26 71171873 := by
  decide +kernel
/-- Cell 2 at j = 3432: u = 7 + 3432*8 = 27463, B = 15818770, arrivals 116/116. -/
theorem cell2_arrivals :
    iter 116 15818770 = 1 ∧ iter 116 142368929 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15818770 ↔ P 142368929 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 87, value 911. -/
theorem cell2_meet : iter 87 15818770 = iter 87 142368929 := by
  decide +kernel
/-- Cell 3 at j = 3432: u = 11 + 3432*16 = 54923, B = 31635730, arrivals 101/190. -/
theorem cell3_arrivals :
    iter 101 31635730 = 1 ∧ iter 190 284721569 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31635730 ↔ P 284721569 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31635730 ≠ iter k 284721569 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3432: u = 19 + 3432*32 = 109843, B = 63269650, arrivals 88/88. -/
theorem cell4_arrivals :
    iter 88 63269650 = 1 ∧ iter 88 569426849 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63269650 ↔ P 569426849 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 54, value 8930. -/
theorem cell4_meet : iter 54 63269650 = iter 54 569426849 := by
  decide +kernel
/-- Cell 5 at j = 3432: u = 3 + 3432*64 = 219651, B = 126519058, arrivals 165/103. -/
theorem cell5_arrivals :
    iter 165 126519058 = 1 ∧ iter 103 1138671521 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126519058 ↔ P 1138671521 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 164, value 2. -/
theorem cell5_meet : iter 164 126519058 = iter 164 1138671521 := by
  decide +kernel
/-- Cell 6 at j = 3432: u = 99 + 3432*128 = 439395, B = 253091602, arrivals 120/201. -/
theorem cell6_arrivals :
    iter 120 253091602 = 1 ∧ iter 201 2277824417 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253091602 ↔ P 2277824417 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 253091602 ≠ iter k 2277824417 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3432: u = 35 + 3432*256 = 878627, B = 506089234, arrivals 105/105. -/
theorem cell7_arrivals :
    iter 105 506089234 = 1 ∧ iter 105 4554803105 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 506089234 ↔ P 4554803105 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 50666069. -/
theorem cell7_meet : iter 16 506089234 = iter 16 4554803105 := by
  decide +kernel
/-- Cell 8 at j = 3432: u = 419 + 3432*512 = 1757603, B = 1012379410, arrivals 106/106. -/
theorem cell8_arrivals :
    iter 106 1012379410 = 1 ∧ iter 106 9111414689 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1012379410 ↔ P 9111414689 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 76014191. -/
theorem cell8_meet : iter 18 1012379410 = iter 18 9111414689 := by
  decide +kernel
/-- Cell 9 at j = 3432: u = 675 + 3432*1024 = 3515043, B = 2024664850, arrivals 107/158. -/
theorem cell9_arrivals :
    iter 107 2024664850 = 1 ∧ iter 158 18221983649 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2024664850 ↔ P 18221983649 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2024664850 ≠ iter k 18221983649 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3432: u = 163 + 3432*2048 = 7028899, B = 4048645906, arrivals 205/94. -/
theorem cell10_arrivals :
    iter 205 4048645906 = 1 ∧ iter 94 36437813153 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4048645906 ↔ P 36437813153 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4048645906 ≠ iter k 36437813153 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3432: u = 1187 + 3432*4096 = 14058659, B = 8097787666, arrivals 76/141. -/
theorem cell11_arrivals :
    iter 76 8097787666 = 1 ∧ iter 141 72880088993 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8097787666 ↔ P 72880088993 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8097787666 ≠ iter k 72880088993 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3432: u = 7331 + 3432*8192 = 28122275, B = 16198430482, arrivals 142/110. -/
theorem cell12_arrivals :
    iter 142 16198430482 = 1 ∧ iter 110 145785874337 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16198430482 ↔ P 145785874337 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 141, value 2. -/
theorem cell12_meet : iter 141 16198430482 = iter 141 145785874337 := by
  decide +kernel
/-- Cell 13 at j = 3432: u = 3235 + 3432*16384 = 56233123, B = 32390278930, arrivals 227/227. -/
theorem cell13_arrivals :
    iter 227 32390278930 = 1 ∧ iter 227 291512510369 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32390278930 ↔ P 291512510369 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 69, value 8235884. -/
theorem cell13_meet : iter 69 32390278930 = iter 69 291512510369 := by
  decide +kernel
/-- Cell 14 at j = 3432: u = 11427 + 3432*32768 = 112471203, B = 64783413010, arrivals 117/117. -/
theorem cell14_arrivals :
    iter 117 64783413010 = 1 ∧ iter 117 583050717089 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64783413010 ↔ P 583050717089 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 75, value 257384. -/
theorem cell14_meet : iter 75 64783413010 = iter 75 583050717089 := by
  decide +kernel
/-- Cell 16 at j = 3432: u = 27811 + 3432*131072 = 449866915, B = 259123343122, arrivals 119/146. -/
theorem cell16_arrivals :
    iter 119 259123343122 = 1 ∧ iter 146 2332110088097 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259123343122 ↔ P 2332110088097 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 259123343122 ≠ iter k 2332110088097 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3432: u = 224419 + 3432*262144 = 899902627, B = 518343913234, arrivals 204/212. -/
theorem cell17_arrivals :
    iter 204 518343913234 = 1 ∧ iter 212 4665095219105 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 518343913234 ↔ P 4665095219105 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 211, value 2. -/
theorem cell17_meet : iter 211 518343913234 = iter 211 4665095219105 := by
  decide +kernel
/-- Cell 18 at j = 3432: u = 93347 + 3432*524288 = 1799449763, B = 1036483063570, arrivals 116/116. -/
theorem cell18_arrivals :
    iter 116 1036483063570 = 1 ∧ iter 116 9328347572129 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1036483063570 ↔ P 9328347572129 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 35, value 144281261. -/
theorem cell18_meet : iter 35 1036483063570 = iter 35 9328347572129 := by
  decide +kernel
/-- Cell 28 at j = 3432: u = 409824419 + 3432*452984832 = 1555053767843, B = 895710970277650, arrivals 172/172. -/
theorem cell28_arrivals :
    iter 172 895710970277650 = 1 ∧ iter 172 8061398732498849 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 895710970277650 ↔ P 8061398732498849 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 631219849508. -/
theorem cell28_meet : iter 39 895710970277650 = iter 39 8061398732498849 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3432: [3, 6, 9, 10, 11, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 31635730 ≠ iter k 284721569 ∧
    iter k 253091602 ≠ iter k 2277824417 ∧
    iter k 2024664850 ≠ iter k 18221983649 ∧
    iter k 4048645906 ≠ iter k 36437813153 ∧
    iter k 8097787666 ≠ iter k 72880088993 ∧
    iter k 259123343122 ≠ iter k 2332110088097 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3432
