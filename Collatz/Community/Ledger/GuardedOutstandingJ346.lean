set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 346.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 346, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 346 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 346.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ346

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










/-- Cell 0 at j = 346: u = 0 + 346*2 = 692, B = 398674, arrivals 152/95. -/
theorem cell0_arrivals :
    iter 152 398674 = 1 ∧ iter 95 3588065 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 398674 ↔ P 3588065 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 398674 ≠ iter k 3588065 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 346: u = 1 + 346*4 = 1385, B = 797842, arrivals 69/107. -/
theorem cell1_arrivals :
    iter 69 797842 = 1 ∧ iter 107 7180577 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 797842 ↔ P 7180577 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 106, value 2. -/
theorem cell1_meet : iter 106 797842 = iter 106 7180577 := by
  decide +kernel
/-- Cell 2 at j = 346: u = 7 + 346*8 = 2775, B = 1598482, arrivals 65/97. -/
theorem cell2_arrivals :
    iter 65 1598482 = 1 ∧ iter 97 14386337 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1598482 ↔ P 14386337 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 96, value 2. -/
theorem cell2_meet : iter 96 1598482 = iter 96 14386337 := by
  decide +kernel
/-- Cell 3 at j = 346: u = 11 + 346*16 = 5547, B = 3195154, arrivals 174/174. -/
theorem cell3_arrivals :
    iter 174 3195154 = 1 ∧ iter 174 28756385 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3195154 ↔ P 28756385 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 43, value 102593. -/
theorem cell3_meet : iter 43 3195154 = iter 43 28756385 := by
  decide +kernel
/-- Cell 4 at j = 346: u = 19 + 346*32 = 11091, B = 6388498, arrivals 156/91. -/
theorem cell4_arrivals :
    iter 156 6388498 = 1 ∧ iter 91 57496481 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6388498 ↔ P 57496481 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 6388498 ≠ iter k 57496481 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 346: u = 3 + 346*64 = 22147, B = 12756754, arrivals 54/103. -/
theorem cell5_arrivals :
    iter 54 12756754 = 1 ∧ iter 103 114810785 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12756754 ↔ P 114810785 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 12756754 ≠ iter k 114810785 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 346: u = 99 + 346*128 = 44387, B = 25566994, arrivals 101/242. -/
theorem cell6_arrivals :
    iter 101 25566994 = 1 ∧ iter 242 230102945 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25566994 ↔ P 230102945 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 25566994 ≠ iter k 230102945 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 346: u = 35 + 346*256 = 88611, B = 51040018, arrivals 94/94. -/
theorem cell7_arrivals :
    iter 94 51040018 = 1 ∧ iter 94 459360161 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51040018 ↔ P 459360161 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 33, value 767333. -/
theorem cell7_meet : iter 33 51040018 = iter 33 459360161 := by
  decide +kernel
/-- Cell 8 at j = 346: u = 419 + 346*512 = 177571, B = 102280978, arrivals 198/198. -/
theorem cell8_arrivals :
    iter 198 102280978 = 1 ∧ iter 198 920528801 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102280978 ↔ P 920528801 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 58317995. -/
theorem cell8_meet : iter 23 102280978 = iter 23 920528801 := by
  decide +kernel
/-- Cell 9 at j = 346: u = 675 + 346*1024 = 354979, B = 204467986, arrivals 161/161. -/
theorem cell9_arrivals :
    iter 161 204467986 = 1 ∧ iter 161 1840211873 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204467986 ↔ P 1840211873 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 56, value 194744. -/
theorem cell9_meet : iter 56 204467986 = iter 56 1840211873 := by
  decide +kernel
/-- Cell 10 at j = 346: u = 163 + 346*2048 = 708771, B = 408252178, arrivals 108/97. -/
theorem cell10_arrivals :
    iter 108 408252178 = 1 ∧ iter 97 3674269601 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 408252178 ↔ P 3674269601 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 408252178 ≠ iter k 3674269601 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 346: u = 1187 + 346*4096 = 1418403, B = 817000210, arrivals 144/98. -/
theorem cell11_arrivals :
    iter 144 817000210 = 1 ∧ iter 98 7353001889 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 817000210 ↔ P 7353001889 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 143, value 2. -/
theorem cell11_meet : iter 143 817000210 = iter 143 7353001889 := by
  decide +kernel
/-- Cell 12 at j = 346: u = 7331 + 346*8192 = 2841763, B = 1636855570, arrivals 107/248. -/
theorem cell12_arrivals :
    iter 107 1636855570 = 1 ∧ iter 248 14731700129 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1636855570 ↔ P 14731700129 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1636855570 ≠ iter k 14731700129 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 346: u = 3235 + 346*16384 = 5672099, B = 3267129106, arrivals 111/184. -/
theorem cell13_arrivals :
    iter 111 3267129106 = 1 ∧ iter 184 29404161953 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3267129106 ↔ P 29404161953 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 3267129106 ≠ iter k 29404161953 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 346: u = 11427 + 346*32768 = 11349155, B = 6537113362, arrivals 185/185. -/
theorem cell14_arrivals :
    iter 185 6537113362 = 1 ∧ iter 185 58834020257 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6537113362 ↔ P 58834020257 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 66, value 13297547. -/
theorem cell14_meet : iter 66 6537113362 = iter 66 58834020257 := by
  decide +kernel
/-- Cell 16 at j = 346: u = 27811 + 346*131072 = 45378723, B = 26138144530, arrivals 168/111. -/
theorem cell16_arrivals :
    iter 168 26138144530 = 1 ∧ iter 111 235243300769 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26138144530 ↔ P 235243300769 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 26138144530 ≠ iter k 235243300769 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 346: u = 224419 + 346*262144 = 90926243, B = 52373516050, arrivals 188/188. -/
theorem cell17_arrivals :
    iter 188 52373516050 = 1 ∧ iter 188 471361644449 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52373516050 ↔ P 471361644449 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 59, value 6235319. -/
theorem cell17_meet : iter 59 52373516050 = iter 59 471361644449 := by
  decide +kernel
/-- Cell 18 at j = 346: u = 93347 + 346*524288 = 181496995, B = 104542269202, arrivals 151/170. -/
theorem cell18_arrivals :
    iter 151 104542269202 = 1 ∧ iter 170 940880422817 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104542269202 ↔ P 940880422817 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 104542269202 ≠ iter k 940880422817 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 346: u = 409824419 + 346*452984832 = 157142576291, B = 90514123943698, arrivals 129/170. -/
theorem cell28_arrivals :
    iter 129 90514123943698 = 1 ∧ iter 170 814627115493281 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90514123943698 ↔ P 814627115493281 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 90514123943698 ≠ iter k 814627115493281 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 346: [0, 4, 5, 6, 10, 12, 13, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 398674 ≠ iter k 3588065 ∧
    iter k 6388498 ≠ iter k 57496481 ∧
    iter k 12756754 ≠ iter k 114810785 ∧
    iter k 25566994 ≠ iter k 230102945 ∧
    iter k 408252178 ≠ iter k 3674269601 ∧
    iter k 1636855570 ≠ iter k 14731700129 ∧
    iter k 3267129106 ≠ iter k 29404161953 ∧
    iter k 26138144530 ≠ iter k 235243300769 ∧
    iter k 104542269202 ≠ iter k 940880422817 ∧
    iter k 90514123943698 ≠ iter k 814627115493281 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ346
