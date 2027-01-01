set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3888.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3888, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3888 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3888.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3888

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










/-- Cell 0 at j = 3888: u = 0 + 3888*2 = 7776, B = 4479058, arrivals 100/111. -/
theorem cell0_arrivals :
    iter 100 4479058 = 1 ∧ iter 111 40311521 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4479058 ↔ P 40311521 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4479058 ≠ iter k 40311521 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3888: u = 1 + 3888*4 = 15553, B = 8958610, arrivals 101/101. -/
theorem cell1_arrivals :
    iter 101 8958610 = 1 ∧ iter 101 80627489 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8958610 ↔ P 80627489 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 24, value 851330. -/
theorem cell1_meet : iter 24 8958610 = iter 24 80627489 := by
  decide +kernel
/-- Cell 2 at j = 3888: u = 7 + 3888*8 = 31111, B = 17920018, arrivals 186/140. -/
theorem cell2_arrivals :
    iter 186 17920018 = 1 ∧ iter 140 161280161 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17920018 ↔ P 161280161 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 185, value 2. -/
theorem cell2_meet : iter 185 17920018 = iter 185 161280161 := by
  decide +kernel
/-- Cell 3 at j = 3888: u = 11 + 3888*16 = 62219, B = 35838226, arrivals 65/111. -/
theorem cell3_arrivals :
    iter 65 35838226 = 1 ∧ iter 111 322544033 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35838226 ↔ P 322544033 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 110, value 2. -/
theorem cell3_meet : iter 110 35838226 = iter 110 322544033 := by
  decide +kernel
/-- Cell 4 at j = 3888: u = 19 + 3888*32 = 124435, B = 71674642, arrivals 188/85. -/
theorem cell4_arrivals :
    iter 188 71674642 = 1 ∧ iter 85 645071777 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71674642 ↔ P 645071777 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 71674642 ≠ iter k 645071777 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3888: u = 3 + 3888*64 = 248835, B = 143329042, arrivals 105/113. -/
theorem cell5_arrivals :
    iter 105 143329042 = 1 ∧ iter 113 1289961377 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143329042 ↔ P 1289961377 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 112, value 2. -/
theorem cell5_meet : iter 112 143329042 = iter 112 1289961377 := by
  decide +kernel
/-- Cell 6 at j = 3888: u = 99 + 3888*128 = 497763, B = 286711570, arrivals 106/114. -/
theorem cell6_arrivals :
    iter 106 286711570 = 1 ∧ iter 114 2580404129 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286711570 ↔ P 2580404129 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 113, value 2. -/
theorem cell6_meet : iter 113 286711570 = iter 113 2580404129 := by
  decide +kernel
/-- Cell 7 at j = 3888: u = 35 + 3888*256 = 995363, B = 573329170, arrivals 118/118. -/
theorem cell7_arrivals :
    iter 118 573329170 = 1 ∧ iter 118 5159962529 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 573329170 ↔ P 5159962529 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 57397655. -/
theorem cell7_meet : iter 16 573329170 = iter 16 5159962529 := by
  decide +kernel
/-- Cell 8 at j = 3888: u = 419 + 3888*512 = 1991075, B = 1146859282, arrivals 116/116. -/
theorem cell8_arrivals :
    iter 116 1146859282 = 1 ∧ iter 116 10321733537 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1146859282 ↔ P 10321733537 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 86111570. -/
theorem cell8_meet : iter 18 1146859282 = iter 18 10321733537 := by
  decide +kernel
/-- Cell 9 at j = 3888: u = 675 + 3888*1024 = 3981987, B = 2293624594, arrivals 109/117. -/
theorem cell9_arrivals :
    iter 109 2293624594 = 1 ∧ iter 117 20642621345 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2293624594 ↔ P 20642621345 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 116, value 2. -/
theorem cell9_meet : iter 116 2293624594 = iter 116 20642621345 := by
  decide +kernel
/-- Cell 10 at j = 3888: u = 163 + 3888*2048 = 7962787, B = 4586565394, arrivals 175/175. -/
theorem cell10_arrivals :
    iter 175 4586565394 = 1 ∧ iter 175 41279088545 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4586565394 ↔ P 41279088545 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 169, value 20. -/
theorem cell10_meet : iter 169 4586565394 = iter 169 41279088545 := by
  decide +kernel
/-- Cell 11 at j = 3888: u = 1187 + 3888*4096 = 15926435, B = 9173626642, arrivals 92/92. -/
theorem cell11_arrivals :
    iter 92 9173626642 = 1 ∧ iter 92 82562639777 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9173626642 ↔ P 82562639777 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 40, value 1077464. -/
theorem cell11_meet : iter 40 9173626642 = iter 40 82562639777 := by
  decide +kernel
/-- Cell 12 at j = 3888: u = 7331 + 3888*8192 = 31857827, B = 18350108434, arrivals 280/120. -/
theorem cell12_arrivals :
    iter 280 18350108434 = 1 ∧ iter 120 165150975905 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18350108434 ↔ P 165150975905 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 279, value 2. -/
theorem cell12_meet : iter 279 18350108434 = iter 279 165150975905 := by
  decide +kernel
/-- Cell 13 at j = 3888: u = 3235 + 3888*16384 = 63704227, B = 36693634834, arrivals 159/124. -/
theorem cell13_arrivals :
    iter 159 36693634834 = 1 ∧ iter 124 330242713505 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36693634834 ↔ P 330242713505 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 36693634834 ≠ iter k 330242713505 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3888: u = 11427 + 3888*32768 = 127413411, B = 73390124818, arrivals 198/179. -/
theorem cell14_arrivals :
    iter 198 73390124818 = 1 ∧ iter 179 660511123361 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73390124818 ↔ P 660511123361 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 73390124818 ≠ iter k 660511123361 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3888: u = 27811 + 3888*131072 = 509635747, B = 293550190354, arrivals 173/303. -/
theorem cell16_arrivals :
    iter 173 293550190354 = 1 ∧ iter 303 2641951713185 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293550190354 ↔ P 2641951713185 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 302, value 2. -/
theorem cell16_meet : iter 302 293550190354 = iter 302 2641951713185 := by
  decide +kernel
/-- Cell 17 at j = 3888: u = 224419 + 3888*262144 = 1019440291, B = 587197607698, arrivals 182/182. -/
theorem cell17_arrivals :
    iter 182 587197607698 = 1 ∧ iter 182 5284778469281 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 587197607698 ↔ P 5284778469281 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 75, value 28802. -/
theorem cell17_meet : iter 75 587197607698 = iter 75 5284778469281 := by
  decide +kernel
/-- Cell 18 at j = 3888: u = 93347 + 3888*524288 = 2038525091, B = 1174190452498, arrivals 118/156. -/
theorem cell18_arrivals :
    iter 118 1174190452498 = 1 ∧ iter 156 10567714072481 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1174190452498 ↔ P 10567714072481 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 155, value 2. -/
theorem cell18_meet : iter 155 1174190452498 = iter 155 10567714072481 := by
  decide +kernel
/-- Cell 28 at j = 3888: u = 409824419 + 3888*452984832 = 1761614851235, B = 1014690154311442, arrivals 272/272. -/
theorem cell28_arrivals :
    iter 272 1014690154311442 = 1 ∧ iter 272 9132211388802977 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1014690154311442 ↔ P 9132211388802977 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 54, value 15908300786. -/
theorem cell28_meet : iter 54 1014690154311442 = iter 54 9132211388802977 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3888: [0, 4, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4479058 ≠ iter k 40311521 ∧
    iter k 71674642 ≠ iter k 645071777 ∧
    iter k 36693634834 ≠ iter k 330242713505 ∧
    iter k 73390124818 ≠ iter k 660511123361 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3888
