set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4139.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4139, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4139 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4139.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4139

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










/-- Cell 0 at j = 4139: u = 0 + 4139*2 = 8278, B = 4768210, arrivals 119/127. -/
theorem cell0_arrivals :
    iter 119 4768210 = 1 ∧ iter 127 42913889 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4768210 ↔ P 42913889 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 126, value 2. -/
theorem cell0_meet : iter 126 4768210 = iter 126 42913889 := by
  decide +kernel
/-- Cell 1 at j = 4139: u = 1 + 4139*4 = 16557, B = 9536914, arrivals 71/128. -/
theorem cell1_arrivals :
    iter 71 9536914 = 1 ∧ iter 128 85832225 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9536914 ↔ P 85832225 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9536914 ≠ iter k 85832225 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4139: u = 7 + 4139*8 = 33119, B = 19076626, arrivals 102/110. -/
theorem cell2_arrivals :
    iter 102 19076626 = 1 ∧ iter 110 171689633 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19076626 ↔ P 171689633 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 109, value 2. -/
theorem cell2_meet : iter 109 19076626 = iter 109 171689633 := by
  decide +kernel
/-- Cell 3 at j = 4139: u = 11 + 4139*16 = 66235, B = 38151442, arrivals 176/176. -/
theorem cell3_arrivals :
    iter 176 38151442 = 1 ∧ iter 176 343362977 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38151442 ↔ P 343362977 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 65, value 155216. -/
theorem cell3_meet : iter 65 38151442 = iter 65 343362977 := by
  decide +kernel
/-- Cell 4 at j = 4139: u = 19 + 4139*32 = 132467, B = 76301074, arrivals 74/123. -/
theorem cell4_arrivals :
    iter 74 76301074 = 1 ∧ iter 123 686709665 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76301074 ↔ P 686709665 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 76301074 ≠ iter k 686709665 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4139: u = 3 + 4139*64 = 264899, B = 152581906, arrivals 197/102. -/
theorem cell5_arrivals :
    iter 197 152581906 = 1 ∧ iter 102 1373237153 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152581906 ↔ P 1373237153 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 152581906 ≠ iter k 1373237153 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4139: u = 99 + 4139*128 = 529891, B = 305217298, arrivals 125/103. -/
theorem cell6_arrivals :
    iter 125 305217298 = 1 ∧ iter 103 2746955681 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305217298 ↔ P 2746955681 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 124, value 2. -/
theorem cell6_meet : iter 124 305217298 = iter 124 2746955681 := by
  decide +kernel
/-- Cell 7 at j = 4139: u = 35 + 4139*256 = 1059619, B = 610340626, arrivals 161/161. -/
theorem cell7_arrivals :
    iter 161 610340626 = 1 ∧ iter 161 5493065633 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 610340626 ↔ P 5493065633 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 309333836. -/
theorem cell7_meet : iter 20 610340626 = iter 20 5493065633 := by
  decide +kernel
/-- Cell 8 at j = 4139: u = 419 + 4139*512 = 2119587, B = 1220882194, arrivals 162/116. -/
theorem cell8_arrivals :
    iter 162 1220882194 = 1 ∧ iter 116 10987939745 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1220882194 ↔ P 10987939745 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 161, value 2. -/
theorem cell8_meet : iter 161 1220882194 = iter 161 10987939745 := by
  decide +kernel
/-- Cell 9 at j = 4139: u = 675 + 4139*1024 = 4239011, B = 2441670418, arrivals 182/182. -/
theorem cell9_arrivals :
    iter 182 2441670418 = 1 ∧ iter 182 21975033761 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2441670418 ↔ P 21975033761 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 30, value 32629169. -/
theorem cell9_meet : iter 30 2441670418 = iter 30 21975033761 := by
  decide +kernel
/-- Cell 10 at j = 4139: u = 163 + 4139*2048 = 8476835, B = 4882657042, arrivals 164/137. -/
theorem cell10_arrivals :
    iter 164 4882657042 = 1 ∧ iter 137 43943913377 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4882657042 ↔ P 43943913377 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4882657042 ≠ iter k 43943913377 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4139: u = 1187 + 4139*4096 = 16954531, B = 9765809938, arrivals 127/165. -/
theorem cell11_arrivals :
    iter 127 9765809938 = 1 ∧ iter 165 87892289441 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9765809938 ↔ P 87892289441 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 164, value 2. -/
theorem cell11_meet : iter 164 9765809938 = iter 164 87892289441 := by
  decide +kernel
/-- Cell 12 at j = 4139: u = 7331 + 4139*8192 = 33914019, B = 19534475026, arrivals 109/112. -/
theorem cell12_arrivals :
    iter 109 19534475026 = 1 ∧ iter 112 175810275233 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19534475026 ↔ P 175810275233 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19534475026 ≠ iter k 175810275233 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4139: u = 3235 + 4139*16384 = 67816611, B = 39062368018, arrivals 129/400. -/
theorem cell13_arrivals :
    iter 129 39062368018 = 1 ∧ iter 400 351561312161 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39062368018 ↔ P 351561312161 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 39062368018 ≠ iter k 351561312161 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4139: u = 11427 + 4139*32768 = 135638179, B = 78127591186, arrivals 168/168. -/
theorem cell14_arrivals :
    iter 168 78127591186 = 1 ∧ iter 168 703148320673 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78127591186 ↔ P 703148320673 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 153, value 38. -/
theorem cell14_meet : iter 153 78127591186 = iter 153 703148320673 := by
  decide +kernel
/-- Cell 16 at j = 4139: u = 27811 + 4139*131072 = 542534819, B = 312500055826, arrivals 246/132. -/
theorem cell16_arrivals :
    iter 246 312500055826 = 1 ∧ iter 132 2812500502433 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312500055826 ↔ P 2812500502433 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 245, value 2. -/
theorem cell16_meet : iter 245 312500055826 = iter 245 2812500502433 := by
  decide +kernel
/-- Cell 17 at j = 4139: u = 224419 + 4139*262144 = 1085238435, B = 625097338642, arrivals 136/274. -/
theorem cell17_arrivals :
    iter 136 625097338642 = 1 ∧ iter 274 5625876047777 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 625097338642 ↔ P 5625876047777 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 273, value 2. -/
theorem cell17_meet : iter 273 625097338642 = iter 273 5625876047777 := by
  decide +kernel
/-- Cell 18 at j = 4139: u = 93347 + 4139*524288 = 2170121379, B = 1249989914386, arrivals 115/172. -/
theorem cell18_arrivals :
    iter 115 1249989914386 = 1 ∧ iter 172 11249909229473 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1249989914386 ↔ P 11249909229473 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1249989914386 ≠ iter k 11249909229473 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4139: u = 409824419 + 4139*452984832 = 1875314044067, B = 1080180889382674, arrivals 204/204. -/
theorem cell28_arrivals :
    iter 204 1080180889382674 = 1 ∧ iter 204 9721628004444065 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1080180889382674 ↔ P 9721628004444065 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 380609170292. -/
theorem cell28_meet : iter 40 1080180889382674 = iter 40 9721628004444065 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 4139: [1, 4, 5, 10, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9536914 ≠ iter k 85832225 ∧
    iter k 76301074 ≠ iter k 686709665 ∧
    iter k 152581906 ≠ iter k 1373237153 ∧
    iter k 4882657042 ≠ iter k 43943913377 ∧
    iter k 19534475026 ≠ iter k 175810275233 ∧
    iter k 39062368018 ≠ iter k 351561312161 ∧
    iter k 1249989914386 ≠ iter k 11249909229473 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4139
