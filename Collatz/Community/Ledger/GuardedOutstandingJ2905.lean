set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2905.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2905, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2905 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2905.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2905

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










/-- Cell 0 at j = 2905: u = 0 + 2905*2 = 5810, B = 3346642, arrivals 163/182. -/
theorem cell0_arrivals :
    iter 163 3346642 = 1 ∧ iter 182 30119777 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3346642 ↔ P 30119777 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3346642 ≠ iter k 30119777 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2905: u = 1 + 2905*4 = 11621, B = 6693778, arrivals 137/137. -/
theorem cell1_arrivals :
    iter 137 6693778 = 1 ∧ iter 137 60244001 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6693778 ↔ P 60244001 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 28, value 119270. -/
theorem cell1_meet : iter 28 6693778 = iter 28 60244001 := by
  decide +kernel
/-- Cell 2 at j = 2905: u = 7 + 2905*8 = 23247, B = 13390354, arrivals 203/165. -/
theorem cell2_arrivals :
    iter 203 13390354 = 1 ∧ iter 165 120513185 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13390354 ↔ P 120513185 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 202, value 2. -/
theorem cell2_meet : iter 202 13390354 = iter 202 120513185 := by
  decide +kernel
/-- Cell 3 at j = 2905: u = 11 + 2905*16 = 46491, B = 26778898, arrivals 185/185. -/
theorem cell3_arrivals :
    iter 185 26778898 = 1 ∧ iter 185 241010081 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26778898 ↔ P 241010081 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 51, value 90686. -/
theorem cell3_meet : iter 51 26778898 = iter 51 241010081 := by
  decide +kernel
/-- Cell 4 at j = 2905: u = 19 + 2905*32 = 92979, B = 53555986, arrivals 140/140. -/
theorem cell4_arrivals :
    iter 140 53555986 = 1 ∧ iter 140 482003873 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53555986 ↔ P 482003873 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 80, value 182. -/
theorem cell4_meet : iter 80 53555986 = iter 80 482003873 := by
  decide +kernel
/-- Cell 5 at j = 2905: u = 3 + 2905*64 = 185923, B = 107091730, arrivals 168/179. -/
theorem cell5_arrivals :
    iter 168 107091730 = 1 ∧ iter 179 963825569 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107091730 ↔ P 963825569 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 107091730 ≠ iter k 963825569 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2905: u = 99 + 2905*128 = 371939, B = 214236946, arrivals 188/169. -/
theorem cell6_arrivals :
    iter 188 214236946 = 1 ∧ iter 169 1928132513 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214236946 ↔ P 1928132513 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 214236946 ≠ iter k 1928132513 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2905: u = 35 + 2905*256 = 743715, B = 428379922, arrivals 189/189. -/
theorem cell7_arrivals :
    iter 189 428379922 = 1 ∧ iter 189 3855419297 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 428379922 ↔ P 3855419297 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 64329545. -/
theorem cell7_meet : iter 17 428379922 = iter 17 3855419297 := by
  decide +kernel
/-- Cell 8 at j = 2905: u = 419 + 2905*512 = 1487779, B = 856960786, arrivals 171/144. -/
theorem cell8_arrivals :
    iter 171 856960786 = 1 ∧ iter 144 7712647073 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 856960786 ↔ P 7712647073 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 856960786 ≠ iter k 7712647073 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2905: u = 675 + 2905*1024 = 2975395, B = 1713827602, arrivals 229/175. -/
theorem cell9_arrivals :
    iter 229 1713827602 = 1 ∧ iter 175 15424448417 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1713827602 ↔ P 15424448417 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 228, value 2. -/
theorem cell9_meet : iter 228 1713827602 = iter 228 15424448417 := by
  decide +kernel
/-- Cell 10 at j = 2905: u = 163 + 2905*2048 = 5949603, B = 3426971410, arrivals 173/276. -/
theorem cell10_arrivals :
    iter 173 3426971410 = 1 ∧ iter 276 30842742689 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3426971410 ↔ P 30842742689 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3426971410 ≠ iter k 30842742689 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2905: u = 1187 + 2905*4096 = 11900067, B = 6854438674, arrivals 193/193. -/
theorem cell11_arrivals :
    iter 193 6854438674 = 1 ∧ iter 193 61689948065 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6854438674 ↔ P 61689948065 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 59, value 2448164. -/
theorem cell11_meet : iter 59 6854438674 = iter 59 61689948065 := by
  decide +kernel
/-- Cell 12 at j = 2905: u = 7331 + 2905*8192 = 23805091, B = 13711732498, arrivals 175/202. -/
theorem cell12_arrivals :
    iter 175 13711732498 = 1 ∧ iter 202 123405592481 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13711732498 ↔ P 123405592481 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13711732498 ≠ iter k 123405592481 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2905: u = 3235 + 2905*16384 = 47598755, B = 27416882962, arrivals 157/179. -/
theorem cell13_arrivals :
    iter 157 27416882962 = 1 ∧ iter 179 246751946657 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27416882962 ↔ P 246751946657 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 178, value 2. -/
theorem cell13_meet : iter 178 27416882962 = iter 178 246751946657 := by
  decide +kernel
/-- Cell 14 at j = 2905: u = 11427 + 2905*32768 = 95202467, B = 54836621074, arrivals 139/242. -/
theorem cell14_arrivals :
    iter 139 54836621074 = 1 ∧ iter 242 493529589665 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54836621074 ↔ P 493529589665 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 54836621074 ≠ iter k 493529589665 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2905: u = 27811 + 2905*131072 = 380791971, B = 219336175378, arrivals 198/122. -/
theorem cell16_arrivals :
    iter 198 219336175378 = 1 ∧ iter 122 1974025578401 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219336175378 ↔ P 1974025578401 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 197, value 2. -/
theorem cell16_meet : iter 197 219336175378 = iter 197 1974025578401 := by
  decide +kernel
/-- Cell 17 at j = 2905: u = 224419 + 2905*262144 = 761752739, B = 438769577746, arrivals 126/180. -/
theorem cell17_arrivals :
    iter 126 438769577746 = 1 ∧ iter 180 3948926199713 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 438769577746 ↔ P 3948926199713 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 179, value 2. -/
theorem cell17_meet : iter 179 438769577746 = iter 179 3948926199713 := by
  decide +kernel
/-- Cell 18 at j = 2905: u = 93347 + 2905*524288 = 1523149987, B = 877334392594, arrivals 200/162. -/
theorem cell18_arrivals :
    iter 200 877334392594 = 1 ∧ iter 162 7896009533345 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 877334392594 ↔ P 7896009533345 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 199, value 2. -/
theorem cell18_meet : iter 199 877334392594 = iter 199 7896009533345 := by
  decide +kernel
/-- Cell 28 at j = 2905: u = 409824419 + 2905*452984832 = 1316330761379, B = 758206518554386, arrivals 151/151. -/
theorem cell28_arrivals :
    iter 151 758206518554386 = 1 ∧ iter 151 6823858666989473 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 758206518554386 ↔ P 6823858666989473 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 158316613256. -/
theorem cell28_meet : iter 36 758206518554386 = iter 36 6823858666989473 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2905: [0, 5, 6, 8, 10, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3346642 ≠ iter k 30119777 ∧
    iter k 107091730 ≠ iter k 963825569 ∧
    iter k 214236946 ≠ iter k 1928132513 ∧
    iter k 856960786 ≠ iter k 7712647073 ∧
    iter k 3426971410 ≠ iter k 30842742689 ∧
    iter k 13711732498 ≠ iter k 123405592481 ∧
    iter k 54836621074 ≠ iter k 493529589665 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2905
