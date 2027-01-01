set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3058.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3058, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3058 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3058.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3058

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










/-- Cell 0 at j = 3058: u = 0 + 3058*2 = 6116, B = 3522898, arrivals 68/101. -/
theorem cell0_arrivals :
    iter 68 3522898 = 1 ∧ iter 101 31706081 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3522898 ↔ P 31706081 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3522898 ≠ iter k 31706081 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3058: u = 1 + 3058*4 = 12233, B = 7046290, arrivals 115/191. -/
theorem cell1_arrivals :
    iter 115 7046290 = 1 ∧ iter 191 63416609 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7046290 ↔ P 63416609 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 190, value 2. -/
theorem cell1_meet : iter 190 7046290 = iter 190 63416609 := by
  decide +kernel
/-- Cell 2 at j = 3058: u = 7 + 3058*8 = 24471, B = 14095378, arrivals 119/135. -/
theorem cell2_arrivals :
    iter 119 14095378 = 1 ∧ iter 135 126858401 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14095378 ↔ P 126858401 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 134, value 2. -/
theorem cell2_meet : iter 134 14095378 = iter 134 126858401 := by
  decide +kernel
/-- Cell 3 at j = 3058: u = 11 + 3058*16 = 48939, B = 28188946, arrivals 193/174. -/
theorem cell3_arrivals :
    iter 193 28188946 = 1 ∧ iter 174 253700513 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28188946 ↔ P 253700513 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28188946 ≠ iter k 253700513 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3058: u = 19 + 3058*32 = 97875, B = 56376082, arrivals 110/194. -/
theorem cell4_arrivals :
    iter 110 56376082 = 1 ∧ iter 194 507384737 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56376082 ↔ P 507384737 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 193, value 2. -/
theorem cell4_meet : iter 193 56376082 = iter 193 507384737 := by
  decide +kernel
/-- Cell 5 at j = 3058: u = 3 + 3058*64 = 195715, B = 112731922, arrivals 138/73. -/
theorem cell5_arrivals :
    iter 138 112731922 = 1 ∧ iter 73 1014587297 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112731922 ↔ P 1014587297 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 112731922 ≠ iter k 1014587297 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3058: u = 99 + 3058*128 = 391523, B = 225517330, arrivals 177/177. -/
theorem cell6_arrivals :
    iter 177 225517330 = 1 ∧ iter 177 2029655969 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225517330 ↔ P 2029655969 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 84, value 2790065. -/
theorem cell6_meet : iter 84 225517330 = iter 84 2029655969 := by
  decide +kernel
/-- Cell 7 at j = 3058: u = 35 + 3058*256 = 782883, B = 450940690, arrivals 140/197. -/
theorem cell7_arrivals :
    iter 140 450940690 = 1 ∧ iter 197 4058466209 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 450940690 ↔ P 4058466209 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 450940690 ≠ iter k 4058466209 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3058: u = 419 + 3058*512 = 1566115, B = 902082322, arrivals 198/198. -/
theorem cell8_arrivals :
    iter 198 902082322 = 1 ∧ iter 198 8118740897 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 902082322 ↔ P 8118740897 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 152398280. -/
theorem cell8_meet : iter 20 902082322 = iter 20 8118740897 := by
  decide +kernel
/-- Cell 9 at j = 3058: u = 675 + 3058*1024 = 3132067, B = 1804070674, arrivals 142/142. -/
theorem cell9_arrivals :
    iter 142 1804070674 = 1 ∧ iter 142 16236636065 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1804070674 ↔ P 16236636065 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 42859784. -/
theorem cell9_meet : iter 26 1804070674 = iter 26 16236636065 := by
  decide +kernel
/-- Cell 10 at j = 3058: u = 163 + 3058*2048 = 6262947, B = 3607457554, arrivals 227/97. -/
theorem cell10_arrivals :
    iter 227 3607457554 = 1 ∧ iter 97 32467117985 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3607457554 ↔ P 32467117985 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 226, value 2. -/
theorem cell10_meet : iter 226 3607457554 = iter 226 32467117985 := by
  decide +kernel
/-- Cell 11 at j = 3058: u = 1187 + 3058*4096 = 12526755, B = 7215410962, arrivals 285/201. -/
theorem cell11_arrivals :
    iter 285 7215410962 = 1 ∧ iter 201 64938698657 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7215410962 ↔ P 64938698657 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 284, value 2. -/
theorem cell11_meet : iter 284 7215410962 = iter 284 64938698657 := by
  decide +kernel
/-- Cell 12 at j = 3058: u = 7331 + 3058*8192 = 25058467, B = 14433677074, arrivals 156/202. -/
theorem cell12_arrivals :
    iter 156 14433677074 = 1 ∧ iter 202 129903093665 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14433677074 ↔ P 129903093665 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 201, value 2. -/
theorem cell12_meet : iter 201 14433677074 = iter 201 129903093665 := by
  decide +kernel
/-- Cell 13 at j = 3058: u = 3235 + 3058*16384 = 50105507, B = 28860772114, arrivals 165/165. -/
theorem cell13_arrivals :
    iter 165 28860772114 = 1 ∧ iter 165 259746949025 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28860772114 ↔ P 259746949025 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 101, value 661952. -/
theorem cell13_meet : iter 101 28860772114 = iter 101 259746949025 := by
  decide +kernel
/-- Cell 14 at j = 3058: u = 11427 + 3058*32768 = 100215971, B = 57724399378, arrivals 204/131. -/
theorem cell14_arrivals :
    iter 204 57724399378 = 1 ∧ iter 131 519519594401 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57724399378 ↔ P 519519594401 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 57724399378 ≠ iter k 519519594401 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3058: u = 27811 + 3058*131072 = 400845987, B = 230887288594, arrivals 141/149. -/
theorem cell16_arrivals :
    iter 141 230887288594 = 1 ∧ iter 149 2077985597345 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230887288594 ↔ P 2077985597345 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 148, value 2. -/
theorem cell16_meet : iter 148 230887288594 = iter 148 2077985597345 := by
  decide +kernel
/-- Cell 17 at j = 3058: u = 224419 + 3058*262144 = 801860771, B = 461871804178, arrivals 104/188. -/
theorem cell17_arrivals :
    iter 104 461871804178 = 1 ∧ iter 188 4156846237601 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 461871804178 ↔ P 4156846237601 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 187, value 2. -/
theorem cell17_meet : iter 187 461871804178 = iter 187 4156846237601 := by
  decide +kernel
/-- Cell 18 at j = 3058: u = 93347 + 3058*524288 = 1603366051, B = 923538845458, arrivals 200/200. -/
theorem cell18_arrivals :
    iter 200 923538845458 = 1 ∧ iter 200 8311849609121 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 923538845458 ↔ P 8311849609121 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 63, value 556630319. -/
theorem cell18_meet : iter 63 923538845458 = iter 63 8311849609121 := by
  decide +kernel
/-- Cell 28 at j = 3058: u = 409824419 + 3058*452984832 = 1385637440675, B = 798127165828882, arrivals 194/194. -/
theorem cell28_arrivals :
    iter 194 798127165828882 = 1 ∧ iter 194 7183144492459937 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 798127165828882 ↔ P 7183144492459937 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 70306399919. -/
theorem cell28_meet : iter 42 798127165828882 = iter 42 7183144492459937 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3058: [0, 3, 5, 7, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3522898 ≠ iter k 31706081 ∧
    iter k 28188946 ≠ iter k 253700513 ∧
    iter k 112731922 ≠ iter k 1014587297 ∧
    iter k 450940690 ≠ iter k 4058466209 ∧
    iter k 57724399378 ≠ iter k 519519594401 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell7_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3058
