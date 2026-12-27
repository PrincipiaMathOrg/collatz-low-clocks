set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1330.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1330, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1330 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1330.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1330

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










/-- Cell 0 at j = 1330: u = 0 + 1330*2 = 2660, B = 1532242, arrivals 46/73. -/
theorem cell0_arrivals :
    iter 46 1532242 = 1 ∧ iter 73 13790177 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1532242 ↔ P 13790177 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1532242 ≠ iter k 13790177 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1330: u = 1 + 1330*4 = 5321, B = 3064978, arrivals 212/212. -/
theorem cell1_arrivals :
    iter 212 3064978 = 1 ∧ iter 212 27584801 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3064978 ↔ P 27584801 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 19, value 115067. -/
theorem cell1_meet : iter 19 3064978 = iter 19 27584801 := by
  decide +kernel
/-- Cell 2 at j = 1330: u = 7 + 1330*8 = 10647, B = 6132754, arrivals 148/110. -/
theorem cell2_arrivals :
    iter 148 6132754 = 1 ∧ iter 110 55194785 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6132754 ↔ P 55194785 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 147, value 2. -/
theorem cell2_meet : iter 147 6132754 = iter 147 55194785 := by
  decide +kernel
/-- Cell 3 at j = 1330: u = 11 + 1330*16 = 21291, B = 12263698, arrivals 214/149. -/
theorem cell3_arrivals :
    iter 214 12263698 = 1 ∧ iter 149 110373281 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12263698 ↔ P 110373281 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12263698 ≠ iter k 110373281 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1330: u = 19 + 1330*32 = 42579, B = 24525586, arrivals 150/234. -/
theorem cell4_arrivals :
    iter 150 24525586 = 1 ∧ iter 234 220730273 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24525586 ↔ P 220730273 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 233, value 2. -/
theorem cell4_meet : iter 233 24525586 = iter 233 220730273 := by
  decide +kernel
/-- Cell 5 at j = 1330: u = 3 + 1330*64 = 85123, B = 49030930, arrivals 216/124. -/
theorem cell5_arrivals :
    iter 216 49030930 = 1 ∧ iter 124 441278369 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49030930 ↔ P 441278369 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 215, value 2. -/
theorem cell5_meet : iter 215 49030930 = iter 215 441278369 := by
  decide +kernel
/-- Cell 6 at j = 1330: u = 99 + 1330*128 = 170339, B = 98115346, arrivals 114/106. -/
theorem cell6_arrivals :
    iter 114 98115346 = 1 ∧ iter 106 883038113 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98115346 ↔ P 883038113 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 113, value 2. -/
theorem cell6_meet : iter 113 98115346 = iter 113 883038113 := by
  decide +kernel
/-- Cell 7 at j = 1330: u = 35 + 1330*256 = 340515, B = 196136722, arrivals 145/199. -/
theorem cell7_arrivals :
    iter 145 196136722 = 1 ∧ iter 199 1765230497 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196136722 ↔ P 1765230497 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 198, value 2. -/
theorem cell7_meet : iter 198 196136722 = iter 198 1765230497 := by
  decide +kernel
/-- Cell 8 at j = 1330: u = 419 + 1330*512 = 681379, B = 392474386, arrivals 116/116. -/
theorem cell8_arrivals :
    iter 116 392474386 = 1 ∧ iter 116 3532269473 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 392474386 ↔ P 3532269473 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 66304838. -/
theorem cell8_meet : iter 20 392474386 = iter 20 3532269473 := by
  decide +kernel
/-- Cell 9 at j = 1330: u = 675 + 1330*1024 = 1362595, B = 784854802, arrivals 193/193. -/
theorem cell9_arrivals :
    iter 193 784854802 = 1 ∧ iter 193 7063693217 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 784854802 ↔ P 7063693217 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 133, value 182. -/
theorem cell9_meet : iter 133 784854802 = iter 133 7063693217 := by
  decide +kernel
/-- Cell 10 at j = 1330: u = 163 + 1330*2048 = 2724003, B = 1569025810, arrivals 221/118. -/
theorem cell10_arrivals :
    iter 221 1569025810 = 1 ∧ iter 118 14121232289 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1569025810 ↔ P 14121232289 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1569025810 ≠ iter k 14121232289 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1330: u = 1187 + 1330*4096 = 5448867, B = 3138547474, arrivals 149/149. -/
theorem cell11_arrivals :
    iter 149 3138547474 = 1 ∧ iter 149 28246927265 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3138547474 ↔ P 28246927265 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 103, value 668. -/
theorem cell11_meet : iter 103 3138547474 = iter 103 28246927265 := by
  decide +kernel
/-- Cell 12 at j = 1330: u = 7331 + 1330*8192 = 10902691, B = 6279950098, arrivals 204/120. -/
theorem cell12_arrivals :
    iter 204 6279950098 = 1 ∧ iter 120 56519550881 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6279950098 ↔ P 56519550881 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 203, value 2. -/
theorem cell12_meet : iter 203 6279950098 = iter 203 56519550881 := by
  decide +kernel
/-- Cell 13 at j = 1330: u = 3235 + 1330*16384 = 21793955, B = 12553318162, arrivals 151/151. -/
theorem cell13_arrivals :
    iter 151 12553318162 = 1 ∧ iter 151 112979863457 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12553318162 ↔ P 112979863457 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 49, value 18893837. -/
theorem cell13_meet : iter 49 12553318162 = iter 49 112979863457 := by
  decide +kernel
/-- Cell 14 at j = 1330: u = 11427 + 1330*32768 = 43592867, B = 25109491474, arrivals 198/133. -/
theorem cell14_arrivals :
    iter 198 25109491474 = 1 ∧ iter 133 225985423265 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25109491474 ↔ P 225985423265 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 25109491474 ≠ iter k 225985423265 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1330: u = 27811 + 1330*131072 = 174353571, B = 100427656978, arrivals 154/181. -/
theorem cell16_arrivals :
    iter 154 100427656978 = 1 ∧ iter 181 903848912801 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100427656978 ↔ P 903848912801 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 100427656978 ≠ iter k 903848912801 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1330: u = 224419 + 1330*262144 = 348875939, B = 200952540946, arrivals 209/223. -/
theorem cell17_arrivals :
    iter 209 200952540946 = 1 ∧ iter 223 1808572868513 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200952540946 ↔ P 1808572868513 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 222, value 2. -/
theorem cell17_meet : iter 222 200952540946 = iter 222 1808572868513 := by
  decide +kernel
/-- Cell 18 at j = 1330: u = 93347 + 1330*524288 = 697396387, B = 401700318994, arrivals 172/248. -/
theorem cell18_arrivals :
    iter 172 401700318994 = 1 ∧ iter 248 3615302870945 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 401700318994 ↔ P 3615302870945 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 247, value 2. -/
theorem cell18_meet : iter 247 401700318994 = iter 247 3615302870945 := by
  decide +kernel
/-- Cell 28 at j = 1330: u = 409824419 + 1330*452984832 = 602879650979, B = 347258678963986, arrivals 177/180. -/
theorem cell28_arrivals :
    iter 177 347258678963986 = 1 ∧ iter 180 3125328110675873 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 347258678963986 ↔ P 3125328110675873 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 347258678963986 ≠ iter k 3125328110675873 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1330: [0, 3, 10, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1532242 ≠ iter k 13790177 ∧
    iter k 12263698 ≠ iter k 110373281 ∧
    iter k 1569025810 ≠ iter k 14121232289 ∧
    iter k 25109491474 ≠ iter k 225985423265 ∧
    iter k 100427656978 ≠ iter k 903848912801 ∧
    iter k 347258678963986 ≠ iter k 3125328110675873 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1330
