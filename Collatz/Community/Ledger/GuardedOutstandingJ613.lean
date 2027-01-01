set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 613.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 613, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 613 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 613.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ613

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










/-- Cell 0 at j = 613: u = 0 + 613*2 = 1226, B = 706258, arrivals 72/102. -/
theorem cell0_arrivals :
    iter 72 706258 = 1 ∧ iter 102 6356321 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 706258 ↔ P 6356321 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 101, value 2. -/
theorem cell0_meet : iter 101 706258 = iter 101 6356321 := by
  decide +kernel
/-- Cell 1 at j = 613: u = 1 + 613*4 = 2453, B = 1413010, arrivals 100/176. -/
theorem cell1_arrivals :
    iter 100 1413010 = 1 ∧ iter 176 12717089 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1413010 ↔ P 12717089 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 175, value 2. -/
theorem cell1_meet : iter 175 1413010 = iter 175 12717089 := by
  decide +kernel
/-- Cell 2 at j = 613: u = 7 + 613*8 = 4911, B = 2828818, arrivals 131/112. -/
theorem cell2_arrivals :
    iter 131 2828818 = 1 ∧ iter 112 25459361 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2828818 ↔ P 25459361 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2828818 ≠ iter k 25459361 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 613: u = 11 + 613*16 = 9819, B = 5655826, arrivals 132/132. -/
theorem cell3_arrivals :
    iter 132 5655826 = 1 ∧ iter 132 50902433 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5655826 ↔ P 50902433 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 47, value 11351. -/
theorem cell3_meet : iter 47 5655826 = iter 47 50902433 := by
  decide +kernel
/-- Cell 4 at j = 613: u = 19 + 613*32 = 19635, B = 11309842, arrivals 217/244. -/
theorem cell4_arrivals :
    iter 217 11309842 = 1 ∧ iter 244 101788577 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11309842 ↔ P 101788577 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 11309842 ≠ iter k 101788577 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 613: u = 3 + 613*64 = 39235, B = 22599442, arrivals 126/161. -/
theorem cell5_arrivals :
    iter 126 22599442 = 1 ∧ iter 161 203394977 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22599442 ↔ P 203394977 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 22599442 ≠ iter k 203394977 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 613: u = 99 + 613*128 = 78563, B = 45252370, arrivals 78/78. -/
theorem cell6_arrivals :
    iter 78 45252370 = 1 ∧ iter 78 407271329 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45252370 ↔ P 407271329 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 2418914. -/
theorem cell6_meet : iter 28 45252370 = iter 28 407271329 := by
  decide +kernel
/-- Cell 7 at j = 613: u = 35 + 613*256 = 156963, B = 90410770, arrivals 163/106. -/
theorem cell7_arrivals :
    iter 163 90410770 = 1 ∧ iter 106 813696929 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90410770 ↔ P 813696929 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 90410770 ≠ iter k 813696929 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 613: u = 419 + 613*512 = 314275, B = 181022482, arrivals 83/145. -/
theorem cell8_arrivals :
    iter 83 181022482 = 1 ∧ iter 145 1629202337 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181022482 ↔ P 1629202337 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 144, value 2. -/
theorem cell8_meet : iter 144 181022482 = iter 144 1629202337 := by
  decide +kernel
/-- Cell 9 at j = 613: u = 675 + 613*1024 = 628387, B = 361950994, arrivals 192/157. -/
theorem cell9_arrivals :
    iter 192 361950994 = 1 ∧ iter 157 3257558945 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 361950994 ↔ P 3257558945 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 361950994 ≠ iter k 3257558945 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 613: u = 163 + 613*2048 = 1255587, B = 723218194, arrivals 96/193. -/
theorem cell10_arrivals :
    iter 96 723218194 = 1 ∧ iter 193 6508963745 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 723218194 ↔ P 6508963745 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 723218194 ≠ iter k 6508963745 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 613: u = 1187 + 613*4096 = 2512035, B = 1446932242, arrivals 110/113. -/
theorem cell11_arrivals :
    iter 110 1446932242 = 1 ∧ iter 113 13022390177 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1446932242 ↔ P 13022390177 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1446932242 ≠ iter k 13022390177 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 613: u = 7331 + 613*8192 = 5029027, B = 2896719634, arrivals 122/168. -/
theorem cell12_arrivals :
    iter 122 2896719634 = 1 ∧ iter 168 26070476705 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2896719634 ↔ P 26070476705 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 167, value 2. -/
theorem cell12_meet : iter 167 2896719634 = iter 167 26070476705 := by
  decide +kernel
/-- Cell 13 at j = 613: u = 3235 + 613*16384 = 10046627, B = 5786857234, arrivals 85/207. -/
theorem cell13_arrivals :
    iter 85 5786857234 = 1 ∧ iter 207 52081715105 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5786857234 ↔ P 52081715105 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 206, value 2. -/
theorem cell13_meet : iter 206 5786857234 = iter 206 52081715105 := by
  decide +kernel
/-- Cell 14 at j = 613: u = 11427 + 613*32768 = 20098211, B = 11576569618, arrivals 132/132. -/
theorem cell14_arrivals :
    iter 132 11576569618 = 1 ∧ iter 132 104189126561 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11576569618 ↔ P 104189126561 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 31, value 77351519. -/
theorem cell14_meet : iter 31 11576569618 = iter 31 104189126561 := by
  decide +kernel
/-- Cell 16 at j = 613: u = 27811 + 613*131072 = 80374947, B = 46295969554, arrivals 248/118. -/
theorem cell16_arrivals :
    iter 248 46295969554 = 1 ∧ iter 118 416663725985 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46295969554 ↔ P 416663725985 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 247, value 2. -/
theorem cell16_meet : iter 247 46295969554 = iter 247 416663725985 := by
  decide +kernel
/-- Cell 17 at j = 613: u = 224419 + 613*262144 = 160918691, B = 92689166098, arrivals 154/211. -/
theorem cell17_arrivals :
    iter 154 92689166098 = 1 ∧ iter 211 834202494881 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92689166098 ↔ P 834202494881 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 92689166098 ≠ iter k 834202494881 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 613: u = 93347 + 613*524288 = 321481891, B = 185173569298, arrivals 136/231. -/
theorem cell18_arrivals :
    iter 136 185173569298 = 1 ∧ iter 231 1666562123681 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185173569298 ↔ P 1666562123681 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 185173569298 ≠ iter k 1666562123681 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 613: u = 409824419 + 613*452984832 = 278089526435, B = 160179567226642, arrivals 160/160. -/
theorem cell28_arrivals :
    iter 160 160179567226642 = 1 ∧ iter 160 1441616105039777 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160179567226642 ↔ P 1441616105039777 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 92, value 31855376. -/
theorem cell28_meet : iter 92 160179567226642 = iter 92 1441616105039777 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 613: [2, 4, 5, 7, 9, 10, 11, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2828818 ≠ iter k 25459361 ∧
    iter k 11309842 ≠ iter k 101788577 ∧
    iter k 22599442 ≠ iter k 203394977 ∧
    iter k 90410770 ≠ iter k 813696929 ∧
    iter k 361950994 ≠ iter k 3257558945 ∧
    iter k 723218194 ≠ iter k 6508963745 ∧
    iter k 1446932242 ≠ iter k 13022390177 ∧
    iter k 92689166098 ≠ iter k 834202494881 ∧
    iter k 185173569298 ≠ iter k 1666562123681 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ613
