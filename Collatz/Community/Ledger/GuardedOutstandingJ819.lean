set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 819.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 819, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 819 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 819.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ819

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










/-- Cell 0 at j = 819: u = 0 + 819*2 = 1638, B = 943570, arrivals 150/101. -/
theorem cell0_arrivals :
    iter 150 943570 = 1 ∧ iter 101 8492129 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 943570 ↔ P 8492129 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 943570 ≠ iter k 8492129 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 819: u = 1 + 819*4 = 3277, B = 1887634, arrivals 113/75. -/
theorem cell1_arrivals :
    iter 113 1887634 = 1 ∧ iter 75 16988705 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1887634 ↔ P 16988705 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 112, value 2. -/
theorem cell1_meet : iter 112 1887634 = iter 112 16988705 := by
  decide +kernel
/-- Cell 2 at j = 819: u = 7 + 819*8 = 6559, B = 3778066, arrivals 141/141. -/
theorem cell2_arrivals :
    iter 141 3778066 = 1 ∧ iter 141 34002593 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3778066 ↔ P 34002593 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 40, value 107831. -/
theorem cell2_meet : iter 40 3778066 = iter 40 34002593 := by
  decide +kernel
/-- Cell 3 at j = 819: u = 11 + 819*16 = 13115, B = 7554322, arrivals 77/161. -/
theorem cell3_arrivals :
    iter 77 7554322 = 1 ∧ iter 161 67988897 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7554322 ↔ P 67988897 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 160, value 2. -/
theorem cell3_meet : iter 160 7554322 = iter 160 67988897 := by
  decide +kernel
/-- Cell 4 at j = 819: u = 19 + 819*32 = 26227, B = 15106834, arrivals 135/162. -/
theorem cell4_arrivals :
    iter 135 15106834 = 1 ∧ iter 162 135961505 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15106834 ↔ P 135961505 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 15106834 ≠ iter k 135961505 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 819: u = 3 + 819*64 = 52419, B = 30193426, arrivals 106/144. -/
theorem cell5_arrivals :
    iter 106 30193426 = 1 ∧ iter 144 271740833 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30193426 ↔ P 271740833 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 143, value 2. -/
theorem cell5_meet : iter 143 30193426 = iter 143 271740833 := by
  decide +kernel
/-- Cell 6 at j = 819: u = 99 + 819*128 = 104931, B = 60440338, arrivals 107/80. -/
theorem cell6_arrivals :
    iter 107 60440338 = 1 ∧ iter 80 543963041 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60440338 ↔ P 543963041 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 60440338 ≠ iter k 543963041 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 819: u = 35 + 819*256 = 209699, B = 120786706, arrivals 84/84. -/
theorem cell7_arrivals :
    iter 84 120786706 = 1 ∧ iter 84 1087080353 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120786706 ↔ P 1087080353 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 40811546. -/
theorem cell7_meet : iter 19 120786706 = iter 19 1087080353 := by
  decide +kernel
/-- Cell 8 at j = 819: u = 419 + 819*512 = 419747, B = 241774354, arrivals 109/166. -/
theorem cell8_arrivals :
    iter 109 241774354 = 1 ∧ iter 166 2175969185 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241774354 ↔ P 2175969185 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 241774354 ≠ iter k 2175969185 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 819: u = 675 + 819*1024 = 839331, B = 483454738, arrivals 167/186. -/
theorem cell9_arrivals :
    iter 167 483454738 = 1 ∧ iter 186 4351092641 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 483454738 ↔ P 4351092641 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 483454738 ≠ iter k 4351092641 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 819: u = 163 + 819*2048 = 1677475, B = 966225682, arrivals 84/160. -/
theorem cell10_arrivals :
    iter 84 966225682 = 1 ∧ iter 160 8696031137 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 966225682 ↔ P 8696031137 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 159, value 2. -/
theorem cell10_meet : iter 159 966225682 = iter 159 8696031137 := by
  decide +kernel
/-- Cell 11 at j = 819: u = 1187 + 819*4096 = 3355811, B = 1932947218, arrivals 150/188. -/
theorem cell11_arrivals :
    iter 150 1932947218 = 1 ∧ iter 188 17396524961 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1932947218 ↔ P 17396524961 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 187, value 2. -/
theorem cell11_meet : iter 187 1932947218 = iter 187 17396524961 := by
  decide +kernel
/-- Cell 12 at j = 819: u = 7331 + 819*8192 = 6716579, B = 3868749586, arrivals 113/105. -/
theorem cell12_arrivals :
    iter 113 3868749586 = 1 ∧ iter 105 34818746273 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3868749586 ↔ P 34818746273 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 112, value 2. -/
theorem cell12_meet : iter 112 3868749586 = iter 112 34818746273 := by
  decide +kernel
/-- Cell 13 at j = 819: u = 3235 + 819*16384 = 13421731, B = 7730917138, arrivals 152/152. -/
theorem cell13_arrivals :
    iter 152 7730917138 = 1 ∧ iter 152 69578254241 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7730917138 ↔ P 69578254241 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 66, value 15725936. -/
theorem cell13_meet : iter 66 7730917138 = iter 66 69578254241 := by
  decide +kernel
/-- Cell 14 at j = 819: u = 11427 + 819*32768 = 26848419, B = 15464689426, arrivals 191/294. -/
theorem cell14_arrivals :
    iter 191 15464689426 = 1 ∧ iter 294 139182204833 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15464689426 ↔ P 139182204833 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 15464689426 ≠ iter k 139182204833 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 819: u = 27811 + 819*131072 = 107375779, B = 61848448786, arrivals 93/93. -/
theorem cell16_arrivals :
    iter 93 61848448786 = 1 ∧ iter 93 556636039073 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61848448786 ↔ P 556636039073 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 619882004. -/
theorem cell16_meet : iter 32 61848448786 = iter 32 556636039073 := by
  decide +kernel
/-- Cell 17 at j = 819: u = 224419 + 819*262144 = 214920355, B = 123794124562, arrivals 148/156. -/
theorem cell17_arrivals :
    iter 148 123794124562 = 1 ∧ iter 156 1114147121057 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123794124562 ↔ P 1114147121057 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 155, value 2. -/
theorem cell17_meet : iter 155 123794124562 = iter 155 1114147121057 := by
  decide +kernel
/-- Cell 18 at j = 819: u = 93347 + 819*524288 = 429485219, B = 247383486226, arrivals 119/157. -/
theorem cell18_arrivals :
    iter 119 247383486226 = 1 ∧ iter 157 2226451376033 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247383486226 ↔ P 2226451376033 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 156, value 2. -/
theorem cell18_meet : iter 156 247383486226 = iter 156 2226451376033 := by
  decide +kernel
/-- Cell 28 at j = 819: u = 409824419 + 819*452984832 = 371404401827, B = 213928935452434, arrivals 265/154. -/
theorem cell28_arrivals :
    iter 265 213928935452434 = 1 ∧ iter 154 1925360419071905 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213928935452434 ↔ P 1925360419071905 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 213928935452434 ≠ iter k 1925360419071905 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 819: [0, 4, 6, 8, 9, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 943570 ≠ iter k 8492129 ∧
    iter k 15106834 ≠ iter k 135961505 ∧
    iter k 60440338 ≠ iter k 543963041 ∧
    iter k 241774354 ≠ iter k 2175969185 ∧
    iter k 483454738 ≠ iter k 4351092641 ∧
    iter k 15464689426 ≠ iter k 139182204833 ∧
    iter k 213928935452434 ≠ iter k 1925360419071905 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ819
