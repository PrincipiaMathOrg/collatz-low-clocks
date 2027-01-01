set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2691.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2691, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2691 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2691.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2691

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










/-- Cell 0 at j = 2691: u = 0 + 2691*2 = 5382, B = 3100114, arrivals 109/147. -/
theorem cell0_arrivals :
    iter 109 3100114 = 1 ∧ iter 147 27901025 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3100114 ↔ P 27901025 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 146, value 2. -/
theorem cell0_meet : iter 146 3100114 = iter 146 27901025 := by
  decide +kernel
/-- Cell 1 at j = 2691: u = 1 + 2691*4 = 10765, B = 6200722, arrivals 110/72. -/
theorem cell1_arrivals :
    iter 110 6200722 = 1 ∧ iter 72 55806497 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6200722 ↔ P 55806497 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 109, value 2. -/
theorem cell1_meet : iter 109 6200722 = iter 109 55806497 := by
  decide +kernel
/-- Cell 2 at j = 2691: u = 7 + 2691*8 = 21535, B = 12404242, arrivals 111/111. -/
theorem cell2_arrivals :
    iter 111 12404242 = 1 ∧ iter 111 111638177 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12404242 ↔ P 111638177 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 70, value 14195. -/
theorem cell2_meet : iter 70 12404242 = iter 70 111638177 := by
  decide +kernel
/-- Cell 3 at j = 2691: u = 11 + 2691*16 = 43067, B = 24806674, arrivals 253/253. -/
theorem cell3_arrivals :
    iter 253 24806674 = 1 ∧ iter 253 223260065 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24806674 ↔ P 223260065 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 46, value 8064623. -/
theorem cell3_meet : iter 46 24806674 = iter 46 223260065 := by
  decide +kernel
/-- Cell 4 at j = 2691: u = 19 + 2691*32 = 86131, B = 49611538, arrivals 113/276. -/
theorem cell4_arrivals :
    iter 113 49611538 = 1 ∧ iter 276 446503841 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49611538 ↔ P 446503841 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 49611538 ≠ iter k 446503841 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2691: u = 3 + 2691*64 = 172227, B = 99202834, arrivals 68/114. -/
theorem cell5_arrivals :
    iter 68 99202834 = 1 ∧ iter 114 892825505 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99202834 ↔ P 892825505 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 113, value 2. -/
theorem cell5_meet : iter 113 99202834 = iter 113 892825505 := by
  decide +kernel
/-- Cell 6 at j = 2691: u = 99 + 2691*128 = 344547, B = 198459154, arrivals 80/80. -/
theorem cell6_arrivals :
    iter 80 198459154 = 1 ∧ iter 80 1786132385 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198459154 ↔ P 1786132385 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 41, value 2832104. -/
theorem cell6_meet : iter 41 198459154 = iter 41 1786132385 := by
  decide +kernel
/-- Cell 7 at j = 2691: u = 35 + 2691*256 = 688931, B = 396824338, arrivals 173/116. -/
theorem cell7_arrivals :
    iter 173 396824338 = 1 ∧ iter 116 3571419041 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 396824338 ↔ P 3571419041 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 396824338 ≠ iter k 3571419041 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2691: u = 419 + 2691*512 = 1378211, B = 793849618, arrivals 136/117. -/
theorem cell8_arrivals :
    iter 136 793849618 = 1 ∧ iter 117 7144646561 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 793849618 ↔ P 7144646561 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 793849618 ≠ iter k 7144646561 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2691: u = 675 + 2691*1024 = 2756259, B = 1587605266, arrivals 267/156. -/
theorem cell9_arrivals :
    iter 267 1587605266 = 1 ∧ iter 156 14288447393 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1587605266 ↔ P 14288447393 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1587605266 ≠ iter k 14288447393 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2691: u = 163 + 2691*2048 = 5511331, B = 3174526738, arrivals 260/146. -/
theorem cell10_arrivals :
    iter 260 3174526738 = 1 ∧ iter 146 28570740641 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3174526738 ↔ P 28570740641 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 259, value 2. -/
theorem cell10_meet : iter 259 3174526738 = iter 259 28570740641 := by
  decide +kernel
/-- Cell 11 at j = 2691: u = 1187 + 2691*4096 = 11023523, B = 6349549330, arrivals 147/123. -/
theorem cell11_arrivals :
    iter 147 6349549330 = 1 ∧ iter 123 57145943969 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6349549330 ↔ P 57145943969 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 146, value 2. -/
theorem cell11_meet : iter 146 6349549330 = iter 146 57145943969 := by
  decide +kernel
/-- Cell 12 at j = 2691: u = 7331 + 2691*8192 = 22052003, B = 12701953810, arrivals 140/186. -/
theorem cell12_arrivals :
    iter 140 12701953810 = 1 ∧ iter 186 114317584289 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12701953810 ↔ P 114317584289 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 185, value 2. -/
theorem cell12_meet : iter 185 12701953810 = iter 185 114317584289 := by
  decide +kernel
/-- Cell 13 at j = 2691: u = 3235 + 2691*16384 = 44092579, B = 25397325586, arrivals 187/149. -/
theorem cell13_arrivals :
    iter 187 25397325586 = 1 ∧ iter 149 228575930273 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25397325586 ↔ P 228575930273 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 186, value 2. -/
theorem cell13_meet : iter 186 25397325586 = iter 186 228575930273 := by
  decide +kernel
/-- Cell 14 at j = 2691: u = 11427 + 2691*32768 = 88190115, B = 50797506322, arrivals 142/150. -/
theorem cell14_arrivals :
    iter 142 50797506322 = 1 ∧ iter 150 457177556897 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50797506322 ↔ P 457177556897 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 149, value 2. -/
theorem cell14_meet : iter 149 50797506322 = iter 149 457177556897 := by
  decide +kernel
/-- Cell 16 at j = 2691: u = 27811 + 2691*131072 = 352742563, B = 203179716370, arrivals 152/152. -/
theorem cell16_arrivals :
    iter 152 203179716370 = 1 ∧ iter 152 1828617447329 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203179716370 ↔ P 1828617447329 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 129, value 344. -/
theorem cell16_meet : iter 129 203179716370 = iter 129 1828617447329 := by
  decide +kernel
/-- Cell 17 at j = 2691: u = 224419 + 2691*262144 = 705653923, B = 406456659730, arrivals 191/229. -/
theorem cell17_arrivals :
    iter 191 406456659730 = 1 ∧ iter 229 3658109937569 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 406456659730 ↔ P 3658109937569 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 228, value 2. -/
theorem cell17_meet : iter 228 406456659730 = iter 228 3658109937569 := by
  decide +kernel
/-- Cell 18 at j = 2691: u = 93347 + 2691*524288 = 1410952355, B = 812708556562, arrivals 192/154. -/
theorem cell18_arrivals :
    iter 192 812708556562 = 1 ∧ iter 154 7314377009057 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 812708556562 ↔ P 7314377009057 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 191, value 2. -/
theorem cell18_meet : iter 191 812708556562 = iter 191 7314377009057 := by
  decide +kernel
/-- Cell 28 at j = 2691: u = 409824419 + 2691*452984832 = 1219392007331, B = 702369796222738, arrivals 216/189. -/
theorem cell28_arrivals :
    iter 216 702369796222738 = 1 ∧ iter 189 6321328166004641 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 702369796222738 ↔ P 6321328166004641 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 702369796222738 ≠ iter k 6321328166004641 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 2691: [4, 7, 8, 9, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 49611538 ≠ iter k 446503841 ∧
    iter k 396824338 ≠ iter k 3571419041 ∧
    iter k 793849618 ≠ iter k 7144646561 ∧
    iter k 1587605266 ≠ iter k 14288447393 ∧
    iter k 702369796222738 ≠ iter k 6321328166004641 :=
  ⟨cell4_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2691
