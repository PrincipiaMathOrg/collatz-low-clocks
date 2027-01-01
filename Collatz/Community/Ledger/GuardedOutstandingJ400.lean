set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 400.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 400, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 400 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 400.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ400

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










/-- Cell 0 at j = 400: u = 0 + 400*2 = 800, B = 460882, arrivals 106/176. -/
theorem cell0_arrivals :
    iter 106 460882 = 1 ∧ iter 176 4147937 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 460882 ↔ P 4147937 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 175, value 2. -/
theorem cell0_meet : iter 175 460882 = iter 175 4147937 := by
  decide +kernel
/-- Cell 1 at j = 400: u = 1 + 400*4 = 1601, B = 922258, arrivals 131/55. -/
theorem cell1_arrivals :
    iter 131 922258 = 1 ∧ iter 55 8300321 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 922258 ↔ P 8300321 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 130, value 2. -/
theorem cell1_meet : iter 130 922258 = iter 130 8300321 := by
  decide +kernel
/-- Cell 2 at j = 400: u = 7 + 400*8 = 3207, B = 1847314, arrivals 105/108. -/
theorem cell2_arrivals :
    iter 105 1847314 = 1 ∧ iter 108 16625825 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1847314 ↔ P 16625825 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1847314 ≠ iter k 16625825 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 400: u = 11 + 400*16 = 6411, B = 3692818, arrivals 152/152. -/
theorem cell3_arrivals :
    iter 152 3692818 = 1 ∧ iter 152 33235361 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3692818 ↔ P 33235361 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 64, value 3341. -/
theorem cell3_meet : iter 64 3692818 = iter 64 33235361 := by
  decide +kernel
/-- Cell 4 at j = 400: u = 19 + 400*32 = 12819, B = 7383826, arrivals 110/110. -/
theorem cell4_arrivals :
    iter 110 7383826 = 1 ∧ iter 110 66454433 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7383826 ↔ P 66454433 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 29, value 65783. -/
theorem cell4_meet : iter 29 7383826 = iter 29 66454433 := by
  decide +kernel
/-- Cell 5 at j = 400: u = 3 + 400*64 = 25603, B = 14747410, arrivals 135/135. -/
theorem cell5_arrivals :
    iter 135 14747410 = 1 ∧ iter 135 132726689 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14747410 ↔ P 132726689 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 26, value 1051076. -/
theorem cell5_meet : iter 26 14747410 = iter 26 132726689 := by
  decide +kernel
/-- Cell 6 at j = 400: u = 99 + 400*128 = 51299, B = 29548306, arrivals 128/155. -/
theorem cell6_arrivals :
    iter 128 29548306 = 1 ∧ iter 155 265934753 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29548306 ↔ P 265934753 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 29548306 ≠ iter k 265934753 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 400: u = 35 + 400*256 = 102435, B = 59002642, arrivals 156/156. -/
theorem cell7_arrivals :
    iter 156 59002642 = 1 ∧ iter 156 531023777 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59002642 ↔ P 531023777 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 5906927. -/
theorem cell7_meet : iter 16 59002642 = iter 16 531023777 := by
  decide +kernel
/-- Cell 8 at j = 400: u = 419 + 400*512 = 205219, B = 118206226, arrivals 114/114. -/
theorem cell8_arrivals :
    iter 114 118206226 = 1 ∧ iter 114 1063856033 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118206226 ↔ P 1063856033 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 8875478. -/
theorem cell8_meet : iter 18 118206226 = iter 18 1063856033 := by
  decide +kernel
/-- Cell 9 at j = 400: u = 675 + 400*1024 = 410275, B = 236318482, arrivals 158/215. -/
theorem cell9_arrivals :
    iter 158 236318482 = 1 ∧ iter 215 2126866337 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236318482 ↔ P 2126866337 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 236318482 ≠ iter k 2126866337 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 400: u = 163 + 400*2048 = 819363, B = 471953170, arrivals 67/148. -/
theorem cell10_arrivals :
    iter 67 471953170 = 1 ∧ iter 148 4247578529 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 471953170 ↔ P 4247578529 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 471953170 ≠ iter k 4247578529 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 400: u = 1187 + 400*4096 = 1639587, B = 944402194, arrivals 141/103. -/
theorem cell11_arrivals :
    iter 141 944402194 = 1 ∧ iter 103 8499619745 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 944402194 ↔ P 8499619745 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 140, value 2. -/
theorem cell11_meet : iter 140 944402194 = iter 140 8499619745 := by
  decide +kernel
/-- Cell 12 at j = 400: u = 7331 + 400*8192 = 3284131, B = 1891659538, arrivals 134/207. -/
theorem cell12_arrivals :
    iter 134 1891659538 = 1 ∧ iter 207 17024935841 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1891659538 ↔ P 17024935841 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1891659538 ≠ iter k 17024935841 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 400: u = 3235 + 400*16384 = 6556835, B = 3776737042, arrivals 181/219. -/
theorem cell13_arrivals :
    iter 181 3776737042 = 1 ∧ iter 219 33990633377 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3776737042 ↔ P 33990633377 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 218, value 2. -/
theorem cell13_meet : iter 218 3776737042 = iter 218 33990633377 := by
  decide +kernel
/-- Cell 14 at j = 400: u = 11427 + 400*32768 = 13118627, B = 7556329234, arrivals 152/152. -/
theorem cell14_arrivals :
    iter 152 7556329234 = 1 ∧ iter 152 68006963105 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7556329234 ↔ P 68006963105 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 49, value 3790982. -/
theorem cell14_meet : iter 49 7556329234 = iter 49 68006963105 := by
  decide +kernel
/-- Cell 16 at j = 400: u = 27811 + 400*131072 = 52456611, B = 30215008018, arrivals 138/146. -/
theorem cell16_arrivals :
    iter 138 30215008018 = 1 ∧ iter 146 271935072161 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30215008018 ↔ P 271935072161 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 145, value 2. -/
theorem cell16_meet : iter 145 30215008018 = iter 145 271935072161 := by
  decide +kernel
/-- Cell 17 at j = 400: u = 224419 + 400*262144 = 105082019, B = 60527243026, arrivals 120/212. -/
theorem cell17_arrivals :
    iter 120 60527243026 = 1 ∧ iter 212 544745187233 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60527243026 ↔ P 544745187233 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 211, value 2. -/
theorem cell17_meet : iter 211 60527243026 = iter 211 544745187233 := by
  decide +kernel
/-- Cell 18 at j = 400: u = 93347 + 400*524288 = 209808547, B = 120849723154, arrivals 140/194. -/
theorem cell18_arrivals :
    iter 140 120849723154 = 1 ∧ iter 194 1087647508385 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120849723154 ↔ P 1087647508385 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 193, value 2. -/
theorem cell18_meet : iter 193 120849723154 = iter 193 1087647508385 := by
  decide +kernel
/-- Cell 28 at j = 400: u = 409824419 + 400*452984832 = 181603757219, B = 104603764158226, arrivals 213/213. -/
theorem cell28_arrivals :
    iter 213 104603764158226 = 1 ∧ iter 213 941433877424033 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104603764158226 ↔ P 941433877424033 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 202, value 227. -/
theorem cell28_meet : iter 202 104603764158226 = iter 202 941433877424033 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 400: [2, 6, 9, 10, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1847314 ≠ iter k 16625825 ∧
    iter k 29548306 ≠ iter k 265934753 ∧
    iter k 236318482 ≠ iter k 2126866337 ∧
    iter k 471953170 ≠ iter k 4247578529 ∧
    iter k 1891659538 ≠ iter k 17024935841 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ400
