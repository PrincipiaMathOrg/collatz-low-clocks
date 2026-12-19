set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 188.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 188, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 188 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 188.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ188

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










/-- Cell 0 at j = 188: u = 0 + 188*2 = 376, B = 216658, arrivals 83/116. -/
theorem cell0_arrivals :
    iter 83 216658 = 1 ∧ iter 116 1949921 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216658 ↔ P 1949921 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 216658 ≠ iter k 1949921 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 188: u = 1 + 188*4 = 753, B = 433810, arrivals 57/122. -/
theorem cell1_arrivals :
    iter 57 433810 = 1 ∧ iter 122 3904289 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 433810 ↔ P 3904289 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 433810 ≠ iter k 3904289 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 188: u = 7 + 188*8 = 1511, B = 870418, arrivals 66/142. -/
theorem cell2_arrivals :
    iter 66 870418 = 1 ∧ iter 142 7833761 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 870418 ↔ P 7833761 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 141, value 2. -/
theorem cell2_meet : iter 141 870418 = iter 141 7833761 := by
  decide +kernel
/-- Cell 3 at j = 188: u = 11 + 188*16 = 3019, B = 1739026, arrivals 89/105. -/
theorem cell3_arrivals :
    iter 89 1739026 = 1 ∧ iter 105 15651233 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1739026 ↔ P 15651233 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 104, value 2. -/
theorem cell3_meet : iter 104 1739026 = iter 104 15651233 := by
  decide +kernel
/-- Cell 4 at j = 188: u = 19 + 188*32 = 6035, B = 3476242, arrivals 98/125. -/
theorem cell4_arrivals :
    iter 98 3476242 = 1 ∧ iter 125 31286177 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3476242 ↔ P 31286177 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 3476242 ≠ iter k 31286177 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 188: u = 3 + 188*64 = 12035, B = 6932242, arrivals 153/145. -/
theorem cell5_arrivals :
    iter 153 6932242 = 1 ∧ iter 145 62390177 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6932242 ↔ P 62390177 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 152, value 2. -/
theorem cell5_meet : iter 152 6932242 = iter 152 62390177 := by
  decide +kernel
/-- Cell 6 at j = 188: u = 99 + 188*128 = 24163, B = 13917970, arrivals 70/70. -/
theorem cell6_arrivals :
    iter 70 13917970 = 1 ∧ iter 70 125261729 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13917970 ↔ P 125261729 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 587828. -/
theorem cell6_meet : iter 22 13917970 = iter 22 125261729 := by
  decide +kernel
/-- Cell 7 at j = 188: u = 35 + 188*256 = 48163, B = 27741970, arrivals 74/74. -/
theorem cell7_arrivals :
    iter 74 27741970 = 1 ∧ iter 74 249677729 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27741970 ↔ P 249677729 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 2777330. -/
theorem cell7_meet : iter 16 27741970 = iter 16 249677729 := by
  decide +kernel
/-- Cell 8 at j = 188: u = 419 + 188*512 = 96675, B = 55684882, arrivals 110/110. -/
theorem cell8_arrivals :
    iter 110 55684882 = 1 ∧ iter 110 501163937 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55684882 ↔ P 501163937 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 881948. -/
theorem cell8_meet : iter 25 55684882 = iter 25 501163937 := by
  decide +kernel
/-- Cell 9 at j = 188: u = 675 + 188*1024 = 193187, B = 111275794, arrivals 111/138. -/
theorem cell9_arrivals :
    iter 111 111275794 = 1 ∧ iter 138 1001482145 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111275794 ↔ P 1001482145 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 111275794 ≠ iter k 1001482145 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 188: u = 163 + 188*2048 = 385187, B = 221867794, arrivals 93/142. -/
theorem cell10_arrivals :
    iter 93 221867794 = 1 ∧ iter 142 1996810145 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221867794 ↔ P 1996810145 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 221867794 ≠ iter k 1996810145 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 188: u = 1187 + 188*4096 = 771235, B = 444231442, arrivals 159/159. -/
theorem cell11_arrivals :
    iter 159 444231442 = 1 ∧ iter 159 3998082977 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 444231442 ↔ P 3998082977 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 137, value 173. -/
theorem cell11_meet : iter 137 444231442 = iter 137 3998082977 := by
  decide +kernel
/-- Cell 12 at j = 188: u = 7331 + 188*8192 = 1547427, B = 891318034, arrivals 217/217. -/
theorem cell12_arrivals :
    iter 217 891318034 = 1 ∧ iter 217 8021862305 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 891318034 ↔ P 8021862305 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 211, value 20. -/
theorem cell12_meet : iter 211 891318034 = iter 211 8021862305 := by
  decide +kernel
/-- Cell 13 at j = 188: u = 3235 + 188*16384 = 3083427, B = 1776054034, arrivals 96/129. -/
theorem cell13_arrivals :
    iter 96 1776054034 = 1 ∧ iter 129 15984486305 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1776054034 ↔ P 15984486305 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1776054034 ≠ iter k 15984486305 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 188: u = 11427 + 188*32768 = 6171811, B = 3554963218, arrivals 116/116. -/
theorem cell14_arrivals :
    iter 116 3554963218 = 1 ∧ iter 116 31994668961 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3554963218 ↔ P 31994668961 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 30, value 15835538. -/
theorem cell14_meet : iter 30 3554963218 = iter 30 31994668961 := by
  decide +kernel
/-- Cell 16 at j = 188: u = 27811 + 188*131072 = 24669347, B = 14209543954, arrivals 175/175. -/
theorem cell16_arrivals :
    iter 175 14209543954 = 1 ∧ iter 175 127885895585 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14209543954 ↔ P 127885895585 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 31648115. -/
theorem cell16_meet : iter 31 14209543954 = iter 31 127885895585 := by
  decide +kernel
/-- Cell 17 at j = 188: u = 224419 + 188*262144 = 49507491, B = 28516314898, arrivals 146/230. -/
theorem cell17_arrivals :
    iter 146 28516314898 = 1 ∧ iter 230 256646834081 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28516314898 ↔ P 256646834081 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 229, value 2. -/
theorem cell17_meet : iter 229 28516314898 = iter 229 256646834081 := by
  decide +kernel
/-- Cell 18 at j = 188: u = 93347 + 188*524288 = 98659491, B = 56827866898, arrivals 120/120. -/
theorem cell18_arrivals :
    iter 120 56827866898 = 1 ∧ iter 120 511450802081 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56827866898 ↔ P 511450802081 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 68, value 118928. -/
theorem cell18_meet : iter 68 56827866898 = iter 68 511450802081 := by
  decide +kernel
/-- Cell 28 at j = 188: u = 409824419 + 188*452984832 = 85570972835, B = 49288880353042, arrivals 152/155. -/
theorem cell28_arrivals :
    iter 152 49288880353042 = 1 ∧ iter 155 443599923177377 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49288880353042 ↔ P 443599923177377 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 49288880353042 ≠ iter k 443599923177377 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 188: [0, 1, 4, 9, 10, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 216658 ≠ iter k 1949921 ∧
    iter k 433810 ≠ iter k 3904289 ∧
    iter k 3476242 ≠ iter k 31286177 ∧
    iter k 111275794 ≠ iter k 1001482145 ∧
    iter k 221867794 ≠ iter k 1996810145 ∧
    iter k 1776054034 ≠ iter k 15984486305 ∧
    iter k 49288880353042 ≠ iter k 443599923177377 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ188
