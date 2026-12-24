set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1429.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1429, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1429 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1429.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1429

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










/-- Cell 0 at j = 1429: u = 0 + 1429*2 = 2858, B = 1646290, arrivals 116/78. -/
theorem cell0_arrivals :
    iter 116 1646290 = 1 ∧ iter 78 14816609 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1646290 ↔ P 14816609 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 115, value 2. -/
theorem cell0_meet : iter 115 1646290 = iter 115 14816609 := by
  decide +kernel
/-- Cell 1 at j = 1429: u = 1 + 1429*4 = 5717, B = 3293074, arrivals 82/82. -/
theorem cell1_arrivals :
    iter 82 3293074 = 1 ∧ iter 82 29637665 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3293074 ↔ P 29637665 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 59, value 3530. -/
theorem cell1_meet : iter 59 3293074 = iter 59 29637665 := by
  decide +kernel
/-- Cell 2 at j = 1429: u = 7 + 1429*8 = 11439, B = 6588946, arrivals 145/99. -/
theorem cell2_arrivals :
    iter 145 6588946 = 1 ∧ iter 99 59300513 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6588946 ↔ P 59300513 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 144, value 2. -/
theorem cell2_meet : iter 144 6588946 = iter 144 59300513 := by
  decide +kernel
/-- Cell 3 at j = 1429: u = 11 + 1429*16 = 22875, B = 13176082, arrivals 146/146. -/
theorem cell3_arrivals :
    iter 146 13176082 = 1 ∧ iter 146 118584737 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13176082 ↔ P 118584737 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 91, value 3827. -/
theorem cell3_meet : iter 91 13176082 = iter 91 118584737 := by
  decide +kernel
/-- Cell 4 at j = 1429: u = 19 + 1429*32 = 45747, B = 26350354, arrivals 85/85. -/
theorem cell4_arrivals :
    iter 85 26350354 = 1 ∧ iter 85 237153185 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26350354 ↔ P 237153185 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 51, value 29747. -/
theorem cell4_meet : iter 51 26350354 = iter 51 237153185 := by
  decide +kernel
/-- Cell 5 at j = 1429: u = 3 + 1429*64 = 91459, B = 52680466, arrivals 116/116. -/
theorem cell5_arrivals :
    iter 116 52680466 = 1 ∧ iter 116 474124193 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52680466 ↔ P 474124193 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 42, value 3382985. -/
theorem cell5_meet : iter 42 52680466 = iter 42 474124193 := by
  decide +kernel
/-- Cell 6 at j = 1429: u = 99 + 1429*128 = 183011, B = 105414418, arrivals 141/87. -/
theorem cell6_arrivals :
    iter 141 105414418 = 1 ∧ iter 87 948729761 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105414418 ↔ P 948729761 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 140, value 2. -/
theorem cell6_meet : iter 140 105414418 = iter 140 948729761 := by
  decide +kernel
/-- Cell 7 at j = 1429: u = 35 + 1429*256 = 365859, B = 210734866, arrivals 104/115. -/
theorem cell7_arrivals :
    iter 104 210734866 = 1 ∧ iter 115 1896613793 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210734866 ↔ P 1896613793 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 210734866 ≠ iter k 1896613793 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1429: u = 419 + 1429*512 = 732067, B = 421670674, arrivals 151/151. -/
theorem cell8_arrivals :
    iter 151 421670674 = 1 ∧ iter 151 3795036065 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 421670674 ↔ P 3795036065 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 17809319. -/
theorem cell8_meet : iter 22 421670674 = iter 22 3795036065 := by
  decide +kernel
/-- Cell 9 at j = 1429: u = 675 + 1429*1024 = 1463971, B = 843247378, arrivals 90/120. -/
theorem cell9_arrivals :
    iter 90 843247378 = 1 ∧ iter 120 7589226401 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 843247378 ↔ P 7589226401 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 119, value 2. -/
theorem cell9_meet : iter 119 843247378 = iter 119 7589226401 := by
  decide +kernel
/-- Cell 10 at j = 1429: u = 163 + 1429*2048 = 2926755, B = 1685810962, arrivals 107/153. -/
theorem cell10_arrivals :
    iter 107 1685810962 = 1 ∧ iter 153 15172298657 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1685810962 ↔ P 15172298657 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 152, value 2. -/
theorem cell10_meet : iter 152 1685810962 = iter 152 15172298657 := by
  decide +kernel
/-- Cell 11 at j = 1429: u = 1187 + 1429*4096 = 5854371, B = 3372117778, arrivals 230/165. -/
theorem cell11_arrivals :
    iter 230 3372117778 = 1 ∧ iter 165 30349060001 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3372117778 ↔ P 30349060001 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3372117778 ≠ iter k 30349060001 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1429: u = 7331 + 1429*8192 = 11713699, B = 6747090706, arrivals 147/147. -/
theorem cell12_arrivals :
    iter 147 6747090706 = 1 ∧ iter 147 60723816353 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6747090706 ↔ P 60723816353 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 125, value 1640. -/
theorem cell12_meet : iter 125 6747090706 = iter 125 60723816353 := by
  decide +kernel
/-- Cell 13 at j = 1429: u = 3235 + 1429*16384 = 23415971, B = 13487599378, arrivals 232/232. -/
theorem cell13_arrivals :
    iter 232 13487599378 = 1 ∧ iter 232 121388394401 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13487599378 ↔ P 121388394401 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 56, value 1427345. -/
theorem cell13_meet : iter 56 13487599378 = iter 56 121388394401 := by
  decide +kernel
/-- Cell 14 at j = 1429: u = 11427 + 1429*32768 = 46836899, B = 26978053906, arrivals 141/252. -/
theorem cell14_arrivals :
    iter 141 26978053906 = 1 ∧ iter 252 242802485153 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26978053906 ↔ P 242802485153 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 26978053906 ≠ iter k 242802485153 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1429: u = 27811 + 1429*131072 = 187329699, B = 107901906706, arrivals 170/143. -/
theorem cell16_arrivals :
    iter 170 107901906706 = 1 ∧ iter 143 971117160353 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107901906706 ↔ P 971117160353 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 107901906706 ≠ iter k 971117160353 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1429: u = 224419 + 1429*262144 = 374828195, B = 215901040402, arrivals 144/160. -/
theorem cell17_arrivals :
    iter 144 215901040402 = 1 ∧ iter 160 1943109363617 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215901040402 ↔ P 1943109363617 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 159, value 2. -/
theorem cell17_meet : iter 159 215901040402 = iter 159 1943109363617 := by
  decide +kernel
/-- Cell 18 at j = 1429: u = 93347 + 1429*524288 = 749300899, B = 431597317906, arrivals 145/129. -/
theorem cell18_arrivals :
    iter 145 431597317906 = 1 ∧ iter 129 3884375861153 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 431597317906 ↔ P 3884375861153 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 144, value 2. -/
theorem cell18_meet : iter 144 431597317906 = iter 144 3884375861153 := by
  decide +kernel
/-- Cell 28 at j = 1429: u = 409824419 + 1429*452984832 = 647725149347, B = 373089686023954, arrivals 166/215. -/
theorem cell28_arrivals :
    iter 166 373089686023954 = 1 ∧ iter 215 3357807174215585 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 373089686023954 ↔ P 3357807174215585 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 373089686023954 ≠ iter k 3357807174215585 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 1429: [7, 11, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 210734866 ≠ iter k 1896613793 ∧
    iter k 3372117778 ≠ iter k 30349060001 ∧
    iter k 26978053906 ≠ iter k 242802485153 ∧
    iter k 107901906706 ≠ iter k 971117160353 ∧
    iter k 373089686023954 ≠ iter k 3357807174215585 :=
  ⟨cell7_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1429
