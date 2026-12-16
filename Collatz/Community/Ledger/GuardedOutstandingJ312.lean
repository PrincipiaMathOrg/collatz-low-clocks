set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 312.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 312, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 312 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 312.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ312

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










/-- Cell 0 at j = 312: u = 0 + 312*2 = 624, B = 359506, arrivals 52/155. -/
theorem cell0_arrivals :
    iter 52 359506 = 1 ∧ iter 155 3235553 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 359506 ↔ P 3235553 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 359506 ≠ iter k 3235553 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 312: u = 1 + 312*4 = 1249, B = 719506, arrivals 72/48. -/
theorem cell1_arrivals :
    iter 72 719506 = 1 ∧ iter 48 6475553 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 719506 ↔ P 6475553 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 71, value 2. -/
theorem cell1_meet : iter 71 719506 = iter 71 6475553 := by
  decide +kernel
/-- Cell 2 at j = 312: u = 7 + 312*8 = 2503, B = 1441810, arrivals 49/165. -/
theorem cell2_arrivals :
    iter 49 1441810 = 1 ∧ iter 165 12976289 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1441810 ↔ P 12976289 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 164, value 2. -/
theorem cell2_meet : iter 164 1441810 = iter 164 12976289 := by
  decide +kernel
/-- Cell 3 at j = 312: u = 11 + 312*16 = 5003, B = 2881810, arrivals 66/131. -/
theorem cell3_arrivals :
    iter 66 2881810 = 1 ∧ iter 131 25936289 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2881810 ↔ P 25936289 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2881810 ≠ iter k 25936289 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 312: u = 19 + 312*32 = 10003, B = 5761810, arrivals 67/140. -/
theorem cell4_arrivals :
    iter 67 5761810 = 1 ∧ iter 140 51856289 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5761810 ↔ P 51856289 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 5761810 ≠ iter k 51856289 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 312: u = 3 + 312*64 = 19971, B = 11503378, arrivals 206/152. -/
theorem cell5_arrivals :
    iter 206 11503378 = 1 ∧ iter 152 103530401 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11503378 ↔ P 103530401 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 205, value 2. -/
theorem cell5_meet : iter 205 11503378 = iter 205 103530401 := by
  decide +kernel
/-- Cell 6 at j = 312: u = 99 + 312*128 = 40035, B = 23060242, arrivals 126/134. -/
theorem cell6_arrivals :
    iter 126 23060242 = 1 ∧ iter 134 207542177 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23060242 ↔ P 207542177 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 133, value 2. -/
theorem cell6_meet : iter 133 23060242 = iter 133 207542177 := by
  decide +kernel
/-- Cell 7 at j = 312: u = 35 + 312*256 = 79907, B = 46026514, arrivals 181/181. -/
theorem cell7_arrivals :
    iter 181 46026514 = 1 ∧ iter 181 414238625 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46026514 ↔ P 414238625 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 4607849. -/
theorem cell7_meet : iter 16 46026514 = iter 16 414238625 := by
  decide +kernel
/-- Cell 8 at j = 312: u = 419 + 312*512 = 160163, B = 92253970, arrivals 139/139. -/
theorem cell8_arrivals :
    iter 139 92253970 = 1 ∧ iter 139 830285729 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92253970 ↔ P 830285729 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 6926861. -/
theorem cell8_meet : iter 18 92253970 = iter 18 830285729 := by
  decide +kernel
/-- Cell 9 at j = 312: u = 675 + 312*1024 = 320163, B = 184413970, arrivals 88/88. -/
theorem cell9_arrivals :
    iter 88 184413970 = 1 ∧ iter 88 1659725729 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184413970 ↔ P 1659725729 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 65, value 344. -/
theorem cell9_meet : iter 65 184413970 = iter 65 1659725729 := by
  decide +kernel
/-- Cell 10 at j = 312: u = 163 + 312*2048 = 639139, B = 368144146, arrivals 81/157. -/
theorem cell10_arrivals :
    iter 81 368144146 = 1 ∧ iter 157 3313297313 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 368144146 ↔ P 3313297313 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 156, value 2. -/
theorem cell10_meet : iter 156 368144146 = iter 156 3313297313 := by
  decide +kernel
/-- Cell 11 at j = 312: u = 1187 + 312*4096 = 1279139, B = 736784146, arrivals 185/185. -/
theorem cell11_arrivals :
    iter 185 736784146 = 1 ∧ iter 185 6631057313 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 736784146 ↔ P 6631057313 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 3281996. -/
theorem cell11_meet : iter 30 736784146 = iter 30 6631057313 := by
  decide +kernel
/-- Cell 12 at j = 312: u = 7331 + 312*8192 = 2563235, B = 1476423442, arrivals 224/194. -/
theorem cell12_arrivals :
    iter 224 1476423442 = 1 ∧ iter 194 13287810977 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1476423442 ↔ P 13287810977 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 223, value 2. -/
theorem cell12_meet : iter 223 1476423442 = iter 223 13287810977 := by
  decide +kernel
/-- Cell 13 at j = 312: u = 3235 + 312*16384 = 5115043, B = 2946264850, arrivals 206/228. -/
theorem cell13_arrivals :
    iter 206 2946264850 = 1 ∧ iter 228 26516383649 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2946264850 ↔ P 26516383649 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 227, value 2. -/
theorem cell13_meet : iter 227 2946264850 = iter 227 26516383649 := by
  decide +kernel
/-- Cell 14 at j = 312: u = 11427 + 312*32768 = 10235043, B = 5895384850, arrivals 150/188. -/
theorem cell14_arrivals :
    iter 150 5895384850 = 1 ∧ iter 188 53058463649 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5895384850 ↔ P 53058463649 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 187, value 2. -/
theorem cell14_meet : iter 187 5895384850 = iter 187 53058463649 := by
  decide +kernel
/-- Cell 16 at j = 312: u = 27811 + 312*131072 = 40922275, B = 23571230482, arrivals 125/125. -/
theorem cell16_arrivals :
    iter 125 23571230482 = 1 ∧ iter 125 212141074337 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23571230482 ↔ P 212141074337 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 36, value 44295923. -/
theorem cell16_meet : iter 36 23571230482 = iter 36 212141074337 := by
  decide +kernel
/-- Cell 17 at j = 312: u = 224419 + 312*262144 = 82013347, B = 47239687954, arrivals 88/137. -/
theorem cell17_arrivals :
    iter 88 47239687954 = 1 ∧ iter 137 425157191585 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47239687954 ↔ P 425157191585 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 47239687954 ≠ iter k 425157191585 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 312: u = 93347 + 312*524288 = 163671203, B = 94274613010, arrivals 173/173. -/
theorem cell18_arrivals :
    iter 173 94274613010 = 1 ∧ iter 173 848471517089 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94274613010 ↔ P 848471517089 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 86, value 14816. -/
theorem cell18_meet : iter 86 94274613010 = iter 86 848471517089 := by
  decide +kernel
/-- Cell 28 at j = 312: u = 409824419 + 312*452984832 = 141741092003, B = 81642868993810, arrivals 205/205. -/
theorem cell28_arrivals :
    iter 205 81642868993810 = 1 ∧ iter 205 734785820944289 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81642868993810 ↔ P 734785820944289 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 36408774503. -/
theorem cell28_meet : iter 46 81642868993810 = iter 46 734785820944289 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 312: [0, 3, 4, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 359506 ≠ iter k 3235553 ∧
    iter k 2881810 ≠ iter k 25936289 ∧
    iter k 5761810 ≠ iter k 51856289 ∧
    iter k 47239687954 ≠ iter k 425157191585 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ312
