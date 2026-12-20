set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1065.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1065, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1065 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1065.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1065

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










/-- Cell 0 at j = 1065: u = 0 + 1065*2 = 2130, B = 1226962, arrivals 68/95. -/
theorem cell0_arrivals :
    iter 68 1226962 = 1 ∧ iter 95 11042657 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1226962 ↔ P 11042657 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1226962 ≠ iter k 11042657 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1065: u = 1 + 1065*4 = 4261, B = 2454418, arrivals 180/96. -/
theorem cell1_arrivals :
    iter 180 2454418 = 1 ∧ iter 96 22089761 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2454418 ↔ P 22089761 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 179, value 2. -/
theorem cell1_meet : iter 179 2454418 = iter 179 22089761 := by
  decide +kernel
/-- Cell 2 at j = 1065: u = 7 + 1065*8 = 8527, B = 4911634, arrivals 173/135. -/
theorem cell2_arrivals :
    iter 173 4911634 = 1 ∧ iter 135 44204705 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4911634 ↔ P 44204705 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 172, value 2. -/
theorem cell2_meet : iter 172 4911634 = iter 172 44204705 := by
  decide +kernel
/-- Cell 3 at j = 1065: u = 11 + 1065*16 = 17051, B = 9821458, arrivals 174/174. -/
theorem cell3_arrivals :
    iter 174 9821458 = 1 ∧ iter 174 88393121 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9821458 ↔ P 88393121 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 81, value 1334. -/
theorem cell3_meet : iter 81 9821458 = iter 81 88393121 := by
  decide +kernel
/-- Cell 4 at j = 1065: u = 19 + 1065*32 = 34099, B = 19641106, arrivals 183/259. -/
theorem cell4_arrivals :
    iter 183 19641106 = 1 ∧ iter 259 176769953 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19641106 ↔ P 176769953 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 258, value 2. -/
theorem cell4_meet : iter 258 19641106 = iter 258 176769953 := by
  decide +kernel
/-- Cell 5 at j = 1065: u = 3 + 1065*64 = 68163, B = 39261970, arrivals 119/100. -/
theorem cell5_arrivals :
    iter 119 39261970 = 1 ∧ iter 100 353357729 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39261970 ↔ P 353357729 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 39261970 ≠ iter k 353357729 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1065: u = 99 + 1065*128 = 136419, B = 78577426, arrivals 199/120. -/
theorem cell6_arrivals :
    iter 199 78577426 = 1 ∧ iter 120 707196833 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78577426 ↔ P 707196833 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 78577426 ≠ iter k 707196833 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1065: u = 35 + 1065*256 = 272675, B = 157060882, arrivals 151/151. -/
theorem cell7_arrivals :
    iter 151 157060882 = 1 ∧ iter 151 1413547937 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157060882 ↔ P 1413547937 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 23585735. -/
theorem cell7_meet : iter 17 157060882 = iter 17 1413547937 := by
  decide +kernel
/-- Cell 8 at j = 1065: u = 419 + 1065*512 = 545699, B = 314322706, arrivals 117/117. -/
theorem cell8_arrivals :
    iter 117 314322706 = 1 ∧ iter 117 2828904353 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314322706 ↔ P 2828904353 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 17700617. -/
theorem cell8_meet : iter 20 314322706 = iter 20 2828904353 := by
  decide +kernel
/-- Cell 9 at j = 1065: u = 675 + 1065*1024 = 1091235, B = 628551442, arrivals 180/180. -/
theorem cell9_arrivals :
    iter 180 628551442 = 1 ∧ iter 180 5656962977 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 628551442 ↔ P 5656962977 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 17697971. -/
theorem cell9_meet : iter 21 628551442 = iter 21 5656962977 := by
  decide +kernel
/-- Cell 10 at j = 1065: u = 163 + 1065*2048 = 2181283, B = 1256419090, arrivals 105/105. -/
theorem cell10_arrivals :
    iter 105 1256419090 = 1 ∧ iter 105 11307771809 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1256419090 ↔ P 11307771809 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 47, value 2521361. -/
theorem cell10_meet : iter 47 1256419090 = iter 47 11307771809 := by
  decide +kernel
/-- Cell 11 at j = 1065: u = 1187 + 1065*4096 = 4363427, B = 2513334034, arrivals 209/228. -/
theorem cell11_arrivals :
    iter 209 2513334034 = 1 ∧ iter 228 22620006305 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2513334034 ↔ P 22620006305 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2513334034 ≠ iter k 22620006305 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1065: u = 7331 + 1065*8192 = 8731811, B = 5029523218, arrivals 121/191. -/
theorem cell12_arrivals :
    iter 121 5029523218 = 1 ∧ iter 191 45265708961 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5029523218 ↔ P 45265708961 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 190, value 2. -/
theorem cell12_meet : iter 190 5029523218 = iter 190 45265708961 := by
  decide +kernel
/-- Cell 13 at j = 1065: u = 3235 + 1065*16384 = 17452195, B = 10052464402, arrivals 211/211. -/
theorem cell13_arrivals :
    iter 211 10052464402 = 1 ∧ iter 211 90472179617 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10052464402 ↔ P 90472179617 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 136, value 290. -/
theorem cell13_meet : iter 136 10052464402 = iter 136 90472179617 := by
  decide +kernel
/-- Cell 14 at j = 1065: u = 11427 + 1065*32768 = 34909347, B = 20107783954, arrivals 231/109. -/
theorem cell14_arrivals :
    iter 231 20107783954 = 1 ∧ iter 109 180970055585 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20107783954 ↔ P 180970055585 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 230, value 2. -/
theorem cell14_meet : iter 230 20107783954 = iter 230 180970055585 := by
  decide +kernel
/-- Cell 16 at j = 1065: u = 27811 + 1065*131072 = 139619491, B = 80420826898, arrivals 233/111. -/
theorem cell16_arrivals :
    iter 233 80420826898 = 1 ∧ iter 111 723787442081 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80420826898 ↔ P 723787442081 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 232, value 2. -/
theorem cell16_meet : iter 232 80420826898 = iter 232 723787442081 := by
  decide +kernel
/-- Cell 17 at j = 1065: u = 224419 + 1065*262144 = 279407779, B = 160938880786, arrivals 158/253. -/
theorem cell17_arrivals :
    iter 158 160938880786 = 1 ∧ iter 253 1448449927073 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160938880786 ↔ P 1448449927073 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 160938880786 ≠ iter k 1448449927073 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1065: u = 93347 + 1065*524288 = 558460067, B = 321672998674, arrivals 189/151. -/
theorem cell18_arrivals :
    iter 189 321672998674 = 1 ∧ iter 151 2895056988065 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 321672998674 ↔ P 2895056988065 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 188, value 2. -/
theorem cell18_meet : iter 188 321672998674 = iter 188 2895056988065 := by
  decide +kernel
/-- Cell 28 at j = 1065: u = 409824419 + 1065*452984832 = 482838670499, B = 278115074207506, arrivals 194/194. -/
theorem cell28_arrivals :
    iter 194 278115074207506 = 1 ∧ iter 194 2503035667867553 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278115074207506 ↔ P 2503035667867553 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 87107342591. -/
theorem cell28_meet : iter 37 278115074207506 = iter 37 2503035667867553 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1065: [0, 5, 6, 11, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1226962 ≠ iter k 11042657 ∧
    iter k 39261970 ≠ iter k 353357729 ∧
    iter k 78577426 ≠ iter k 707196833 ∧
    iter k 2513334034 ≠ iter k 22620006305 ∧
    iter k 160938880786 ≠ iter k 1448449927073 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell6_never_meet k, cell11_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1065
