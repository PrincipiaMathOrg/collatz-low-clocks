set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3764.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3764, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3764 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3764.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3764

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










/-- Cell 0 at j = 3764: u = 0 + 3764*2 = 7528, B = 4336210, arrivals 100/157. -/
theorem cell0_arrivals :
    iter 100 4336210 = 1 ∧ iter 157 39025889 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4336210 ↔ P 39025889 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4336210 ≠ iter k 39025889 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3764: u = 1 + 3764*4 = 15057, B = 8672914, arrivals 139/74. -/
theorem cell1_arrivals :
    iter 139 8672914 = 1 ∧ iter 74 78056225 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8672914 ↔ P 78056225 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8672914 ≠ iter k 78056225 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3764: u = 7 + 3764*8 = 30119, B = 17348626, arrivals 121/121. -/
theorem cell2_arrivals :
    iter 121 17348626 = 1 ∧ iter 121 156137633 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17348626 ↔ P 156137633 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 29, value 154559. -/
theorem cell2_meet : iter 29 17348626 = iter 29 156137633 := by
  decide +kernel
/-- Cell 3 at j = 3764: u = 11 + 3764*16 = 60235, B = 34695442, arrivals 149/68. -/
theorem cell3_arrivals :
    iter 149 34695442 = 1 ∧ iter 68 312258977 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34695442 ↔ P 312258977 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34695442 ≠ iter k 312258977 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3764: u = 19 + 3764*32 = 120467, B = 69389074, arrivals 123/169. -/
theorem cell4_arrivals :
    iter 123 69389074 = 1 ∧ iter 169 624501665 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69389074 ↔ P 624501665 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 168, value 2. -/
theorem cell4_meet : iter 168 69389074 = iter 168 624501665 := by
  decide +kernel
/-- Cell 5 at j = 3764: u = 3 + 3764*64 = 240899, B = 138757906, arrivals 151/151. -/
theorem cell5_arrivals :
    iter 151 138757906 = 1 ∧ iter 151 1248821153 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138757906 ↔ P 1248821153 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 69, value 317540. -/
theorem cell5_meet : iter 69 138757906 = iter 69 1248821153 := by
  decide +kernel
/-- Cell 6 at j = 3764: u = 99 + 3764*128 = 481891, B = 277569298, arrivals 71/190. -/
theorem cell6_arrivals :
    iter 71 277569298 = 1 ∧ iter 190 2498123681 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277569298 ↔ P 2498123681 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 277569298 ≠ iter k 2498123681 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3764: u = 35 + 3764*256 = 963619, B = 555044626, arrivals 107/107. -/
theorem cell7_arrivals :
    iter 107 555044626 = 1 ∧ iter 107 4995401633 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 555044626 ↔ P 4995401633 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 55567136. -/
theorem cell7_meet : iter 16 555044626 = iter 16 4995401633 := by
  decide +kernel
/-- Cell 8 at j = 3764: u = 419 + 3764*512 = 1927587, B = 1110290194, arrivals 146/127. -/
theorem cell8_arrivals :
    iter 146 1110290194 = 1 ∧ iter 127 9992611745 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1110290194 ↔ P 9992611745 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1110290194 ≠ iter k 9992611745 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3764: u = 675 + 3764*1024 = 3855011, B = 2220486418, arrivals 128/128. -/
theorem cell9_arrivals :
    iter 128 2220486418 = 1 ∧ iter 128 19984377761 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2220486418 ↔ P 19984377761 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 118, value 11. -/
theorem cell9_meet : iter 118 2220486418 = iter 118 19984377761 := by
  decide +kernel
/-- Cell 10 at j = 3764: u = 163 + 3764*2048 = 7708835, B = 4440289042, arrivals 110/156. -/
theorem cell10_arrivals :
    iter 110 4440289042 = 1 ∧ iter 156 39962601377 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4440289042 ↔ P 39962601377 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 155, value 2. -/
theorem cell10_meet : iter 155 4440289042 = iter 155 39962601377 := by
  decide +kernel
/-- Cell 11 at j = 3764: u = 1187 + 3764*4096 = 15418531, B = 8881073938, arrivals 111/111. -/
theorem cell11_arrivals :
    iter 111 8881073938 = 1 ∧ iter 111 79929665441 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8881073938 ↔ P 79929665441 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 93773342. -/
theorem cell11_meet : iter 24 8881073938 = iter 24 79929665441 := by
  decide +kernel
/-- Cell 12 at j = 3764: u = 7331 + 3764*8192 = 30842019, B = 17765003026, arrivals 131/242. -/
theorem cell12_arrivals :
    iter 131 17765003026 = 1 ∧ iter 242 159885027233 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17765003026 ↔ P 159885027233 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17765003026 ≠ iter k 159885027233 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3764: u = 3235 + 3764*16384 = 61672611, B = 35523424018, arrivals 132/132. -/
theorem cell13_arrivals :
    iter 132 35523424018 = 1 ∧ iter 132 319710816161 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35523424018 ↔ P 319710816161 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 58, value 76126169. -/
theorem cell13_meet : iter 58 35523424018 = iter 58 319710816161 := by
  decide +kernel
/-- Cell 14 at j = 3764: u = 11427 + 3764*32768 = 123350179, B = 71049703186, arrivals 117/228. -/
theorem cell14_arrivals :
    iter 117 71049703186 = 1 ∧ iter 228 639447328673 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71049703186 ↔ P 639447328673 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 71049703186 ≠ iter k 639447328673 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3764: u = 27811 + 3764*131072 = 493382819, B = 284188503826, arrivals 249/200. -/
theorem cell16_arrivals :
    iter 249 284188503826 = 1 ∧ iter 200 2557696534433 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284188503826 ↔ P 2557696534433 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 284188503826 ≠ iter k 2557696534433 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3764: u = 224419 + 3764*262144 = 986934435, B = 568474234642, arrivals 136/258. -/
theorem cell17_arrivals :
    iter 136 568474234642 = 1 ∧ iter 258 5116268111777 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 568474234642 ↔ P 5116268111777 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 257, value 2. -/
theorem cell17_meet : iter 257 568474234642 = iter 257 5116268111777 := by
  decide +kernel
/-- Cell 18 at j = 3764: u = 93347 + 3764*524288 = 1973513379, B = 1136743706386, arrivals 118/118. -/
theorem cell18_arrivals :
    iter 118 1136743706386 = 1 ∧ iter 118 10230693357473 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1136743706386 ↔ P 10230693357473 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 69, value 1189466. -/
theorem cell18_meet : iter 69 1136743706386 = iter 69 10230693357473 := by
  decide +kernel
/-- Cell 28 at j = 3764: u = 409824419 + 3764*452984832 = 1705444732067, B = 982336165670674, arrivals 180/275. -/
theorem cell28_arrivals :
    iter 180 982336165670674 = 1 ∧ iter 275 8841025491036065 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 982336165670674 ↔ P 8841025491036065 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 982336165670674 ≠ iter k 8841025491036065 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3764: [0, 1, 3, 6, 8, 12, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4336210 ≠ iter k 39025889 ∧
    iter k 8672914 ≠ iter k 78056225 ∧
    iter k 34695442 ≠ iter k 312258977 ∧
    iter k 277569298 ≠ iter k 2498123681 ∧
    iter k 1110290194 ≠ iter k 9992611745 ∧
    iter k 17765003026 ≠ iter k 159885027233 ∧
    iter k 71049703186 ≠ iter k 639447328673 ∧
    iter k 284188503826 ≠ iter k 2557696534433 ∧
    iter k 982336165670674 ≠ iter k 8841025491036065 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3764
