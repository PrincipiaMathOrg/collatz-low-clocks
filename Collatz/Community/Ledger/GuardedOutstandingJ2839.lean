set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2839.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2839, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2839 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2839.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2839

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










/-- Cell 0 at j = 2839: u = 0 + 2839*2 = 5678, B = 3270610, arrivals 63/220. -/
theorem cell0_arrivals :
    iter 63 3270610 = 1 ∧ iter 220 29435489 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3270610 ↔ P 29435489 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3270610 ≠ iter k 29435489 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2839: u = 1 + 2839*4 = 11357, B = 6541714, arrivals 61/118. -/
theorem cell1_arrivals :
    iter 61 6541714 = 1 ∧ iter 118 58875425 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6541714 ↔ P 58875425 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6541714 ≠ iter k 58875425 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2839: u = 7 + 2839*8 = 22719, B = 13086226, arrivals 119/119. -/
theorem cell2_arrivals :
    iter 119 13086226 = 1 ∧ iter 119 117776033 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13086226 ↔ P 117776033 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 20, value 2210795. -/
theorem cell2_meet : iter 20 13086226 = iter 20 117776033 := by
  decide +kernel
/-- Cell 3 at j = 2839: u = 11 + 2839*16 = 45435, B = 26170642, arrivals 120/147. -/
theorem cell3_arrivals :
    iter 120 26170642 = 1 ∧ iter 147 235535777 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26170642 ↔ P 235535777 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26170642 ≠ iter k 235535777 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2839: u = 19 + 2839*32 = 90867, B = 52339474, arrivals 75/102. -/
theorem cell4_arrivals :
    iter 75 52339474 = 1 ∧ iter 102 471055265 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52339474 ↔ P 471055265 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 52339474 ≠ iter k 471055265 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2839: u = 3 + 2839*64 = 181699, B = 104658706, arrivals 141/225. -/
theorem cell5_arrivals :
    iter 141 104658706 = 1 ∧ iter 225 941928353 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104658706 ↔ P 941928353 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 224, value 2. -/
theorem cell5_meet : iter 224 104658706 = iter 224 941928353 := by
  decide +kernel
/-- Cell 6 at j = 2839: u = 99 + 2839*128 = 363491, B = 209370898, arrivals 226/142. -/
theorem cell6_arrivals :
    iter 226 209370898 = 1 ∧ iter 142 1884338081 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209370898 ↔ P 1884338081 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 225, value 2. -/
theorem cell6_meet : iter 225 209370898 = iter 225 1884338081 := by
  decide +kernel
/-- Cell 7 at j = 2839: u = 35 + 2839*256 = 726819, B = 418647826, arrivals 227/227. -/
theorem cell7_arrivals :
    iter 227 418647826 = 1 ∧ iter 227 3767830433 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 418647826 ↔ P 3767830433 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 68, value 70967. -/
theorem cell7_meet : iter 68 418647826 = iter 68 3767830433 := by
  decide +kernel
/-- Cell 8 at j = 2839: u = 419 + 2839*512 = 1453987, B = 837496594, arrivals 182/152. -/
theorem cell8_arrivals :
    iter 182 837496594 = 1 ∧ iter 152 7537469345 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 837496594 ↔ P 7537469345 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 181, value 2. -/
theorem cell8_meet : iter 181 837496594 = iter 181 7537469345 := by
  decide +kernel
/-- Cell 9 at j = 2839: u = 675 + 2839*1024 = 2907811, B = 1674899218, arrivals 126/126. -/
theorem cell9_arrivals :
    iter 126 1674899218 = 1 ∧ iter 126 15074092961 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1674899218 ↔ P 15074092961 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 34, value 4196711. -/
theorem cell9_meet : iter 34 1674899218 = iter 34 15074092961 := by
  decide +kernel
/-- Cell 10 at j = 2839: u = 163 + 2839*2048 = 5814435, B = 3349114642, arrivals 127/146. -/
theorem cell10_arrivals :
    iter 127 3349114642 = 1 ∧ iter 146 30142031777 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3349114642 ↔ P 30142031777 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3349114642 ≠ iter k 30142031777 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2839: u = 1187 + 2839*4096 = 11629731, B = 6698725138, arrivals 128/147. -/
theorem cell11_arrivals :
    iter 128 6698725138 = 1 ∧ iter 147 60288526241 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6698725138 ↔ P 60288526241 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6698725138 ≠ iter k 60288526241 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2839: u = 7331 + 2839*8192 = 23264419, B = 13400305426, arrivals 148/167. -/
theorem cell12_arrivals :
    iter 148 13400305426 = 1 ∧ iter 167 120602748833 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13400305426 ↔ P 120602748833 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13400305426 ≠ iter k 120602748833 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2839: u = 3235 + 2839*16384 = 46517411, B = 26794028818, arrivals 214/214. -/
theorem cell13_arrivals :
    iter 214 26794028818 = 1 ∧ iter 214 241146259361 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26794028818 ↔ P 241146259361 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 55, value 153117884. -/
theorem cell13_meet : iter 55 26794028818 = iter 55 241146259361 := by
  decide +kernel
/-- Cell 14 at j = 2839: u = 11427 + 2839*32768 = 93039779, B = 53590912786, arrivals 131/210. -/
theorem cell14_arrivals :
    iter 131 53590912786 = 1 ∧ iter 210 482318215073 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53590912786 ↔ P 482318215073 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 53590912786 ≠ iter k 482318215073 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2839: u = 27811 + 2839*131072 = 372141219, B = 214353342226, arrivals 190/114. -/
theorem cell16_arrivals :
    iter 190 214353342226 = 1 ∧ iter 114 1929180080033 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214353342226 ↔ P 1929180080033 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 189, value 2. -/
theorem cell16_meet : iter 189 214353342226 = iter 189 1929180080033 := by
  decide +kernel
/-- Cell 17 at j = 2839: u = 224419 + 2839*262144 = 744451235, B = 428803911442, arrivals 88/88. -/
theorem cell17_arrivals :
    iter 88 428803911442 = 1 ∧ iter 88 3859235202977 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 428803911442 ↔ P 3859235202977 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 48, value 5311829. -/
theorem cell17_meet : iter 48 428803911442 = iter 48 3859235202977 := by
  decide +kernel
/-- Cell 18 at j = 2839: u = 93347 + 2839*524288 = 1488546979, B = 857403059986, arrivals 154/200. -/
theorem cell18_arrivals :
    iter 154 857403059986 = 1 ∧ iter 200 7716627539873 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 857403059986 ↔ P 7716627539873 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 199, value 2. -/
theorem cell18_meet : iter 199 857403059986 = iter 199 7716627539873 := by
  decide +kernel
/-- Cell 28 at j = 2839: u = 409824419 + 2839*452984832 = 1286433762467, B = 740985847181074, arrivals 281/281. -/
theorem cell28_arrivals :
    iter 281 740985847181074 = 1 ∧ iter 281 6668872624629665 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 740985847181074 ↔ P 6668872624629665 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 116040650132. -/
theorem cell28_meet : iter 38 740985847181074 = iter 38 6668872624629665 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2839: [0, 1, 3, 4, 10, 11, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3270610 ≠ iter k 29435489 ∧
    iter k 6541714 ≠ iter k 58875425 ∧
    iter k 26170642 ≠ iter k 235535777 ∧
    iter k 52339474 ≠ iter k 471055265 ∧
    iter k 3349114642 ≠ iter k 30142031777 ∧
    iter k 6698725138 ≠ iter k 60288526241 ∧
    iter k 13400305426 ≠ iter k 120602748833 ∧
    iter k 53590912786 ≠ iter k 482318215073 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2839
