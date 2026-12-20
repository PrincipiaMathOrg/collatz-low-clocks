set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 162.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 162, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 162 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 162.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ162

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










/-- Cell 0 at j = 162: u = 0 + 162*2 = 324, B = 186706, arrivals 59/78. -/
theorem cell0_arrivals :
    iter 59 186706 = 1 ∧ iter 78 1680353 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186706 ↔ P 1680353 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 186706 ≠ iter k 1680353 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 162: u = 1 + 162*4 = 649, B = 373906, arrivals 52/79. -/
theorem cell1_arrivals :
    iter 52 373906 = 1 ∧ iter 79 3365153 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 373906 ↔ P 3365153 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 373906 ≠ iter k 3365153 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 162: u = 7 + 162*8 = 1303, B = 750610, arrivals 91/64. -/
theorem cell2_arrivals :
    iter 91 750610 = 1 ∧ iter 64 6755489 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 750610 ↔ P 6755489 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 750610 ≠ iter k 6755489 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 162: u = 11 + 162*16 = 2603, B = 1499410, arrivals 165/165. -/
theorem cell3_arrivals :
    iter 165 1499410 = 1 ∧ iter 165 13494689 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1499410 ↔ P 13494689 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 81, value 16490. -/
theorem cell3_meet : iter 81 1499410 = iter 81 13494689 := by
  decide +kernel
/-- Cell 4 at j = 162: u = 19 + 162*32 = 5203, B = 2997010, arrivals 120/120. -/
theorem cell4_arrivals :
    iter 120 2997010 = 1 ∧ iter 120 26973089 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2997010 ↔ P 26973089 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 34, value 22529. -/
theorem cell4_meet : iter 34 2997010 = iter 34 26973089 := by
  decide +kernel
/-- Cell 5 at j = 162: u = 3 + 162*64 = 10371, B = 5973778, arrivals 140/140. -/
theorem cell5_arrivals :
    iter 140 5973778 = 1 ∧ iter 140 53764001 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5973778 ↔ P 53764001 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 756911. -/
theorem cell5_meet : iter 22 5973778 = iter 22 53764001 := by
  decide +kernel
/-- Cell 6 at j = 162: u = 99 + 162*128 = 20835, B = 12001042, arrivals 179/111. -/
theorem cell6_arrivals :
    iter 179 12001042 = 1 ∧ iter 111 108009377 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12001042 ↔ P 108009377 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 178, value 2. -/
theorem cell6_meet : iter 178 12001042 = iter 178 108009377 := by
  decide +kernel
/-- Cell 7 at j = 162: u = 35 + 162*256 = 41507, B = 23908114, arrivals 112/96. -/
theorem cell7_arrivals :
    iter 112 23908114 = 1 ∧ iter 96 215173025 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23908114 ↔ P 215173025 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 111, value 2. -/
theorem cell7_meet : iter 111 23908114 = iter 111 215173025 := by
  decide +kernel
/-- Cell 8 at j = 162: u = 419 + 162*512 = 83363, B = 48017170, arrivals 116/81. -/
theorem cell8_arrivals :
    iter 116 48017170 = 1 ∧ iter 81 432154529 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48017170 ↔ P 432154529 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 48017170 ≠ iter k 432154529 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 162: u = 675 + 162*1024 = 166563, B = 95940370, arrivals 171/144. -/
theorem cell9_arrivals :
    iter 171 95940370 = 1 ∧ iter 144 863463329 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95940370 ↔ P 863463329 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 95940370 ≠ iter k 863463329 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 162: u = 163 + 162*2048 = 331939, B = 191196946, arrivals 53/107. -/
theorem cell10_arrivals :
    iter 53 191196946 = 1 ∧ iter 107 1720772513 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191196946 ↔ P 1720772513 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 106, value 2. -/
theorem cell10_meet : iter 106 191196946 = iter 106 1720772513 := by
  decide +kernel
/-- Cell 11 at j = 162: u = 1187 + 162*4096 = 664739, B = 382889746, arrivals 211/108. -/
theorem cell11_arrivals :
    iter 211 382889746 = 1 ∧ iter 108 3446007713 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 382889746 ↔ P 3446007713 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 382889746 ≠ iter k 3446007713 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 162: u = 7331 + 162*8192 = 1334435, B = 768634642, arrivals 117/117. -/
theorem cell12_arrivals :
    iter 117 768634642 = 1 ∧ iter 117 6917711777 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 768634642 ↔ P 6917711777 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 58, value 6779. -/
theorem cell12_meet : iter 58 768634642 = iter 58 6917711777 := by
  decide +kernel
/-- Cell 13 at j = 162: u = 3235 + 162*16384 = 2657443, B = 1530687250, arrivals 213/118. -/
theorem cell13_arrivals :
    iter 213 1530687250 = 1 ∧ iter 118 13776185249 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1530687250 ↔ P 13776185249 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1530687250 ≠ iter k 13776185249 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 162: u = 11427 + 162*32768 = 5319843, B = 3064229650, arrivals 176/176. -/
theorem cell14_arrivals :
    iter 176 3064229650 = 1 ∧ iter 176 27578066849 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3064229650 ↔ P 27578066849 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 42, value 7287995. -/
theorem cell14_meet : iter 42 3064229650 = iter 42 27578066849 := by
  decide +kernel
/-- Cell 16 at j = 162: u = 27811 + 162*131072 = 21261475, B = 12246609682, arrivals 173/151. -/
theorem cell16_arrivals :
    iter 173 12246609682 = 1 ∧ iter 151 110219487137 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12246609682 ↔ P 110219487137 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 172, value 2. -/
theorem cell16_meet : iter 172 12246609682 = iter 172 110219487137 := by
  decide +kernel
/-- Cell 17 at j = 162: u = 224419 + 162*262144 = 42691747, B = 24590446354, arrivals 206/174. -/
theorem cell17_arrivals :
    iter 206 24590446354 = 1 ∧ iter 174 221314017185 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24590446354 ↔ P 221314017185 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 205, value 2. -/
theorem cell17_meet : iter 205 24590446354 = iter 205 221314017185 := by
  decide +kernel
/-- Cell 18 at j = 162: u = 93347 + 162*524288 = 85028003, B = 48976129810, arrivals 245/245. -/
theorem cell18_arrivals :
    iter 245 48976129810 = 1 ∧ iter 245 440785168289 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48976129810 ↔ P 440785168289 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 83, value 1662302. -/
theorem cell18_meet : iter 83 48976129810 = iter 83 440785168289 := by
  decide +kernel
/-- Cell 28 at j = 162: u = 409824419 + 162*452984832 = 73793367203, B = 42504979509010, arrivals 128/204. -/
theorem cell28_arrivals :
    iter 128 42504979509010 = 1 ∧ iter 204 382544815581089 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42504979509010 ↔ P 382544815581089 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 203, value 2. -/
theorem cell28_meet : iter 203 42504979509010 = iter 203 382544815581089 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 162: [0, 1, 2, 8, 9, 11, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 186706 ≠ iter k 1680353 ∧
    iter k 373906 ≠ iter k 3365153 ∧
    iter k 750610 ≠ iter k 6755489 ∧
    iter k 48017170 ≠ iter k 432154529 ∧
    iter k 95940370 ≠ iter k 863463329 ∧
    iter k 382889746 ≠ iter k 3446007713 ∧
    iter k 1530687250 ≠ iter k 13776185249 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ162
