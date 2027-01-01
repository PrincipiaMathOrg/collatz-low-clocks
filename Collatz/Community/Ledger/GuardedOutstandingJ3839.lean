set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3839.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3839, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3839 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3839.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3839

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










/-- Cell 0 at j = 3839: u = 0 + 3839*2 = 7678, B = 4422610, arrivals 111/111. -/
theorem cell0_arrivals :
    iter 111 4422610 = 1 ∧ iter 111 39803489 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4422610 ↔ P 39803489 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 32, value 44327. -/
theorem cell0_meet : iter 32 4422610 = iter 32 39803489 := by
  decide +kernel
/-- Cell 1 at j = 3839: u = 1 + 3839*4 = 15357, B = 8845714, arrivals 185/185. -/
theorem cell1_arrivals :
    iter 185 8845714 = 1 ∧ iter 185 79611425 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8845714 ↔ P 79611425 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 37, value 224414. -/
theorem cell1_meet : iter 37 8845714 = iter 37 79611425 := by
  decide +kernel
/-- Cell 2 at j = 3839: u = 7 + 3839*8 = 30719, B = 17694226, arrivals 113/113. -/
theorem cell2_arrivals :
    iter 113 17694226 = 1 ∧ iter 113 159248033 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17694226 ↔ P 159248033 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 67, value 668. -/
theorem cell2_meet : iter 67 17694226 = iter 67 159248033 := by
  decide +kernel
/-- Cell 3 at j = 3839: u = 11 + 3839*16 = 61435, B = 35386642, arrivals 103/103. -/
theorem cell3_arrivals :
    iter 103 35386642 = 1 ∧ iter 103 318479777 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35386642 ↔ P 318479777 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 78, value 1424. -/
theorem cell3_meet : iter 78 35386642 = iter 78 318479777 := by
  decide +kernel
/-- Cell 4 at j = 3839: u = 19 + 3839*32 = 122867, B = 70771474, arrivals 96/161. -/
theorem cell4_arrivals :
    iter 96 70771474 = 1 ∧ iter 161 636943265 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70771474 ↔ P 636943265 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 70771474 ≠ iter k 636943265 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3839: u = 3 + 3839*64 = 245699, B = 141522706, arrivals 105/105. -/
theorem cell5_arrivals :
    iter 105 141522706 = 1 ∧ iter 105 1273704353 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141522706 ↔ P 1273704353 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 33, value 2127638. -/
theorem cell5_meet : iter 33 141522706 = iter 33 1273704353 := by
  decide +kernel
/-- Cell 6 at j = 3839: u = 99 + 3839*128 = 491491, B = 283098898, arrivals 209/163. -/
theorem cell6_arrivals :
    iter 209 283098898 = 1 ∧ iter 163 2547890081 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283098898 ↔ P 2547890081 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 208, value 2. -/
theorem cell6_meet : iter 208 283098898 = iter 208 2547890081 := by
  decide +kernel
/-- Cell 7 at j = 3839: u = 35 + 3839*256 = 982819, B = 566103826, arrivals 118/118. -/
theorem cell7_arrivals :
    iter 118 566103826 = 1 ∧ iter 118 5094934433 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 566103826 ↔ P 5094934433 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 127517186. -/
theorem cell7_meet : iter 18 566103826 = iter 18 5094934433 := by
  decide +kernel
/-- Cell 8 at j = 3839: u = 419 + 3839*512 = 1965987, B = 1132408594, arrivals 219/211. -/
theorem cell8_arrivals :
    iter 219 1132408594 = 1 ∧ iter 211 10191677345 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1132408594 ↔ P 10191677345 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 218, value 2. -/
theorem cell8_meet : iter 218 1132408594 = iter 218 10191677345 := by
  decide +kernel
/-- Cell 9 at j = 3839: u = 675 + 3839*1024 = 3931811, B = 2264723218, arrivals 193/136. -/
theorem cell9_arrivals :
    iter 193 2264723218 = 1 ∧ iter 136 20382508961 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2264723218 ↔ P 20382508961 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2264723218 ≠ iter k 20382508961 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3839: u = 163 + 3839*2048 = 7862435, B = 4528762642, arrivals 213/121. -/
theorem cell10_arrivals :
    iter 213 4528762642 = 1 ∧ iter 121 40758863777 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4528762642 ↔ P 40758863777 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 212, value 2. -/
theorem cell10_meet : iter 212 4528762642 = iter 212 40758863777 := by
  decide +kernel
/-- Cell 11 at j = 3839: u = 1187 + 3839*4096 = 15725731, B = 9058021138, arrivals 195/195. -/
theorem cell11_arrivals :
    iter 195 9058021138 = 1 ∧ iter 195 81522190241 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9058021138 ↔ P 81522190241 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 99, value 3422. -/
theorem cell11_meet : iter 99 9058021138 = iter 99 81522190241 := by
  decide +kernel
/-- Cell 12 at j = 3839: u = 7331 + 3839*8192 = 31456419, B = 18118897426, arrivals 123/191. -/
theorem cell12_arrivals :
    iter 123 18118897426 = 1 ∧ iter 191 163070076833 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18118897426 ↔ P 163070076833 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 190, value 2. -/
theorem cell12_meet : iter 190 18118897426 = iter 190 163070076833 := by
  decide +kernel
/-- Cell 13 at j = 3839: u = 3235 + 3839*16384 = 62901411, B = 36231212818, arrivals 170/197. -/
theorem cell13_arrivals :
    iter 170 36231212818 = 1 ∧ iter 197 326080915361 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36231212818 ↔ P 326080915361 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 36231212818 ≠ iter k 326080915361 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3839: u = 11427 + 3839*32768 = 125807779, B = 72465280786, arrivals 114/225. -/
theorem cell14_arrivals :
    iter 114 72465280786 = 1 ∧ iter 225 652187527073 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72465280786 ↔ P 652187527073 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 72465280786 ≠ iter k 652187527073 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3839: u = 27811 + 3839*131072 = 503213219, B = 289850814226, arrivals 181/181. -/
theorem cell16_arrivals :
    iter 181 289850814226 = 1 ∧ iter 181 2608657328033 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289850814226 ↔ P 2608657328033 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 119, value 166394. -/
theorem cell16_meet : iter 119 289850814226 = iter 119 2608657328033 := by
  decide +kernel
/-- Cell 17 at j = 3839: u = 224419 + 3839*262144 = 1006595235, B = 579798855442, arrivals 220/220. -/
theorem cell17_arrivals :
    iter 220 579798855442 = 1 ∧ iter 220 5218189698977 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 579798855442 ↔ P 5218189698977 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 124, value 31205. -/
theorem cell17_meet : iter 124 579798855442 = iter 124 5218189698977 := by
  decide +kernel
/-- Cell 18 at j = 3839: u = 93347 + 3839*524288 = 2012834979, B = 1159392947986, arrivals 202/148. -/
theorem cell18_arrivals :
    iter 202 1159392947986 = 1 ∧ iter 148 10434536531873 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1159392947986 ↔ P 10434536531873 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 201, value 2. -/
theorem cell18_meet : iter 201 1159392947986 = iter 201 10434536531873 := by
  decide +kernel
/-- Cell 28 at j = 3839: u = 409824419 + 3839*452984832 = 1739418594467, B = 1001905110413074, arrivals 226/226. -/
theorem cell28_arrivals :
    iter 226 1001905110413074 = 1 ∧ iter 226 9017145993717665 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1001905110413074 ↔ P 9017145993717665 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 160, value 47. -/
theorem cell28_meet : iter 160 1001905110413074 = iter 160 9017145993717665 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3839: [4, 9, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 70771474 ≠ iter k 636943265 ∧
    iter k 2264723218 ≠ iter k 20382508961 ∧
    iter k 36231212818 ≠ iter k 326080915361 ∧
    iter k 72465280786 ≠ iter k 652187527073 :=
  ⟨cell4_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3839
