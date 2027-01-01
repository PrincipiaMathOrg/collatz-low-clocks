set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4195.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4195, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4195 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4195.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4195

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










/-- Cell 0 at j = 4195: u = 0 + 4195*2 = 8390, B = 4832722, arrivals 108/135. -/
theorem cell0_arrivals :
    iter 108 4832722 = 1 ∧ iter 135 43494497 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4832722 ↔ P 43494497 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4832722 ≠ iter k 43494497 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4195: u = 1 + 4195*4 = 16781, B = 9665938, arrivals 98/98. -/
theorem cell1_arrivals :
    iter 98 9665938 = 1 ∧ iter 98 86993441 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9665938 ↔ P 86993441 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 37, value 9083. -/
theorem cell1_meet : iter 37 9665938 = iter 37 86993441 := by
  decide +kernel
/-- Cell 2 at j = 4195: u = 7 + 4195*8 = 33567, B = 19334674, arrivals 102/137. -/
theorem cell2_arrivals :
    iter 102 19334674 = 1 ∧ iter 137 174012065 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19334674 ↔ P 174012065 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 19334674 ≠ iter k 174012065 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4195: u = 11 + 4195*16 = 67131, B = 38667538, arrivals 157/165. -/
theorem cell3_arrivals :
    iter 157 38667538 = 1 ∧ iter 165 348007841 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38667538 ↔ P 348007841 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 164, value 2. -/
theorem cell3_meet : iter 164 38667538 = iter 164 348007841 := by
  decide +kernel
/-- Cell 4 at j = 4195: u = 19 + 4195*32 = 134259, B = 77333266, arrivals 104/166. -/
theorem cell4_arrivals :
    iter 104 77333266 = 1 ∧ iter 166 695999393 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77333266 ↔ P 695999393 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 165, value 2. -/
theorem cell4_meet : iter 165 77333266 = iter 165 695999393 := by
  decide +kernel
/-- Cell 5 at j = 4195: u = 3 + 4195*64 = 268483, B = 154646290, arrivals 102/159. -/
theorem cell5_arrivals :
    iter 102 154646290 = 1 ∧ iter 159 1391816609 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154646290 ↔ P 1391816609 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 154646290 ≠ iter k 1391816609 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4195: u = 99 + 4195*128 = 537059, B = 309346066, arrivals 141/160. -/
theorem cell6_arrivals :
    iter 141 309346066 = 1 ∧ iter 160 2784114593 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309346066 ↔ P 2784114593 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 309346066 ≠ iter k 2784114593 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4195: u = 35 + 4195*256 = 1073955, B = 618598162, arrivals 107/142. -/
theorem cell7_arrivals :
    iter 107 618598162 = 1 ∧ iter 142 5567383457 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 618598162 ↔ P 5567383457 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 618598162 ≠ iter k 5567383457 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 4195: u = 419 + 4195*512 = 2148259, B = 1237397266, arrivals 105/143. -/
theorem cell8_arrivals :
    iter 105 1237397266 = 1 ∧ iter 143 11136575393 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1237397266 ↔ P 11136575393 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 142, value 2. -/
theorem cell8_meet : iter 142 1237397266 = iter 142 11136575393 := by
  decide +kernel
/-- Cell 9 at j = 4195: u = 675 + 4195*1024 = 4296355, B = 2474700562, arrivals 144/144. -/
theorem cell9_arrivals :
    iter 144 2474700562 = 1 ∧ iter 144 22272305057 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2474700562 ↔ P 22272305057 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 129, value 38. -/
theorem cell9_meet : iter 129 2474700562 = iter 129 22272305057 := by
  decide +kernel
/-- Cell 10 at j = 4195: u = 163 + 4195*2048 = 8591523, B = 4948717330, arrivals 164/75. -/
theorem cell10_arrivals :
    iter 164 4948717330 = 1 ∧ iter 75 44538455969 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4948717330 ↔ P 44538455969 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4948717330 ≠ iter k 44538455969 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4195: u = 1187 + 4195*4096 = 17183907, B = 9897930514, arrivals 184/184. -/
theorem cell11_arrivals :
    iter 184 9897930514 = 1 ∧ iter 184 89081374625 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9897930514 ↔ P 89081374625 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 98, value 2492. -/
theorem cell11_meet : iter 98 9897930514 = iter 98 89081374625 := by
  decide +kernel
/-- Cell 12 at j = 4195: u = 7331 + 4195*8192 = 34372771, B = 19798716178, arrivals 109/310. -/
theorem cell12_arrivals :
    iter 109 19798716178 = 1 ∧ iter 310 178188445601 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19798716178 ↔ P 178188445601 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19798716178 ≠ iter k 178188445601 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4195: u = 3235 + 4195*16384 = 68734115, B = 39590850322, arrivals 148/297. -/
theorem cell13_arrivals :
    iter 148 39590850322 = 1 ∧ iter 297 356317652897 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39590850322 ↔ P 356317652897 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 39590850322 ≠ iter k 356317652897 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4195: u = 11427 + 4195*32768 = 137473187, B = 79184555794, arrivals 176/176. -/
theorem cell14_arrivals :
    iter 176 79184555794 = 1 ∧ iter 176 712661002145 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79184555794 ↔ P 712661002145 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 47, value 158906186. -/
theorem cell14_meet : iter 47 79184555794 = iter 47 712661002145 := by
  decide +kernel
/-- Cell 16 at j = 4195: u = 27811 + 4195*131072 = 549874851, B = 316727914258, arrivals 170/170. -/
theorem cell16_arrivals :
    iter 170 316727914258 = 1 ∧ iter 170 2850551228321 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316727914258 ↔ P 2850551228321 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 940573586. -/
theorem cell16_meet : iter 29 316727914258 = iter 29 2850551228321 := by
  decide +kernel
/-- Cell 17 at j = 4195: u = 224419 + 4195*262144 = 1099918499, B = 633553055506, arrivals 117/171. -/
theorem cell17_arrivals :
    iter 117 633553055506 = 1 ∧ iter 171 5701977499553 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 633553055506 ↔ P 5701977499553 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 170, value 2. -/
theorem cell17_meet : iter 170 633553055506 = iter 170 5701977499553 := by
  decide +kernel
/-- Cell 18 at j = 4195: u = 93347 + 4195*524288 = 2199481507, B = 1266901348114, arrivals 256/302. -/
theorem cell18_arrivals :
    iter 256 1266901348114 = 1 ∧ iter 302 11402112133025 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1266901348114 ↔ P 11402112133025 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 301, value 2. -/
theorem cell18_meet : iter 301 1266901348114 = iter 301 11402112133025 := by
  decide +kernel
/-- Cell 28 at j = 4195: u = 409824419 + 4195*452984832 = 1900681194659, B = 1094792368123666, arrivals 188/188. -/
theorem cell28_arrivals :
    iter 188 1094792368123666 = 1 ∧ iter 188 9853131313112993 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1094792368123666 ↔ P 9853131313112993 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 65, value 678855242. -/
theorem cell28_meet : iter 65 1094792368123666 = iter 65 9853131313112993 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 4195: [0, 2, 5, 6, 7, 10, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4832722 ≠ iter k 43494497 ∧
    iter k 19334674 ≠ iter k 174012065 ∧
    iter k 154646290 ≠ iter k 1391816609 ∧
    iter k 309346066 ≠ iter k 2784114593 ∧
    iter k 618598162 ≠ iter k 5567383457 ∧
    iter k 4948717330 ≠ iter k 44538455969 ∧
    iter k 19798716178 ≠ iter k 178188445601 ∧
    iter k 39590850322 ≠ iter k 356317652897 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ4195
