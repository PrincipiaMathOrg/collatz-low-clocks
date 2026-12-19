set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 651.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 651, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 651 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 651.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ651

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










/-- Cell 0 at j = 651: u = 0 + 651*2 = 1302, B = 750034, arrivals 75/91. -/
theorem cell0_arrivals :
    iter 75 750034 = 1 ∧ iter 91 6750305 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 750034 ↔ P 6750305 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 90, value 2. -/
theorem cell0_meet : iter 90 750034 = iter 90 6750305 := by
  decide +kernel
/-- Cell 1 at j = 651: u = 1 + 651*4 = 2605, B = 1500562, arrivals 203/203. -/
theorem cell1_arrivals :
    iter 203 1500562 = 1 ∧ iter 203 13505057 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1500562 ↔ P 13505057 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 126, value 398. -/
theorem cell1_meet : iter 126 1500562 = iter 126 13505057 := by
  decide +kernel
/-- Cell 2 at j = 651: u = 7 + 651*8 = 5215, B = 3003922, arrivals 112/120. -/
theorem cell2_arrivals :
    iter 112 3003922 = 1 ∧ iter 120 27035297 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3003922 ↔ P 27035297 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 119, value 2. -/
theorem cell2_meet : iter 119 3003922 = iter 119 27035297 := by
  decide +kernel
/-- Cell 3 at j = 651: u = 11 + 651*16 = 10427, B = 6006034, arrivals 64/67. -/
theorem cell3_arrivals :
    iter 64 6006034 = 1 ∧ iter 67 54054305 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6006034 ↔ P 54054305 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6006034 ≠ iter k 54054305 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 651: u = 19 + 651*32 = 20851, B = 12010258, arrivals 95/133. -/
theorem cell4_arrivals :
    iter 95 12010258 = 1 ∧ iter 133 108092321 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12010258 ↔ P 108092321 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 132, value 2. -/
theorem cell4_meet : iter 132 12010258 = iter 132 108092321 := by
  decide +kernel
/-- Cell 5 at j = 651: u = 3 + 651*64 = 41667, B = 24000274, arrivals 80/96. -/
theorem cell5_arrivals :
    iter 80 24000274 = 1 ∧ iter 96 216002465 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24000274 ↔ P 216002465 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 95, value 2. -/
theorem cell5_meet : iter 95 24000274 = iter 95 216002465 := by
  decide +kernel
/-- Cell 6 at j = 651: u = 99 + 651*128 = 83427, B = 48054034, arrivals 208/113. -/
theorem cell6_arrivals :
    iter 208 48054034 = 1 ∧ iter 113 432486305 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48054034 ↔ P 432486305 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 48054034 ≠ iter k 432486305 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 651: u = 35 + 651*256 = 166691, B = 96014098, arrivals 82/171. -/
theorem cell7_arrivals :
    iter 82 96014098 = 1 ∧ iter 171 864126881 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96014098 ↔ P 864126881 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 96014098 ≠ iter k 864126881 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 651: u = 419 + 651*512 = 333731, B = 192229138, arrivals 172/172. -/
theorem cell8_arrivals :
    iter 172 192229138 = 1 ∧ iter 172 1730062241 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192229138 ↔ P 1730062241 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 1522280. -/
theorem cell8_meet : iter 26 192229138 = iter 26 1730062241 := by
  decide +kernel
/-- Cell 9 at j = 651: u = 675 + 651*1024 = 667299, B = 384364306, arrivals 173/200. -/
theorem cell9_arrivals :
    iter 173 384364306 = 1 ∧ iter 200 3459278753 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 384364306 ↔ P 3459278753 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 384364306 ≠ iter k 3459278753 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 651: u = 163 + 651*2048 = 1333411, B = 768044818, arrivals 193/155. -/
theorem cell10_arrivals :
    iter 193 768044818 = 1 ∧ iter 155 6912403361 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 768044818 ↔ P 6912403361 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 192, value 2. -/
theorem cell10_meet : iter 192 768044818 = iter 192 6912403361 := by
  decide +kernel
/-- Cell 11 at j = 651: u = 1187 + 651*4096 = 2667683, B = 1536585490, arrivals 121/175. -/
theorem cell11_arrivals :
    iter 121 1536585490 = 1 ∧ iter 175 13829269409 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1536585490 ↔ P 13829269409 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 174, value 2. -/
theorem cell11_meet : iter 174 1536585490 = iter 174 13829269409 := by
  decide +kernel
/-- Cell 12 at j = 651: u = 7331 + 651*8192 = 5340323, B = 3076026130, arrivals 122/176. -/
theorem cell12_arrivals :
    iter 122 3076026130 = 1 ∧ iter 176 27684235169 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3076026130 ↔ P 27684235169 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 175, value 2. -/
theorem cell12_meet : iter 175 3076026130 = iter 175 27684235169 := by
  decide +kernel
/-- Cell 13 at j = 651: u = 3235 + 651*16384 = 10669219, B = 6145470226, arrivals 93/188. -/
theorem cell13_arrivals :
    iter 93 6145470226 = 1 ∧ iter 188 55309232033 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6145470226 ↔ P 55309232033 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 6145470226 ≠ iter k 55309232033 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 651: u = 11427 + 651*32768 = 21343395, B = 12293795602, arrivals 178/159. -/
theorem cell14_arrivals :
    iter 178 12293795602 = 1 ∧ iter 159 110644160417 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12293795602 ↔ P 110644160417 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 12293795602 ≠ iter k 110644160417 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 651: u = 27811 + 651*131072 = 85355683, B = 49164873490, arrivals 172/91. -/
theorem cell16_arrivals :
    iter 172 49164873490 = 1 ∧ iter 91 442483861409 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49164873490 ↔ P 442483861409 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 49164873490 ≠ iter k 442483861409 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 651: u = 224419 + 651*262144 = 170880163, B = 98426973970, arrivals 219/208. -/
theorem cell17_arrivals :
    iter 219 98426973970 = 1 ∧ iter 208 885842765729 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98426973970 ↔ P 885842765729 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 98426973970 ≠ iter k 885842765729 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 651: u = 93347 + 651*524288 = 341404835, B = 196649185042, arrivals 128/163. -/
theorem cell18_arrivals :
    iter 128 196649185042 = 1 ∧ iter 163 1769842665377 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196649185042 ↔ P 1769842665377 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 196649185042 ≠ iter k 1769842665377 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 651: u = 409824419 + 651*452984832 = 295302950051, B = 170094499229458, arrivals 214/214. -/
theorem cell28_arrivals :
    iter 214 170094499229458 = 1 ∧ iter 214 1530850493065121 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170094499229458 ↔ P 1530850493065121 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 190, value 692. -/
theorem cell28_meet : iter 190 170094499229458 = iter 190 1530850493065121 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 651: [3, 6, 7, 9, 13, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6006034 ≠ iter k 54054305 ∧
    iter k 48054034 ≠ iter k 432486305 ∧
    iter k 96014098 ≠ iter k 864126881 ∧
    iter k 384364306 ≠ iter k 3459278753 ∧
    iter k 6145470226 ≠ iter k 55309232033 ∧
    iter k 12293795602 ≠ iter k 110644160417 ∧
    iter k 49164873490 ≠ iter k 442483861409 ∧
    iter k 98426973970 ≠ iter k 885842765729 ∧
    iter k 196649185042 ≠ iter k 1769842665377 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ651
