set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4182.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4182, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4182 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4182.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4182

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










/-- Cell 0 at j = 4182: u = 0 + 4182*2 = 8364, B = 4817746, arrivals 165/65. -/
theorem cell0_arrivals :
    iter 165 4817746 = 1 ∧ iter 65 43359713 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4817746 ↔ P 43359713 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 164, value 2. -/
theorem cell0_meet : iter 164 4817746 = iter 164 43359713 := by
  decide +kernel
/-- Cell 1 at j = 4182: u = 1 + 4182*4 = 16729, B = 9635986, arrivals 66/66. -/
theorem cell1_arrivals :
    iter 66 9635986 = 1 ∧ iter 66 86723873 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9635986 ↔ P 86723873 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 17, value 1447031. -/
theorem cell1_meet : iter 17 9635986 = iter 17 86723873 := by
  decide +kernel
/-- Cell 2 at j = 4182: u = 7 + 4182*8 = 33463, B = 19274770, arrivals 83/156. -/
theorem cell2_arrivals :
    iter 83 19274770 = 1 ∧ iter 156 173472929 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19274770 ↔ P 173472929 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 19274770 ≠ iter k 173472929 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4182: u = 11 + 4182*16 = 66923, B = 38547730, arrivals 68/203. -/
theorem cell3_arrivals :
    iter 68 38547730 = 1 ∧ iter 203 346929569 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38547730 ↔ P 346929569 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 38547730 ≠ iter k 346929569 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4182: u = 19 + 4182*32 = 133843, B = 77093650, arrivals 139/101. -/
theorem cell4_arrivals :
    iter 139 77093650 = 1 ∧ iter 101 693842849 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77093650 ↔ P 693842849 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 138, value 2. -/
theorem cell4_meet : iter 138 77093650 = iter 138 693842849 := by
  decide +kernel
/-- Cell 5 at j = 4182: u = 3 + 4182*64 = 267651, B = 154167058, arrivals 132/132. -/
theorem cell5_arrivals :
    iter 132 154167058 = 1 ∧ iter 132 1387503521 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154167058 ↔ P 1387503521 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 36, value 7822352. -/
theorem cell5_meet : iter 36 154167058 = iter 36 1387503521 := by
  decide +kernel
/-- Cell 6 at j = 4182: u = 99 + 4182*128 = 535395, B = 308387602, arrivals 103/160. -/
theorem cell6_arrivals :
    iter 103 308387602 = 1 ∧ iter 160 2775488417 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308387602 ↔ P 2775488417 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 308387602 ≠ iter k 2775488417 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4182: u = 35 + 4182*256 = 1070627, B = 616681234, arrivals 72/88. -/
theorem cell7_arrivals :
    iter 72 616681234 = 1 ∧ iter 88 5550131105 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 616681234 ↔ P 5550131105 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 87, value 2. -/
theorem cell7_meet : iter 87 616681234 = iter 87 5550131105 := by
  decide +kernel
/-- Cell 8 at j = 4182: u = 419 + 4182*512 = 2141603, B = 1233563410, arrivals 127/127. -/
theorem cell8_arrivals :
    iter 127 1233563410 = 1 ∧ iter 127 11102070689 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1233563410 ↔ P 11102070689 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 80, value 37217. -/
theorem cell8_meet : iter 80 1233563410 = iter 80 11102070689 := by
  decide +kernel
/-- Cell 9 at j = 4182: u = 675 + 4182*1024 = 4283043, B = 2467032850, arrivals 163/201. -/
theorem cell9_arrivals :
    iter 163 2467032850 = 1 ∧ iter 201 22203295649 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2467032850 ↔ P 22203295649 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 200, value 2. -/
theorem cell9_meet : iter 200 2467032850 = iter 200 22203295649 := by
  decide +kernel
/-- Cell 10 at j = 4182: u = 163 + 4182*2048 = 8564899, B = 4933381906, arrivals 145/75. -/
theorem cell10_arrivals :
    iter 145 4933381906 = 1 ∧ iter 75 44400437153 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4933381906 ↔ P 44400437153 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 144, value 2. -/
theorem cell10_meet : iter 144 4933381906 = iter 144 44400437153 := by
  decide +kernel
/-- Cell 11 at j = 4182: u = 1187 + 4182*4096 = 17130659, B = 9867259666, arrivals 203/203. -/
theorem cell11_arrivals :
    iter 203 9867259666 = 1 ∧ iter 203 88805336993 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9867259666 ↔ P 88805336993 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 87, value 565157. -/
theorem cell11_meet : iter 87 9867259666 = iter 87 88805336993 := by
  decide +kernel
/-- Cell 12 at j = 4182: u = 7331 + 4182*8192 = 34266275, B = 19737374482, arrivals 166/131. -/
theorem cell12_arrivals :
    iter 166 19737374482 = 1 ∧ iter 131 177636370337 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19737374482 ↔ P 177636370337 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19737374482 ≠ iter k 177636370337 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4182: u = 3235 + 4182*16384 = 68521123, B = 39468166930, arrivals 178/205. -/
theorem cell13_arrivals :
    iter 178 39468166930 = 1 ∧ iter 205 355213502369 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39468166930 ↔ P 355213502369 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 39468166930 ≠ iter k 355213502369 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4182: u = 11427 + 4182*32768 = 137047203, B = 78939189010, arrivals 206/176. -/
theorem cell14_arrivals :
    iter 206 78939189010 = 1 ∧ iter 176 710452701089 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78939189010 ↔ P 710452701089 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 205, value 2. -/
theorem cell14_meet : iter 205 78939189010 = iter 205 710452701089 := by
  decide +kernel
/-- Cell 16 at j = 4182: u = 27811 + 4182*131072 = 548170915, B = 315746447122, arrivals 181/189. -/
theorem cell16_arrivals :
    iter 181 315746447122 = 1 ∧ iter 189 2841718024097 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315746447122 ↔ P 2841718024097 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 188, value 2. -/
theorem cell16_meet : iter 188 315746447122 = iter 188 2841718024097 := by
  decide +kernel
/-- Cell 17 at j = 4182: u = 224419 + 4182*262144 = 1096510627, B = 631590121234, arrivals 82/179. -/
theorem cell17_arrivals :
    iter 82 631590121234 = 1 ∧ iter 179 5684311091105 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 631590121234 ↔ P 5684311091105 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 631590121234 ≠ iter k 5684311091105 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4182: u = 93347 + 4182*524288 = 2192665763, B = 1262975479570, arrivals 183/210. -/
theorem cell18_arrivals :
    iter 183 1262975479570 = 1 ∧ iter 210 11366779316129 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1262975479570 ↔ P 11366779316129 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1262975479570 ≠ iter k 11366779316129 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4182: u = 409824419 + 4182*452984832 = 1894792391843, B = 1091400417701650, arrivals 188/188. -/
theorem cell28_arrivals :
    iter 188 1091400417701650 = 1 ∧ iter 188 9822603759314849 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1091400417701650 ↔ P 9822603759314849 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 140, value 72596. -/
theorem cell28_meet : iter 140 1091400417701650 = iter 140 9822603759314849 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 4182: [2, 3, 6, 12, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 19274770 ≠ iter k 173472929 ∧
    iter k 38547730 ≠ iter k 346929569 ∧
    iter k 308387602 ≠ iter k 2775488417 ∧
    iter k 19737374482 ≠ iter k 177636370337 ∧
    iter k 39468166930 ≠ iter k 355213502369 ∧
    iter k 631590121234 ≠ iter k 5684311091105 ∧
    iter k 1262975479570 ≠ iter k 11366779316129 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4182
