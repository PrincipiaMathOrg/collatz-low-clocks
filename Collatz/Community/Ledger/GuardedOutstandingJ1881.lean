set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1881.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1881, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1881 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1881.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1881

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










/-- Cell 0 at j = 1881: u = 0 + 1881*2 = 3762, B = 2166994, arrivals 137/80. -/
theorem cell0_arrivals :
    iter 137 2166994 = 1 ∧ iter 80 19502945 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2166994 ↔ P 19502945 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2166994 ≠ iter k 19502945 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1881: u = 1 + 1881*4 = 7525, B = 4334482, arrivals 138/100. -/
theorem cell1_arrivals :
    iter 138 4334482 = 1 ∧ iter 100 39010337 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4334482 ↔ P 39010337 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 137, value 2. -/
theorem cell1_meet : iter 137 4334482 = iter 137 39010337 := by
  decide +kernel
/-- Cell 2 at j = 1881: u = 7 + 1881*8 = 15055, B = 8671762, arrivals 101/101. -/
theorem cell2_arrivals :
    iter 101 8671762 = 1 ∧ iter 101 78045857 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8671762 ↔ P 78045857 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 50, value 6527. -/
theorem cell2_meet : iter 50 8671762 = iter 50 78045857 := by
  decide +kernel
/-- Cell 3 at j = 1881: u = 11 + 1881*16 = 30107, B = 17341714, arrivals 159/159. -/
theorem cell3_arrivals :
    iter 159 17341714 = 1 ∧ iter 159 156075425 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17341714 ↔ P 156075425 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 46, value 626420. -/
theorem cell3_meet : iter 46 17341714 = iter 46 156075425 := by
  decide +kernel
/-- Cell 4 at j = 1881: u = 19 + 1881*32 = 60211, B = 34681618, arrivals 152/179. -/
theorem cell4_arrivals :
    iter 152 34681618 = 1 ∧ iter 179 312134561 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34681618 ↔ P 312134561 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 34681618 ≠ iter k 312134561 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1881: u = 3 + 1881*64 = 120387, B = 69342994, arrivals 107/180. -/
theorem cell5_arrivals :
    iter 107 69342994 = 1 ∧ iter 180 624086945 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69342994 ↔ P 624086945 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 69342994 ≠ iter k 624086945 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1881: u = 99 + 1881*128 = 240867, B = 138739474, arrivals 89/105. -/
theorem cell6_arrivals :
    iter 89 138739474 = 1 ∧ iter 105 1248655265 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138739474 ↔ P 1248655265 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 104, value 2. -/
theorem cell6_meet : iter 104 138739474 = iter 104 1248655265 := by
  decide +kernel
/-- Cell 7 at j = 1881: u = 35 + 1881*256 = 481571, B = 277384978, arrivals 125/125. -/
theorem cell7_arrivals :
    iter 125 277384978 = 1 ∧ iter 125 2496464801 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277384978 ↔ P 2496464801 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 41654729. -/
theorem cell7_meet : iter 17 277384978 = iter 17 2496464801 := by
  decide +kernel
/-- Cell 8 at j = 1881: u = 419 + 1881*512 = 963491, B = 554970898, arrivals 107/107. -/
theorem cell8_arrivals :
    iter 107 554970898 = 1 ∧ iter 107 4994738081 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 554970898 ↔ P 4994738081 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 4394864. -/
theorem cell8_meet : iter 26 554970898 = iter 26 4994738081 := by
  decide +kernel
/-- Cell 9 at j = 1881: u = 675 + 1881*1024 = 1926819, B = 1109847826, arrivals 165/111. -/
theorem cell9_arrivals :
    iter 165 1109847826 = 1 ∧ iter 111 9988630433 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1109847826 ↔ P 9988630433 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 164, value 2. -/
theorem cell9_meet : iter 164 1109847826 = iter 164 9988630433 := by
  decide +kernel
/-- Cell 10 at j = 1881: u = 163 + 1881*2048 = 3852451, B = 2219011858, arrivals 90/90. -/
theorem cell10_arrivals :
    iter 90 2219011858 = 1 ∧ iter 90 19971106721 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2219011858 ↔ P 19971106721 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 57, value 117416. -/
theorem cell10_meet : iter 57 2219011858 = iter 57 19971106721 := by
  decide +kernel
/-- Cell 11 at j = 1881: u = 1187 + 1881*4096 = 7705763, B = 4438519570, arrivals 251/175. -/
theorem cell11_arrivals :
    iter 251 4438519570 = 1 ∧ iter 175 39946676129 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4438519570 ↔ P 39946676129 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 250, value 2. -/
theorem cell11_meet : iter 250 4438519570 = iter 250 39946676129 := by
  decide +kernel
/-- Cell 12 at j = 1881: u = 7331 + 1881*8192 = 15416483, B = 8879894290, arrivals 168/176. -/
theorem cell12_arrivals :
    iter 168 8879894290 = 1 ∧ iter 176 79919048609 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8879894290 ↔ P 79919048609 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 175, value 2. -/
theorem cell12_meet : iter 175 8879894290 = iter 175 79919048609 := by
  decide +kernel
/-- Cell 13 at j = 1881: u = 3235 + 1881*16384 = 30821539, B = 17753206546, arrivals 177/145. -/
theorem cell13_arrivals :
    iter 177 17753206546 = 1 ∧ iter 145 159778858913 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17753206546 ↔ P 159778858913 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 176, value 2. -/
theorem cell13_meet : iter 176 17753206546 = iter 176 159778858913 := by
  decide +kernel
/-- Cell 14 at j = 1881: u = 11427 + 1881*32768 = 61648035, B = 35509268242, arrivals 143/162. -/
theorem cell14_arrivals :
    iter 143 35509268242 = 1 ∧ iter 162 319583414177 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35509268242 ↔ P 319583414177 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 35509268242 ≠ iter k 319583414177 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1881: u = 27811 + 1881*131072 = 246574243, B = 142026764050, arrivals 191/164. -/
theorem cell16_arrivals :
    iter 191 142026764050 = 1 ∧ iter 164 1278240876449 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142026764050 ↔ P 1278240876449 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 142026764050 ≠ iter k 1278240876449 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1881: u = 224419 + 1881*262144 = 493317283, B = 284150755090, arrivals 119/165. -/
theorem cell17_arrivals :
    iter 119 284150755090 = 1 ∧ iter 165 2557356795809 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284150755090 ↔ P 2557356795809 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 164, value 2. -/
theorem cell17_meet : iter 164 284150755090 = iter 164 2557356795809 := by
  decide +kernel
/-- Cell 18 at j = 1881: u = 93347 + 1881*524288 = 986279075, B = 568096747282, arrivals 82/150. -/
theorem cell18_arrivals :
    iter 82 568096747282 = 1 ∧ iter 150 5112870725537 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 568096747282 ↔ P 5112870725537 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 149, value 2. -/
theorem cell18_meet : iter 149 568096747282 = iter 149 5112870725537 := by
  decide +kernel
/-- Cell 28 at j = 1881: u = 409824419 + 1881*452984832 = 852474293411, B = 491025193004818, arrivals 187/187. -/
theorem cell28_arrivals :
    iter 187 491025193004818 = 1 ∧ iter 187 4419226737043361 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 491025193004818 ↔ P 4419226737043361 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 102528062840. -/
theorem cell28_meet : iter 36 491025193004818 = iter 36 4419226737043361 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1881: [0, 4, 5, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2166994 ≠ iter k 19502945 ∧
    iter k 34681618 ≠ iter k 312134561 ∧
    iter k 69342994 ≠ iter k 624086945 ∧
    iter k 35509268242 ≠ iter k 319583414177 ∧
    iter k 142026764050 ≠ iter k 1278240876449 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1881
