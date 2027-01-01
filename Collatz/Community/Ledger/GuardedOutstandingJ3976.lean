set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3976.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3976, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3976 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3976.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3976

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










/-- Cell 0 at j = 3976: u = 0 + 3976*2 = 7952, B = 4580434, arrivals 127/81. -/
theorem cell0_arrivals :
    iter 127 4580434 = 1 ∧ iter 81 41223905 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4580434 ↔ P 41223905 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 126, value 2. -/
theorem cell0_meet : iter 126 4580434 = iter 126 41223905 := by
  decide +kernel
/-- Cell 1 at j = 3976: u = 1 + 3976*4 = 15905, B = 9161362, arrivals 90/90. -/
theorem cell1_arrivals :
    iter 90 9161362 = 1 ∧ iter 90 82452257 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9161362 ↔ P 82452257 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 33, value 1239581. -/
theorem cell1_meet : iter 33 9161362 = iter 33 82452257 := by
  decide +kernel
/-- Cell 2 at j = 3976: u = 7 + 3976*8 = 31815, B = 18325522, arrivals 148/148. -/
theorem cell2_arrivals :
    iter 148 18325522 = 1 ∧ iter 148 164929697 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18325522 ↔ P 164929697 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 82, value 47. -/
theorem cell2_meet : iter 82 18325522 = iter 82 164929697 := by
  decide +kernel
/-- Cell 3 at j = 3976: u = 11 + 3976*16 = 63627, B = 36649234, arrivals 60/60. -/
theorem cell3_arrivals :
    iter 60 36649234 = 1 ∧ iter 60 329843105 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36649234 ↔ P 329843105 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 32, value 1101962. -/
theorem cell3_meet : iter 32 36649234 = iter 32 329843105 := by
  decide +kernel
/-- Cell 4 at j = 3976: u = 19 + 3976*32 = 127251, B = 73296658, arrivals 150/161. -/
theorem cell4_arrivals :
    iter 150 73296658 = 1 ∧ iter 161 659669921 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73296658 ↔ P 659669921 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 73296658 ≠ iter k 659669921 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3976: u = 3 + 3976*64 = 254467, B = 146573074, arrivals 132/132. -/
theorem cell5_arrivals :
    iter 132 146573074 = 1 ∧ iter 132 1319157665 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146573074 ↔ P 1319157665 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 104, value 1262. -/
theorem cell5_meet : iter 104 146573074 = iter 104 1319157665 := by
  decide +kernel
/-- Cell 6 at j = 3976: u = 99 + 3976*128 = 509027, B = 293199634, arrivals 133/133. -/
theorem cell6_arrivals :
    iter 133 293199634 = 1 ∧ iter 133 2638796705 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293199634 ↔ P 2638796705 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 12383327. -/
theorem cell6_meet : iter 22 293199634 = iter 22 2638796705 := by
  decide +kernel
/-- Cell 7 at j = 3976: u = 35 + 3976*256 = 1017891, B = 586305298, arrivals 153/153. -/
theorem cell7_arrivals :
    iter 153 586305298 = 1 ∧ iter 153 5276747681 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 586305298 ↔ P 5276747681 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 58696733. -/
theorem cell7_meet : iter 16 586305298 = iter 16 5276747681 := by
  decide +kernel
/-- Cell 8 at j = 3976: u = 419 + 3976*512 = 2036131, B = 1172811538, arrivals 135/135. -/
theorem cell8_arrivals :
    iter 135 1172811538 = 1 ∧ iter 135 10555303841 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1172811538 ↔ P 10555303841 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 88060187. -/
theorem cell8_meet : iter 18 1172811538 = iter 18 10555303841 := by
  decide +kernel
/-- Cell 9 at j = 3976: u = 675 + 3976*1024 = 4072099, B = 2345529106, arrivals 182/182. -/
theorem cell9_arrivals :
    iter 182 2345529106 = 1 ∧ iter 182 21109761953 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2345529106 ↔ P 21109761953 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 49531871. -/
theorem cell9_meet : iter 23 2345529106 = iter 23 21109761953 := by
  decide +kernel
/-- Cell 10 at j = 3976: u = 163 + 3976*2048 = 8143011, B = 4690374418, arrivals 137/137. -/
theorem cell10_arrivals :
    iter 137 4690374418 = 1 ∧ iter 137 42213369761 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4690374418 ↔ P 42213369761 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 109, value 1262. -/
theorem cell10_meet : iter 109 4690374418 = iter 109 42213369761 := by
  decide +kernel
/-- Cell 11 at j = 3976: u = 1187 + 3976*4096 = 16286883, B = 9381244690, arrivals 138/100. -/
theorem cell11_arrivals :
    iter 138 9381244690 = 1 ∧ iter 100 84431202209 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9381244690 ↔ P 84431202209 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 137, value 2. -/
theorem cell11_meet : iter 137 9381244690 = iter 137 84431202209 := by
  decide +kernel
/-- Cell 12 at j = 3976: u = 7331 + 3976*8192 = 32578723, B = 18765344530, arrivals 93/215. -/
theorem cell12_arrivals :
    iter 93 18765344530 = 1 ∧ iter 215 168888100769 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18765344530 ↔ P 168888100769 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 214, value 2. -/
theorem cell12_meet : iter 214 18765344530 = iter 214 168888100769 := by
  decide +kernel
/-- Cell 13 at j = 3976: u = 3235 + 3976*16384 = 65146019, B = 37524107026, arrivals 140/216. -/
theorem cell13_arrivals :
    iter 140 37524107026 = 1 ∧ iter 216 337716963233 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37524107026 ↔ P 337716963233 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 215, value 2. -/
theorem cell13_meet : iter 215 37524107026 = iter 215 337716963233 := by
  decide +kernel
/-- Cell 14 at j = 3976: u = 11427 + 3976*32768 = 130296995, B = 75051069202, arrivals 103/103. -/
theorem cell14_arrivals :
    iter 103 75051069202 = 1 ∧ iter 103 675459622817 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75051069202 ↔ P 675459622817 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 31, value 501471020. -/
theorem cell14_meet : iter 31 75051069202 = iter 31 675459622817 := by
  decide +kernel
/-- Cell 16 at j = 3976: u = 27811 + 3976*131072 = 521170083, B = 300193967890, arrivals 143/143. -/
theorem cell16_arrivals :
    iter 143 300193967890 = 1 ∧ iter 143 2701745711009 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300193967890 ↔ P 2701745711009 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 121, value 533. -/
theorem cell16_meet : iter 121 300193967890 = iter 121 2701745711009 := by
  decide +kernel
/-- Cell 17 at j = 3976: u = 224419 + 3976*262144 = 1042508963, B = 600485162770, arrivals 163/144. -/
theorem cell17_arrivals :
    iter 163 600485162770 = 1 ∧ iter 144 5404366464929 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 600485162770 ↔ P 5404366464929 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 600485162770 ≠ iter k 5404366464929 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3976: u = 93347 + 3976*524288 = 2084662435, B = 1200765562642, arrivals 248/145. -/
theorem cell18_arrivals :
    iter 248 1200765562642 = 1 ∧ iter 145 10806890063777 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1200765562642 ↔ P 10806890063777 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1200765562642 ≠ iter k 10806890063777 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3976: u = 409824419 + 3976*452984832 = 1801477516451, B = 1037651049475858, arrivals 226/299. -/
theorem cell28_arrivals :
    iter 226 1037651049475858 = 1 ∧ iter 299 9338859445282721 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1037651049475858 ↔ P 9338859445282721 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1037651049475858 ≠ iter k 9338859445282721 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 3976: [4, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 73296658 ≠ iter k 659669921 ∧
    iter k 600485162770 ≠ iter k 5404366464929 ∧
    iter k 1200765562642 ≠ iter k 10806890063777 ∧
    iter k 1037651049475858 ≠ iter k 9338859445282721 :=
  ⟨cell4_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3976
