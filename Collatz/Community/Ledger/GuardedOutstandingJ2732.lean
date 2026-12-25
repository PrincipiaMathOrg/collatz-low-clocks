set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2732.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2732, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2732 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2732.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2732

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










/-- Cell 0 at j = 2732: u = 0 + 2732*2 = 5464, B = 3147346, arrivals 71/169. -/
theorem cell0_arrivals :
    iter 71 3147346 = 1 ∧ iter 169 28326113 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3147346 ↔ P 28326113 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 168, value 2. -/
theorem cell0_meet : iter 168 3147346 = iter 168 28326113 := by
  decide +kernel
/-- Cell 1 at j = 2732: u = 1 + 2732*4 = 10929, B = 6295186, arrivals 72/91. -/
theorem cell1_arrivals :
    iter 72 6295186 = 1 ∧ iter 91 56656673 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6295186 ↔ P 56656673 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6295186 ≠ iter k 56656673 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2732: u = 7 + 2732*8 = 21863, B = 12593170, arrivals 73/233. -/
theorem cell2_arrivals :
    iter 73 12593170 = 1 ∧ iter 233 113338529 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12593170 ↔ P 113338529 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 232, value 2. -/
theorem cell2_meet : iter 232 12593170 = iter 232 113338529 := by
  decide +kernel
/-- Cell 3 at j = 2732: u = 11 + 2732*16 = 43723, B = 25184530, arrivals 93/123. -/
theorem cell3_arrivals :
    iter 93 25184530 = 1 ∧ iter 123 226660769 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25184530 ↔ P 226660769 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 122, value 2. -/
theorem cell3_meet : iter 122 25184530 = iter 122 226660769 := by
  decide +kernel
/-- Cell 4 at j = 2732: u = 19 + 2732*32 = 87443, B = 50367250, arrivals 113/113. -/
theorem cell4_arrivals :
    iter 113 50367250 = 1 ∧ iter 113 453305249 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50367250 ↔ P 453305249 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 25, value 797726. -/
theorem cell4_meet : iter 25 50367250 = iter 25 453305249 := by
  decide +kernel
/-- Cell 5 at j = 2732: u = 3 + 2732*64 = 174851, B = 100714258, arrivals 174/95. -/
theorem cell5_arrivals :
    iter 174 100714258 = 1 ∧ iter 95 906428321 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100714258 ↔ P 906428321 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 100714258 ≠ iter k 906428321 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2732: u = 99 + 2732*128 = 349795, B = 201482002, arrivals 153/237. -/
theorem cell6_arrivals :
    iter 153 201482002 = 1 ∧ iter 237 1813338017 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201482002 ↔ P 1813338017 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 236, value 2. -/
theorem cell6_meet : iter 236 201482002 = iter 236 1813338017 := by
  decide +kernel
/-- Cell 7 at j = 2732: u = 35 + 2732*256 = 699427, B = 402870034, arrivals 200/200. -/
theorem cell7_arrivals :
    iter 200 402870034 = 1 ∧ iter 200 3625830305 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 402870034 ↔ P 3625830305 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 40332494. -/
theorem cell7_meet : iter 16 402870034 = iter 16 3625830305 := by
  decide +kernel
/-- Cell 8 at j = 2732: u = 419 + 2732*512 = 1399203, B = 805941010, arrivals 182/79. -/
theorem cell8_arrivals :
    iter 182 805941010 = 1 ∧ iter 79 7253469089 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 805941010 ↔ P 7253469089 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 805941010 ≠ iter k 7253469089 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2732: u = 675 + 2732*1024 = 2798243, B = 1611788050, arrivals 210/129. -/
theorem cell9_arrivals :
    iter 210 1611788050 = 1 ∧ iter 129 14506092449 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1611788050 ↔ P 14506092449 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1611788050 ≠ iter k 14506092449 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2732: u = 163 + 2732*2048 = 5595299, B = 3222892306, arrivals 100/165. -/
theorem cell10_arrivals :
    iter 100 3222892306 = 1 ∧ iter 165 29006030753 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3222892306 ↔ P 29006030753 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3222892306 ≠ iter k 29006030753 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2732: u = 1187 + 2732*4096 = 11191459, B = 6446280466, arrivals 166/166. -/
theorem cell11_arrivals :
    iter 166 6446280466 = 1 ∧ iter 166 58016524193 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6446280466 ↔ P 58016524193 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 60, value 3453572. -/
theorem cell11_meet : iter 60 6446280466 = iter 60 58016524193 := by
  decide +kernel
/-- Cell 12 at j = 2732: u = 7331 + 2732*8192 = 22387875, B = 12895416082, arrivals 243/265. -/
theorem cell12_arrivals :
    iter 243 12895416082 = 1 ∧ iter 265 116058744737 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12895416082 ↔ P 116058744737 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 264, value 2. -/
theorem cell12_meet : iter 264 12895416082 = iter 264 116058744737 := by
  decide +kernel
/-- Cell 13 at j = 2732: u = 3235 + 2732*16384 = 44764323, B = 25784250130, arrivals 168/187. -/
theorem cell13_arrivals :
    iter 168 25784250130 = 1 ∧ iter 187 232058251169 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25784250130 ↔ P 232058251169 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25784250130 ≠ iter k 232058251169 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2732: u = 11427 + 2732*32768 = 89533603, B = 51571355410, arrivals 161/134. -/
theorem cell14_arrivals :
    iter 161 51571355410 = 1 ∧ iter 134 464142198689 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51571355410 ↔ P 464142198689 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 51571355410 ≠ iter k 464142198689 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2732: u = 27811 + 2732*131072 = 358116515, B = 206275112722, arrivals 209/190. -/
theorem cell16_arrivals :
    iter 209 206275112722 = 1 ∧ iter 190 1856476014497 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206275112722 ↔ P 1856476014497 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 206275112722 ≠ iter k 1856476014497 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2732: u = 224419 + 2732*262144 = 716401827, B = 412647452434, arrivals 164/218. -/
theorem cell17_arrivals :
    iter 164 412647452434 = 1 ∧ iter 218 3713827071905 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 412647452434 ↔ P 3713827071905 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 217, value 2. -/
theorem cell17_meet : iter 217 412647452434 = iter 217 3713827071905 := by
  decide +kernel
/-- Cell 18 at j = 2732: u = 93347 + 2732*524288 = 1432448163, B = 825090141970, arrivals 192/360. -/
theorem cell18_arrivals :
    iter 192 825090141970 = 1 ∧ iter 360 7425811277729 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 825090141970 ↔ P 7425811277729 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 359, value 2. -/
theorem cell18_meet : iter 359 825090141970 = iter 359 7425811277729 := by
  decide +kernel
/-- Cell 28 at j = 2732: u = 409824419 + 2732*452984832 = 1237964385443, B = 713067486015250, arrivals 170/338. -/
theorem cell28_arrivals :
    iter 170 713067486015250 = 1 ∧ iter 338 6417607374137249 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 713067486015250 ↔ P 6417607374137249 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 337, value 2. -/
theorem cell28_meet : iter 337 713067486015250 = iter 337 6417607374137249 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2732: [1, 5, 8, 9, 10, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6295186 ≠ iter k 56656673 ∧
    iter k 100714258 ≠ iter k 906428321 ∧
    iter k 805941010 ≠ iter k 7253469089 ∧
    iter k 1611788050 ≠ iter k 14506092449 ∧
    iter k 3222892306 ≠ iter k 29006030753 ∧
    iter k 25784250130 ≠ iter k 232058251169 ∧
    iter k 51571355410 ≠ iter k 464142198689 ∧
    iter k 206275112722 ≠ iter k 1856476014497 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2732
