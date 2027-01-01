set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 600.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 600, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 600 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 600.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ600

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










/-- Cell 0 at j = 600: u = 0 + 600*2 = 1200, B = 691282, arrivals 129/129. -/
theorem cell0_arrivals :
    iter 129 691282 = 1 ∧ iter 129 6221537 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 691282 ↔ P 6221537 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 53, value 587. -/
theorem cell0_meet : iter 53 691282 = iter 53 6221537 := by
  decide +kernel
/-- Cell 1 at j = 600: u = 1 + 600*4 = 2401, B = 1383058, arrivals 176/130. -/
theorem cell1_arrivals :
    iter 176 1383058 = 1 ∧ iter 130 12447521 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1383058 ↔ P 12447521 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 175, value 2. -/
theorem cell1_meet : iter 175 1383058 = iter 175 12447521 := by
  decide +kernel
/-- Cell 2 at j = 600: u = 7 + 600*8 = 4807, B = 2768914, arrivals 107/107. -/
theorem cell2_arrivals :
    iter 107 2768914 = 1 ∧ iter 107 24920225 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2768914 ↔ P 24920225 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 74, value 5348. -/
theorem cell2_meet : iter 74 2768914 = iter 74 24920225 := by
  decide +kernel
/-- Cell 3 at j = 600: u = 11 + 600*16 = 9611, B = 5536018, arrivals 132/281. -/
theorem cell3_arrivals :
    iter 132 5536018 = 1 ∧ iter 281 49824161 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5536018 ↔ P 49824161 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5536018 ≠ iter k 49824161 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 600: u = 19 + 600*32 = 19219, B = 11070226, arrivals 152/133. -/
theorem cell4_arrivals :
    iter 152 11070226 = 1 ∧ iter 133 99632033 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11070226 ↔ P 99632033 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 11070226 ≠ iter k 99632033 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 600: u = 3 + 600*64 = 38403, B = 22120210, arrivals 110/110. -/
theorem cell5_arrivals :
    iter 110 22120210 = 1 ∧ iter 110 199081889 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22120210 ↔ P 199081889 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 30, value 7981274. -/
theorem cell5_meet : iter 30 22120210 = iter 30 199081889 := by
  decide +kernel
/-- Cell 6 at j = 600: u = 99 + 600*128 = 76899, B = 44293906, arrivals 62/89. -/
theorem cell6_arrivals :
    iter 62 44293906 = 1 ∧ iter 89 398645153 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44293906 ↔ P 398645153 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 44293906 ≠ iter k 398645153 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 600: u = 35 + 600*256 = 153635, B = 88493842, arrivals 128/128. -/
theorem cell7_arrivals :
    iter 128 88493842 = 1 ∧ iter 128 796444577 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88493842 ↔ P 796444577 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 8859377. -/
theorem cell7_meet : iter 16 88493842 = iter 16 796444577 := by
  decide +kernel
/-- Cell 8 at j = 600: u = 419 + 600*512 = 307619, B = 177188626, arrivals 113/113. -/
theorem cell8_arrivals :
    iter 113 177188626 = 1 ∧ iter 113 1594697633 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177188626 ↔ P 1594697633 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 13304153. -/
theorem cell8_meet : iter 18 177188626 = iter 18 1594697633 := by
  decide +kernel
/-- Cell 9 at j = 600: u = 675 + 600*1024 = 615075, B = 354283282, arrivals 92/92. -/
theorem cell9_arrivals :
    iter 92 354283282 = 1 ∧ iter 92 3188549537 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 354283282 ↔ P 3188549537 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 69, value 10010. -/
theorem cell9_meet : iter 69 354283282 = iter 69 3188549537 := by
  decide +kernel
/-- Cell 10 at j = 600: u = 163 + 600*2048 = 1228963, B = 707882770, arrivals 66/131. -/
theorem cell10_arrivals :
    iter 66 707882770 = 1 ∧ iter 131 6370944929 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 707882770 ↔ P 6370944929 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 707882770 ≠ iter k 6370944929 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 600: u = 1187 + 600*4096 = 2458787, B = 1416261394, arrivals 178/178. -/
theorem cell11_arrivals :
    iter 178 1416261394 = 1 ∧ iter 178 12746352545 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1416261394 ↔ P 12746352545 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 36, value 2661491. -/
theorem cell11_meet : iter 36 1416261394 = iter 36 12746352545 := by
  decide +kernel
/-- Cell 12 at j = 600: u = 7331 + 600*8192 = 4922531, B = 2835377938, arrivals 179/117. -/
theorem cell12_arrivals :
    iter 179 2835377938 = 1 ∧ iter 117 25518401441 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2835377938 ↔ P 25518401441 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 178, value 2. -/
theorem cell12_meet : iter 178 2835377938 = iter 178 25518401441 := by
  decide +kernel
/-- Cell 13 at j = 600: u = 3235 + 600*16384 = 9833635, B = 5664173842, arrivals 180/207. -/
theorem cell13_arrivals :
    iter 180 5664173842 = 1 ∧ iter 207 50977564577 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5664173842 ↔ P 50977564577 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5664173842 ≠ iter k 50977564577 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 600: u = 11427 + 600*32768 = 19672227, B = 11331202834, arrivals 189/189. -/
theorem cell14_arrivals :
    iter 189 11331202834 = 1 ∧ iter 189 101980825505 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11331202834 ↔ P 101980825505 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 34, value 9464006. -/
theorem cell14_meet : iter 34 11331202834 = iter 34 101980825505 := by
  decide +kernel
/-- Cell 16 at j = 600: u = 27811 + 600*131072 = 78671011, B = 45314502418, arrivals 183/183. -/
theorem cell16_arrivals :
    iter 183 45314502418 = 1 ∧ iter 183 407830521761 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45314502418 ↔ P 407830521761 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 52, value 25575851. -/
theorem cell16_meet : iter 52 45314502418 = iter 52 407830521761 := by
  decide +kernel
/-- Cell 17 at j = 600: u = 224419 + 600*262144 = 157510819, B = 90726231826, arrivals 192/154. -/
theorem cell17_arrivals :
    iter 192 90726231826 = 1 ∧ iter 154 816536086433 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90726231826 ↔ P 816536086433 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 191, value 2. -/
theorem cell17_meet : iter 191 90726231826 = iter 191 816536086433 := by
  decide +kernel
/-- Cell 18 at j = 600: u = 93347 + 600*524288 = 314666147, B = 181247700754, arrivals 185/185. -/
theorem cell18_arrivals :
    iter 185 181247700754 = 1 ∧ iter 185 1631229306785 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181247700754 ↔ P 1631229306785 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 45, value 17961716. -/
theorem cell18_meet : iter 45 181247700754 = iter 45 1631229306785 := by
  decide +kernel
/-- Cell 28 at j = 600: u = 409824419 + 600*452984832 = 272200723619, B = 156787616804626, arrivals 526/190. -/
theorem cell28_arrivals :
    iter 526 156787616804626 = 1 ∧ iter 190 1411088551241633 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156787616804626 ↔ P 1411088551241633 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 525, value 2. -/
theorem cell28_meet : iter 525 156787616804626 = iter 525 1411088551241633 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 600: [3, 4, 6, 10, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5536018 ≠ iter k 49824161 ∧
    iter k 11070226 ≠ iter k 99632033 ∧
    iter k 44293906 ≠ iter k 398645153 ∧
    iter k 707882770 ≠ iter k 6370944929 ∧
    iter k 5664173842 ≠ iter k 50977564577 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ600
