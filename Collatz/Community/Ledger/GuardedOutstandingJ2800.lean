set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2800.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2800, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2800 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2800.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2800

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










/-- Cell 0 at j = 2800: u = 0 + 2800*2 = 5600, B = 3225682, arrivals 55/128. -/
theorem cell0_arrivals :
    iter 55 3225682 = 1 ∧ iter 128 29031137 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3225682 ↔ P 29031137 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3225682 ≠ iter k 29031137 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2800: u = 1 + 2800*4 = 11201, B = 6451858, arrivals 56/156. -/
theorem cell1_arrivals :
    iter 56 6451858 = 1 ∧ iter 156 58066721 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6451858 ↔ P 58066721 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 155, value 2. -/
theorem cell1_meet : iter 155 6451858 = iter 155 58066721 := by
  decide +kernel
/-- Cell 2 at j = 2800: u = 7 + 2800*8 = 22407, B = 12906514, arrivals 92/92. -/
theorem cell2_arrivals :
    iter 92 12906514 = 1 ∧ iter 92 116158625 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12906514 ↔ P 116158625 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 71, value 821. -/
theorem cell2_meet : iter 71 12906514 = iter 71 116158625 := by
  decide +kernel
/-- Cell 3 at j = 2800: u = 11 + 2800*16 = 44811, B = 25811218, arrivals 131/166. -/
theorem cell3_arrivals :
    iter 131 25811218 = 1 ∧ iter 166 232300961 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25811218 ↔ P 232300961 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25811218 ≠ iter k 232300961 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2800: u = 19 + 2800*32 = 89619, B = 51620626, arrivals 132/105. -/
theorem cell4_arrivals :
    iter 132 51620626 = 1 ∧ iter 105 464585633 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51620626 ↔ P 464585633 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 51620626 ≠ iter k 464585633 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2800: u = 3 + 2800*64 = 179203, B = 103221010, arrivals 95/133. -/
theorem cell5_arrivals :
    iter 95 103221010 = 1 ∧ iter 133 928989089 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103221010 ↔ P 928989089 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 132, value 2. -/
theorem cell5_meet : iter 132 103221010 = iter 132 928989089 := by
  decide +kernel
/-- Cell 6 at j = 2800: u = 99 + 2800*128 = 358499, B = 206495506, arrivals 134/207. -/
theorem cell6_arrivals :
    iter 134 206495506 = 1 ∧ iter 207 1858459553 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206495506 ↔ P 1858459553 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 206495506 ≠ iter k 1858459553 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2800: u = 35 + 2800*256 = 716835, B = 412897042, arrivals 135/135. -/
theorem cell7_arrivals :
    iter 135 412897042 = 1 ∧ iter 135 3716073377 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 412897042 ↔ P 3716073377 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 41336327. -/
theorem cell7_meet : iter 16 412897042 = iter 16 3716073377 := by
  decide +kernel
/-- Cell 8 at j = 2800: u = 419 + 2800*512 = 1434019, B = 825995026, arrivals 98/98. -/
theorem cell8_arrivals :
    iter 98 825995026 = 1 ∧ iter 98 7433955233 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 825995026 ↔ P 7433955233 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 62019578. -/
theorem cell8_meet : iter 18 825995026 = iter 18 7433955233 := by
  decide +kernel
/-- Cell 9 at j = 2800: u = 675 + 2800*1024 = 2867875, B = 1651896082, arrivals 91/91. -/
theorem cell9_arrivals :
    iter 91 1651896082 = 1 ∧ iter 91 14867064737 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1651896082 ↔ P 14867064737 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 13081511. -/
theorem cell9_meet : iter 26 1651896082 = iter 26 14867064737 := by
  decide +kernel
/-- Cell 10 at j = 2800: u = 163 + 2800*2048 = 5734563, B = 3303108370, arrivals 138/184. -/
theorem cell10_arrivals :
    iter 138 3303108370 = 1 ∧ iter 184 29727975329 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3303108370 ↔ P 29727975329 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 183, value 2. -/
theorem cell10_meet : iter 183 3303108370 = iter 183 29727975329 := by
  decide +kernel
/-- Cell 11 at j = 2800: u = 1187 + 2800*4096 = 11469987, B = 6606712594, arrivals 93/166. -/
theorem cell11_arrivals :
    iter 93 6606712594 = 1 ∧ iter 166 59460413345 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6606712594 ↔ P 59460413345 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6606712594 ≠ iter k 59460413345 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2800: u = 7331 + 2800*8192 = 22944931, B = 13216280338, arrivals 102/148. -/
theorem cell12_arrivals :
    iter 102 13216280338 = 1 ∧ iter 148 118946523041 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13216280338 ↔ P 118946523041 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 147, value 2. -/
theorem cell12_meet : iter 147 13216280338 = iter 147 118946523041 := by
  decide +kernel
/-- Cell 13 at j = 2800: u = 3235 + 2800*16384 = 45878435, B = 26425978642, arrivals 168/168. -/
theorem cell13_arrivals :
    iter 168 26425978642 = 1 ∧ iter 168 237833807777 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26425978642 ↔ P 237833807777 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 103, value 50510. -/
theorem cell13_meet : iter 103 26425978642 = iter 103 237833807777 := by
  decide +kernel
/-- Cell 14 at j = 2800: u = 11427 + 2800*32768 = 91761827, B = 52854812434, arrivals 131/104. -/
theorem cell14_arrivals :
    iter 131 52854812434 = 1 ∧ iter 104 475693311905 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52854812434 ↔ P 475693311905 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 52854812434 ≠ iter k 475693311905 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2800: u = 27811 + 2800*131072 = 367029411, B = 211408940818, arrivals 106/133. -/
theorem cell16_arrivals :
    iter 106 211408940818 = 1 ∧ iter 133 1902680467361 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211408940818 ↔ P 1902680467361 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 211408940818 ≠ iter k 1902680467361 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2800: u = 224419 + 2800*262144 = 734227619, B = 422915108626, arrivals 107/180. -/
theorem cell17_arrivals :
    iter 107 422915108626 = 1 ∧ iter 180 3806235977633 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 422915108626 ↔ P 3806235977633 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 422915108626 ≠ iter k 3806235977633 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2800: u = 93347 + 2800*524288 = 1468099747, B = 845625454354, arrivals 108/173. -/
theorem cell18_arrivals :
    iter 108 845625454354 = 1 ∧ iter 173 7610629089185 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 845625454354 ↔ P 7610629089185 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 845625454354 ≠ iter k 7610629089185 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2800: u = 409824419 + 2800*452984832 = 1268767354019, B = 730809995915026, arrivals 216/216. -/
theorem cell28_arrivals :
    iter 216 730809995915026 = 1 ∧ iter 216 6577289963235233 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 730809995915026 ↔ P 6577289963235233 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 70, value 3441170477. -/
theorem cell28_meet : iter 70 730809995915026 = iter 70 6577289963235233 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2800: [0, 3, 4, 6, 11, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3225682 ≠ iter k 29031137 ∧
    iter k 25811218 ≠ iter k 232300961 ∧
    iter k 51620626 ≠ iter k 464585633 ∧
    iter k 206495506 ≠ iter k 1858459553 ∧
    iter k 6606712594 ≠ iter k 59460413345 ∧
    iter k 52854812434 ≠ iter k 475693311905 ∧
    iter k 211408940818 ≠ iter k 1902680467361 ∧
    iter k 422915108626 ≠ iter k 3806235977633 ∧
    iter k 845625454354 ≠ iter k 7610629089185 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2800
