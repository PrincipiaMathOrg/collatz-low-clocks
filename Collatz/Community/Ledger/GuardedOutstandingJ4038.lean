set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4038.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4038, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4038 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4038.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4038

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










/-- Cell 0 at j = 4038: u = 0 + 4038*2 = 8076, B = 4651858, arrivals 73/146. -/
theorem cell0_arrivals :
    iter 73 4651858 = 1 ∧ iter 146 41866721 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4651858 ↔ P 41866721 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4651858 ≠ iter k 41866721 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4038: u = 1 + 4038*4 = 16153, B = 9304210, arrivals 166/109. -/
theorem cell1_arrivals :
    iter 166 9304210 = 1 ∧ iter 109 83737889 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9304210 ↔ P 83737889 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9304210 ≠ iter k 83737889 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4038: u = 7 + 4038*8 = 32311, B = 18611218, arrivals 129/129. -/
theorem cell2_arrivals :
    iter 129 18611218 = 1 ∧ iter 129 167500961 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18611218 ↔ P 167500961 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 83, value 5690. -/
theorem cell2_meet : iter 83 18611218 = iter 83 167500961 := by
  decide +kernel
/-- Cell 3 at j = 4038: u = 11 + 4038*16 = 64619, B = 37220626, arrivals 111/176. -/
theorem cell3_arrivals :
    iter 111 37220626 = 1 ∧ iter 176 334985633 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37220626 ↔ P 334985633 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37220626 ≠ iter k 334985633 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4038: u = 19 + 4038*32 = 129235, B = 74439442, arrivals 112/112. -/
theorem cell4_arrivals :
    iter 112 74439442 = 1 ∧ iter 112 669954977 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74439442 ↔ P 669954977 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 54, value 3503. -/
theorem cell4_meet : iter 54 74439442 = iter 54 669954977 := by
  decide +kernel
/-- Cell 5 at j = 4038: u = 3 + 4038*64 = 258435, B = 148858642, arrivals 124/124. -/
theorem cell5_arrivals :
    iter 124 148858642 = 1 ∧ iter 124 1339727777 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148858642 ↔ P 1339727777 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 33, value 745976. -/
theorem cell5_meet : iter 33 148858642 = iter 33 1339727777 := by
  decide +kernel
/-- Cell 6 at j = 4038: u = 99 + 4038*128 = 516963, B = 297770770, arrivals 141/198. -/
theorem cell6_arrivals :
    iter 141 297770770 = 1 ∧ iter 198 2679936929 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297770770 ↔ P 2679936929 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 297770770 ≠ iter k 2679936929 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4038: u = 35 + 4038*256 = 1033763, B = 595447570, arrivals 115/115. -/
theorem cell7_arrivals :
    iter 115 595447570 = 1 ∧ iter 115 5359028129 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 595447570 ↔ P 5359028129 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 32, value 663104. -/
theorem cell7_meet : iter 32 595447570 = iter 32 5359028129 := by
  decide +kernel
/-- Cell 8 at j = 4038: u = 419 + 4038*512 = 2067875, B = 1191096082, arrivals 257/116. -/
theorem cell8_arrivals :
    iter 257 1191096082 = 1 ∧ iter 116 10719864737 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1191096082 ↔ P 10719864737 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1191096082 ≠ iter k 10719864737 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4038: u = 675 + 4038*1024 = 4135587, B = 2382098194, arrivals 220/220. -/
theorem cell9_arrivals :
    iter 220 2382098194 = 1 ∧ iter 220 21438883745 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2382098194 ↔ P 21438883745 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 58, value 5104802. -/
theorem cell9_meet : iter 58 2382098194 = iter 58 21438883745 := by
  decide +kernel
/-- Cell 10 at j = 4038: u = 163 + 4038*2048 = 8269987, B = 4763512594, arrivals 129/118. -/
theorem cell10_arrivals :
    iter 129 4763512594 = 1 ∧ iter 118 42871613345 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4763512594 ↔ P 42871613345 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4763512594 ≠ iter k 42871613345 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4038: u = 1187 + 4038*4096 = 16540835, B = 9527521042, arrivals 176/198. -/
theorem cell11_arrivals :
    iter 176 9527521042 = 1 ∧ iter 198 85747689377 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9527521042 ↔ P 85747689377 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 197, value 2. -/
theorem cell11_meet : iter 197 9527521042 = iter 197 85747689377 := by
  decide +kernel
/-- Cell 12 at j = 4038: u = 7331 + 4038*8192 = 33086627, B = 19057897234, arrivals 120/185. -/
theorem cell12_arrivals :
    iter 120 19057897234 = 1 ∧ iter 185 171521075105 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19057897234 ↔ P 171521075105 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19057897234 ≠ iter k 171521075105 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4038: u = 3235 + 4038*16384 = 66161827, B = 38109212434, arrivals 205/205. -/
theorem cell13_arrivals :
    iter 205 38109212434 = 1 ∧ iter 205 342982911905 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38109212434 ↔ P 342982911905 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 199, value 20. -/
theorem cell13_meet : iter 199 38109212434 = iter 199 342982911905 := by
  decide +kernel
/-- Cell 14 at j = 4038: u = 11427 + 4038*32768 = 132328611, B = 76221280018, arrivals 206/206. -/
theorem cell14_arrivals :
    iter 206 76221280018 = 1 ∧ iter 206 685991520161 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76221280018 ↔ P 685991520161 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 95, value 153479. -/
theorem cell14_meet : iter 95 76221280018 = iter 95 685991520161 := by
  decide +kernel
/-- Cell 16 at j = 4038: u = 27811 + 4038*131072 = 529296547, B = 304874811154, arrivals 208/208. -/
theorem cell16_arrivals :
    iter 208 304874811154 = 1 ∧ iter 208 2743873300385 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304874811154 ↔ P 2743873300385 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 78, value 4088000. -/
theorem cell16_meet : iter 78 304874811154 = iter 78 2743873300385 := by
  decide +kernel
/-- Cell 17 at j = 4038: u = 224419 + 4038*262144 = 1058761891, B = 609846849298, arrivals 152/274. -/
theorem cell17_arrivals :
    iter 152 609846849298 = 1 ∧ iter 274 5488621643681 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 609846849298 ↔ P 5488621643681 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 273, value 2. -/
theorem cell17_meet : iter 273 609846849298 = iter 273 5488621643681 := by
  decide +kernel
/-- Cell 18 at j = 4038: u = 93347 + 4038*524288 = 2117168291, B = 1219488935698, arrivals 164/267. -/
theorem cell18_arrivals :
    iter 164 1219488935698 = 1 ∧ iter 267 10975400421281 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1219488935698 ↔ P 10975400421281 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1219488935698 ≠ iter k 10975400421281 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4038: u = 409824419 + 4038*452984832 = 1829562576035, B = 1053828043796242, arrivals 294/486. -/
theorem cell28_arrivals :
    iter 294 1053828043796242 = 1 ∧ iter 486 9484452394166177 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1053828043796242 ↔ P 9484452394166177 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 485, value 2. -/
theorem cell28_meet : iter 485 1053828043796242 = iter 485 9484452394166177 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 4038: [0, 1, 3, 6, 8, 10, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4651858 ≠ iter k 41866721 ∧
    iter k 9304210 ≠ iter k 83737889 ∧
    iter k 37220626 ≠ iter k 334985633 ∧
    iter k 297770770 ≠ iter k 2679936929 ∧
    iter k 1191096082 ≠ iter k 10719864737 ∧
    iter k 4763512594 ≠ iter k 42871613345 ∧
    iter k 19057897234 ≠ iter k 171521075105 ∧
    iter k 1219488935698 ≠ iter k 10975400421281 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4038
