set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 949.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 949, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 949 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 949.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ949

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










/-- Cell 0 at j = 949: u = 0 + 949*2 = 1898, B = 1093330, arrivals 63/98. -/
theorem cell0_arrivals :
    iter 63 1093330 = 1 ∧ iter 98 9839969 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1093330 ↔ P 9839969 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1093330 ≠ iter k 9839969 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 949: u = 1 + 949*4 = 3797, B = 2187154, arrivals 137/64. -/
theorem cell1_arrivals :
    iter 137 2187154 = 1 ∧ iter 64 19684385 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2187154 ↔ P 19684385 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2187154 ≠ iter k 19684385 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 949: u = 7 + 949*8 = 7599, B = 4377106, arrivals 203/203. -/
theorem cell2_arrivals :
    iter 203 4377106 = 1 ∧ iter 203 39393953 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4377106 ↔ P 39393953 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 77, value 85574. -/
theorem cell2_meet : iter 77 4377106 = iter 77 39393953 := by
  decide +kernel
/-- Cell 3 at j = 949: u = 11 + 949*16 = 15195, B = 8752402, arrivals 120/120. -/
theorem cell3_arrivals :
    iter 120 8752402 = 1 ∧ iter 120 78771617 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8752402 ↔ P 78771617 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 25, value 1247600. -/
theorem cell3_meet : iter 25 8752402 = iter 25 78771617 := by
  decide +kernel
/-- Cell 4 at j = 949: u = 19 + 949*32 = 30387, B = 17502994, arrivals 116/132. -/
theorem cell4_arrivals :
    iter 116 17502994 = 1 ∧ iter 132 157526945 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17502994 ↔ P 157526945 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 131, value 2. -/
theorem cell4_meet : iter 131 17502994 = iter 131 157526945 := by
  decide +kernel
/-- Cell 5 at j = 949: u = 3 + 949*64 = 60739, B = 34985746, arrivals 149/141. -/
theorem cell5_arrivals :
    iter 149 34985746 = 1 ∧ iter 141 314871713 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34985746 ↔ P 314871713 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 148, value 2. -/
theorem cell5_meet : iter 148 34985746 = iter 148 314871713 := by
  decide +kernel
/-- Cell 6 at j = 949: u = 99 + 949*128 = 121571, B = 70024978, arrivals 118/115. -/
theorem cell6_arrivals :
    iter 118 70024978 = 1 ∧ iter 115 630224801 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70024978 ↔ P 630224801 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 70024978 ≠ iter k 630224801 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 949: u = 35 + 949*256 = 242979, B = 139955986, arrivals 119/143. -/
theorem cell7_arrivals :
    iter 119 139955986 = 1 ∧ iter 143 1259603873 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139955986 ↔ P 1259603873 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 142, value 2. -/
theorem cell7_meet : iter 142 139955986 = iter 142 1259603873 := by
  decide +kernel
/-- Cell 8 at j = 949: u = 419 + 949*512 = 486307, B = 280112914, arrivals 120/120. -/
theorem cell8_arrivals :
    iter 120 280112914 = 1 ∧ iter 120 2521016225 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280112914 ↔ P 2521016225 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 28, value 134758019. -/
theorem cell8_meet : iter 28 280112914 = iter 28 2521016225 := by
  decide +kernel
/-- Cell 9 at j = 949: u = 675 + 949*1024 = 972451, B = 560131858, arrivals 164/164. -/
theorem cell9_arrivals :
    iter 164 560131858 = 1 ∧ iter 164 5041186721 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 560131858 ↔ P 5041186721 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 17742935. -/
theorem cell9_meet : iter 24 560131858 = iter 24 5041186721 := by
  decide +kernel
/-- Cell 10 at j = 949: u = 163 + 949*2048 = 1943715, B = 1119579922, arrivals 108/108. -/
theorem cell10_arrivals :
    iter 108 1119579922 = 1 ∧ iter 108 10076219297 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1119579922 ↔ P 10076219297 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 55, value 236963. -/
theorem cell10_meet : iter 55 1119579922 = iter 55 10076219297 := by
  decide +kernel
/-- Cell 11 at j = 949: u = 1187 + 949*4096 = 3888291, B = 2239655698, arrivals 166/166. -/
theorem cell11_arrivals :
    iter 166 2239655698 = 1 ∧ iter 166 20156901281 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2239655698 ↔ P 20156901281 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 40, value 7102424. -/
theorem cell11_meet : iter 40 2239655698 = iter 40 20156901281 := by
  decide +kernel
/-- Cell 12 at j = 949: u = 7331 + 949*8192 = 7781539, B = 4482166546, arrivals 110/213. -/
theorem cell12_arrivals :
    iter 110 4482166546 = 1 ∧ iter 213 40339498913 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4482166546 ↔ P 40339498913 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4482166546 ≠ iter k 40339498913 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 949: u = 3235 + 949*16384 = 15551651, B = 8957751058, arrivals 125/125. -/
theorem cell13_arrivals :
    iter 125 8957751058 = 1 ∧ iter 125 80619759521 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8957751058 ↔ P 80619759521 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 97, value 13529. -/
theorem cell13_meet : iter 97 8957751058 = iter 97 80619759521 := by
  decide +kernel
/-- Cell 14 at j = 949: u = 11427 + 949*32768 = 31108259, B = 17918357266, arrivals 104/104. -/
theorem cell14_arrivals :
    iter 104 17918357266 = 1 ∧ iter 104 161265215393 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17918357266 ↔ P 161265215393 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 57, value 105347. -/
theorem cell14_meet : iter 57 17918357266 = iter 57 161265215393 := by
  decide +kernel
/-- Cell 16 at j = 949: u = 27811 + 949*131072 = 124415139, B = 71663120146, arrivals 171/209. -/
theorem cell16_arrivals :
    iter 171 71663120146 = 1 ∧ iter 209 644968081313 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71663120146 ↔ P 644968081313 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 208, value 2. -/
theorem cell16_meet : iter 208 71663120146 = iter 208 644968081313 := by
  decide +kernel
/-- Cell 17 at j = 949: u = 224419 + 949*262144 = 248999075, B = 143423467282, arrivals 129/145. -/
theorem cell17_arrivals :
    iter 129 143423467282 = 1 ∧ iter 145 1290811205537 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143423467282 ↔ P 1290811205537 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 144, value 2. -/
theorem cell17_meet : iter 144 143423467282 = iter 144 1290811205537 := by
  decide +kernel
/-- Cell 18 at j = 949: u = 93347 + 949*524288 = 497642659, B = 286642171666, arrivals 154/165. -/
theorem cell18_arrivals :
    iter 154 286642171666 = 1 ∧ iter 165 2579779544993 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286642171666 ↔ P 2579779544993 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 286642171666 ≠ iter k 2579779544993 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 949: u = 409824419 + 949*452984832 = 430292429987, B = 247848439672594, arrivals 224/243. -/
theorem cell28_arrivals :
    iter 224 247848439672594 = 1 ∧ iter 243 2230635957053345 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247848439672594 ↔ P 2230635957053345 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 247848439672594 ≠ iter k 2230635957053345 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 949: [0, 1, 6, 12, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1093330 ≠ iter k 9839969 ∧
    iter k 2187154 ≠ iter k 19684385 ∧
    iter k 70024978 ≠ iter k 630224801 ∧
    iter k 4482166546 ≠ iter k 40339498913 ∧
    iter k 286642171666 ≠ iter k 2579779544993 ∧
    iter k 247848439672594 ≠ iter k 2230635957053345 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell6_never_meet k, cell12_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ949
