set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 282.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 282, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 282 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 282.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ282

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










/-- Cell 0 at j = 282: u = 0 + 282*2 = 564, B = 324946, arrivals 139/147. -/
theorem cell0_arrivals :
    iter 139 324946 = 1 ∧ iter 147 2924513 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 324946 ↔ P 2924513 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 146, value 2. -/
theorem cell0_meet : iter 146 324946 = iter 146 2924513 := by
  decide +kernel
/-- Cell 1 at j = 282: u = 1 + 282*4 = 1129, B = 650386, arrivals 67/121. -/
theorem cell1_arrivals :
    iter 67 650386 = 1 ∧ iter 121 5853473 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 650386 ↔ P 5853473 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 120, value 2. -/
theorem cell1_meet : iter 120 650386 = iter 120 5853473 := by
  decide +kernel
/-- Cell 2 at j = 282: u = 7 + 282*8 = 2263, B = 1303570, arrivals 65/149. -/
theorem cell2_arrivals :
    iter 65 1303570 = 1 ∧ iter 149 11732129 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1303570 ↔ P 11732129 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 148, value 2. -/
theorem cell2_meet : iter 148 1303570 = iter 148 11732129 := by
  decide +kernel
/-- Cell 3 at j = 282: u = 11 + 282*16 = 4523, B = 2605330, arrivals 85/85. -/
theorem cell3_arrivals :
    iter 85 2605330 = 1 ∧ iter 85 23447969 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2605330 ↔ P 23447969 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 22, value 330110. -/
theorem cell3_meet : iter 22 2605330 = iter 22 23447969 := by
  decide +kernel
/-- Cell 4 at j = 282: u = 19 + 282*32 = 9043, B = 5208850, arrivals 86/162. -/
theorem cell4_arrivals :
    iter 86 5208850 = 1 ∧ iter 162 46879649 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5208850 ↔ P 46879649 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 161, value 2. -/
theorem cell4_meet : iter 161 5208850 = iter 161 46879649 := by
  decide +kernel
/-- Cell 5 at j = 282: u = 3 + 282*64 = 18051, B = 10397458, arrivals 106/144. -/
theorem cell5_arrivals :
    iter 106 10397458 = 1 ∧ iter 144 93577121 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10397458 ↔ P 93577121 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 143, value 2. -/
theorem cell5_meet : iter 143 10397458 = iter 143 93577121 := by
  decide +kernel
/-- Cell 6 at j = 282: u = 99 + 282*128 = 36195, B = 20848402, arrivals 210/164. -/
theorem cell6_arrivals :
    iter 210 20848402 = 1 ∧ iter 164 187635617 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20848402 ↔ P 187635617 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 209, value 2. -/
theorem cell6_meet : iter 209 20848402 = iter 209 187635617 := by
  decide +kernel
/-- Cell 7 at j = 282: u = 35 + 282*256 = 72227, B = 41602834, arrivals 108/89. -/
theorem cell7_arrivals :
    iter 108 41602834 = 1 ∧ iter 89 374425505 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41602834 ↔ P 374425505 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 41602834 ≠ iter k 374425505 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 282: u = 419 + 282*512 = 144803, B = 83406610, arrivals 166/315. -/
theorem cell8_arrivals :
    iter 166 83406610 = 1 ∧ iter 315 750659489 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83406610 ↔ P 750659489 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 83406610 ≠ iter k 750659489 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 282: u = 675 + 282*1024 = 289443, B = 166719250, arrivals 94/156. -/
theorem cell9_arrivals :
    iter 94 166719250 = 1 ∧ iter 156 1500473249 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166719250 ↔ P 1500473249 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 155, value 2. -/
theorem cell9_meet : iter 155 166719250 = iter 155 1500473249 := by
  decide +kernel
/-- Cell 10 at j = 282: u = 163 + 282*2048 = 577699, B = 332754706, arrivals 149/141. -/
theorem cell10_arrivals :
    iter 149 332754706 = 1 ∧ iter 141 2994792353 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 332754706 ↔ P 2994792353 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 148, value 2. -/
theorem cell10_meet : iter 148 332754706 = iter 148 2994792353 := by
  decide +kernel
/-- Cell 11 at j = 282: u = 1187 + 282*4096 = 1156259, B = 666005266, arrivals 77/215. -/
theorem cell11_arrivals :
    iter 77 666005266 = 1 ∧ iter 215 5994047393 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 666005266 ↔ P 5994047393 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 214, value 2. -/
theorem cell11_meet : iter 214 666005266 = iter 214 5994047393 := by
  decide +kernel
/-- Cell 12 at j = 282: u = 7331 + 282*8192 = 2317475, B = 1334865682, arrivals 78/235. -/
theorem cell12_arrivals :
    iter 78 1334865682 = 1 ∧ iter 235 12013791137 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1334865682 ↔ P 12013791137 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1334865682 ≠ iter k 12013791137 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 282: u = 3235 + 282*16384 = 4623523, B = 2663149330, arrivals 144/244. -/
theorem cell13_arrivals :
    iter 144 2663149330 = 1 ∧ iter 244 23968343969 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2663149330 ↔ P 23968343969 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 243, value 2. -/
theorem cell13_meet : iter 243 2663149330 = iter 243 23968343969 := by
  decide +kernel
/-- Cell 14 at j = 282: u = 11427 + 282*32768 = 9252003, B = 5329153810, arrivals 99/172. -/
theorem cell14_arrivals :
    iter 99 5329153810 = 1 ∧ iter 172 47962384289 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5329153810 ↔ P 47962384289 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 5329153810 ≠ iter k 47962384289 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 282: u = 27811 + 282*131072 = 36990115, B = 21306306322, arrivals 220/220. -/
theorem cell16_arrivals :
    iter 220 21306306322 = 1 ∧ iter 220 191756756897 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21306306322 ↔ P 191756756897 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 57, value 10146467. -/
theorem cell16_meet : iter 57 21306306322 = iter 57 191756756897 := by
  decide +kernel
/-- Cell 17 at j = 282: u = 224419 + 282*262144 = 74149027, B = 42709839634, arrivals 221/145. -/
theorem cell17_arrivals :
    iter 221 42709839634 = 1 ∧ iter 145 384388556705 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42709839634 ↔ P 384388556705 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 220, value 2. -/
theorem cell17_meet : iter 220 42709839634 = iter 220 384388556705 := by
  decide +kernel
/-- Cell 18 at j = 282: u = 93347 + 282*524288 = 147942563, B = 85214916370, arrivals 119/149. -/
theorem cell18_arrivals :
    iter 119 85214916370 = 1 ∧ iter 149 766934247329 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85214916370 ↔ P 766934247329 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 148, value 2. -/
theorem cell18_meet : iter 148 85214916370 = iter 148 766934247329 := by
  decide +kernel
/-- Cell 28 at j = 282: u = 409824419 + 282*452984832 = 128151547043, B = 73815291096850, arrivals 246/189. -/
theorem cell28_arrivals :
    iter 246 73815291096850 = 1 ∧ iter 189 664337619871649 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73815291096850 ↔ P 664337619871649 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 73815291096850 ≠ iter k 664337619871649 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 282: [7, 8, 12, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 41602834 ≠ iter k 374425505 ∧
    iter k 83406610 ≠ iter k 750659489 ∧
    iter k 1334865682 ≠ iter k 12013791137 ∧
    iter k 5329153810 ≠ iter k 47962384289 ∧
    iter k 73815291096850 ≠ iter k 664337619871649 :=
  ⟨cell7_never_meet k, cell8_never_meet k, cell12_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ282
