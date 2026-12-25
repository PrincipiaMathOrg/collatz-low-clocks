set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1963.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1963, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1963 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1963.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1963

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










/-- Cell 0 at j = 1963: u = 0 + 1963*2 = 3926, B = 2261458, arrivals 145/145. -/
theorem cell0_arrivals :
    iter 145 2261458 = 1 ∧ iter 145 20353121 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2261458 ↔ P 20353121 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 25, value 107453. -/
theorem cell0_meet : iter 25 2261458 = iter 25 20353121 := by
  decide +kernel
/-- Cell 1 at j = 1963: u = 1 + 1963*4 = 7853, B = 4523410, arrivals 62/165. -/
theorem cell1_arrivals :
    iter 62 4523410 = 1 ∧ iter 165 40710689 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4523410 ↔ P 40710689 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4523410 ≠ iter k 40710689 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1963: u = 7 + 1963*8 = 15711, B = 9049618, arrivals 120/147. -/
theorem cell2_arrivals :
    iter 120 9049618 = 1 ∧ iter 147 81446561 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9049618 ↔ P 81446561 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9049618 ≠ iter k 81446561 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1963: u = 11 + 1963*16 = 31419, B = 18097426, arrivals 148/83. -/
theorem cell3_arrivals :
    iter 148 18097426 = 1 ∧ iter 83 162876833 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18097426 ↔ P 162876833 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18097426 ≠ iter k 162876833 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1963: u = 19 + 1963*32 = 62835, B = 36193042, arrivals 168/168. -/
theorem cell4_arrivals :
    iter 168 36193042 = 1 ∧ iter 168 325737377 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36193042 ↔ P 325737377 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 84, value 49754. -/
theorem cell4_meet : iter 84 36193042 = iter 84 325737377 := by
  decide +kernel
/-- Cell 5 at j = 1963: u = 3 + 1963*64 = 125635, B = 72365842, arrivals 169/150. -/
theorem cell5_arrivals :
    iter 169 72365842 = 1 ∧ iter 150 651292577 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72365842 ↔ P 651292577 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 72365842 ≠ iter k 651292577 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1963: u = 99 + 1963*128 = 251363, B = 144785170, arrivals 116/170. -/
theorem cell6_arrivals :
    iter 116 144785170 = 1 ∧ iter 170 1303066529 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144785170 ↔ P 1303066529 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 169, value 2. -/
theorem cell6_meet : iter 169 144785170 = iter 169 1303066529 := by
  decide +kernel
/-- Cell 7 at j = 1963: u = 35 + 1963*256 = 502563, B = 289476370, arrivals 152/152. -/
theorem cell7_arrivals :
    iter 152 289476370 = 1 ∧ iter 152 2605287329 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289476370 ↔ P 2605287329 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 146712890. -/
theorem cell7_meet : iter 20 289476370 = iter 20 2605287329 := by
  decide +kernel
/-- Cell 8 at j = 1963: u = 419 + 1963*512 = 1005475, B = 579153682, arrivals 172/153. -/
theorem cell8_arrivals :
    iter 172 579153682 = 1 ∧ iter 153 5212383137 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 579153682 ↔ P 5212383137 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 579153682 ≠ iter k 5212383137 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1963: u = 675 + 1963*1024 = 2010787, B = 1158213394, arrivals 116/154. -/
theorem cell9_arrivals :
    iter 116 1158213394 = 1 ∧ iter 154 10423920545 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1158213394 ↔ P 10423920545 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 153, value 2. -/
theorem cell9_meet : iter 153 1158213394 = iter 153 10423920545 := by
  decide +kernel
/-- Cell 10 at j = 1963: u = 163 + 1963*2048 = 4020387, B = 2315742994, arrivals 101/120. -/
theorem cell10_arrivals :
    iter 101 2315742994 = 1 ∧ iter 120 20841686945 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2315742994 ↔ P 20841686945 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2315742994 ≠ iter k 20841686945 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1963: u = 1187 + 1963*4096 = 8041635, B = 4631981842, arrivals 259/121. -/
theorem cell11_arrivals :
    iter 259 4631981842 = 1 ∧ iter 121 41687836577 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4631981842 ↔ P 41687836577 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 258, value 2. -/
theorem cell11_meet : iter 258 4631981842 = iter 258 41687836577 := by
  decide +kernel
/-- Cell 12 at j = 1963: u = 7331 + 1963*8192 = 16088227, B = 9266818834, arrivals 157/157. -/
theorem cell12_arrivals :
    iter 157 9266818834 = 1 ∧ iter 157 83401369505 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9266818834 ↔ P 83401369505 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 139, value 101. -/
theorem cell12_meet : iter 139 9266818834 = iter 139 83401369505 := by
  decide +kernel
/-- Cell 13 at j = 1963: u = 3235 + 1963*16384 = 32165027, B = 18527055634, arrivals 112/158. -/
theorem cell13_arrivals :
    iter 112 18527055634 = 1 ∧ iter 158 166743500705 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18527055634 ↔ P 166743500705 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 157, value 2. -/
theorem cell13_meet : iter 157 18527055634 = iter 157 166743500705 := by
  decide +kernel
/-- Cell 14 at j = 1963: u = 11427 + 1963*32768 = 64335011, B = 37056966418, arrivals 178/124. -/
theorem cell14_arrivals :
    iter 178 37056966418 = 1 ∧ iter 124 333512697761 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37056966418 ↔ P 333512697761 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 177, value 2. -/
theorem cell14_meet : iter 177 37056966418 = iter 177 333512697761 := by
  decide +kernel
/-- Cell 16 at j = 1963: u = 27811 + 1963*131072 = 257322147, B = 148217556754, arrivals 142/180. -/
theorem cell16_arrivals :
    iter 142 148217556754 = 1 ∧ iter 180 1333958010785 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148217556754 ↔ P 1333958010785 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 179, value 2. -/
theorem cell16_meet : iter 179 148217556754 = iter 179 1333958010785 := by
  decide +kernel
/-- Cell 17 at j = 1963: u = 224419 + 1963*262144 = 514813091, B = 296532340498, arrivals 162/162. -/
theorem cell17_arrivals :
    iter 162 296532340498 = 1 ∧ iter 162 2668791064481 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296532340498 ↔ P 2668791064481 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 144, value 101. -/
theorem cell17_meet : iter 144 296532340498 = iter 144 2668791064481 := by
  decide +kernel
/-- Cell 18 at j = 1963: u = 93347 + 1963*524288 = 1029270691, B = 592859918098, arrivals 163/228. -/
theorem cell18_arrivals :
    iter 163 592859918098 = 1 ∧ iter 228 5335739262881 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 592859918098 ↔ P 5335739262881 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 592859918098 ≠ iter k 5335739262881 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1963: u = 409824419 + 1963*452984832 = 889619049635, B = 512420572589842, arrivals 355/355. -/
theorem cell28_arrivals :
    iter 355 512420572589842 = 1 ∧ iter 355 4611785153308577 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 512420572589842 ↔ P 4611785153308577 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 120369943523. -/
theorem cell28_meet : iter 39 512420572589842 = iter 39 4611785153308577 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1963: [1, 2, 3, 5, 8, 10, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4523410 ≠ iter k 40710689 ∧
    iter k 9049618 ≠ iter k 81446561 ∧
    iter k 18097426 ≠ iter k 162876833 ∧
    iter k 72365842 ≠ iter k 651292577 ∧
    iter k 579153682 ≠ iter k 5212383137 ∧
    iter k 2315742994 ≠ iter k 20841686945 ∧
    iter k 592859918098 ≠ iter k 5335739262881 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1963
