set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1832.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1832, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1832 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1832.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1832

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










/-- Cell 0 at j = 1832: u = 0 + 1832*2 = 3664, B = 2110546, arrivals 72/129. -/
theorem cell0_arrivals :
    iter 72 2110546 = 1 ∧ iter 129 18994913 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2110546 ↔ P 18994913 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2110546 ≠ iter k 18994913 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1832: u = 1 + 1832*4 = 7329, B = 4221586, arrivals 103/87. -/
theorem cell1_arrivals :
    iter 103 4221586 = 1 ∧ iter 87 37994273 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4221586 ↔ P 37994273 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 102, value 2. -/
theorem cell1_meet : iter 102 4221586 = iter 102 37994273 := by
  decide +kernel
/-- Cell 2 at j = 1832: u = 7 + 1832*8 = 14663, B = 8445970, arrivals 104/261. -/
theorem cell2_arrivals :
    iter 104 8445970 = 1 ∧ iter 261 76013729 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8445970 ↔ P 76013729 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8445970 ≠ iter k 76013729 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1832: u = 11 + 1832*16 = 29323, B = 16890130, arrivals 189/186. -/
theorem cell3_arrivals :
    iter 189 16890130 = 1 ∧ iter 186 152011169 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16890130 ↔ P 152011169 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16890130 ≠ iter k 152011169 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1832: u = 19 + 1832*32 = 58643, B = 33778450, arrivals 152/152. -/
theorem cell4_arrivals :
    iter 152 33778450 = 1 ∧ iter 152 304006049 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33778450 ↔ P 304006049 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 30, value 4062575. -/
theorem cell4_meet : iter 30 33778450 = iter 30 304006049 := by
  decide +kernel
/-- Cell 5 at j = 1832: u = 3 + 1832*64 = 117251, B = 67536658, arrivals 123/123. -/
theorem cell5_arrivals :
    iter 123 67536658 = 1 ∧ iter 123 607829921 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67536658 ↔ P 607829921 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 34, value 1523009. -/
theorem cell5_meet : iter 34 67536658 = iter 34 607829921 := by
  decide +kernel
/-- Cell 6 at j = 1832: u = 99 + 1832*128 = 234595, B = 135126802, arrivals 124/124. -/
theorem cell6_arrivals :
    iter 124 135126802 = 1 ∧ iter 124 1216141217 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135126802 ↔ P 1216141217 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 72, value 38657. -/
theorem cell6_meet : iter 72 135126802 = iter 72 1216141217 := by
  decide +kernel
/-- Cell 7 at j = 1832: u = 35 + 1832*256 = 469027, B = 270159634, arrivals 201/201. -/
theorem cell7_arrivals :
    iter 201 270159634 = 1 ∧ iter 201 2431436705 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270159634 ↔ P 2431436705 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 27046469. -/
theorem cell7_meet : iter 16 270159634 = iter 16 2431436705 := by
  decide +kernel
/-- Cell 8 at j = 1832: u = 419 + 1832*512 = 938403, B = 540520210, arrivals 94/94. -/
theorem cell8_arrivals :
    iter 94 540520210 = 1 ∧ iter 94 4864681889 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 540520210 ↔ P 4864681889 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 40584791. -/
theorem cell8_meet : iter 18 540520210 = iter 18 4864681889 := by
  decide +kernel
/-- Cell 9 at j = 1832: u = 675 + 1832*1024 = 1876643, B = 1080946450, arrivals 100/100. -/
theorem cell9_arrivals :
    iter 100 1080946450 = 1 ∧ iter 100 9728518049 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1080946450 ↔ P 9728518049 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 51360662. -/
theorem cell9_meet : iter 25 1080946450 = iter 25 9728518049 := by
  decide +kernel
/-- Cell 10 at j = 1832: u = 163 + 1832*2048 = 3752099, B = 2161209106, arrivals 166/185. -/
theorem cell10_arrivals :
    iter 166 2161209106 = 1 ∧ iter 185 19450881953 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2161209106 ↔ P 19450881953 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2161209106 ≠ iter k 19450881953 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1832: u = 1187 + 1832*4096 = 7505059, B = 4322914066, arrivals 97/97. -/
theorem cell11_arrivals :
    iter 97 4322914066 = 1 ∧ iter 97 38906226593 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4322914066 ↔ P 38906226593 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 17116769. -/
theorem cell11_meet : iter 27 4322914066 = iter 27 38906226593 := by
  decide +kernel
/-- Cell 12 at j = 1832: u = 7331 + 1832*8192 = 15015075, B = 8648683282, arrivals 84/225. -/
theorem cell12_arrivals :
    iter 84 8648683282 = 1 ∧ iter 225 77838149537 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8648683282 ↔ P 77838149537 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8648683282 ≠ iter k 77838149537 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1832: u = 3235 + 1832*16384 = 30018723, B = 17290784530, arrivals 150/207. -/
theorem cell13_arrivals :
    iter 150 17290784530 = 1 ∧ iter 207 155617060769 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17290784530 ↔ P 155617060769 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17290784530 ≠ iter k 155617060769 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1832: u = 11427 + 1832*32768 = 60042403, B = 34584424210, arrivals 100/170. -/
theorem cell14_arrivals :
    iter 100 34584424210 = 1 ∧ iter 170 311259817889 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34584424210 ↔ P 311259817889 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 169, value 2. -/
theorem cell14_meet : iter 169 34584424210 = iter 169 311259817889 := by
  decide +kernel
/-- Cell 16 at j = 1832: u = 27811 + 1832*131072 = 240151715, B = 138327387922, arrivals 210/218. -/
theorem cell16_arrivals :
    iter 210 138327387922 = 1 ∧ iter 218 1244946491297 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138327387922 ↔ P 1244946491297 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 217, value 2. -/
theorem cell16_meet : iter 217 138327387922 = iter 217 1244946491297 := by
  decide +kernel
/-- Cell 17 at j = 1832: u = 224419 + 1832*262144 = 480472227, B = 276752002834, arrivals 219/211. -/
theorem cell17_arrivals :
    iter 219 276752002834 = 1 ∧ iter 211 2490768025505 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276752002834 ↔ P 2490768025505 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 218, value 2. -/
theorem cell17_meet : iter 218 276752002834 = iter 218 2490768025505 := by
  decide +kernel
/-- Cell 18 at j = 1832: u = 93347 + 1832*524288 = 960588963, B = 553299242770, arrivals 136/166. -/
theorem cell18_arrivals :
    iter 136 553299242770 = 1 ∧ iter 166 4979693184929 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 553299242770 ↔ P 4979693184929 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 165, value 2. -/
theorem cell18_meet : iter 165 553299242770 = iter 165 4979693184929 := by
  decide +kernel
/-- Cell 28 at j = 1832: u = 409824419 + 1832*452984832 = 830278036643, B = 478240149106450, arrivals 225/225. -/
theorem cell28_arrivals :
    iter 225 478240149106450 = 1 ∧ iter 225 4304161341958049 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 478240149106450 ↔ P 4304161341958049 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 224681610449. -/
theorem cell28_meet : iter 38 478240149106450 = iter 38 4304161341958049 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1832: [0, 2, 3, 10, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2110546 ≠ iter k 18994913 ∧
    iter k 8445970 ≠ iter k 76013729 ∧
    iter k 16890130 ≠ iter k 152011169 ∧
    iter k 2161209106 ≠ iter k 19450881953 ∧
    iter k 8648683282 ≠ iter k 77838149537 ∧
    iter k 17290784530 ≠ iter k 155617060769 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1832
