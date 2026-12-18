set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 137.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 137, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 137 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 137.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ137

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










/-- Cell 0 at j = 137: u = 0 + 137*2 = 274, B = 157906, arrivals 138/92. -/
theorem cell0_arrivals :
    iter 138 157906 = 1 ∧ iter 92 1421153 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157906 ↔ P 1421153 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 137, value 2. -/
theorem cell0_meet : iter 137 157906 = iter 137 1421153 := by
  decide +kernel
/-- Cell 1 at j = 137: u = 1 + 137*4 = 549, B = 316306, arrivals 158/69. -/
theorem cell1_arrivals :
    iter 158 316306 = 1 ∧ iter 69 2846753 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316306 ↔ P 2846753 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 316306 ≠ iter k 2846753 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 137: u = 7 + 137*8 = 1103, B = 635410, arrivals 102/102. -/
theorem cell2_arrivals :
    iter 102 635410 = 1 ∧ iter 102 5718689 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 635410 ↔ P 5718689 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 51, value 2153. -/
theorem cell2_meet : iter 51 635410 = iter 51 5718689 := by
  decide +kernel
/-- Cell 3 at j = 137: u = 11 + 137*16 = 2203, B = 1269010, arrivals 114/114. -/
theorem cell3_arrivals :
    iter 114 1269010 = 1 ∧ iter 114 11421089 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1269010 ↔ P 11421089 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 20, value 214388. -/
theorem cell3_meet : iter 20 1269010 = iter 20 11421089 := by
  decide +kernel
/-- Cell 4 at j = 137: u = 19 + 137*32 = 4403, B = 2536210, arrivals 104/134. -/
theorem cell4_arrivals :
    iter 104 2536210 = 1 ∧ iter 134 22825889 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2536210 ↔ P 22825889 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 133, value 2. -/
theorem cell4_meet : iter 133 2536210 = iter 133 22825889 := by
  decide +kernel
/-- Cell 5 at j = 137: u = 3 + 137*64 = 8771, B = 5052178, arrivals 89/89. -/
theorem cell5_arrivals :
    iter 89 5052178 = 1 ∧ iter 89 45469601 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5052178 ↔ P 45469601 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 56, value 14438. -/
theorem cell5_meet : iter 56 5052178 = iter 56 45469601 := by
  decide +kernel
/-- Cell 6 at j = 137: u = 99 + 137*128 = 17635, B = 10157842, arrivals 182/90. -/
theorem cell6_arrivals :
    iter 182 10157842 = 1 ∧ iter 90 91420577 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10157842 ↔ P 91420577 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 181, value 2. -/
theorem cell6_meet : iter 181 10157842 = iter 181 91420577 := by
  decide +kernel
/-- Cell 7 at j = 137: u = 35 + 137*256 = 35107, B = 20221714, arrivals 91/91. -/
theorem cell7_arrivals :
    iter 91 20221714 = 1 ∧ iter 91 181995425 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20221714 ↔ P 181995425 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 3036683. -/
theorem cell7_meet : iter 17 20221714 = iter 17 181995425 := by
  decide +kernel
/-- Cell 8 at j = 137: u = 419 + 137*512 = 70563, B = 40644370, arrivals 138/138. -/
theorem cell8_arrivals :
    iter 138 40644370 = 1 ∧ iter 138 365799329 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40644370 ↔ P 365799329 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 2288828. -/
theorem cell8_meet : iter 20 40644370 = iter 20 365799329 := by
  decide +kernel
/-- Cell 9 at j = 137: u = 675 + 137*1024 = 140963, B = 81194770, arrivals 77/77. -/
theorem cell9_arrivals :
    iter 77 81194770 = 1 ∧ iter 77 730752929 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81194770 ↔ P 730752929 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 2286182. -/
theorem cell9_meet : iter 21 81194770 = iter 21 730752929 := by
  decide +kernel
/-- Cell 10 at j = 137: u = 163 + 137*2048 = 280739, B = 161705746, arrivals 110/167. -/
theorem cell10_arrivals :
    iter 110 161705746 = 1 ∧ iter 167 1455351713 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161705746 ↔ P 1455351713 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 161705746 ≠ iter k 1455351713 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 137: u = 1187 + 137*4096 = 562339, B = 323907346, arrivals 114/168. -/
theorem cell11_arrivals :
    iter 114 323907346 = 1 ∧ iter 168 2915166113 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 323907346 ↔ P 2915166113 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 167, value 2. -/
theorem cell11_meet : iter 167 323907346 = iter 167 2915166113 := by
  decide +kernel
/-- Cell 12 at j = 137: u = 7331 + 137*8192 = 1129635, B = 650669842, arrivals 85/150. -/
theorem cell12_arrivals :
    iter 85 650669842 = 1 ∧ iter 150 5856028577 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 650669842 ↔ P 5856028577 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 650669842 ≠ iter k 5856028577 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 137: u = 3235 + 137*16384 = 2247843, B = 1294757650, arrivals 189/97. -/
theorem cell13_arrivals :
    iter 189 1294757650 = 1 ∧ iter 97 11652818849 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1294757650 ↔ P 11652818849 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 188, value 2. -/
theorem cell13_meet : iter 188 1294757650 = iter 188 11652818849 := by
  decide +kernel
/-- Cell 14 at j = 137: u = 11427 + 137*32768 = 4500643, B = 2592370450, arrivals 339/236. -/
theorem cell14_arrivals :
    iter 339 2592370450 = 1 ∧ iter 236 23331334049 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2592370450 ↔ P 23331334049 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 2592370450 ≠ iter k 23331334049 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 137: u = 27811 + 137*131072 = 17984675, B = 10359172882, arrivals 146/116. -/
theorem cell16_arrivals :
    iter 146 10359172882 = 1 ∧ iter 116 93232555937 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10359172882 ↔ P 93232555937 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 145, value 2. -/
theorem cell16_meet : iter 145 10359172882 = iter 145 93232555937 := by
  decide +kernel
/-- Cell 17 at j = 137: u = 224419 + 137*262144 = 36138147, B = 20815572754, arrivals 117/174. -/
theorem cell17_arrivals :
    iter 117 20815572754 = 1 ∧ iter 174 187340154785 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20815572754 ↔ P 187340154785 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 20815572754 ≠ iter k 187340154785 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 137: u = 93347 + 137*524288 = 71920803, B = 41426382610, arrivals 129/297. -/
theorem cell18_arrivals :
    iter 129 41426382610 = 1 ∧ iter 297 372837443489 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41426382610 ↔ P 372837443489 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 296, value 2. -/
theorem cell18_meet : iter 296 41426382610 = iter 296 372837443489 := by
  decide +kernel
/-- Cell 28 at j = 137: u = 409824419 + 137*452984832 = 62468746403, B = 35981997928210, arrivals 161/161. -/
theorem cell28_arrivals :
    iter 161 35981997928210 = 1 ∧ iter 161 323837981353889 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35981997928210 ↔ P 323837981353889 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 16904672804. -/
theorem cell28_meet : iter 38 35981997928210 = iter 38 323837981353889 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 137: [1, 10, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 316306 ≠ iter k 2846753 ∧
    iter k 161705746 ≠ iter k 1455351713 ∧
    iter k 650669842 ≠ iter k 5856028577 ∧
    iter k 2592370450 ≠ iter k 23331334049 ∧
    iter k 20815572754 ≠ iter k 187340154785 :=
  ⟨cell1_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ137
