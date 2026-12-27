set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3412.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3412, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3412 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3412.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3412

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










/-- Cell 0 at j = 3412: u = 0 + 3412*2 = 6824, B = 3930706, arrivals 84/168. -/
theorem cell0_arrivals :
    iter 84 3930706 = 1 ∧ iter 168 35376353 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3930706 ↔ P 35376353 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 167, value 2. -/
theorem cell0_meet : iter 167 3930706 = iter 167 35376353 := by
  decide +kernel
/-- Cell 1 at j = 3412: u = 1 + 3412*4 = 13649, B = 7861906, arrivals 85/85. -/
theorem cell1_arrivals :
    iter 85 7861906 = 1 ∧ iter 85 70757153 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7861906 ↔ P 70757153 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 45, value 7013. -/
theorem cell1_meet : iter 45 7861906 = iter 45 70757153 := by
  decide +kernel
/-- Cell 2 at j = 3412: u = 7 + 3412*8 = 27303, B = 15726610, arrivals 162/86. -/
theorem cell2_arrivals :
    iter 162 15726610 = 1 ∧ iter 86 141539489 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15726610 ↔ P 141539489 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 161, value 2. -/
theorem cell2_meet : iter 161 15726610 = iter 161 141539489 := by
  decide +kernel
/-- Cell 3 at j = 3412: u = 11 + 3412*16 = 54603, B = 31451410, arrivals 190/190. -/
theorem cell3_arrivals :
    iter 190 31451410 = 1 ∧ iter 190 283062689 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31451410 ↔ P 283062689 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 43, value 336620. -/
theorem cell3_meet : iter 43 31451410 = iter 43 283062689 := by
  decide +kernel
/-- Cell 4 at j = 3412: u = 19 + 3412*32 = 109203, B = 62901010, arrivals 118/191. -/
theorem cell4_arrivals :
    iter 118 62901010 = 1 ∧ iter 191 566109089 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62901010 ↔ P 566109089 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 62901010 ≠ iter k 566109089 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3412: u = 3 + 3412*64 = 218371, B = 125781778, arrivals 219/165. -/
theorem cell5_arrivals :
    iter 219 125781778 = 1 ∧ iter 165 1132036001 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125781778 ↔ P 1132036001 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 218, value 2. -/
theorem cell5_meet : iter 218 125781778 = iter 218 1132036001 := by
  decide +kernel
/-- Cell 6 at j = 3412: u = 99 + 3412*128 = 436835, B = 251617042, arrivals 147/212. -/
theorem cell6_arrivals :
    iter 147 251617042 = 1 ∧ iter 212 2264553377 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251617042 ↔ P 2264553377 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 251617042 ≠ iter k 2264553377 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3412: u = 35 + 3412*256 = 873507, B = 503140114, arrivals 91/91. -/
theorem cell7_arrivals :
    iter 91 503140114 = 1 ∧ iter 91 4528261025 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 503140114 ↔ P 4528261025 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 50370824. -/
theorem cell7_meet : iter 16 503140114 = iter 16 4528261025 := by
  decide +kernel
/-- Cell 8 at j = 3412: u = 419 + 3412*512 = 1747363, B = 1006481170, arrivals 195/195. -/
theorem cell8_arrivals :
    iter 195 1006481170 = 1 ∧ iter 195 9058330529 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1006481170 ↔ P 9058330529 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 58, value 79886. -/
theorem cell8_meet : iter 58 1006481170 = iter 58 9058330529 := by
  decide +kernel
/-- Cell 9 at j = 3412: u = 675 + 3412*1024 = 3494563, B = 2012868370, arrivals 196/215. -/
theorem cell9_arrivals :
    iter 196 2012868370 = 1 ∧ iter 215 18115815329 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2012868370 ↔ P 18115815329 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2012868370 ≠ iter k 18115815329 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3412: u = 163 + 3412*2048 = 6987939, B = 4025052946, arrivals 113/262. -/
theorem cell10_arrivals :
    iter 113 4025052946 = 1 ∧ iter 262 36225476513 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4025052946 ↔ P 36225476513 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4025052946 ≠ iter k 36225476513 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3412: u = 1187 + 3412*4096 = 13976739, B = 8050601746, arrivals 95/255. -/
theorem cell11_arrivals :
    iter 95 8050601746 = 1 ∧ iter 255 72455415713 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8050601746 ↔ P 72455415713 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 254, value 2. -/
theorem cell11_meet : iter 254 8050601746 = iter 254 72455415713 := by
  decide +kernel
/-- Cell 12 at j = 3412: u = 7331 + 3412*8192 = 27958435, B = 16104058642, arrivals 126/218. -/
theorem cell12_arrivals :
    iter 126 16104058642 = 1 ∧ iter 218 144936527777 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16104058642 ↔ P 144936527777 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 217, value 2. -/
theorem cell12_meet : iter 217 16104058642 = iter 217 144936527777 := by
  decide +kernel
/-- Cell 13 at j = 3412: u = 3235 + 3412*16384 = 55905443, B = 32201535250, arrivals 257/181. -/
theorem cell13_arrivals :
    iter 257 32201535250 = 1 ∧ iter 181 289813817249 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32201535250 ↔ P 289813817249 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 256, value 2. -/
theorem cell13_meet : iter 256 32201535250 = iter 256 289813817249 := by
  decide +kernel
/-- Cell 14 at j = 3412: u = 11427 + 3412*32768 = 111815843, B = 64405925650, arrivals 128/201. -/
theorem cell14_arrivals :
    iter 128 64405925650 = 1 ∧ iter 201 579653330849 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64405925650 ↔ P 579653330849 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 64405925650 ≠ iter k 579653330849 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3412: u = 27811 + 3412*131072 = 447245475, B = 257613393682, arrivals 184/119. -/
theorem cell16_arrivals :
    iter 184 257613393682 = 1 ∧ iter 119 2318520543137 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257613393682 ↔ P 2318520543137 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 257613393682 ≠ iter k 2318520543137 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3412: u = 224419 + 3412*262144 = 894659747, B = 515324014354, arrivals 204/231. -/
theorem cell17_arrivals :
    iter 204 515324014354 = 1 ∧ iter 231 4637916129185 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 515324014354 ↔ P 4637916129185 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 515324014354 ≠ iter k 4637916129185 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3412: u = 93347 + 3412*524288 = 1788964003, B = 1030443265810, arrivals 186/262. -/
theorem cell18_arrivals :
    iter 186 1030443265810 = 1 ∧ iter 262 9273989392289 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1030443265810 ↔ P 9273989392289 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 261, value 2. -/
theorem cell18_meet : iter 261 1030443265810 = iter 261 9273989392289 := by
  decide +kernel
/-- Cell 28 at j = 3412: u = 409824419 + 3412*452984832 = 1545994071203, B = 890492585013010, arrivals 229/210. -/
theorem cell28_arrivals :
    iter 229 890492585013010 = 1 ∧ iter 210 8014433265117089 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 890492585013010 ↔ P 8014433265117089 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 890492585013010 ≠ iter k 8014433265117089 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3412: [4, 6, 9, 10, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 62901010 ≠ iter k 566109089 ∧
    iter k 251617042 ≠ iter k 2264553377 ∧
    iter k 2012868370 ≠ iter k 18115815329 ∧
    iter k 4025052946 ≠ iter k 36225476513 ∧
    iter k 64405925650 ≠ iter k 579653330849 ∧
    iter k 257613393682 ≠ iter k 2318520543137 ∧
    iter k 515324014354 ≠ iter k 4637916129185 ∧
    iter k 890492585013010 ≠ iter k 8014433265117089 :=
  ⟨cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3412
