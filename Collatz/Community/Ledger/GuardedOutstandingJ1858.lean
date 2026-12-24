set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1858.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1858, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1858 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1858.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1858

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










/-- Cell 0 at j = 1858: u = 0 + 1858*2 = 3716, B = 2140498, arrivals 137/156. -/
theorem cell0_arrivals :
    iter 137 2140498 = 1 ∧ iter 156 19264481 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2140498 ↔ P 19264481 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2140498 ≠ iter k 19264481 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1858: u = 1 + 1858*4 = 7433, B = 4281490, arrivals 100/100. -/
theorem cell1_arrivals :
    iter 100 4281490 = 1 ∧ iter 100 38533409 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4281490 ↔ P 38533409 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 19, value 482213. -/
theorem cell1_meet : iter 19 4281490 = iter 19 38533409 := by
  decide +kernel
/-- Cell 2 at j = 1858: u = 7 + 1858*8 = 14871, B = 8565778, arrivals 85/158. -/
theorem cell2_arrivals :
    iter 85 8565778 = 1 ∧ iter 158 77092001 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8565778 ↔ P 77092001 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8565778 ≠ iter k 77092001 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1858: u = 11 + 1858*16 = 29739, B = 17129746, arrivals 132/70. -/
theorem cell3_arrivals :
    iter 132 17129746 = 1 ∧ iter 70 154167713 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17129746 ↔ P 154167713 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 131, value 2. -/
theorem cell3_meet : iter 131 17129746 = iter 131 154167713 := by
  decide +kernel
/-- Cell 4 at j = 1858: u = 19 + 1858*32 = 59475, B = 34257682, arrivals 179/122. -/
theorem cell4_arrivals :
    iter 179 34257682 = 1 ∧ iter 122 308319137 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34257682 ↔ P 308319137 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 34257682 ≠ iter k 308319137 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1858: u = 3 + 1858*64 = 118915, B = 68495122, arrivals 161/169. -/
theorem cell5_arrivals :
    iter 161 68495122 = 1 ∧ iter 169 616456097 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68495122 ↔ P 616456097 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 168, value 2. -/
theorem cell5_meet : iter 168 68495122 = iter 168 616456097 := by
  decide +kernel
/-- Cell 6 at j = 1858: u = 99 + 1858*128 = 237923, B = 137043730, arrivals 143/162. -/
theorem cell6_arrivals :
    iter 143 137043730 = 1 ∧ iter 162 1233393569 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137043730 ↔ P 1233393569 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 137043730 ≠ iter k 1233393569 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1858: u = 35 + 1858*256 = 475683, B = 273993490, arrivals 163/79. -/
theorem cell7_arrivals :
    iter 163 273993490 = 1 ∧ iter 79 2465941409 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273993490 ↔ P 2465941409 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 162, value 2. -/
theorem cell7_meet : iter 162 273993490 = iter 162 2465941409 := by
  decide +kernel
/-- Cell 8 at j = 1858: u = 419 + 1858*512 = 951715, B = 548187922, arrivals 172/172. -/
theorem cell8_arrivals :
    iter 172 548187922 = 1 ∧ iter 172 4933691297 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 548187922 ↔ P 4933691297 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 66, value 371702. -/
theorem cell8_meet : iter 66 548187922 = iter 66 4933691297 := by
  decide +kernel
/-- Cell 9 at j = 1858: u = 675 + 1858*1024 = 1903267, B = 1096281874, arrivals 203/203. -/
theorem cell9_arrivals :
    iter 203 1096281874 = 1 ∧ iter 203 9866536865 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1096281874 ↔ P 9866536865 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 31, value 65925542. -/
theorem cell9_meet : iter 31 1096281874 = iter 31 9866536865 := by
  decide +kernel
/-- Cell 10 at j = 1858: u = 163 + 1858*2048 = 3805347, B = 2191879954, arrivals 109/174. -/
theorem cell10_arrivals :
    iter 109 2191879954 = 1 ∧ iter 174 19726919585 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2191879954 ↔ P 19726919585 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2191879954 ≠ iter k 19726919585 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1858: u = 1187 + 1858*4096 = 7611555, B = 4384255762, arrivals 167/167. -/
theorem cell11_arrivals :
    iter 167 4384255762 = 1 ∧ iter 167 39458301857 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4384255762 ↔ P 39458301857 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 101, value 47. -/
theorem cell11_meet : iter 101 4384255762 = iter 101 39458301857 := by
  decide +kernel
/-- Cell 12 at j = 1858: u = 7331 + 1858*8192 = 15228067, B = 8771366674, arrivals 149/168. -/
theorem cell12_arrivals :
    iter 149 8771366674 = 1 ∧ iter 168 78942300065 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8771366674 ↔ P 78942300065 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8771366674 ≠ iter k 78942300065 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1858: u = 3235 + 1858*16384 = 30444707, B = 17536151314, arrivals 207/207. -/
theorem cell13_arrivals :
    iter 207 17536151314 = 1 ∧ iter 207 157825361825 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17536151314 ↔ P 157825361825 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 70, value 2229464. -/
theorem cell13_meet : iter 70 17536151314 = iter 70 157825361825 := by
  decide +kernel
/-- Cell 14 at j = 1858: u = 11427 + 1858*32768 = 60894371, B = 35075157778, arrivals 113/292. -/
theorem cell14_arrivals :
    iter 113 35075157778 = 1 ∧ iter 292 315676420001 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35075157778 ↔ P 315676420001 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 35075157778 ≠ iter k 315676420001 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1858: u = 27811 + 1858*131072 = 243559587, B = 140290322194, arrivals 115/115. -/
theorem cell16_arrivals :
    iter 115 140290322194 = 1 ∧ iter 115 1262612899745 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140290322194 ↔ P 1262612899745 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 57, value 2474408. -/
theorem cell16_meet : iter 57 140290322194 = iter 57 1262612899745 := by
  decide +kernel
/-- Cell 17 at j = 1858: u = 224419 + 1858*262144 = 487287971, B = 280677871378, arrivals 181/211. -/
theorem cell17_arrivals :
    iter 181 280677871378 = 1 ∧ iter 211 2526100842401 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280677871378 ↔ P 2526100842401 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 210, value 2. -/
theorem cell17_meet : iter 210 280677871378 = iter 210 2526100842401 := by
  decide +kernel
/-- Cell 18 at j = 1858: u = 93347 + 1858*524288 = 974220451, B = 561150979858, arrivals 201/201. -/
theorem cell18_arrivals :
    iter 201 561150979858 = 1 ∧ iter 201 5050358818721 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 561150979858 ↔ P 5050358818721 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 67, value 63415100. -/
theorem cell18_meet : iter 67 561150979858 = iter 67 5050358818721 := by
  decide +kernel
/-- Cell 28 at j = 1858: u = 409824419 + 1858*452984832 = 842055642275, B = 485024049950482, arrivals 255/255. -/
theorem cell28_arrivals :
    iter 255 485024049950482 = 1 ∧ iter 255 4365216449554337 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 485024049950482 ↔ P 4365216449554337 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 47, value 108148644695. -/
theorem cell28_meet : iter 47 485024049950482 = iter 47 4365216449554337 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1858: [0, 2, 4, 6, 10, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2140498 ≠ iter k 19264481 ∧
    iter k 8565778 ≠ iter k 77092001 ∧
    iter k 34257682 ≠ iter k 308319137 ∧
    iter k 137043730 ≠ iter k 1233393569 ∧
    iter k 2191879954 ≠ iter k 19726919585 ∧
    iter k 8771366674 ≠ iter k 78942300065 ∧
    iter k 35075157778 ≠ iter k 315676420001 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1858
