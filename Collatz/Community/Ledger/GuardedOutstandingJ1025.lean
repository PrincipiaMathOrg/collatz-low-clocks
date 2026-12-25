set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1025.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1025, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1025 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1025.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1025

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










/-- Cell 0 at j = 1025: u = 0 + 1025*2 = 2050, B = 1180882, arrivals 171/144. -/
theorem cell0_arrivals :
    iter 171 1180882 = 1 ∧ iter 144 10627937 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1180882 ↔ P 10627937 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1180882 ≠ iter k 10627937 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1025: u = 1 + 1025*4 = 4101, B = 2362258, arrivals 153/115. -/
theorem cell1_arrivals :
    iter 153 2362258 = 1 ∧ iter 115 21260321 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2362258 ↔ P 21260321 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 152, value 2. -/
theorem cell1_meet : iter 152 2362258 = iter 152 21260321 := by
  decide +kernel
/-- Cell 2 at j = 1025: u = 7 + 1025*8 = 8207, B = 4727314, arrivals 154/62. -/
theorem cell2_arrivals :
    iter 154 4727314 = 1 ∧ iter 62 42545825 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4727314 ↔ P 42545825 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 153, value 2. -/
theorem cell2_meet : iter 153 4727314 = iter 153 42545825 := by
  decide +kernel
/-- Cell 3 at j = 1025: u = 11 + 1025*16 = 16411, B = 9452818, arrivals 109/147. -/
theorem cell3_arrivals :
    iter 109 9452818 = 1 ∧ iter 147 85075361 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9452818 ↔ P 85075361 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 146, value 2. -/
theorem cell3_meet : iter 146 9452818 = iter 146 85075361 := by
  decide +kernel
/-- Cell 4 at j = 1025: u = 19 + 1025*32 = 32819, B = 18903826, arrivals 156/170. -/
theorem cell4_arrivals :
    iter 156 18903826 = 1 ∧ iter 170 170134433 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18903826 ↔ P 170134433 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 169, value 2. -/
theorem cell4_meet : iter 169 18903826 = iter 169 170134433 := by
  decide +kernel
/-- Cell 5 at j = 1025: u = 3 + 1025*64 = 65603, B = 37787410, arrivals 149/92. -/
theorem cell5_arrivals :
    iter 149 37787410 = 1 ∧ iter 92 340086689 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37787410 ↔ P 340086689 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 37787410 ≠ iter k 340086689 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1025: u = 99 + 1025*128 = 131299, B = 75628306, arrivals 66/196. -/
theorem cell6_arrivals :
    iter 66 75628306 = 1 ∧ iter 196 680654753 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75628306 ↔ P 680654753 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 195, value 2. -/
theorem cell6_meet : iter 195 75628306 = iter 195 680654753 := by
  decide +kernel
/-- Cell 7 at j = 1025: u = 35 + 1025*256 = 262435, B = 151162642, arrivals 197/197. -/
theorem cell7_arrivals :
    iter 197 151162642 = 1 ∧ iter 197 1360463777 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151162642 ↔ P 1360463777 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 22700000. -/
theorem cell7_meet : iter 17 151162642 = iter 17 1360463777 := by
  decide +kernel
/-- Cell 8 at j = 1025: u = 419 + 1025*512 = 525219, B = 302526226, arrivals 179/179. -/
theorem cell8_arrivals :
    iter 179 302526226 = 1 ∧ iter 179 2722736033 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302526226 ↔ P 2722736033 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 72, value 28847. -/
theorem cell8_meet : iter 72 302526226 = iter 72 2722736033 := by
  decide +kernel
/-- Cell 9 at j = 1025: u = 675 + 1025*1024 = 1050275, B = 604958482, arrivals 180/180. -/
theorem cell9_arrivals :
    iter 180 604958482 = 1 ∧ iter 180 5444626337 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 604958482 ↔ P 5444626337 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 57488636. -/
theorem cell9_meet : iter 24 604958482 = iter 24 5444626337 := by
  decide +kernel
/-- Cell 10 at j = 1025: u = 163 + 1025*2048 = 2099363, B = 1209233170, arrivals 154/97. -/
theorem cell10_arrivals :
    iter 154 1209233170 = 1 ∧ iter 97 10883098529 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1209233170 ↔ P 10883098529 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1209233170 ≠ iter k 10883098529 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1025: u = 1187 + 1025*4096 = 4199587, B = 2418962194, arrivals 239/201. -/
theorem cell11_arrivals :
    iter 239 2418962194 = 1 ∧ iter 201 21770659745 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2418962194 ↔ P 21770659745 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 238, value 2. -/
theorem cell11_meet : iter 238 2418962194 = iter 238 21770659745 := by
  decide +kernel
/-- Cell 12 at j = 1025: u = 7331 + 1025*8192 = 8404131, B = 4840779538, arrivals 99/164. -/
theorem cell12_arrivals :
    iter 99 4840779538 = 1 ∧ iter 164 43567015841 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4840779538 ↔ P 43567015841 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4840779538 ≠ iter k 43567015841 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1025: u = 3235 + 1025*16384 = 16796835, B = 9674977042, arrivals 184/184. -/
theorem cell13_arrivals :
    iter 184 9674977042 = 1 ∧ iter 184 87074793377 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9674977042 ↔ P 87074793377 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 51, value 134831. -/
theorem cell13_meet : iter 51 9674977042 = iter 51 87074793377 := by
  decide +kernel
/-- Cell 14 at j = 1025: u = 11427 + 1025*32768 = 33598627, B = 19352809234, arrivals 131/158. -/
theorem cell14_arrivals :
    iter 131 19352809234 = 1 ∧ iter 158 174175283105 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19352809234 ↔ P 174175283105 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 19352809234 ≠ iter k 174175283105 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1025: u = 27811 + 1025*131072 = 134376611, B = 77400928018, arrivals 187/160. -/
theorem cell16_arrivals :
    iter 187 77400928018 = 1 ∧ iter 160 696608352161 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77400928018 ↔ P 696608352161 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 77400928018 ≠ iter k 696608352161 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1025: u = 224419 + 1025*262144 = 268922019, B = 154899083026, arrivals 104/183. -/
theorem cell17_arrivals :
    iter 104 154899083026 = 1 ∧ iter 183 1394091747233 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154899083026 ↔ P 1394091747233 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 154899083026 ≠ iter k 1394091747233 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1025: u = 93347 + 1025*524288 = 537488547, B = 309593403154, arrivals 132/184. -/
theorem cell18_arrivals :
    iter 132 309593403154 = 1 ∧ iter 184 2786340628385 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309593403154 ↔ P 2786340628385 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 183, value 2. -/
theorem cell18_meet : iter 183 309593403154 = iter 183 2786340628385 := by
  decide +kernel
/-- Cell 28 at j = 1025: u = 409824419 + 1025*452984832 = 464719277219, B = 267678303678226, arrivals 232/205. -/
theorem cell28_arrivals :
    iter 232 267678303678226 = 1 ∧ iter 205 2409104733104033 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267678303678226 ↔ P 2409104733104033 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 267678303678226 ≠ iter k 2409104733104033 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1025: [0, 5, 10, 12, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1180882 ≠ iter k 10627937 ∧
    iter k 37787410 ≠ iter k 340086689 ∧
    iter k 1209233170 ≠ iter k 10883098529 ∧
    iter k 4840779538 ≠ iter k 43567015841 ∧
    iter k 19352809234 ≠ iter k 174175283105 ∧
    iter k 77400928018 ≠ iter k 696608352161 ∧
    iter k 154899083026 ≠ iter k 1394091747233 ∧
    iter k 267678303678226 ≠ iter k 2409104733104033 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1025
