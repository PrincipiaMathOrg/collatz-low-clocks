set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3596.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3596, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3596 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3596.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3596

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










/-- Cell 0 at j = 3596: u = 0 + 3596*2 = 7192, B = 4142674, arrivals 168/176. -/
theorem cell0_arrivals :
    iter 168 4142674 = 1 ∧ iter 176 37284065 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4142674 ↔ P 37284065 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 175, value 2. -/
theorem cell0_meet : iter 175 4142674 = iter 175 37284065 := by
  decide +kernel
/-- Cell 1 at j = 3596: u = 1 + 3596*4 = 14385, B = 8285842, arrivals 93/169. -/
theorem cell1_arrivals :
    iter 93 8285842 = 1 ∧ iter 169 74572577 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8285842 ↔ P 74572577 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 168, value 2. -/
theorem cell1_meet : iter 168 8285842 = iter 168 74572577 := by
  decide +kernel
/-- Cell 2 at j = 3596: u = 7 + 3596*8 = 28775, B = 16574482, arrivals 108/170. -/
theorem cell2_arrivals :
    iter 108 16574482 = 1 ∧ iter 170 149170337 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16574482 ↔ P 149170337 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 169, value 2. -/
theorem cell2_meet : iter 169 16574482 = iter 169 149170337 := by
  decide +kernel
/-- Cell 3 at j = 3596: u = 11 + 3596*16 = 57547, B = 33147154, arrivals 171/171. -/
theorem cell3_arrivals :
    iter 171 33147154 = 1 ∧ iter 171 298324385 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33147154 ↔ P 298324385 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 78, value 1334. -/
theorem cell3_meet : iter 78 33147154 = iter 78 298324385 := by
  decide +kernel
/-- Cell 4 at j = 3596: u = 19 + 3596*32 = 115091, B = 66292498, arrivals 88/172. -/
theorem cell4_arrivals :
    iter 88 66292498 = 1 ∧ iter 172 596632481 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66292498 ↔ P 596632481 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 171, value 2. -/
theorem cell4_meet : iter 171 66292498 = iter 171 596632481 := by
  decide +kernel
/-- Cell 5 at j = 3596: u = 3 + 3596*64 = 230147, B = 132564754, arrivals 97/181. -/
theorem cell5_arrivals :
    iter 97 132564754 = 1 ∧ iter 181 1193082785 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132564754 ↔ P 1193082785 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 180, value 2. -/
theorem cell5_meet : iter 180 132564754 = iter 180 1193082785 := by
  decide +kernel
/-- Cell 6 at j = 3596: u = 99 + 3596*128 = 460387, B = 265182994, arrivals 174/174. -/
theorem cell6_arrivals :
    iter 174 265182994 = 1 ∧ iter 174 2386646945 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265182994 ↔ P 2386646945 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 14933387. -/
theorem cell6_meet : iter 20 265182994 = iter 20 2386646945 := by
  decide +kernel
/-- Cell 7 at j = 3596: u = 35 + 3596*256 = 920611, B = 530272018, arrivals 148/148. -/
theorem cell7_arrivals :
    iter 148 530272018 = 1 ∧ iter 148 4772448161 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 530272018 ↔ P 4772448161 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 53087078. -/
theorem cell7_meet : iter 16 530272018 = iter 16 4772448161 := by
  decide +kernel
/-- Cell 8 at j = 3596: u = 419 + 3596*512 = 1841571, B = 1060744978, arrivals 92/100. -/
theorem cell8_arrivals :
    iter 92 1060744978 = 1 ∧ iter 100 9546704801 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1060744978 ↔ P 9546704801 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 99, value 2. -/
theorem cell8_meet : iter 99 1060744978 = iter 99 9546704801 := by
  decide +kernel
/-- Cell 9 at j = 3596: u = 675 + 3596*1024 = 3682979, B = 2121395986, arrivals 242/177. -/
theorem cell9_arrivals :
    iter 242 2121395986 = 1 ∧ iter 177 19092563873 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2121395986 ↔ P 19092563873 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2121395986 ≠ iter k 19092563873 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3596: u = 163 + 3596*2048 = 7364771, B = 4242108178, arrivals 186/148. -/
theorem cell10_arrivals :
    iter 186 4242108178 = 1 ∧ iter 148 38178973601 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4242108178 ↔ P 38178973601 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 185, value 2. -/
theorem cell10_meet : iter 185 4242108178 = iter 185 38178973601 := by
  decide +kernel
/-- Cell 11 at j = 3596: u = 1187 + 3596*4096 = 14730403, B = 8484712210, arrivals 179/179. -/
theorem cell11_arrivals :
    iter 179 8484712210 = 1 ∧ iter 179 76362409889 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8484712210 ↔ P 76362409889 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 61, value 757613. -/
theorem cell11_meet : iter 61 8484712210 = iter 61 76362409889 := by
  decide +kernel
/-- Cell 12 at j = 3596: u = 7331 + 3596*8192 = 29465763, B = 16972279570, arrivals 180/253. -/
theorem cell12_arrivals :
    iter 180 16972279570 = 1 ∧ iter 253 152750516129 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16972279570 ↔ P 152750516129 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16972279570 ≠ iter k 152750516129 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3596: u = 3235 + 3596*16384 = 58920099, B = 33937977106, arrivals 143/246. -/
theorem cell13_arrivals :
    iter 143 33937977106 = 1 ∧ iter 246 305441793953 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33937977106 ↔ P 305441793953 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 33937977106 ≠ iter k 305441793953 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3596: u = 11427 + 3596*32768 = 117845155, B = 67878809362, arrivals 182/247. -/
theorem cell14_arrivals :
    iter 182 67878809362 = 1 ∧ iter 247 610909284257 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67878809362 ↔ P 610909284257 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 67878809362 ≠ iter k 610909284257 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3596: u = 27811 + 3596*131072 = 471362723, B = 271504928530, arrivals 184/249. -/
theorem cell16_arrivals :
    iter 184 271504928530 = 1 ∧ iter 249 2443544356769 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271504928530 ↔ P 2443544356769 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 271504928530 ≠ iter k 2443544356769 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3596: u = 224419 + 3596*262144 = 942894243, B = 543107084050, arrivals 123/185. -/
theorem cell17_arrivals :
    iter 123 543107084050 = 1 ∧ iter 185 4887963756449 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 543107084050 ↔ P 4887963756449 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 184, value 2. -/
theorem cell17_meet : iter 184 543107084050 = iter 184 4887963756449 := by
  decide +kernel
/-- Cell 18 at j = 3596: u = 93347 + 3596*524288 = 1885432995, B = 1086009405202, arrivals 167/167. -/
theorem cell18_arrivals :
    iter 167 1086009405202 = 1 ∧ iter 167 9774084646817 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1086009405202 ↔ P 9774084646817 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 48, value 121076930. -/
theorem cell18_meet : iter 48 1086009405202 = iter 48 9774084646817 := by
  decide +kernel
/-- Cell 28 at j = 3596: u = 409824419 + 3596*452984832 = 1629343280291, B = 938501729447698, arrivals 237/237. -/
theorem cell28_arrivals :
    iter 237 938501729447698 = 1 ∧ iter 237 8446515565029281 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 938501729447698 ↔ P 8446515565029281 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 55, value 66212187842. -/
theorem cell28_meet : iter 55 938501729447698 = iter 55 8446515565029281 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3596: [9, 12, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2121395986 ≠ iter k 19092563873 ∧
    iter k 16972279570 ≠ iter k 152750516129 ∧
    iter k 33937977106 ≠ iter k 305441793953 ∧
    iter k 67878809362 ≠ iter k 610909284257 ∧
    iter k 271504928530 ≠ iter k 2443544356769 :=
  ⟨cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3596
