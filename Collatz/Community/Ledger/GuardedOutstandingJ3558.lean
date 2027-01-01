set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3558.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3558, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3558 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3558.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3558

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










/-- Cell 0 at j = 3558: u = 0 + 3558*2 = 7116, B = 4098898, arrivals 57/76. -/
theorem cell0_arrivals :
    iter 57 4098898 = 1 ∧ iter 76 36890081 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4098898 ↔ P 36890081 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4098898 ≠ iter k 36890081 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3558: u = 1 + 3558*4 = 14233, B = 8198290, arrivals 77/150. -/
theorem cell1_arrivals :
    iter 77 8198290 = 1 ∧ iter 150 73784609 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8198290 ↔ P 73784609 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8198290 ≠ iter k 73784609 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3558: u = 7 + 3558*8 = 28471, B = 16399378, arrivals 124/170. -/
theorem cell2_arrivals :
    iter 124 16399378 = 1 ∧ iter 170 147594401 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16399378 ↔ P 147594401 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 169, value 2. -/
theorem cell2_meet : iter 169 16399378 = iter 169 147594401 := by
  decide +kernel
/-- Cell 3 at j = 3558: u = 11 + 3558*16 = 56939, B = 32796946, arrivals 171/144. -/
theorem cell3_arrivals :
    iter 171 32796946 = 1 ∧ iter 144 295172513 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32796946 ↔ P 295172513 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 32796946 ≠ iter k 295172513 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3558: u = 19 + 3558*32 = 113875, B = 65592082, arrivals 153/153. -/
theorem cell4_arrivals :
    iter 153 65592082 = 1 ∧ iter 153 590328737 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65592082 ↔ P 590328737 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 72, value 6257. -/
theorem cell4_meet : iter 72 65592082 = iter 72 590328737 := by
  decide +kernel
/-- Cell 5 at j = 3558: u = 3 + 3558*64 = 227715, B = 131163922, arrivals 154/154. -/
theorem cell5_arrivals :
    iter 154 131163922 = 1 ∧ iter 154 1180475297 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131163922 ↔ P 1180475297 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 7386302. -/
theorem cell5_meet : iter 20 131163922 = iter 20 1180475297 := by
  decide +kernel
/-- Cell 6 at j = 3558: u = 99 + 3558*128 = 455523, B = 262381330, arrivals 131/147. -/
theorem cell6_arrivals :
    iter 131 262381330 = 1 ∧ iter 147 2361431969 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262381330 ↔ P 2361431969 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 146, value 2. -/
theorem cell6_meet : iter 146 262381330 = iter 146 2361431969 := by
  decide +kernel
/-- Cell 7 at j = 3558: u = 35 + 3558*256 = 910883, B = 524668690, arrivals 148/83. -/
theorem cell7_arrivals :
    iter 148 524668690 = 1 ∧ iter 83 4722018209 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 524668690 ↔ P 4722018209 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 524668690 ≠ iter k 4722018209 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3558: u = 419 + 3558*512 = 1822115, B = 1049538322, arrivals 133/149. -/
theorem cell8_arrivals :
    iter 133 1049538322 = 1 ∧ iter 149 9445844897 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1049538322 ↔ P 9445844897 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 148, value 2. -/
theorem cell8_meet : iter 148 1049538322 = iter 148 9445844897 := by
  decide +kernel
/-- Cell 9 at j = 3558: u = 675 + 3558*1024 = 3644067, B = 2098982674, arrivals 204/177. -/
theorem cell9_arrivals :
    iter 204 2098982674 = 1 ∧ iter 177 18890844065 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2098982674 ↔ P 18890844065 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2098982674 ≠ iter k 18890844065 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3558: u = 163 + 3558*2048 = 7286947, B = 4197281554, arrivals 121/121. -/
theorem cell10_arrivals :
    iter 121 4197281554 = 1 ∧ iter 121 37775533985 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4197281554 ↔ P 37775533985 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 84, value 23744. -/
theorem cell10_meet : iter 84 4197281554 = iter 84 37775533985 := by
  decide +kernel
/-- Cell 11 at j = 3558: u = 1187 + 3558*4096 = 14574755, B = 8395058962, arrivals 225/225. -/
theorem cell11_arrivals :
    iter 225 8395058962 = 1 ∧ iter 225 75555530657 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8395058962 ↔ P 75555530657 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 59, value 2998415. -/
theorem cell11_meet : iter 59 8395058962 = iter 59 75555530657 := by
  decide +kernel
/-- Cell 12 at j = 3558: u = 7331 + 3558*8192 = 29154467, B = 16792973074, arrivals 137/180. -/
theorem cell12_arrivals :
    iter 137 16792973074 = 1 ∧ iter 180 151136757665 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16792973074 ↔ P 151136757665 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16792973074 ≠ iter k 151136757665 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3558: u = 3235 + 3558*16384 = 58297507, B = 33579364114, arrivals 154/143. -/
theorem cell13_arrivals :
    iter 154 33579364114 = 1 ∧ iter 143 302214277025 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33579364114 ↔ P 302214277025 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 33579364114 ≠ iter k 302214277025 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3558: u = 11427 + 3558*32768 = 116599971, B = 67161583378, arrivals 155/155. -/
theorem cell14_arrivals :
    iter 155 67161583378 = 1 ∧ iter 155 604454250401 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67161583378 ↔ P 604454250401 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 110, value 335. -/
theorem cell14_meet : iter 110 67161583378 = iter 110 604454250401 := by
  decide +kernel
/-- Cell 16 at j = 3558: u = 27811 + 3558*131072 = 466381987, B = 268636024594, arrivals 157/157. -/
theorem cell16_arrivals :
    iter 157 268636024594 = 1 ∧ iter 157 2417724221345 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268636024594 ↔ P 2417724221345 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 112, value 335. -/
theorem cell16_meet : iter 112 268636024594 = iter 112 2417724221345 := by
  decide +kernel
/-- Cell 17 at j = 3558: u = 224419 + 3558*262144 = 932932771, B = 537369276178, arrivals 139/231. -/
theorem cell17_arrivals :
    iter 139 537369276178 = 1 ∧ iter 231 4836323485601 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 537369276178 ↔ P 4836323485601 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 230, value 2. -/
theorem cell17_meet : iter 230 537369276178 = iter 230 4836323485601 := by
  decide +kernel
/-- Cell 18 at j = 3558: u = 93347 + 3558*524288 = 1865510051, B = 1074533789458, arrivals 159/159. -/
theorem cell18_arrivals :
    iter 159 1074533789458 = 1 ∧ iter 159 9670804105121 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1074533789458 ↔ P 9670804105121 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 38, value 168275279. -/
theorem cell18_meet : iter 38 1074533789458 = iter 38 9670804105121 := by
  decide +kernel
/-- Cell 28 at j = 3558: u = 409824419 + 3558*452984832 = 1612129856675, B = 928586797444882, arrivals 237/283. -/
theorem cell28_arrivals :
    iter 237 928586797444882 = 1 ∧ iter 283 8357281177003937 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 928586797444882 ↔ P 8357281177003937 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 282, value 2. -/
theorem cell28_meet : iter 282 928586797444882 = iter 282 8357281177003937 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3558: [0, 1, 3, 7, 9, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4098898 ≠ iter k 36890081 ∧
    iter k 8198290 ≠ iter k 73784609 ∧
    iter k 32796946 ≠ iter k 295172513 ∧
    iter k 524668690 ≠ iter k 4722018209 ∧
    iter k 2098982674 ≠ iter k 18890844065 ∧
    iter k 16792973074 ≠ iter k 151136757665 ∧
    iter k 33579364114 ≠ iter k 302214277025 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell7_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ3558
