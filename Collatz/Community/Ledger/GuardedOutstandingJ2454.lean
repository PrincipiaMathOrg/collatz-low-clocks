set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2454.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2454, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2454 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2454.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2454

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










/-- Cell 0 at j = 2454: u = 0 + 2454*2 = 4908, B = 2827090, arrivals 74/158. -/
theorem cell0_arrivals :
    iter 74 2827090 = 1 ∧ iter 158 25443809 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2827090 ↔ P 25443809 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 157, value 2. -/
theorem cell0_meet : iter 157 2827090 = iter 157 25443809 := by
  decide +kernel
/-- Cell 1 at j = 2454: u = 1 + 2454*4 = 9817, B = 5654674, arrivals 75/75. -/
theorem cell1_arrivals :
    iter 75 5654674 = 1 ∧ iter 75 50892065 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5654674 ↔ P 50892065 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 23, value 119414. -/
theorem cell1_meet : iter 23 5654674 = iter 23 50892065 := by
  decide +kernel
/-- Cell 2 at j = 2454: u = 7 + 2454*8 = 19639, B = 11312146, arrivals 76/179. -/
theorem cell2_arrivals :
    iter 76 11312146 = 1 ∧ iter 179 101809313 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11312146 ↔ P 101809313 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11312146 ≠ iter k 101809313 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2454: u = 11 + 2454*16 = 39275, B = 22622482, arrivals 77/180. -/
theorem cell3_arrivals :
    iter 77 22622482 = 1 ∧ iter 180 203602337 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22622482 ↔ P 203602337 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22622482 ≠ iter k 203602337 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2454: u = 19 + 2454*32 = 78547, B = 45243154, arrivals 78/78. -/
theorem cell4_arrivals :
    iter 78 45243154 = 1 ∧ iter 78 407188385 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45243154 ↔ P 407188385 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 63, value 38. -/
theorem cell4_meet : iter 63 45243154 = iter 63 407188385 := by
  decide +kernel
/-- Cell 5 at j = 2454: u = 3 + 2454*64 = 157059, B = 90466066, arrivals 117/163. -/
theorem cell5_arrivals :
    iter 117 90466066 = 1 ∧ iter 163 814194593 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90466066 ↔ P 814194593 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 162, value 2. -/
theorem cell5_meet : iter 162 90466066 = iter 162 814194593 := by
  decide +kernel
/-- Cell 6 at j = 2454: u = 99 + 2454*128 = 314211, B = 180985618, arrivals 156/202. -/
theorem cell6_arrivals :
    iter 156 180985618 = 1 ∧ iter 202 1628870561 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180985618 ↔ P 1628870561 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 201, value 2. -/
theorem cell6_meet : iter 201 180985618 = iter 201 1628870561 := by
  decide +kernel
/-- Cell 7 at j = 2454: u = 35 + 2454*256 = 628259, B = 361877266, arrivals 81/81. -/
theorem cell7_arrivals :
    iter 81 361877266 = 1 ∧ iter 81 3256895393 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 361877266 ↔ P 3256895393 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 36, value 226685. -/
theorem cell7_meet : iter 36 361877266 = iter 36 3256895393 := by
  decide +kernel
/-- Cell 8 at j = 2454: u = 419 + 2454*512 = 1256867, B = 723955474, arrivals 158/185. -/
theorem cell8_arrivals :
    iter 158 723955474 = 1 ∧ iter 185 6515599265 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 723955474 ↔ P 6515599265 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 723955474 ≠ iter k 6515599265 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2454: u = 675 + 2454*1024 = 2513571, B = 1447816978, arrivals 121/121. -/
theorem cell9_arrivals :
    iter 121 1447816978 = 1 ∧ iter 121 13030352801 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1447816978 ↔ P 13030352801 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 44, value 69730895. -/
theorem cell9_meet : iter 44 1447816978 = iter 44 13030352801 := by
  decide +kernel
/-- Cell 10 at j = 2454: u = 163 + 2454*2048 = 5025955, B = 2894950162, arrivals 111/130. -/
theorem cell10_arrivals :
    iter 111 2894950162 = 1 ∧ iter 130 26054551457 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2894950162 ↔ P 26054551457 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2894950162 ≠ iter k 26054551457 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2454: u = 1187 + 2454*4096 = 10052771, B = 5790396178, arrivals 253/253. -/
theorem cell11_arrivals :
    iter 253 5790396178 = 1 ∧ iter 253 52113565601 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5790396178 ↔ P 52113565601 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 51586490. -/
theorem cell11_meet : iter 29 5790396178 = iter 29 52113565601 := by
  decide +kernel
/-- Cell 12 at j = 2454: u = 7331 + 2454*8192 = 20110499, B = 11583647506, arrivals 189/189. -/
theorem cell12_arrivals :
    iter 189 11583647506 = 1 ∧ iter 189 104252827553 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11583647506 ↔ P 104252827553 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 67, value 3927170. -/
theorem cell12_meet : iter 67 11583647506 = iter 67 104252827553 := by
  decide +kernel
/-- Cell 13 at j = 2454: u = 3235 + 2454*16384 = 40209571, B = 23160712978, arrivals 228/117. -/
theorem cell13_arrivals :
    iter 228 23160712978 = 1 ∧ iter 117 208446416801 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23160712978 ↔ P 208446416801 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23160712978 ≠ iter k 208446416801 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2454: u = 11427 + 2454*32768 = 80424099, B = 46324281106, arrivals 126/126. -/
theorem cell14_arrivals :
    iter 126 46324281106 = 1 ∧ iter 126 416918529953 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46324281106 ↔ P 416918529953 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 87, value 294806. -/
theorem cell14_meet : iter 87 46324281106 = iter 87 416918529953 := by
  decide +kernel
/-- Cell 16 at j = 2454: u = 27811 + 2454*131072 = 321678499, B = 185286815506, arrivals 201/201. -/
theorem cell16_arrivals :
    iter 201 185286815506 = 1 ∧ iter 201 1667581339553 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185286815506 ↔ P 1667581339553 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 77377286. -/
theorem cell16_meet : iter 35 185286815506 = iter 35 1667581339553 := by
  decide +kernel
/-- Cell 17 at j = 2454: u = 224419 + 2454*262144 = 643525795, B = 370670858002, arrivals 175/213. -/
theorem cell17_arrivals :
    iter 175 370670858002 = 1 ∧ iter 213 3336037722017 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 370670858002 ↔ P 3336037722017 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 212, value 2. -/
theorem cell17_meet : iter 212 370670858002 = iter 212 3336037722017 := by
  decide +kernel
/-- Cell 18 at j = 2454: u = 93347 + 2454*524288 = 1286696099, B = 741136953106, arrivals 195/203. -/
theorem cell18_arrivals :
    iter 195 741136953106 = 1 ∧ iter 203 6670232577953 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 741136953106 ↔ P 6670232577953 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 202, value 2. -/
theorem cell18_meet : iter 202 741136953106 = iter 202 6670232577953 := by
  decide +kernel
/-- Cell 28 at j = 2454: u = 409824419 + 2454*452984832 = 1112034602147, B = 640531930836754, arrivals 341/238. -/
theorem cell28_arrivals :
    iter 341 640531930836754 = 1 ∧ iter 238 5764787377530785 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 640531930836754 ↔ P 5764787377530785 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 640531930836754 ≠ iter k 5764787377530785 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2454: [2, 3, 8, 10, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11312146 ≠ iter k 101809313 ∧
    iter k 22622482 ≠ iter k 203602337 ∧
    iter k 723955474 ≠ iter k 6515599265 ∧
    iter k 2894950162 ≠ iter k 26054551457 ∧
    iter k 23160712978 ≠ iter k 208446416801 ∧
    iter k 640531930836754 ≠ iter k 5764787377530785 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell10_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2454
