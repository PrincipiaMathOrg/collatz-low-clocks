set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2478.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2478, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2478 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2478.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2478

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










/-- Cell 0 at j = 2478: u = 0 + 2478*2 = 4956, B = 2854738, arrivals 185/158. -/
theorem cell0_arrivals :
    iter 185 2854738 = 1 ∧ iter 158 25692641 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2854738 ↔ P 25692641 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2854738 ≠ iter k 25692641 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2478: u = 1 + 2478*4 = 9913, B = 5709970, arrivals 178/132. -/
theorem cell1_arrivals :
    iter 178 5709970 = 1 ∧ iter 132 51389729 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5709970 ↔ P 51389729 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 177, value 2. -/
theorem cell1_meet : iter 177 5709970 = iter 177 51389729 := by
  decide +kernel
/-- Cell 2 at j = 2478: u = 7 + 2478*8 = 19831, B = 11422738, arrivals 141/160. -/
theorem cell2_arrivals :
    iter 141 11422738 = 1 ∧ iter 160 102804641 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11422738 ↔ P 102804641 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11422738 ≠ iter k 102804641 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2478: u = 11 + 2478*16 = 39659, B = 22843666, arrivals 142/161. -/
theorem cell3_arrivals :
    iter 142 22843666 = 1 ∧ iter 161 205592993 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22843666 ↔ P 205592993 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22843666 ≠ iter k 205592993 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2478: u = 19 + 2478*32 = 79315, B = 45685522, arrivals 73/143. -/
theorem cell4_arrivals :
    iter 73 45685522 = 1 ∧ iter 143 411169697 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45685522 ↔ P 411169697 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 142, value 2. -/
theorem cell4_meet : iter 142 45685522 = iter 142 411169697 := by
  decide +kernel
/-- Cell 5 at j = 2478: u = 3 + 2478*64 = 158595, B = 91350802, arrivals 163/109. -/
theorem cell5_arrivals :
    iter 163 91350802 = 1 ∧ iter 109 822157217 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91350802 ↔ P 822157217 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 162, value 2. -/
theorem cell5_meet : iter 162 91350802 = iter 162 822157217 := by
  decide +kernel
/-- Cell 6 at j = 2478: u = 99 + 2478*128 = 317283, B = 182755090, arrivals 145/145. -/
theorem cell6_arrivals :
    iter 145 182755090 = 1 ∧ iter 145 1644795809 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182755090 ↔ P 1644795809 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 130, value 38. -/
theorem cell6_meet : iter 130 182755090 = iter 130 1644795809 := by
  decide +kernel
/-- Cell 7 at j = 2478: u = 35 + 2478*256 = 634403, B = 365416210, arrivals 138/138. -/
theorem cell7_arrivals :
    iter 138 365416210 = 1 ∧ iter 138 3288745889 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 365416210 ↔ P 3288745889 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 41, value 64379. -/
theorem cell7_meet : iter 41 365416210 = iter 41 3288745889 := by
  decide +kernel
/-- Cell 8 at j = 2478: u = 419 + 2478*512 = 1269155, B = 731033362, arrivals 166/166. -/
theorem cell8_arrivals :
    iter 166 731033362 = 1 ∧ iter 166 6579300257 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 731033362 ↔ P 6579300257 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 82334117. -/
theorem cell8_meet : iter 19 731033362 = iter 19 6579300257 := by
  decide +kernel
/-- Cell 9 at j = 2478: u = 675 + 2478*1024 = 2538147, B = 1461972754, arrivals 167/78. -/
theorem cell9_arrivals :
    iter 167 1461972754 = 1 ∧ iter 78 13157754785 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1461972754 ↔ P 13157754785 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1461972754 ≠ iter k 13157754785 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2478: u = 163 + 2478*2048 = 5075107, B = 2923261714, arrivals 111/179. -/
theorem cell10_arrivals :
    iter 111 2923261714 = 1 ∧ iter 179 26309355425 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2923261714 ↔ P 26309355425 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 178, value 2. -/
theorem cell10_meet : iter 178 2923261714 = iter 178 26309355425 := by
  decide +kernel
/-- Cell 11 at j = 2478: u = 1187 + 2478*4096 = 10151075, B = 5847019282, arrivals 188/196. -/
theorem cell11_arrivals :
    iter 188 5847019282 = 1 ∧ iter 196 52623173537 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5847019282 ↔ P 52623173537 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 195, value 2. -/
theorem cell11_meet : iter 195 5847019282 = iter 195 52623173537 := by
  decide +kernel
/-- Cell 12 at j = 2478: u = 7331 + 2478*8192 = 20307107, B = 11696893714, arrivals 151/113. -/
theorem cell12_arrivals :
    iter 151 11696893714 = 1 ∧ iter 113 105272043425 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11696893714 ↔ P 105272043425 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 150, value 2. -/
theorem cell12_meet : iter 150 11696893714 = iter 150 105272043425 := by
  decide +kernel
/-- Cell 13 at j = 2478: u = 3235 + 2478*16384 = 40602787, B = 23387205394, arrivals 255/228. -/
theorem cell13_arrivals :
    iter 255 23387205394 = 1 ∧ iter 228 210484848545 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23387205394 ↔ P 210484848545 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23387205394 ≠ iter k 210484848545 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2478: u = 11427 + 2478*32768 = 81210531, B = 46777265938, arrivals 99/153. -/
theorem cell14_arrivals :
    iter 99 46777265938 = 1 ∧ iter 153 420995393441 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46777265938 ↔ P 420995393441 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 152, value 2. -/
theorem cell14_meet : iter 152 46777265938 = iter 152 420995393441 := by
  decide +kernel
/-- Cell 16 at j = 2478: u = 27811 + 2478*131072 = 324824227, B = 187098754834, arrivals 193/193. -/
theorem cell16_arrivals :
    iter 193 187098754834 = 1 ∧ iter 193 1683888793505 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187098754834 ↔ P 1683888793505 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 312535865. -/
theorem cell16_meet : iter 33 187098754834 = iter 33 1683888793505 := by
  decide +kernel
/-- Cell 17 at j = 2478: u = 224419 + 2478*262144 = 649817251, B = 374294736658, arrivals 86/186. -/
theorem cell17_arrivals :
    iter 86 374294736658 = 1 ∧ iter 186 3368652629921 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 374294736658 ↔ P 3368652629921 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 185, value 2. -/
theorem cell17_meet : iter 185 374294736658 = iter 185 3368652629921 := by
  decide +kernel
/-- Cell 18 at j = 2478: u = 93347 + 2478*524288 = 1299279011, B = 748384710418, arrivals 187/149. -/
theorem cell18_arrivals :
    iter 187 748384710418 = 1 ∧ iter 149 6735462393761 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 748384710418 ↔ P 6735462393761 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 186, value 2. -/
theorem cell18_meet : iter 186 748384710418 = iter 186 6735462393761 := by
  decide +kernel
/-- Cell 28 at j = 2478: u = 409824419 + 2478*452984832 = 1122906238115, B = 646793993154322, arrivals 219/227. -/
theorem cell28_arrivals :
    iter 219 646793993154322 = 1 ∧ iter 227 5821145938388897 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 646793993154322 ↔ P 5821145938388897 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 226, value 2. -/
theorem cell28_meet : iter 226 646793993154322 = iter 226 5821145938388897 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2478: [0, 2, 3, 9, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2854738 ≠ iter k 25692641 ∧
    iter k 11422738 ≠ iter k 102804641 ∧
    iter k 22843666 ≠ iter k 205592993 ∧
    iter k 1461972754 ≠ iter k 13157754785 ∧
    iter k 23387205394 ≠ iter k 210484848545 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell9_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ2478
