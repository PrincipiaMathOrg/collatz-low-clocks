set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2333.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2333, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2333 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2333.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2333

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










/-- Cell 0 at j = 2333: u = 0 + 2333*2 = 4666, B = 2687698, arrivals 93/207. -/
theorem cell0_arrivals :
    iter 93 2687698 = 1 ∧ iter 207 24189281 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2687698 ↔ P 24189281 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 206, value 2. -/
theorem cell0_meet : iter 206 2687698 = iter 206 24189281 := by
  decide +kernel
/-- Cell 1 at j = 2333: u = 1 + 2333*4 = 9333, B = 5375890, arrivals 94/170. -/
theorem cell1_arrivals :
    iter 94 5375890 = 1 ∧ iter 170 48383009 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5375890 ↔ P 48383009 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 169, value 2. -/
theorem cell1_meet : iter 169 5375890 = iter 169 48383009 := by
  decide +kernel
/-- Cell 2 at j = 2333: u = 7 + 2333*8 = 18671, B = 10754578, arrivals 171/106. -/
theorem cell2_arrivals :
    iter 171 10754578 = 1 ∧ iter 106 96791201 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10754578 ↔ P 96791201 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10754578 ≠ iter k 96791201 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2333: u = 11 + 2333*16 = 37339, B = 21507346, arrivals 69/153. -/
theorem cell3_arrivals :
    iter 69 21507346 = 1 ∧ iter 153 193566113 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21507346 ↔ P 193566113 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 152, value 2. -/
theorem cell3_meet : iter 152 21507346 = iter 152 193566113 := by
  decide +kernel
/-- Cell 4 at j = 2333: u = 19 + 2333*32 = 74675, B = 43012882, arrivals 127/173. -/
theorem cell4_arrivals :
    iter 127 43012882 = 1 ∧ iter 173 387115937 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43012882 ↔ P 387115937 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 172, value 2. -/
theorem cell4_meet : iter 172 43012882 = iter 172 387115937 := by
  decide +kernel
/-- Cell 5 at j = 2333: u = 3 + 2333*64 = 149315, B = 86005522, arrivals 174/212. -/
theorem cell5_arrivals :
    iter 174 86005522 = 1 ∧ iter 212 774049697 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86005522 ↔ P 774049697 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 211, value 2. -/
theorem cell5_meet : iter 211 86005522 = iter 211 774049697 := by
  decide +kernel
/-- Cell 6 at j = 2333: u = 99 + 2333*128 = 298723, B = 172064530, arrivals 151/151. -/
theorem cell6_arrivals :
    iter 151 172064530 = 1 ∧ iter 151 1548580769 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172064530 ↔ P 1548580769 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 54, value 5899709. -/
theorem cell6_meet : iter 54 172064530 = iter 54 1548580769 := by
  decide +kernel
/-- Cell 7 at j = 2333: u = 35 + 2333*256 = 597283, B = 344035090, arrivals 100/100. -/
theorem cell7_arrivals :
    iter 100 344035090 = 1 ∧ iter 100 3096315809 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 344035090 ↔ P 3096315809 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 33, value 574688. -/
theorem cell7_meet : iter 33 344035090 = iter 33 3096315809 := by
  decide +kernel
/-- Cell 8 at j = 2333: u = 419 + 2333*512 = 1194915, B = 688271122, arrivals 139/139. -/
theorem cell8_arrivals :
    iter 139 688271122 = 1 ∧ iter 139 6194440097 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 688271122 ↔ P 6194440097 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 43, value 7366457. -/
theorem cell8_meet : iter 43 688271122 = iter 43 6194440097 := by
  decide +kernel
/-- Cell 9 at j = 2333: u = 675 + 2333*1024 = 2389667, B = 1376448274, arrivals 178/178. -/
theorem cell9_arrivals :
    iter 178 1376448274 = 1 ∧ iter 178 12388034465 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1376448274 ↔ P 12388034465 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 49, value 2071676. -/
theorem cell9_meet : iter 49 1376448274 = iter 49 12388034465 := by
  decide +kernel
/-- Cell 10 at j = 2333: u = 163 + 2333*2048 = 4778147, B = 2752212754, arrivals 141/141. -/
theorem cell10_arrivals :
    iter 141 2752212754 = 1 ∧ iter 141 24769914785 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2752212754 ↔ P 24769914785 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 114, value 209. -/
theorem cell10_meet : iter 114 2752212754 = iter 114 24769914785 := by
  decide +kernel
/-- Cell 11 at j = 2333: u = 1187 + 2333*4096 = 9557155, B = 5504921362, arrivals 226/180. -/
theorem cell11_arrivals :
    iter 226 5504921362 = 1 ∧ iter 180 49544292257 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5504921362 ↔ P 49544292257 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 225, value 2. -/
theorem cell11_meet : iter 225 5504921362 = iter 225 49544292257 := by
  decide +kernel
/-- Cell 12 at j = 2333: u = 7331 + 2333*8192 = 19119267, B = 11012697874, arrivals 181/303. -/
theorem cell12_arrivals :
    iter 181 11012697874 = 1 ∧ iter 303 99114280865 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11012697874 ↔ P 99114280865 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 302, value 2. -/
theorem cell12_meet : iter 302 11012697874 = iter 302 99114280865 := by
  decide +kernel
/-- Cell 13 at j = 2333: u = 3235 + 2333*16384 = 38227107, B = 22018813714, arrivals 174/174. -/
theorem cell13_arrivals :
    iter 174 22018813714 = 1 ∧ iter 174 198169323425 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22018813714 ↔ P 198169323425 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 103, value 42086. -/
theorem cell13_meet : iter 103 22018813714 = iter 103 198169323425 := by
  decide +kernel
/-- Cell 14 at j = 2333: u = 11427 + 2333*32768 = 76459171, B = 44040482578, arrivals 183/229. -/
theorem cell14_arrivals :
    iter 183 44040482578 = 1 ∧ iter 229 396364343201 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44040482578 ↔ P 396364343201 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 228, value 2. -/
theorem cell14_meet : iter 228 44040482578 = iter 228 396364343201 := by
  decide +kernel
/-- Cell 16 at j = 2333: u = 27811 + 2333*131072 = 305818787, B = 176151621394, arrivals 139/250. -/
theorem cell16_arrivals :
    iter 139 176151621394 = 1 ∧ iter 250 1585364592545 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176151621394 ↔ P 1585364592545 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 176151621394 ≠ iter k 1585364592545 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2333: u = 224419 + 2333*262144 = 611806371, B = 352400469778, arrivals 102/316. -/
theorem cell17_arrivals :
    iter 102 352400469778 = 1 ∧ iter 316 3171604228001 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 352400469778 ↔ P 3171604228001 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 315, value 2. -/
theorem cell17_meet : iter 315 352400469778 = iter 315 3171604228001 := by
  decide +kernel
/-- Cell 18 at j = 2333: u = 93347 + 2333*524288 = 1223257251, B = 704596176658, arrivals 225/233. -/
theorem cell18_arrivals :
    iter 225 704596176658 = 1 ∧ iter 233 6341365589921 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 704596176658 ↔ P 6341365589921 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 232, value 2. -/
theorem cell18_meet : iter 232 704596176658 = iter 232 6341365589921 := by
  decide +kernel
/-- Cell 28 at j = 2333: u = 409824419 + 2333*452984832 = 1057223437475, B = 608960699985682, arrivals 276/200. -/
theorem cell28_arrivals :
    iter 276 608960699985682 = 1 ∧ iter 200 5480646299871137 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 608960699985682 ↔ P 5480646299871137 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 275, value 2. -/
theorem cell28_meet : iter 275 608960699985682 = iter 275 5480646299871137 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 2333: [2, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10754578 ≠ iter k 96791201 ∧
    iter k 176151621394 ≠ iter k 1585364592545 :=
  ⟨cell2_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2333
