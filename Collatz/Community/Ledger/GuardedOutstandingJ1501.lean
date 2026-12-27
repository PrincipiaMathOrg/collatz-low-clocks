set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1501.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1501, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1501 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1501.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1501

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










/-- Cell 0 at j = 1501: u = 0 + 1501*2 = 3002, B = 1729234, arrivals 70/116. -/
theorem cell0_arrivals :
    iter 70 1729234 = 1 ∧ iter 116 15563105 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1729234 ↔ P 15563105 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 115, value 2. -/
theorem cell0_meet : iter 115 1729234 = iter 115 15563105 := by
  decide +kernel
/-- Cell 1 at j = 1501: u = 1 + 1501*4 = 6005, B = 3458962, arrivals 125/136. -/
theorem cell1_arrivals :
    iter 125 3458962 = 1 ∧ iter 136 31130657 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3458962 ↔ P 31130657 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3458962 ≠ iter k 31130657 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1501: u = 7 + 1501*8 = 12015, B = 6920722, arrivals 80/121. -/
theorem cell2_arrivals :
    iter 80 6920722 = 1 ∧ iter 121 62286497 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6920722 ↔ P 62286497 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6920722 ≠ iter k 62286497 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1501: u = 11 + 1501*16 = 24027, B = 13839634, arrivals 138/138. -/
theorem cell3_arrivals :
    iter 138 13839634 = 1 ∧ iter 138 124556705 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13839634 ↔ P 124556705 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 27, value 1479566. -/
theorem cell3_meet : iter 27 13839634 = iter 27 124556705 := by
  decide +kernel
/-- Cell 4 at j = 1501: u = 19 + 1501*32 = 48051, B = 27677458, arrivals 147/174. -/
theorem cell4_arrivals :
    iter 147 27677458 = 1 ∧ iter 174 249097121 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27677458 ↔ P 249097121 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 27677458 ≠ iter k 249097121 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1501: u = 3 + 1501*64 = 96067, B = 55334674, arrivals 140/75. -/
theorem cell5_arrivals :
    iter 140 55334674 = 1 ∧ iter 75 498012065 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55334674 ↔ P 498012065 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 55334674 ≠ iter k 498012065 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1501: u = 99 + 1501*128 = 192227, B = 110722834, arrivals 214/214. -/
theorem cell6_arrivals :
    iter 214 110722834 = 1 ∧ iter 214 996505505 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110722834 ↔ P 996505505 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 107, value 3215. -/
theorem cell6_meet : iter 107 110722834 = iter 107 996505505 := by
  decide +kernel
/-- Cell 7 at j = 1501: u = 35 + 1501*256 = 384291, B = 221351698, arrivals 142/169. -/
theorem cell7_arrivals :
    iter 142 221351698 = 1 ∧ iter 169 1992165281 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221351698 ↔ P 1992165281 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 221351698 ≠ iter k 1992165281 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1501: u = 419 + 1501*512 = 768931, B = 442904338, arrivals 216/216. -/
theorem cell8_arrivals :
    iter 216 442904338 = 1 ∧ iter 216 3986139041 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 442904338 ↔ P 3986139041 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 150, value 47. -/
theorem cell8_meet : iter 150 442904338 = iter 150 3986139041 := by
  decide +kernel
/-- Cell 9 at j = 1501: u = 675 + 1501*1024 = 1537699, B = 885714706, arrivals 128/152. -/
theorem cell9_arrivals :
    iter 128 885714706 = 1 ∧ iter 152 7971432353 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 885714706 ↔ P 7971432353 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 151, value 2. -/
theorem cell9_meet : iter 151 885714706 = iter 151 7971432353 := by
  decide +kernel
/-- Cell 10 at j = 1501: u = 163 + 1501*2048 = 3074211, B = 1770745618, arrivals 172/199. -/
theorem cell10_arrivals :
    iter 172 1770745618 = 1 ∧ iter 199 15936710561 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1770745618 ↔ P 15936710561 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1770745618 ≠ iter k 15936710561 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1501: u = 1187 + 1501*4096 = 6149283, B = 3541987090, arrivals 238/173. -/
theorem cell11_arrivals :
    iter 238 3541987090 = 1 ∧ iter 173 31877883809 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3541987090 ↔ P 31877883809 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3541987090 ≠ iter k 31877883809 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1501: u = 7331 + 1501*8192 = 12303523, B = 7086829330, arrivals 247/147. -/
theorem cell12_arrivals :
    iter 247 7086829330 = 1 ∧ iter 147 63781463969 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7086829330 ↔ P 63781463969 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 246, value 2. -/
theorem cell12_meet : iter 246 7086829330 = iter 246 63781463969 := by
  decide +kernel
/-- Cell 13 at j = 1501: u = 3235 + 1501*16384 = 24595619, B = 14167076626, arrivals 148/129. -/
theorem cell13_arrivals :
    iter 148 14167076626 = 1 ∧ iter 129 127503689633 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14167076626 ↔ P 127503689633 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 14167076626 ≠ iter k 127503689633 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1501: u = 11427 + 1501*32768 = 49196195, B = 28337008402, arrivals 249/165. -/
theorem cell14_arrivals :
    iter 249 28337008402 = 1 ∧ iter 165 255033075617 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28337008402 ↔ P 255033075617 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 248, value 2. -/
theorem cell14_meet : iter 248 28337008402 = iter 248 255033075617 := by
  decide +kernel
/-- Cell 16 at j = 1501: u = 27811 + 1501*131072 = 196766883, B = 113337724690, arrivals 159/224. -/
theorem cell16_arrivals :
    iter 159 113337724690 = 1 ∧ iter 224 1020039522209 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113337724690 ↔ P 1020039522209 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 113337724690 ≠ iter k 1020039522209 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1501: u = 224419 + 1501*262144 = 393702563, B = 226772676370, arrivals 95/179. -/
theorem cell17_arrivals :
    iter 95 226772676370 = 1 ∧ iter 179 2040954087329 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226772676370 ↔ P 2040954087329 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 178, value 2. -/
theorem cell17_meet : iter 178 226772676370 = iter 178 2040954087329 := by
  decide +kernel
/-- Cell 18 at j = 1501: u = 93347 + 1501*524288 = 787049635, B = 453340589842, arrivals 88/207. -/
theorem cell18_arrivals :
    iter 88 453340589842 = 1 ∧ iter 207 4080065308577 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 453340589842 ↔ P 4080065308577 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 453340589842 ≠ iter k 4080065308577 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1501: u = 409824419 + 1501*452984832 = 680340057251, B = 391875872976658, arrivals 226/226. -/
theorem cell28_arrivals :
    iter 226 391875872976658 = 1 ∧ iter 226 3526882856789921 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 391875872976658 ↔ P 3526882856789921 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 11506680065. -/
theorem cell28_meet : iter 42 391875872976658 = iter 42 3526882856789921 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 1501: [1, 2, 4, 5, 7, 10, 11, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3458962 ≠ iter k 31130657 ∧
    iter k 6920722 ≠ iter k 62286497 ∧
    iter k 27677458 ≠ iter k 249097121 ∧
    iter k 55334674 ≠ iter k 498012065 ∧
    iter k 221351698 ≠ iter k 1992165281 ∧
    iter k 1770745618 ≠ iter k 15936710561 ∧
    iter k 3541987090 ≠ iter k 31877883809 ∧
    iter k 14167076626 ≠ iter k 127503689633 ∧
    iter k 113337724690 ≠ iter k 1020039522209 ∧
    iter k 453340589842 ≠ iter k 4080065308577 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1501
