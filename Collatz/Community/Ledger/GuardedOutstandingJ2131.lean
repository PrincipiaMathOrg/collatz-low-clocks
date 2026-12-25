set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2131.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2131, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2131 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2131.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2131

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










/-- Cell 0 at j = 2131: u = 0 + 2131*2 = 4262, B = 2454994, arrivals 134/180. -/
theorem cell0_arrivals :
    iter 134 2454994 = 1 ∧ iter 180 22094945 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2454994 ↔ P 22094945 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 179, value 2. -/
theorem cell0_meet : iter 179 2454994 = iter 179 22094945 := by
  decide +kernel
/-- Cell 1 at j = 2131: u = 1 + 2131*4 = 8525, B = 4910482, arrivals 135/135. -/
theorem cell1_arrivals :
    iter 135 4910482 = 1 ∧ iter 135 44194337 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4910482 ↔ P 44194337 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 44, value 974. -/
theorem cell1_meet : iter 44 4910482 = iter 44 44194337 := by
  decide +kernel
/-- Cell 2 at j = 2131: u = 7 + 2131*8 = 17055, B = 9823762, arrivals 174/136. -/
theorem cell2_arrivals :
    iter 174 9823762 = 1 ∧ iter 136 88413857 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9823762 ↔ P 88413857 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 173, value 2. -/
theorem cell2_meet : iter 173 9823762 = iter 173 88413857 := by
  decide +kernel
/-- Cell 3 at j = 2131: u = 11 + 2131*16 = 34107, B = 19645714, arrivals 99/99. -/
theorem cell3_arrivals :
    iter 99 19645714 = 1 ∧ iter 99 176811425 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19645714 ↔ P 176811425 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 44, value 315398. -/
theorem cell3_meet : iter 44 19645714 = iter 44 176811425 := by
  decide +kernel
/-- Cell 4 at j = 2131: u = 19 + 2131*32 = 68211, B = 39289618, arrivals 184/195. -/
theorem cell4_arrivals :
    iter 184 39289618 = 1 ∧ iter 195 353606561 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39289618 ↔ P 353606561 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 39289618 ≠ iter k 353606561 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2131: u = 3 + 2131*64 = 136387, B = 78558994, arrivals 177/158. -/
theorem cell5_arrivals :
    iter 177 78558994 = 1 ∧ iter 158 707030945 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78558994 ↔ P 707030945 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 78558994 ≠ iter k 707030945 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2131: u = 99 + 2131*128 = 272867, B = 157171474, arrivals 186/186. -/
theorem cell6_arrivals :
    iter 186 157171474 = 1 ∧ iter 186 1414543265 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157171474 ↔ P 1414543265 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 31, value 3150533. -/
theorem cell6_meet : iter 31 157171474 = iter 31 1414543265 := by
  decide +kernel
/-- Cell 7 at j = 2131: u = 35 + 2131*256 = 545571, B = 314248978, arrivals 179/179. -/
theorem cell7_arrivals :
    iter 179 314248978 = 1 ∧ iter 179 2828240801 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314248978 ↔ P 2828240801 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 106178789. -/
theorem cell7_meet : iter 19 314248978 = iter 19 2828240801 := by
  decide +kernel
/-- Cell 8 at j = 2131: u = 419 + 2131*512 = 1091491, B = 628698898, arrivals 96/180. -/
theorem cell8_arrivals :
    iter 96 628698898 = 1 ∧ iter 180 5658290081 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 628698898 ↔ P 5658290081 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 179, value 2. -/
theorem cell8_meet : iter 179 628698898 = iter 179 5658290081 := by
  decide +kernel
/-- Cell 9 at j = 2131: u = 675 + 2131*1024 = 2182819, B = 1257303826, arrivals 200/135. -/
theorem cell9_arrivals :
    iter 200 1257303826 = 1 ∧ iter 135 11315734433 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1257303826 ↔ P 11315734433 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1257303826 ≠ iter k 11315734433 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2131: u = 163 + 2131*2048 = 4364451, B = 2513923858, arrivals 182/182. -/
theorem cell10_arrivals :
    iter 182 2513923858 = 1 ∧ iter 182 22625314721 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2513923858 ↔ P 22625314721 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 73, value 39953. -/
theorem cell10_meet : iter 73 2513923858 = iter 73 22625314721 := by
  decide +kernel
/-- Cell 11 at j = 2131: u = 1187 + 2131*4096 = 8729763, B = 5028343570, arrivals 183/183. -/
theorem cell11_arrivals :
    iter 183 5028343570 = 1 ∧ iter 183 45255092129 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5028343570 ↔ P 45255092129 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 90, value 1334. -/
theorem cell11_meet : iter 90 5028343570 = iter 90 45255092129 := by
  decide +kernel
/-- Cell 12 at j = 2131: u = 7331 + 2131*8192 = 17464483, B = 10059542290, arrivals 222/222. -/
theorem cell12_arrivals :
    iter 222 10059542290 = 1 ∧ iter 222 90535880609 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10059542290 ↔ P 90535880609 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 45, value 996905. -/
theorem cell12_meet : iter 45 10059542290 = iter 45 90535880609 := by
  decide +kernel
/-- Cell 13 at j = 2131: u = 3235 + 2131*16384 = 34917539, B = 20112502546, arrivals 155/155. -/
theorem cell13_arrivals :
    iter 155 20112502546 = 1 ∧ iter 155 181012522913 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20112502546 ↔ P 181012522913 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 99, value 205031. -/
theorem cell13_meet : iter 99 20112502546 = iter 99 181012522913 := by
  decide +kernel
/-- Cell 14 at j = 2131: u = 11427 + 2131*32768 = 69840035, B = 40227860242, arrivals 102/159. -/
theorem cell14_arrivals :
    iter 102 40227860242 = 1 ∧ iter 159 362050742177 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40227860242 ↔ P 362050742177 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 40227860242 ≠ iter k 362050742177 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2131: u = 27811 + 2131*131072 = 279342243, B = 160901132050, arrivals 188/188. -/
theorem cell16_arrivals :
    iter 188 160901132050 = 1 ∧ iter 188 1448110188449 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160901132050 ↔ P 1448110188449 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 716732003. -/
theorem cell16_meet : iter 30 160901132050 = iter 30 1448110188449 := by
  decide +kernel
/-- Cell 17 at j = 2131: u = 224419 + 2131*262144 = 558853283, B = 321899491090, arrivals 159/235. -/
theorem cell17_arrivals :
    iter 159 321899491090 = 1 ∧ iter 235 2897095419809 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 321899491090 ↔ P 2897095419809 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 234, value 2. -/
theorem cell17_meet : iter 234 321899491090 = iter 234 2897095419809 := by
  decide +kernel
/-- Cell 18 at j = 2131: u = 93347 + 2131*524288 = 1117351075, B = 643594219282, arrivals 114/217. -/
theorem cell18_arrivals :
    iter 114 643594219282 = 1 ∧ iter 217 5792347973537 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 643594219282 ↔ P 5792347973537 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 643594219282 ≠ iter k 5792347973537 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2131: u = 409824419 + 2131*452984832 = 965720501411, B = 556255008812818, arrivals 168/260. -/
theorem cell28_arrivals :
    iter 168 556255008812818 = 1 ∧ iter 260 5006295079315361 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 556255008812818 ↔ P 5006295079315361 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 259, value 2. -/
theorem cell28_meet : iter 259 556255008812818 = iter 259 5006295079315361 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2131: [4, 5, 9, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 39289618 ≠ iter k 353606561 ∧
    iter k 78558994 ≠ iter k 707030945 ∧
    iter k 1257303826 ≠ iter k 11315734433 ∧
    iter k 40227860242 ≠ iter k 362050742177 ∧
    iter k 643594219282 ≠ iter k 5792347973537 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2131
