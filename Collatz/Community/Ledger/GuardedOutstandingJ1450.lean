set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1450.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1450, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1450 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1450.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1450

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










/-- Cell 0 at j = 1450: u = 0 + 1450*2 = 2900, B = 1670482, arrivals 124/124. -/
theorem cell0_arrivals :
    iter 124 1670482 = 1 ∧ iter 124 15034337 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1670482 ↔ P 15034337 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 54, value 6365. -/
theorem cell0_meet : iter 54 1670482 = iter 54 15034337 := by
  decide +kernel
/-- Cell 1 at j = 1450: u = 1 + 1450*4 = 5801, B = 3341458, arrivals 79/79. -/
theorem cell1_arrivals :
    iter 79 3341458 = 1 ∧ iter 79 30073121 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3341458 ↔ P 30073121 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 54, value 1415. -/
theorem cell1_meet : iter 54 3341458 = iter 54 30073121 := by
  decide +kernel
/-- Cell 2 at j = 1450: u = 7 + 1450*8 = 11607, B = 6685714, arrivals 118/145. -/
theorem cell2_arrivals :
    iter 118 6685714 = 1 ∧ iter 145 60171425 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6685714 ↔ P 60171425 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6685714 ≠ iter k 60171425 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1450: u = 11 + 1450*16 = 23211, B = 13369618, arrivals 184/146. -/
theorem cell3_arrivals :
    iter 184 13369618 = 1 ∧ iter 146 120326561 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13369618 ↔ P 120326561 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 183, value 2. -/
theorem cell3_meet : iter 183 13369618 = iter 183 120326561 := by
  decide +kernel
/-- Cell 4 at j = 1450: u = 19 + 1450*32 = 46419, B = 26737426, arrivals 82/177. -/
theorem cell4_arrivals :
    iter 82 26737426 = 1 ∧ iter 177 240636833 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26737426 ↔ P 240636833 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 26737426 ≠ iter k 240636833 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1450: u = 3 + 1450*64 = 92803, B = 53454610, arrivals 205/129. -/
theorem cell5_arrivals :
    iter 205 53454610 = 1 ∧ iter 129 481091489 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53454610 ↔ P 481091489 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 204, value 2. -/
theorem cell5_meet : iter 204 53454610 = iter 204 481091489 := by
  decide +kernel
/-- Cell 6 at j = 1450: u = 99 + 1450*128 = 185699, B = 106962706, arrivals 122/122. -/
theorem cell6_arrivals :
    iter 122 106962706 = 1 ∧ iter 122 962664353 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106962706 ↔ P 962664353 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 44, value 190802. -/
theorem cell6_meet : iter 44 106962706 = iter 44 962664353 := by
  decide +kernel
/-- Cell 7 at j = 1450: u = 35 + 1450*256 = 371235, B = 213831442, arrivals 131/115. -/
theorem cell7_arrivals :
    iter 131 213831442 = 1 ∧ iter 115 1924482977 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213831442 ↔ P 1924482977 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 130, value 2. -/
theorem cell7_meet : iter 130 213831442 = iter 130 1924482977 := by
  decide +kernel
/-- Cell 8 at j = 1450: u = 419 + 1450*512 = 742819, B = 427863826, arrivals 132/132. -/
theorem cell8_arrivals :
    iter 132 427863826 = 1 ∧ iter 132 3850774433 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 427863826 ↔ P 3850774433 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 108425324. -/
theorem cell8_meet : iter 21 427863826 = iter 21 3850774433 := by
  decide +kernel
/-- Cell 9 at j = 1450: u = 675 + 1450*1024 = 1485475, B = 855633682, arrivals 209/190. -/
theorem cell9_arrivals :
    iter 209 855633682 = 1 ∧ iter 190 7700703137 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 855633682 ↔ P 7700703137 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 855633682 ≠ iter k 7700703137 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1450: u = 163 + 1450*2048 = 2969763, B = 1710583570, arrivals 191/118. -/
theorem cell10_arrivals :
    iter 191 1710583570 = 1 ∧ iter 118 15395252129 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1710583570 ↔ P 15395252129 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1710583570 ≠ iter k 15395252129 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1450: u = 1187 + 1450*4096 = 5940387, B = 3421662994, arrivals 192/192. -/
theorem cell11_arrivals :
    iter 192 3421662994 = 1 ∧ iter 192 30794966945 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3421662994 ↔ P 30794966945 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 44, value 6103586. -/
theorem cell11_meet : iter 44 3421662994 = iter 44 30794966945 := by
  decide +kernel
/-- Cell 12 at j = 1450: u = 7331 + 1450*8192 = 11885731, B = 6846181138, arrivals 90/201. -/
theorem cell12_arrivals :
    iter 90 6846181138 = 1 ∧ iter 201 61615630241 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6846181138 ↔ P 61615630241 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6846181138 ≠ iter k 61615630241 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1450: u = 3235 + 1450*16384 = 23760035, B = 13685780242, arrivals 129/175. -/
theorem cell13_arrivals :
    iter 129 13685780242 = 1 ∧ iter 175 123172022177 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13685780242 ↔ P 123172022177 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 174, value 2. -/
theorem cell13_meet : iter 174 13685780242 = iter 174 123172022177 := by
  decide +kernel
/-- Cell 14 at j = 1450: u = 11427 + 1450*32768 = 47525027, B = 27374415634, arrivals 168/195. -/
theorem cell14_arrivals :
    iter 168 27374415634 = 1 ∧ iter 195 246369740705 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27374415634 ↔ P 246369740705 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 27374415634 ≠ iter k 246369740705 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1450: u = 27811 + 1450*131072 = 190082211, B = 109487353618, arrivals 140/140. -/
theorem cell16_arrivals :
    iter 140 109487353618 = 1 ∧ iter 140 985386182561 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109487353618 ↔ P 985386182561 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 36, value 205752656. -/
theorem cell16_meet : iter 36 109487353618 = iter 36 985386182561 := by
  decide +kernel
/-- Cell 17 at j = 1450: u = 224419 + 1450*262144 = 380333219, B = 219071934226, arrivals 95/179. -/
theorem cell17_arrivals :
    iter 95 219071934226 = 1 ∧ iter 179 1971647408033 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219071934226 ↔ P 1971647408033 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 178, value 2. -/
theorem cell17_meet : iter 178 219071934226 = iter 178 1971647408033 := by
  decide +kernel
/-- Cell 18 at j = 1450: u = 93347 + 1450*524288 = 760310947, B = 437939105554, arrivals 142/180. -/
theorem cell18_arrivals :
    iter 142 437939105554 = 1 ∧ iter 180 3941451949985 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 437939105554 ↔ P 3941451949985 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 179, value 2. -/
theorem cell18_meet : iter 179 437939105554 = iter 179 3941451949985 := by
  decide +kernel
/-- Cell 28 at j = 1450: u = 409824419 + 1450*452984832 = 657237830819, B = 378568990551826, arrivals 223/307. -/
theorem cell28_arrivals :
    iter 223 378568990551826 = 1 ∧ iter 307 3407120914966433 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 378568990551826 ↔ P 3407120914966433 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 306, value 2. -/
theorem cell28_meet : iter 306 378568990551826 = iter 306 3407120914966433 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1450: [2, 4, 9, 10, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6685714 ≠ iter k 60171425 ∧
    iter k 26737426 ≠ iter k 240636833 ∧
    iter k 855633682 ≠ iter k 7700703137 ∧
    iter k 1710583570 ≠ iter k 15395252129 ∧
    iter k 6846181138 ≠ iter k 61615630241 ∧
    iter k 27374415634 ≠ iter k 246369740705 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1450
