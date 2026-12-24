set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1328.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1328, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1328 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1328.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1328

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










/-- Cell 0 at j = 1328: u = 0 + 1328*2 = 2656, B = 1529938, arrivals 73/127. -/
theorem cell0_arrivals :
    iter 73 1529938 = 1 ∧ iter 127 13769441 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1529938 ↔ P 13769441 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 126, value 2. -/
theorem cell0_meet : iter 126 1529938 = iter 126 13769441 := by
  decide +kernel
/-- Cell 1 at j = 1328: u = 1 + 1328*4 = 5313, B = 3060370, arrivals 74/155. -/
theorem cell1_arrivals :
    iter 74 3060370 = 1 ∧ iter 155 27543329 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3060370 ↔ P 27543329 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3060370 ≠ iter k 27543329 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1328: u = 7 + 1328*8 = 10631, B = 6123538, arrivals 83/110. -/
theorem cell2_arrivals :
    iter 83 6123538 = 1 ∧ iter 110 55111841 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6123538 ↔ P 55111841 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6123538 ≠ iter k 55111841 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1328: u = 11 + 1328*16 = 21259, B = 12245266, arrivals 168/130. -/
theorem cell3_arrivals :
    iter 168 12245266 = 1 ∧ iter 130 110207393 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12245266 ↔ P 110207393 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 167, value 2. -/
theorem cell3_meet : iter 167 12245266 = iter 167 110207393 := by
  decide +kernel
/-- Cell 4 at j = 1328: u = 19 + 1328*32 = 42515, B = 24488722, arrivals 150/131. -/
theorem cell4_arrivals :
    iter 150 24488722 = 1 ∧ iter 131 220398497 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24488722 ↔ P 220398497 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 24488722 ≠ iter k 220398497 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1328: u = 3 + 1328*64 = 84995, B = 48957202, arrivals 132/132. -/
theorem cell5_arrivals :
    iter 132 48957202 = 1 ∧ iter 132 440614817 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48957202 ↔ P 440614817 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 48, value 49124. -/
theorem cell5_meet : iter 48 48957202 = iter 48 440614817 := by
  decide +kernel
/-- Cell 6 at j = 1328: u = 99 + 1328*128 = 170083, B = 97967890, arrivals 98/133. -/
theorem cell6_arrivals :
    iter 98 97967890 = 1 ∧ iter 133 881711009 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97967890 ↔ P 881711009 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 97967890 ≠ iter k 881711009 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1328: u = 35 + 1328*256 = 340003, B = 195841810, arrivals 134/134. -/
theorem cell7_arrivals :
    iter 134 195841810 = 1 ∧ iter 134 1762576289 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195841810 ↔ P 1762576289 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 19606295. -/
theorem cell7_meet : iter 16 195841810 = iter 16 1762576289 := by
  decide +kernel
/-- Cell 8 at j = 1328: u = 419 + 1328*512 = 680355, B = 391884562, arrivals 65/65. -/
theorem cell8_arrivals :
    iter 65 391884562 = 1 ∧ iter 65 3526961057 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 391884562 ↔ P 3526961057 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 29424530. -/
theorem cell8_meet : iter 18 391884562 = iter 18 3526961057 := by
  decide +kernel
/-- Cell 9 at j = 1328: u = 675 + 1328*1024 = 1360547, B = 783675154, arrivals 128/174. -/
theorem cell9_arrivals :
    iter 128 783675154 = 1 ∧ iter 174 7053076385 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 783675154 ↔ P 7053076385 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 173, value 2. -/
theorem cell9_meet : iter 173 783675154 = iter 173 7053076385 := by
  decide +kernel
/-- Cell 10 at j = 1328: u = 163 + 1328*2048 = 2719907, B = 1566666514, arrivals 137/156. -/
theorem cell10_arrivals :
    iter 137 1566666514 = 1 ∧ iter 156 14099998625 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1566666514 ↔ P 14099998625 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1566666514 ≠ iter k 14099998625 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1328: u = 1187 + 1328*4096 = 5440675, B = 3133828882, arrivals 165/103. -/
theorem cell11_arrivals :
    iter 165 3133828882 = 1 ∧ iter 103 28204459937 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3133828882 ↔ P 28204459937 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 164, value 2. -/
theorem cell11_meet : iter 164 3133828882 = iter 164 28204459937 := by
  decide +kernel
/-- Cell 12 at j = 1328: u = 7331 + 1328*8192 = 10886307, B = 6270512914, arrivals 120/158. -/
theorem cell12_arrivals :
    iter 120 6270512914 = 1 ∧ iter 158 56434616225 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6270512914 ↔ P 56434616225 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 157, value 2. -/
theorem cell12_meet : iter 157 6270512914 = iter 157 56434616225 := by
  decide +kernel
/-- Cell 13 at j = 1328: u = 3235 + 1328*16384 = 21761187, B = 12534443794, arrivals 140/102. -/
theorem cell13_arrivals :
    iter 140 12534443794 = 1 ∧ iter 102 112809994145 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12534443794 ↔ P 112809994145 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 139, value 2. -/
theorem cell13_meet : iter 139 12534443794 = iter 139 112809994145 := by
  decide +kernel
/-- Cell 14 at j = 1328: u = 11427 + 1328*32768 = 43527331, B = 25071742738, arrivals 160/160. -/
theorem cell14_arrivals :
    iter 160 25071742738 = 1 ∧ iter 160 225645684641 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25071742738 ↔ P 225645684641 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 96, value 75728. -/
theorem cell14_meet : iter 96 25071742738 = iter 96 225645684641 := by
  decide +kernel
/-- Cell 16 at j = 1328: u = 27811 + 1328*131072 = 174091427, B = 100276662034, arrivals 170/349. -/
theorem cell16_arrivals :
    iter 170 100276662034 = 1 ∧ iter 349 902489958305 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100276662034 ↔ P 902489958305 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 100276662034 ≠ iter k 902489958305 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1328: u = 224419 + 1328*262144 = 348351651, B = 200650551058, arrivals 125/125. -/
theorem cell17_arrivals :
    iter 125 200650551058 = 1 ∧ iter 125 1805854959521 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200650551058 ↔ P 1805854959521 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 53, value 18874784. -/
theorem cell17_meet : iter 53 200650551058 = iter 53 1805854959521 := by
  decide +kernel
/-- Cell 18 at j = 1328: u = 93347 + 1328*524288 = 696347811, B = 401096339218, arrivals 145/145. -/
theorem cell18_arrivals :
    iter 145 401096339218 = 1 ∧ iter 145 3609867052961 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 401096339218 ↔ P 3609867052961 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 130, value 38. -/
theorem cell18_meet : iter 130 401096339218 = iter 130 3609867052961 := by
  decide +kernel
/-- Cell 28 at j = 1328: u = 409824419 + 1328*452984832 = 601973681315, B = 346736840437522, arrivals 234/207. -/
theorem cell28_arrivals :
    iter 234 346736840437522 = 1 ∧ iter 207 3120631563937697 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 346736840437522 ↔ P 3120631563937697 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 346736840437522 ≠ iter k 3120631563937697 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1328: [1, 2, 4, 6, 10, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3060370 ≠ iter k 27543329 ∧
    iter k 6123538 ≠ iter k 55111841 ∧
    iter k 24488722 ≠ iter k 220398497 ∧
    iter k 97967890 ≠ iter k 881711009 ∧
    iter k 1566666514 ≠ iter k 14099998625 ∧
    iter k 100276662034 ≠ iter k 902489958305 ∧
    iter k 346736840437522 ≠ iter k 3120631563937697 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1328
