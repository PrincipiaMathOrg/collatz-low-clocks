set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4020.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4020, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4020 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4020.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4020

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










/-- Cell 0 at j = 4020: u = 0 + 4020*2 = 8040, B = 4631122, arrivals 89/92. -/
theorem cell0_arrivals :
    iter 89 4631122 = 1 ∧ iter 92 41680097 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4631122 ↔ P 41680097 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4631122 ≠ iter k 41680097 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4020: u = 1 + 4020*4 = 16081, B = 9262738, arrivals 128/109. -/
theorem cell1_arrivals :
    iter 128 9262738 = 1 ∧ iter 109 83364641 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9262738 ↔ P 83364641 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9262738 ≠ iter k 83364641 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4020: u = 7 + 4020*8 = 32167, B = 18528274, arrivals 148/148. -/
theorem cell2_arrivals :
    iter 148 18528274 = 1 ∧ iter 148 166754465 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18528274 ↔ P 166754465 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 142, value 20. -/
theorem cell2_meet : iter 142 18528274 = iter 142 166754465 := by
  decide +kernel
/-- Cell 3 at j = 4020: u = 11 + 4020*16 = 64331, B = 37054738, arrivals 130/130. -/
theorem cell3_arrivals :
    iter 130 37054738 = 1 ∧ iter 130 333492641 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37054738 ↔ P 333492641 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 41, value 4759094. -/
theorem cell3_meet : iter 41 37054738 = iter 41 333492641 := by
  decide +kernel
/-- Cell 4 at j = 4020: u = 19 + 4020*32 = 128659, B = 74107666, arrivals 74/93. -/
theorem cell4_arrivals :
    iter 74 74107666 = 1 ∧ iter 93 666968993 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74107666 ↔ P 666968993 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 74107666 ≠ iter k 666968993 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4020: u = 3 + 4020*64 = 257283, B = 148195090, arrivals 132/97. -/
theorem cell5_arrivals :
    iter 132 148195090 = 1 ∧ iter 97 1333755809 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148195090 ↔ P 1333755809 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 148195090 ≠ iter k 1333755809 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4020: u = 99 + 4020*128 = 514659, B = 296443666, arrivals 152/114. -/
theorem cell6_arrivals :
    iter 152 296443666 = 1 ∧ iter 114 2667992993 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296443666 ↔ P 2667992993 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 151, value 2. -/
theorem cell6_meet : iter 151 296443666 = iter 151 2667992993 := by
  decide +kernel
/-- Cell 7 at j = 4020: u = 35 + 4020*256 = 1029155, B = 592793362, arrivals 180/180. -/
theorem cell7_arrivals :
    iter 180 592793362 = 1 ∧ iter 180 5335140257 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 592793362 ↔ P 5335140257 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 59346272. -/
theorem cell7_meet : iter 16 592793362 = iter 16 5335140257 := by
  decide +kernel
/-- Cell 8 at j = 4020: u = 419 + 4020*512 = 2058659, B = 1185787666, arrivals 100/154. -/
theorem cell8_arrivals :
    iter 100 1185787666 = 1 ∧ iter 154 10672088993 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1185787666 ↔ P 10672088993 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 153, value 2. -/
theorem cell8_meet : iter 153 1185787666 = iter 153 10672088993 := by
  decide +kernel
/-- Cell 9 at j = 4020: u = 675 + 4020*1024 = 4117155, B = 2371481362, arrivals 98/98. -/
theorem cell9_arrivals :
    iter 98 2371481362 = 1 ∧ iter 98 21343332257 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2371481362 ↔ P 21343332257 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 76, value 524. -/
theorem cell9_meet : iter 76 2371481362 = iter 76 21343332257 := by
  decide +kernel
/-- Cell 10 at j = 4020: u = 163 + 4020*2048 = 8233123, B = 4742278930, arrivals 148/148. -/
theorem cell10_arrivals :
    iter 148 4742278930 = 1 ∧ iter 148 42680510369 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4742278930 ↔ P 42680510369 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 71, value 2713097. -/
theorem cell10_meet : iter 71 4742278930 = iter 71 42680510369 := by
  decide +kernel
/-- Cell 11 at j = 4020: u = 1187 + 4020*4096 = 16467107, B = 9485053714, arrivals 119/119. -/
theorem cell11_arrivals :
    iter 119 9485053714 = 1 ∧ iter 119 85365483425 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9485053714 ↔ P 85365483425 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 100150634. -/
theorem cell11_meet : iter 24 9485053714 = iter 24 85365483425 := by
  decide +kernel
/-- Cell 12 at j = 4020: u = 7331 + 4020*8192 = 32939171, B = 18972962578, arrivals 158/158. -/
theorem cell12_arrivals :
    iter 158 18972962578 = 1 ∧ iter 158 170756663201 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18972962578 ↔ P 170756663201 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 152, value 20. -/
theorem cell12_meet : iter 152 18972962578 = iter 152 170756663201 := by
  decide +kernel
/-- Cell 13 at j = 4020: u = 3235 + 4020*16384 = 65866915, B = 37939343122, arrivals 102/186. -/
theorem cell13_arrivals :
    iter 102 37939343122 = 1 ∧ iter 186 341454088097 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37939343122 ↔ P 341454088097 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 185, value 2. -/
theorem cell13_meet : iter 185 37939343122 = iter 185 341454088097 := by
  decide +kernel
/-- Cell 14 at j = 4020: u = 11427 + 4020*32768 = 131738787, B = 75881541394, arrivals 106/106. -/
theorem cell14_arrivals :
    iter 106 75881541394 = 1 ∧ iter 106 682933872545 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75881541394 ↔ P 682933872545 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 33, value 126755003. -/
theorem cell14_meet : iter 33 75881541394 = iter 33 682933872545 := by
  decide +kernel
/-- Cell 16 at j = 4020: u = 27811 + 4020*131072 = 526937251, B = 303515856658, arrivals 208/108. -/
theorem cell16_arrivals :
    iter 208 303515856658 = 1 ∧ iter 108 2731642709921 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303515856658 ↔ P 2731642709921 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 207, value 2. -/
theorem cell16_meet : iter 207 303515856658 = iter 207 2731642709921 := by
  decide +kernel
/-- Cell 17 at j = 4020: u = 224419 + 4020*262144 = 1054043299, B = 607128940306, arrivals 247/171. -/
theorem cell17_arrivals :
    iter 247 607128940306 = 1 ∧ iter 171 5464160462753 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 607128940306 ↔ P 5464160462753 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 246, value 2. -/
theorem cell17_meet : iter 246 607128940306 = iter 246 5464160462753 := by
  decide +kernel
/-- Cell 18 at j = 4020: u = 93347 + 4020*524288 = 2107731107, B = 1214053117714, arrivals 191/145. -/
theorem cell18_arrivals :
    iter 191 1214053117714 = 1 ∧ iter 145 10926478059425 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1214053117714 ↔ P 10926478059425 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 190, value 2. -/
theorem cell18_meet : iter 190 1214053117714 = iter 190 10926478059425 := by
  decide +kernel
/-- Cell 28 at j = 4020: u = 409824419 + 4020*452984832 = 1821408849059, B = 1049131497058066, arrivals 215/242. -/
theorem cell28_arrivals :
    iter 215 1049131497058066 = 1 ∧ iter 242 9442183473522593 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1049131497058066 ↔ P 9442183473522593 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1049131497058066 ≠ iter k 9442183473522593 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 4020: [0, 1, 4, 5, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4631122 ≠ iter k 41680097 ∧
    iter k 9262738 ≠ iter k 83364641 ∧
    iter k 74107666 ≠ iter k 666968993 ∧
    iter k 148195090 ≠ iter k 1333755809 ∧
    iter k 1049131497058066 ≠ iter k 9442183473522593 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4020
