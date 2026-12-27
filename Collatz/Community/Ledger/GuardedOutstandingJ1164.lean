set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1164.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1164, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1164 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1164.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1164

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










/-- Cell 0 at j = 1164: u = 0 + 1164*2 = 2328, B = 1341010, arrivals 95/168. -/
theorem cell0_arrivals :
    iter 95 1341010 = 1 ∧ iter 168 12069089 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1341010 ↔ P 12069089 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1341010 ≠ iter k 12069089 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1164: u = 1 + 1164*4 = 4657, B = 2682514, arrivals 93/66. -/
theorem cell1_arrivals :
    iter 93 2682514 = 1 ∧ iter 66 24142625 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2682514 ↔ P 24142625 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2682514 ≠ iter k 24142625 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1164: u = 7 + 1164*8 = 9319, B = 5367826, arrivals 116/208. -/
theorem cell2_arrivals :
    iter 116 5367826 = 1 ∧ iter 208 48310433 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5367826 ↔ P 48310433 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 207, value 2. -/
theorem cell2_meet : iter 207 5367826 = iter 207 48310433 := by
  decide +kernel
/-- Cell 3 at j = 1164: u = 11 + 1164*16 = 18635, B = 10733842, arrivals 117/114. -/
theorem cell3_arrivals :
    iter 117 10733842 = 1 ∧ iter 114 96604577 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10733842 ↔ P 96604577 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10733842 ≠ iter k 96604577 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1164: u = 19 + 1164*32 = 37267, B = 21465874, arrivals 69/99. -/
theorem cell4_arrivals :
    iter 69 21465874 = 1 ∧ iter 99 193192865 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21465874 ↔ P 193192865 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 98, value 2. -/
theorem cell4_meet : iter 98 21465874 = iter 98 193192865 := by
  decide +kernel
/-- Cell 5 at j = 1164: u = 3 + 1164*64 = 74499, B = 42911506, arrivals 100/100. -/
theorem cell5_arrivals :
    iter 100 42911506 = 1 ∧ iter 100 386203553 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42911506 ↔ P 386203553 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 1359281. -/
theorem cell5_meet : iter 24 42911506 = iter 24 386203553 := by
  decide +kernel
/-- Cell 6 at j = 1164: u = 99 + 1164*128 = 149091, B = 85876498, arrivals 71/71. -/
theorem cell6_arrivals :
    iter 71 85876498 = 1 ∧ iter 71 772888481 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85876498 ↔ P 772888481 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 4836008. -/
theorem cell6_meet : iter 20 85876498 = iter 20 772888481 := by
  decide +kernel
/-- Cell 7 at j = 1164: u = 35 + 1164*256 = 298019, B = 171659026, arrivals 156/156. -/
theorem cell7_arrivals :
    iter 156 171659026 = 1 ∧ iter 156 1544931233 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171659026 ↔ P 1544931233 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 17185286. -/
theorem cell7_meet : iter 16 171659026 = iter 16 1544931233 := by
  decide +kernel
/-- Cell 8 at j = 1164: u = 419 + 1164*512 = 596387, B = 343518994, arrivals 103/73. -/
theorem cell8_arrivals :
    iter 103 343518994 = 1 ∧ iter 73 3091670945 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 343518994 ↔ P 3091670945 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 102, value 2. -/
theorem cell8_meet : iter 102 343518994 = iter 102 3091670945 := by
  decide +kernel
/-- Cell 9 at j = 1164: u = 675 + 1164*1024 = 1192611, B = 686944018, arrivals 112/101. -/
theorem cell9_arrivals :
    iter 112 686944018 = 1 ∧ iter 101 6182496161 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 686944018 ↔ P 6182496161 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 686944018 ≠ iter k 6182496161 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1164: u = 163 + 1164*2048 = 2384035, B = 1373204242, arrivals 102/105. -/
theorem cell10_arrivals :
    iter 102 1373204242 = 1 ∧ iter 105 12358838177 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1373204242 ↔ P 12358838177 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1373204242 ≠ iter k 12358838177 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1164: u = 1187 + 1164*4096 = 4768931, B = 2746904338, arrivals 179/106. -/
theorem cell11_arrivals :
    iter 179 2746904338 = 1 ∧ iter 106 24722139041 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2746904338 ↔ P 24722139041 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2746904338 ≠ iter k 24722139041 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1164: u = 7331 + 1164*8192 = 9542819, B = 5496663826, arrivals 161/218. -/
theorem cell12_arrivals :
    iter 161 5496663826 = 1 ∧ iter 218 49469974433 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5496663826 ↔ P 49469974433 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5496663826 ≠ iter k 49469974433 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1164: u = 3235 + 1164*16384 = 19074211, B = 10986745618, arrivals 127/162. -/
theorem cell13_arrivals :
    iter 127 10986745618 = 1 ∧ iter 162 98880710561 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10986745618 ↔ P 98880710561 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 10986745618 ≠ iter k 98880710561 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1164: u = 11427 + 1164*32768 = 38153379, B = 21976346386, arrivals 109/163. -/
theorem cell14_arrivals :
    iter 109 21976346386 = 1 ∧ iter 163 197787117473 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21976346386 ↔ P 197787117473 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 162, value 2. -/
theorem cell14_meet : iter 162 21976346386 = iter 162 197787117473 := by
  decide +kernel
/-- Cell 16 at j = 1164: u = 27811 + 1164*131072 = 152595619, B = 87895076626, arrivals 130/127. -/
theorem cell16_arrivals :
    iter 130 87895076626 = 1 ∧ iter 127 791055689633 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87895076626 ↔ P 791055689633 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 87895076626 ≠ iter k 791055689633 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1164: u = 224419 + 1164*262144 = 305360035, B = 175887380242, arrivals 112/193. -/
theorem cell17_arrivals :
    iter 112 175887380242 = 1 ∧ iter 193 1582986422177 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175887380242 ↔ P 1582986422177 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 175887380242 ≠ iter k 1582986422177 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1164: u = 93347 + 1164*524288 = 610364579, B = 351569997586, arrivals 186/186. -/
theorem cell18_arrivals :
    iter 186 351569997586 = 1 ∧ iter 186 3164129978273 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 351569997586 ↔ P 3164129978273 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 39, value 82585406. -/
theorem cell18_meet : iter 39 351569997586 = iter 39 3164129978273 := by
  decide +kernel
/-- Cell 28 at j = 1164: u = 409824419 + 1164*452984832 = 527684168867, B = 303946081267474, arrivals 199/256. -/
theorem cell28_arrivals :
    iter 199 303946081267474 = 1 ∧ iter 256 2735514731407265 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303946081267474 ↔ P 2735514731407265 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 303946081267474 ≠ iter k 2735514731407265 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 1164: [0, 1, 3, 9, 10, 11, 12, 13, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1341010 ≠ iter k 12069089 ∧
    iter k 2682514 ≠ iter k 24142625 ∧
    iter k 10733842 ≠ iter k 96604577 ∧
    iter k 686944018 ≠ iter k 6182496161 ∧
    iter k 1373204242 ≠ iter k 12358838177 ∧
    iter k 2746904338 ≠ iter k 24722139041 ∧
    iter k 5496663826 ≠ iter k 49469974433 ∧
    iter k 10986745618 ≠ iter k 98880710561 ∧
    iter k 87895076626 ≠ iter k 791055689633 ∧
    iter k 175887380242 ≠ iter k 1582986422177 ∧
    iter k 303946081267474 ≠ iter k 2735514731407265 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1164
