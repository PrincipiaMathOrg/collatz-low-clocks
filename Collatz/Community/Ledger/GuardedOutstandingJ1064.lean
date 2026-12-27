set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1064.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1064, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1064 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1064.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1064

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










/-- Cell 0 at j = 1064: u = 0 + 1064*2 = 2128, B = 1225810, arrivals 76/141. -/
theorem cell0_arrivals :
    iter 76 1225810 = 1 ∧ iter 141 11032289 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1225810 ↔ P 11032289 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1225810 ≠ iter k 11032289 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1064: u = 1 + 1064*4 = 4257, B = 2452114, arrivals 107/96. -/
theorem cell1_arrivals :
    iter 107 2452114 = 1 ∧ iter 96 22069025 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2452114 ↔ P 22069025 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2452114 ≠ iter k 22069025 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1064: u = 7 + 1064*8 = 8519, B = 4907026, arrivals 135/97. -/
theorem cell2_arrivals :
    iter 135 4907026 = 1 ∧ iter 97 44163233 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4907026 ↔ P 44163233 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 134, value 2. -/
theorem cell2_meet : iter 134 4907026 = iter 134 44163233 := by
  decide +kernel
/-- Cell 3 at j = 1064: u = 11 + 1064*16 = 17035, B = 9812242, arrivals 136/71. -/
theorem cell3_arrivals :
    iter 136 9812242 = 1 ∧ iter 71 88310177 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9812242 ↔ P 88310177 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9812242 ≠ iter k 88310177 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1064: u = 19 + 1064*32 = 34067, B = 19622674, arrivals 99/175. -/
theorem cell4_arrivals :
    iter 99 19622674 = 1 ∧ iter 175 176604065 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19622674 ↔ P 176604065 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 174, value 2. -/
theorem cell4_meet : iter 174 19622674 = iter 174 176604065 := by
  decide +kernel
/-- Cell 5 at j = 1064: u = 3 + 1064*64 = 68099, B = 39225106, arrivals 84/149. -/
theorem cell5_arrivals :
    iter 84 39225106 = 1 ∧ iter 149 353025953 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39225106 ↔ P 353025953 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 39225106 ≠ iter k 353025953 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1064: u = 99 + 1064*128 = 136291, B = 78503698, arrivals 101/85. -/
theorem cell6_arrivals :
    iter 101 78503698 = 1 ∧ iter 85 706533281 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78503698 ↔ P 706533281 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 100, value 2. -/
theorem cell6_meet : iter 100 78503698 = iter 100 706533281 := by
  decide +kernel
/-- Cell 7 at j = 1064: u = 35 + 1064*256 = 272419, B = 156913426, arrivals 83/83. -/
theorem cell7_arrivals :
    iter 83 156913426 = 1 ∧ iter 83 1412220833 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156913426 ↔ P 1412220833 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 15709061. -/
theorem cell7_meet : iter 16 156913426 = iter 16 1412220833 := by
  decide +kernel
/-- Cell 8 at j = 1064: u = 419 + 1064*512 = 545187, B = 314027794, arrivals 141/141. -/
theorem cell8_arrivals :
    iter 141 314027794 = 1 ∧ iter 141 2826250145 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314027794 ↔ P 2826250145 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 23578679. -/
theorem cell8_meet : iter 18 314027794 = iter 18 2826250145 := by
  decide +kernel
/-- Cell 9 at j = 1064: u = 675 + 1064*1024 = 1090211, B = 627961618, arrivals 142/123. -/
theorem cell9_arrivals :
    iter 142 627961618 = 1 ∧ iter 123 5651654561 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 627961618 ↔ P 5651654561 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 627961618 ≠ iter k 5651654561 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1064: u = 163 + 1064*2048 = 2179235, B = 1255239442, arrivals 124/135. -/
theorem cell10_arrivals :
    iter 124 1255239442 = 1 ∧ iter 135 11297154977 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1255239442 ↔ P 11297154977 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1255239442 ≠ iter k 11297154977 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1064: u = 1187 + 1064*4096 = 4359331, B = 2510974738, arrivals 182/106. -/
theorem cell11_arrivals :
    iter 182 2510974738 = 1 ∧ iter 106 22598772641 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2510974738 ↔ P 22598772641 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 181, value 2. -/
theorem cell11_meet : iter 181 2510974738 = iter 181 22598772641 := by
  decide +kernel
/-- Cell 12 at j = 1064: u = 7331 + 1064*8192 = 8723619, B = 5024804626, arrivals 145/191. -/
theorem cell12_arrivals :
    iter 145 5024804626 = 1 ∧ iter 191 45223241633 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5024804626 ↔ P 45223241633 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 190, value 2. -/
theorem cell12_meet : iter 190 5024804626 = iter 190 45223241633 := by
  decide +kernel
/-- Cell 13 at j = 1064: u = 3235 + 1064*16384 = 17435811, B = 10043027218, arrivals 146/206. -/
theorem cell13_arrivals :
    iter 146 10043027218 = 1 ∧ iter 206 90387244961 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10043027218 ↔ P 90387244961 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 205, value 2. -/
theorem cell13_meet : iter 205 10043027218 = iter 205 90387244961 := by
  decide +kernel
/-- Cell 14 at j = 1064: u = 11427 + 1064*32768 = 34876579, B = 20088909586, arrivals 109/109. -/
theorem cell14_arrivals :
    iter 109 20088909586 = 1 ∧ iter 109 180800186273 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20088909586 ↔ P 180800186273 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 84, value 12629. -/
theorem cell14_meet : iter 84 20088909586 = iter 84 180800186273 := by
  decide +kernel
/-- Cell 16 at j = 1064: u = 27811 + 1064*131072 = 139488419, B = 80345329426, arrivals 130/157. -/
theorem cell16_arrivals :
    iter 130 80345329426 = 1 ∧ iter 157 723107964833 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80345329426 ↔ P 723107964833 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 80345329426 ≠ iter k 723107964833 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1064: u = 224419 + 1064*262144 = 279145635, B = 160787885842, arrivals 215/215. -/
theorem cell17_arrivals :
    iter 215 160787885842 = 1 ∧ iter 215 1447090972577 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160787885842 ↔ P 1447090972577 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 111, value 3602. -/
theorem cell17_meet : iter 111 160787885842 = iter 111 1447090972577 := by
  decide +kernel
/-- Cell 18 at j = 1064: u = 93347 + 1064*524288 = 557935779, B = 321371008786, arrivals 170/132. -/
theorem cell18_arrivals :
    iter 170 321371008786 = 1 ∧ iter 132 2892339079073 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 321371008786 ↔ P 2892339079073 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 169, value 2. -/
theorem cell18_meet : iter 169 321371008786 = iter 169 2892339079073 := by
  decide +kernel
/-- Cell 28 at j = 1064: u = 409824419 + 1064*452984832 = 482385685667, B = 277854154944274, arrivals 194/194. -/
theorem cell28_arrivals :
    iter 194 277854154944274 = 1 ∧ iter 194 2500687394498465 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277854154944274 ↔ P 2500687394498465 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 130538431622. -/
theorem cell28_meet : iter 38 277854154944274 = iter 38 2500687394498465 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1064: [0, 1, 3, 5, 9, 10, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1225810 ≠ iter k 11032289 ∧
    iter k 2452114 ≠ iter k 22069025 ∧
    iter k 9812242 ≠ iter k 88310177 ∧
    iter k 39225106 ≠ iter k 353025953 ∧
    iter k 627961618 ≠ iter k 5651654561 ∧
    iter k 1255239442 ≠ iter k 11297154977 ∧
    iter k 80345329426 ≠ iter k 723107964833 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1064
