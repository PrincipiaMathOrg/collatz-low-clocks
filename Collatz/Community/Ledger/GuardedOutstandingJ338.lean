set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 338.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 338, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 338 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 338.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ338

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










/-- Cell 0 at j = 338: u = 0 + 338*2 = 676, B = 389458, arrivals 117/87. -/
theorem cell0_arrivals :
    iter 117 389458 = 1 ∧ iter 87 3505121 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 389458 ↔ P 3505121 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 116, value 2. -/
theorem cell0_meet : iter 116 389458 = iter 116 3505121 := by
  decide +kernel
/-- Cell 1 at j = 338: u = 1 + 338*4 = 1353, B = 779410, arrivals 102/191. -/
theorem cell1_arrivals :
    iter 102 779410 = 1 ∧ iter 191 7014689 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 779410 ↔ P 7014689 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 779410 ≠ iter k 7014689 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 338: u = 7 + 338*8 = 2711, B = 1561618, arrivals 108/135. -/
theorem cell2_arrivals :
    iter 108 1561618 = 1 ∧ iter 135 14054561 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1561618 ↔ P 14054561 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1561618 ≠ iter k 14054561 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 338: u = 11 + 338*16 = 5419, B = 3121426, arrivals 101/128. -/
theorem cell3_arrivals :
    iter 101 3121426 = 1 ∧ iter 128 28092833 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3121426 ↔ P 28092833 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3121426 ≠ iter k 28092833 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 338: u = 19 + 338*32 = 10835, B = 6241042, arrivals 56/94. -/
theorem cell4_arrivals :
    iter 56 6241042 = 1 ∧ iter 94 56169377 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6241042 ↔ P 56169377 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 93, value 2. -/
theorem cell4_meet : iter 93 6241042 = iter 93 56169377 := by
  decide +kernel
/-- Cell 5 at j = 338: u = 3 + 338*64 = 21635, B = 12461842, arrivals 122/106. -/
theorem cell5_arrivals :
    iter 122 12461842 = 1 ∧ iter 106 112156577 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12461842 ↔ P 112156577 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 121, value 2. -/
theorem cell5_meet : iter 121 12461842 = iter 121 112156577 := by
  decide +kernel
/-- Cell 6 at j = 338: u = 99 + 338*128 = 43363, B = 24977170, arrivals 93/93. -/
theorem cell6_arrivals :
    iter 93 24977170 = 1 ∧ iter 93 224794529 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24977170 ↔ P 224794529 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 32, value 2253026. -/
theorem cell6_meet : iter 32 24977170 = iter 32 224794529 := by
  decide +kernel
/-- Cell 7 at j = 338: u = 35 + 338*256 = 86563, B = 49860370, arrivals 124/132. -/
theorem cell7_arrivals :
    iter 124 49860370 = 1 ∧ iter 132 448743329 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49860370 ↔ P 448743329 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 131, value 2. -/
theorem cell7_meet : iter 131 49860370 = iter 131 448743329 := by
  decide +kernel
/-- Cell 8 at j = 338: u = 419 + 338*512 = 173475, B = 99921682, arrivals 125/125. -/
theorem cell8_arrivals :
    iter 125 99921682 = 1 ∧ iter 125 899295137 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99921682 ↔ P 899295137 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 16880825. -/
theorem cell8_meet : iter 20 99921682 = iter 20 899295137 := by
  decide +kernel
/-- Cell 9 at j = 338: u = 675 + 338*1024 = 346787, B = 199749394, arrivals 199/199. -/
theorem cell9_arrivals :
    iter 199 199749394 = 1 ∧ iter 199 1797744545 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199749394 ↔ P 1797744545 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 14236499. -/
theorem cell9_meet : iter 26 199749394 = iter 26 1797744545 := by
  decide +kernel
/-- Cell 10 at j = 338: u = 163 + 338*2048 = 692387, B = 398814994, arrivals 111/111. -/
theorem cell10_arrivals :
    iter 111 398814994 = 1 ∧ iter 111 3589334945 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 398814994 ↔ P 3589334945 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 43, value 474275. -/
theorem cell10_meet : iter 43 398814994 = iter 43 3589334945 := by
  decide +kernel
/-- Cell 11 at j = 338: u = 1187 + 338*4096 = 1385635, B = 798125842, arrivals 201/128. -/
theorem cell11_arrivals :
    iter 201 798125842 = 1 ∧ iter 128 7183132577 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 798125842 ↔ P 7183132577 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 798125842 ≠ iter k 7183132577 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 338: u = 7331 + 338*8192 = 2776227, B = 1599106834, arrivals 156/145. -/
theorem cell12_arrivals :
    iter 156 1599106834 = 1 ∧ iter 145 14391961505 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1599106834 ↔ P 14391961505 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1599106834 ≠ iter k 14391961505 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 338: u = 3235 + 338*16384 = 5541027, B = 3191631634, arrivals 130/114. -/
theorem cell13_arrivals :
    iter 130 3191631634 = 1 ∧ iter 114 28724684705 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3191631634 ↔ P 28724684705 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 129, value 2. -/
theorem cell13_meet : iter 129 3191631634 = iter 129 28724684705 := by
  decide +kernel
/-- Cell 14 at j = 338: u = 11427 + 338*32768 = 11087011, B = 6386118418, arrivals 131/115. -/
theorem cell14_arrivals :
    iter 131 6386118418 = 1 ∧ iter 115 57475065761 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6386118418 ↔ P 57475065761 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 130, value 2. -/
theorem cell14_meet : iter 130 6386118418 = iter 130 57475065761 := by
  decide +kernel
/-- Cell 16 at j = 338: u = 27811 + 338*131072 = 44330147, B = 25534164754, arrivals 117/149. -/
theorem cell16_arrivals :
    iter 117 25534164754 = 1 ∧ iter 149 229807482785 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25534164754 ↔ P 229807482785 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 148, value 2. -/
theorem cell16_meet : iter 148 25534164754 = iter 148 229807482785 := by
  decide +kernel
/-- Cell 17 at j = 338: u = 224419 + 338*262144 = 88829091, B = 51165556498, arrivals 172/207. -/
theorem cell17_arrivals :
    iter 172 51165556498 = 1 ∧ iter 207 460490008481 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51165556498 ↔ P 460490008481 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 51165556498 ≠ iter k 460490008481 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 338: u = 93347 + 338*524288 = 177302691, B = 102126350098, arrivals 119/227. -/
theorem cell18_arrivals :
    iter 119 102126350098 = 1 ∧ iter 227 919137150881 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102126350098 ↔ P 919137150881 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 226, value 2. -/
theorem cell18_meet : iter 226 102126350098 = iter 226 919137150881 := by
  decide +kernel
/-- Cell 28 at j = 338: u = 409824419 + 338*452984832 = 153518697635, B = 88426769837842, arrivals 232/124. -/
theorem cell28_arrivals :
    iter 232 88426769837842 = 1 ∧ iter 124 795840928540577 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88426769837842 ↔ P 795840928540577 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 231, value 2. -/
theorem cell28_meet : iter 231 88426769837842 = iter 231 795840928540577 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 338: [1, 2, 3, 11, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 779410 ≠ iter k 7014689 ∧
    iter k 1561618 ≠ iter k 14054561 ∧
    iter k 3121426 ≠ iter k 28092833 ∧
    iter k 798125842 ≠ iter k 7183132577 ∧
    iter k 1599106834 ≠ iter k 14391961505 ∧
    iter k 51165556498 ≠ iter k 460490008481 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ338
