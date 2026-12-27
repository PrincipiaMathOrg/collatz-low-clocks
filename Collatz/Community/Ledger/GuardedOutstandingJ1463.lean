set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1463.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1463, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1463 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1463.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1463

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










/-- Cell 0 at j = 1463: u = 0 + 1463*2 = 2926, B = 1685458, arrivals 73/143. -/
theorem cell0_arrivals :
    iter 73 1685458 = 1 ∧ iter 143 15169121 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1685458 ↔ P 15169121 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 142, value 2. -/
theorem cell0_meet : iter 142 1685458 = iter 142 15169121 := by
  decide +kernel
/-- Cell 1 at j = 1463: u = 1 + 1463*4 = 5853, B = 3371410, arrivals 52/90. -/
theorem cell1_arrivals :
    iter 52 3371410 = 1 ∧ iter 90 30342689 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3371410 ↔ P 30342689 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 89, value 2. -/
theorem cell1_meet : iter 89 3371410 = iter 89 30342689 := by
  decide +kernel
/-- Cell 2 at j = 1463: u = 7 + 1463*8 = 11711, B = 6745618, arrivals 126/80. -/
theorem cell2_arrivals :
    iter 126 6745618 = 1 ∧ iter 80 60710561 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6745618 ↔ P 60710561 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 125, value 2. -/
theorem cell2_meet : iter 125 6745618 = iter 125 60710561 := by
  decide +kernel
/-- Cell 3 at j = 1463: u = 11 + 1463*16 = 23419, B = 13489426, arrivals 92/76. -/
theorem cell3_arrivals :
    iter 92 13489426 = 1 ∧ iter 76 121404833 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13489426 ↔ P 121404833 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 91, value 2. -/
theorem cell3_meet : iter 91 13489426 = iter 91 121404833 := by
  decide +kernel
/-- Cell 4 at j = 1463: u = 19 + 1463*32 = 46835, B = 26977042, arrivals 147/139. -/
theorem cell4_arrivals :
    iter 147 26977042 = 1 ∧ iter 139 242793377 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26977042 ↔ P 242793377 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 146, value 2. -/
theorem cell4_meet : iter 146 26977042 = iter 146 242793377 := by
  decide +kernel
/-- Cell 5 at j = 1463: u = 3 + 1463*64 = 93635, B = 53933842, arrivals 148/148. -/
theorem cell5_arrivals :
    iter 148 53933842 = 1 ∧ iter 148 485404577 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53933842 ↔ P 485404577 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 67, value 493697. -/
theorem cell5_meet : iter 67 53933842 = iter 67 485404577 := by
  decide +kernel
/-- Cell 6 at j = 1463: u = 99 + 1463*128 = 187363, B = 107921170, arrivals 217/217. -/
theorem cell6_arrivals :
    iter 217 107921170 = 1 ∧ iter 217 971290529 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107921170 ↔ P 971290529 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 58, value 18733295. -/
theorem cell6_meet : iter 58 107921170 = iter 58 971290529 := by
  decide +kernel
/-- Cell 7 at j = 1463: u = 35 + 1463*256 = 374563, B = 215748370, arrivals 112/112. -/
theorem cell7_arrivals :
    iter 112 215748370 = 1 ∧ iter 112 1941735329 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215748370 ↔ P 1941735329 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 34, value 14595923. -/
theorem cell7_meet : iter 34 215748370 = iter 34 1941735329 := by
  decide +kernel
/-- Cell 8 at j = 1463: u = 419 + 1463*512 = 749475, B = 431697682, arrivals 151/151. -/
theorem cell8_arrivals :
    iter 151 431697682 = 1 ∧ iter 151 3885279137 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 431697682 ↔ P 3885279137 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 30767870. -/
theorem cell8_meet : iter 26 431697682 = iter 26 3885279137 := by
  decide +kernel
/-- Cell 9 at j = 1463: u = 675 + 1463*1024 = 1498787, B = 863301394, arrivals 98/98. -/
theorem cell9_arrivals :
    iter 98 863301394 = 1 ∧ iter 98 7769712545 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 863301394 ↔ P 7769712545 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 38, value 3650285. -/
theorem cell9_meet : iter 38 863301394 = iter 38 7769712545 := by
  decide +kernel
/-- Cell 10 at j = 1463: u = 163 + 1463*2048 = 2996387, B = 1725918994, arrivals 145/191. -/
theorem cell10_arrivals :
    iter 145 1725918994 = 1 ∧ iter 191 15533270945 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1725918994 ↔ P 15533270945 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 190, value 2. -/
theorem cell10_meet : iter 190 1725918994 = iter 190 15533270945 := by
  decide +kernel
/-- Cell 11 at j = 1463: u = 1187 + 1463*4096 = 5993635, B = 3452333842, arrivals 173/192. -/
theorem cell11_arrivals :
    iter 173 3452333842 = 1 ∧ iter 192 31071004577 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3452333842 ↔ P 31071004577 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3452333842 ≠ iter k 31071004577 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1463: u = 7331 + 1463*8192 = 11992227, B = 6907522834, arrivals 90/201. -/
theorem cell12_arrivals :
    iter 90 6907522834 = 1 ∧ iter 201 62167705505 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6907522834 ↔ P 62167705505 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6907522834 ≠ iter k 62167705505 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1463: u = 3235 + 1463*16384 = 23973027, B = 13808463634, arrivals 194/186. -/
theorem cell13_arrivals :
    iter 194 13808463634 = 1 ∧ iter 186 124276172705 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13808463634 ↔ P 124276172705 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 193, value 2. -/
theorem cell13_meet : iter 193 13808463634 = iter 193 124276172705 := by
  decide +kernel
/-- Cell 14 at j = 1463: u = 11427 + 1463*32768 = 47951011, B = 27619782418, arrivals 203/260. -/
theorem cell14_arrivals :
    iter 203 27619782418 = 1 ∧ iter 260 248578041761 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27619782418 ↔ P 248578041761 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 27619782418 ≠ iter k 248578041761 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1463: u = 27811 + 1463*131072 = 191786147, B = 110468820754, arrivals 262/113. -/
theorem cell16_arrivals :
    iter 262 110468820754 = 1 ∧ iter 113 994219386785 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110468820754 ↔ P 994219386785 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 110468820754 ≠ iter k 994219386785 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1463: u = 224419 + 1463*262144 = 383741091, B = 221034868498, arrivals 125/228. -/
theorem cell17_arrivals :
    iter 125 221034868498 = 1 ∧ iter 228 1989313816481 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221034868498 ↔ P 1989313816481 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 221034868498 ≠ iter k 1989313816481 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1463: u = 93347 + 1463*524288 = 767126691, B = 441864974098, arrivals 199/199. -/
theorem cell18_arrivals :
    iter 199 441864974098 = 1 ∧ iter 199 3976784766881 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 441864974098 ↔ P 3976784766881 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 45, value 131366954. -/
theorem cell18_meet : iter 45 441864974098 = iter 45 3976784766881 := by
  decide +kernel
/-- Cell 28 at j = 1463: u = 409824419 + 1463*452984832 = 663126633635, B = 381960940973842, arrivals 277/269. -/
theorem cell28_arrivals :
    iter 277 381960940973842 = 1 ∧ iter 269 3437648468764577 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 381960940973842 ↔ P 3437648468764577 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 276, value 2. -/
theorem cell28_meet : iter 276 381960940973842 = iter 276 3437648468764577 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1463: [11, 12, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3452333842 ≠ iter k 31071004577 ∧
    iter k 6907522834 ≠ iter k 62167705505 ∧
    iter k 27619782418 ≠ iter k 248578041761 ∧
    iter k 110468820754 ≠ iter k 994219386785 ∧
    iter k 221034868498 ≠ iter k 1989313816481 :=
  ⟨cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1463
