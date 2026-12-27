set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 13.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 13, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 13 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 13.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ13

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







/-- Cell 0 at j = 13: u = 0 + 13*2 = 26, B = 15058, arrivals 44/179. -/
theorem cell0_arrivals :
    iter 44 15058 = 1 ∧ iter 179 135521 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15058 ↔ P 135521 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 15058 ≠ iter k 135521 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 13: u = 1 + 13*4 = 53, B = 30610, arrivals 115/142. -/
theorem cell1_arrivals :
    iter 115 30610 = 1 ∧ iter 142 275489 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30610 ↔ P 275489 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 30610 ≠ iter k 275489 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 13: u = 7 + 13*8 = 111, B = 64018, arrivals 59/67. -/
theorem cell2_arrivals :
    iter 59 64018 = 1 ∧ iter 67 576161 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64018 ↔ P 576161 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 66, value 2. -/
theorem cell2_meet : iter 66 64018 = iter 66 576161 := by
  decide +kernel
/-- Cell 3 at j = 13: u = 11 + 13*16 = 219, B = 126226, arrivals 98/117. -/
theorem cell3_arrivals :
    iter 98 126226 = 1 ∧ iter 117 1136033 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126226 ↔ P 1136033 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 126226 ≠ iter k 1136033 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 13: u = 19 + 13*32 = 435, B = 250642, arrivals 61/137. -/
theorem cell4_arrivals :
    iter 61 250642 = 1 ∧ iter 137 2255777 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250642 ↔ P 2255777 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 136, value 2. -/
theorem cell4_meet : iter 136 250642 = iter 136 2255777 := by
  decide +kernel
/-- Cell 5 at j = 13: u = 3 + 13*64 = 835, B = 481042, arrivals 119/49. -/
theorem cell5_arrivals :
    iter 119 481042 = 1 ∧ iter 49 4329377 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 481042 ↔ P 4329377 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 118, value 2. -/
theorem cell5_meet : iter 118 481042 = iter 118 4329377 := by
  decide +kernel
/-- Cell 6 at j = 13: u = 99 + 13*128 = 1763, B = 1015570, arrivals 74/155. -/
theorem cell6_arrivals :
    iter 74 1015570 = 1 ∧ iter 155 9140129 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1015570 ↔ P 9140129 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 1015570 ≠ iter k 9140129 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 13: u = 35 + 13*256 = 3363, B = 1937170, arrivals 67/113. -/
theorem cell7_arrivals :
    iter 67 1937170 = 1 ∧ iter 113 17434529 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1937170 ↔ P 17434529 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 112, value 2. -/
theorem cell7_meet : iter 112 1937170 = iter 112 17434529 := by
  decide +kernel
/-- Cell 8 at j = 13: u = 419 + 13*512 = 7075, B = 4075282, arrivals 76/130. -/
theorem cell8_arrivals :
    iter 76 4075282 = 1 ∧ iter 130 36677537 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4075282 ↔ P 36677537 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 129, value 2. -/
theorem cell8_meet : iter 129 4075282 = iter 129 36677537 := by
  decide +kernel
/-- Cell 9 at j = 13: u = 675 + 13*1024 = 13987, B = 8056594, arrivals 66/69. -/
theorem cell9_arrivals :
    iter 66 8056594 = 1 ∧ iter 69 72509345 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8056594 ↔ P 72509345 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 8056594 ≠ iter k 72509345 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 13: u = 163 + 13*2048 = 26787, B = 15429394, arrivals 86/151. -/
theorem cell10_arrivals :
    iter 86 15429394 = 1 ∧ iter 151 138864545 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15429394 ↔ P 138864545 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 15429394 ≠ iter k 138864545 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 13: u = 1187 + 13*4096 = 54435, B = 31354642, arrivals 125/117. -/
theorem cell11_arrivals :
    iter 125 31354642 = 1 ∧ iter 117 282191777 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31354642 ↔ P 282191777 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 124, value 2. -/
theorem cell11_meet : iter 124 31354642 = iter 124 282191777 := by
  decide +kernel
/-- Cell 12 at j = 13: u = 7331 + 13*8192 = 113827, B = 65564434, arrivals 172/283. -/
theorem cell12_arrivals :
    iter 172 65564434 = 1 ∧ iter 283 590079905 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65564434 ↔ P 590079905 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 65564434 ≠ iter k 590079905 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 13: u = 3235 + 13*16384 = 216227, B = 124546834, arrivals 211/211. -/
theorem cell13_arrivals :
    iter 211 124546834 = 1 ∧ iter 211 1120921505 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124546834 ↔ P 1120921505 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 145, value 47. -/
theorem cell13_meet : iter 145 124546834 = iter 145 1120921505 := by
  decide +kernel
/-- Cell 14 at j = 13: u = 11427 + 13*32768 = 437411, B = 251948818, arrivals 212/212. -/
theorem cell14_arrivals :
    iter 212 251948818 = 1 ∧ iter 212 2267539361 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251948818 ↔ P 2267539361 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 45, value 18201854. -/
theorem cell14_meet : iter 45 251948818 = iter 45 2267539361 := by
  decide +kernel
/-- Cell 16 at j = 13: u = 27811 + 13*131072 = 1731747, B = 997486354, arrivals 130/111. -/
theorem cell16_arrivals :
    iter 130 997486354 = 1 ∧ iter 111 8977377185 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 997486354 ↔ P 8977377185 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 997486354 ≠ iter k 8977377185 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 13: u = 224419 + 13*262144 = 3632291, B = 2092199698, arrivals 93/150. -/
theorem cell17_arrivals :
    iter 93 2092199698 = 1 ∧ iter 150 18829797281 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2092199698 ↔ P 18829797281 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 2092199698 ≠ iter k 18829797281 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 13: u = 93347 + 13*524288 = 6909091, B = 3979636498, arrivals 113/113. -/
theorem cell18_arrivals :
    iter 113 3979636498 = 1 ∧ iter 113 35816728481 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3979636498 ↔ P 35816728481 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 86, value 209. -/
theorem cell18_meet : iter 86 3979636498 = iter 86 35816728481 := by
  decide +kernel
/-- Cell 28 at j = 13: u = 409824419 + 13*452984832 = 6298627235, B = 3628009287442, arrivals 183/229. -/
theorem cell28_arrivals :
    iter 183 3628009287442 = 1 ∧ iter 229 32652083586977 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3628009287442 ↔ P 32652083586977 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 228, value 2. -/
theorem cell28_meet : iter 228 3628009287442 = iter 228 32652083586977 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 13: [0, 1, 3, 6, 9, 10, 12, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 15058 ≠ iter k 135521 ∧
    iter k 30610 ≠ iter k 275489 ∧
    iter k 126226 ≠ iter k 1136033 ∧
    iter k 1015570 ≠ iter k 9140129 ∧
    iter k 8056594 ≠ iter k 72509345 ∧
    iter k 15429394 ≠ iter k 138864545 ∧
    iter k 65564434 ≠ iter k 590079905 ∧
    iter k 997486354 ≠ iter k 8977377185 ∧
    iter k 2092199698 ≠ iter k 18829797281 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ13
