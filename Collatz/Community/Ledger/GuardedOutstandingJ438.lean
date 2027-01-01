set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 438.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 438, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 438 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 438.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ438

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










/-- Cell 0 at j = 438: u = 0 + 438*2 = 876, B = 504658, arrivals 81/146. -/
theorem cell0_arrivals :
    iter 81 504658 = 1 ∧ iter 146 4541921 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 504658 ↔ P 4541921 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 504658 ≠ iter k 4541921 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 438: u = 1 + 438*4 = 1753, B = 1009810, arrivals 101/120. -/
theorem cell1_arrivals :
    iter 101 1009810 = 1 ∧ iter 120 9088289 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1009810 ↔ P 9088289 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1009810 ≠ iter k 9088289 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 438: u = 7 + 438*8 = 3511, B = 2022418, arrivals 59/91. -/
theorem cell2_arrivals :
    iter 59 2022418 = 1 ∧ iter 91 18201761 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2022418 ↔ P 18201761 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 90, value 2. -/
theorem cell2_meet : iter 90 2022418 = iter 90 18201761 := by
  decide +kernel
/-- Cell 3 at j = 438: u = 11 + 438*16 = 7019, B = 4043026, arrivals 141/84. -/
theorem cell3_arrivals :
    iter 141 4043026 = 1 ∧ iter 84 36387233 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4043026 ↔ P 36387233 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4043026 ≠ iter k 36387233 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 438: u = 19 + 438*32 = 14035, B = 8084242, arrivals 85/169. -/
theorem cell4_arrivals :
    iter 85 8084242 = 1 ∧ iter 169 72758177 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8084242 ↔ P 72758177 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 168, value 2. -/
theorem cell4_meet : iter 168 8084242 = iter 168 72758177 := by
  decide +kernel
/-- Cell 5 at j = 438: u = 3 + 438*64 = 28035, B = 16148242, arrivals 124/216. -/
theorem cell5_arrivals :
    iter 124 16148242 = 1 ∧ iter 216 145334177 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16148242 ↔ P 145334177 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 215, value 2. -/
theorem cell5_meet : iter 215 16148242 = iter 215 145334177 := by
  decide +kernel
/-- Cell 6 at j = 438: u = 99 + 438*128 = 56163, B = 32349970, arrivals 163/171. -/
theorem cell6_arrivals :
    iter 163 32349970 = 1 ∧ iter 171 291149729 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32349970 ↔ P 291149729 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 170, value 2. -/
theorem cell6_meet : iter 170 32349970 = iter 170 291149729 := by
  decide +kernel
/-- Cell 7 at j = 438: u = 35 + 438*256 = 112163, B = 64605970, arrivals 134/153. -/
theorem cell7_arrivals :
    iter 134 64605970 = 1 ∧ iter 153 581453729 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64605970 ↔ P 581453729 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 64605970 ≠ iter k 581453729 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 438: u = 419 + 438*512 = 224675, B = 129412882, arrivals 173/173. -/
theorem cell8_arrivals :
    iter 173 129412882 = 1 ∧ iter 173 1164715937 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129412882 ↔ P 1164715937 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 56, value 41087. -/
theorem cell8_meet : iter 56 129412882 = iter 56 1164715937 := by
  decide +kernel
/-- Cell 9 at j = 438: u = 675 + 438*1024 = 449187, B = 258731794, arrivals 90/155. -/
theorem cell9_arrivals :
    iter 90 258731794 = 1 ∧ iter 155 2328586145 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258731794 ↔ P 2328586145 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 258731794 ≠ iter k 2328586145 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 438: u = 163 + 438*2048 = 897187, B = 516779794, arrivals 175/156. -/
theorem cell10_arrivals :
    iter 175 516779794 = 1 ∧ iter 156 4651018145 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 516779794 ↔ P 4651018145 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 516779794 ≠ iter k 4651018145 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 438: u = 1187 + 438*4096 = 1795235, B = 1034055442, arrivals 157/130. -/
theorem cell11_arrivals :
    iter 157 1034055442 = 1 ∧ iter 130 9306498977 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1034055442 ↔ P 9306498977 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1034055442 ≠ iter k 9306498977 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 438: u = 7331 + 438*8192 = 3595427, B = 2070966034, arrivals 153/223. -/
theorem cell12_arrivals :
    iter 153 2070966034 = 1 ∧ iter 223 18638694305 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2070966034 ↔ P 18638694305 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 222, value 2. -/
theorem cell12_meet : iter 222 2070966034 = iter 222 18638694305 := by
  decide +kernel
/-- Cell 13 at j = 438: u = 3235 + 438*16384 = 7179427, B = 4135350034, arrivals 170/178. -/
theorem cell13_arrivals :
    iter 170 4135350034 = 1 ∧ iter 178 37218150305 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4135350034 ↔ P 37218150305 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 177, value 2. -/
theorem cell13_meet : iter 177 4135350034 = iter 177 37218150305 := by
  decide +kernel
/-- Cell 14 at j = 438: u = 11427 + 438*32768 = 14363811, B = 8273555218, arrivals 103/179. -/
theorem cell14_arrivals :
    iter 103 8273555218 = 1 ∧ iter 179 74461996961 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8273555218 ↔ P 74461996961 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 178, value 2. -/
theorem cell14_meet : iter 178 8273555218 = iter 178 74461996961 := by
  decide +kernel
/-- Cell 16 at j = 438: u = 27811 + 438*131072 = 57437347, B = 33083911954, arrivals 105/105. -/
theorem cell16_arrivals :
    iter 105 33083911954 = 1 ∧ iter 105 297755207585 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33083911954 ↔ P 297755207585 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 69, value 11540. -/
theorem cell16_meet : iter 69 33083911954 = iter 69 297755207585 := by
  decide +kernel
/-- Cell 17 at j = 438: u = 224419 + 438*262144 = 115043491, B = 66265050898, arrivals 182/155. -/
theorem cell17_arrivals :
    iter 182 66265050898 = 1 ∧ iter 155 596385458081 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66265050898 ↔ P 596385458081 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 66265050898 ≠ iter k 596385458081 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 438: u = 93347 + 438*524288 = 229731491, B = 132325338898, arrivals 221/221. -/
theorem cell18_arrivals :
    iter 221 132325338898 = 1 ∧ iter 221 1190928050081 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132325338898 ↔ P 1190928050081 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 124, value 21365. -/
theorem cell18_meet : iter 124 132325338898 = iter 124 1190928050081 := by
  decide +kernel
/-- Cell 28 at j = 438: u = 409824419 + 438*452984832 = 198817180835, B = 114518696161042, arrivals 164/234. -/
theorem cell28_arrivals :
    iter 164 114518696161042 = 1 ∧ iter 234 1030668265449377 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114518696161042 ↔ P 1030668265449377 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 233, value 2. -/
theorem cell28_meet : iter 233 114518696161042 = iter 233 1030668265449377 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 438: [0, 1, 3, 7, 9, 10, 11, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 504658 ≠ iter k 4541921 ∧
    iter k 1009810 ≠ iter k 9088289 ∧
    iter k 4043026 ≠ iter k 36387233 ∧
    iter k 64605970 ≠ iter k 581453729 ∧
    iter k 258731794 ≠ iter k 2328586145 ∧
    iter k 516779794 ≠ iter k 4651018145 ∧
    iter k 1034055442 ≠ iter k 9306498977 ∧
    iter k 66265050898 ≠ iter k 596385458081 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ438
