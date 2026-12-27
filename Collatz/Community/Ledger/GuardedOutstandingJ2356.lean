set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2356.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2356, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2356 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2356.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2356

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










/-- Cell 0 at j = 2356: u = 0 + 2356*2 = 4712, B = 2714194, arrivals 93/66. -/
theorem cell0_arrivals :
    iter 93 2714194 = 1 ∧ iter 66 24427745 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2714194 ↔ P 24427745 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2714194 ≠ iter k 24427745 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2356: u = 1 + 2356*4 = 9425, B = 5428882, arrivals 94/151. -/
theorem cell1_arrivals :
    iter 94 5428882 = 1 ∧ iter 151 48859937 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5428882 ↔ P 48859937 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5428882 ≠ iter k 48859937 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2356: u = 7 + 2356*8 = 18855, B = 10860562, arrivals 152/114. -/
theorem cell2_arrivals :
    iter 152 10860562 = 1 ∧ iter 114 97745057 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10860562 ↔ P 97745057 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 151, value 2. -/
theorem cell2_meet : iter 151 10860562 = iter 151 97745057 := by
  decide +kernel
/-- Cell 3 at j = 2356: u = 11 + 2356*16 = 37707, B = 21719314, arrivals 134/145. -/
theorem cell3_arrivals :
    iter 134 21719314 = 1 ∧ iter 145 195473825 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21719314 ↔ P 195473825 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 21719314 ≠ iter k 195473825 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2356: u = 19 + 2356*32 = 75411, B = 43436818, arrivals 154/51. -/
theorem cell4_arrivals :
    iter 154 43436818 = 1 ∧ iter 51 390931361 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43436818 ↔ P 390931361 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 43436818 ≠ iter k 390931361 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2356: u = 3 + 2356*64 = 150787, B = 86853394, arrivals 136/155. -/
theorem cell5_arrivals :
    iter 136 86853394 = 1 ∧ iter 155 781680545 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86853394 ↔ P 781680545 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 86853394 ≠ iter k 781680545 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2356: u = 99 + 2356*128 = 301667, B = 173760274, arrivals 137/194. -/
theorem cell6_arrivals :
    iter 137 173760274 = 1 ∧ iter 194 1563842465 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173760274 ↔ P 1563842465 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 173760274 ≠ iter k 1563842465 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2356: u = 35 + 2356*256 = 603171, B = 347426578, arrivals 157/157. -/
theorem cell7_arrivals :
    iter 157 347426578 = 1 ∧ iter 157 3126839201 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 347426578 ↔ P 3126839201 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 34781888. -/
theorem cell7_meet : iter 16 347426578 = iter 16 3126839201 := by
  decide +kernel
/-- Cell 8 at j = 2356: u = 419 + 2356*512 = 1206691, B = 695054098, arrivals 93/101. -/
theorem cell8_arrivals :
    iter 93 695054098 = 1 ∧ iter 101 6255486881 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 695054098 ↔ P 6255486881 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 100, value 2. -/
theorem cell8_meet : iter 100 695054098 = iter 100 6255486881 := by
  decide +kernel
/-- Cell 9 at j = 2356: u = 675 + 2356*1024 = 2413219, B = 1390014226, arrivals 121/216. -/
theorem cell9_arrivals :
    iter 121 1390014226 = 1 ∧ iter 216 12510128033 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1390014226 ↔ P 12510128033 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1390014226 ≠ iter k 12510128033 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2356: u = 163 + 2356*2048 = 4825251, B = 2779344658, arrivals 141/141. -/
theorem cell10_arrivals :
    iter 141 2779344658 = 1 ∧ iter 141 25014101921 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2779344658 ↔ P 25014101921 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 122, value 200. -/
theorem cell10_meet : iter 122 2779344658 = iter 122 25014101921 := by
  decide +kernel
/-- Cell 11 at j = 2356: u = 1187 + 2356*4096 = 9651363, B = 5559185170, arrivals 142/142. -/
theorem cell11_arrivals :
    iter 142 5559185170 = 1 ∧ iter 142 50032666529 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5559185170 ↔ P 50032666529 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 58698236. -/
theorem cell11_meet : iter 24 5559185170 = iter 24 50032666529 := by
  decide +kernel
/-- Cell 12 at j = 2356: u = 7331 + 2356*8192 = 19307683, B = 11121225490, arrivals 162/219. -/
theorem cell12_arrivals :
    iter 162 11121225490 = 1 ∧ iter 219 100091029409 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11121225490 ↔ P 100091029409 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11121225490 ≠ iter k 100091029409 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2356: u = 3235 + 2356*16384 = 38603939, B = 22235868946, arrivals 144/144. -/
theorem cell13_arrivals :
    iter 144 22235868946 = 1 ∧ iter 144 200122820513 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22235868946 ↔ P 200122820513 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 122, value 533. -/
theorem cell13_meet : iter 122 22235868946 = iter 122 200122820513 := by
  decide +kernel
/-- Cell 14 at j = 2356: u = 11427 + 2356*32768 = 77212835, B = 44474593042, arrivals 107/107. -/
theorem cell14_arrivals :
    iter 107 44474593042 = 1 ∧ iter 107 400271337377 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44474593042 ↔ P 400271337377 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 51, value 1859393. -/
theorem cell14_meet : iter 51 44474593042 = iter 51 400271337377 := by
  decide +kernel
/-- Cell 16 at j = 2356: u = 27811 + 2356*131072 = 308833443, B = 177888063250, arrivals 231/109. -/
theorem cell16_arrivals :
    iter 231 177888063250 = 1 ∧ iter 109 1600992569249 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177888063250 ↔ P 1600992569249 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 230, value 2. -/
theorem cell16_meet : iter 230 177888063250 = iter 230 1600992569249 := by
  decide +kernel
/-- Cell 17 at j = 2356: u = 224419 + 2356*262144 = 617835683, B = 355873353490, arrivals 186/205. -/
theorem cell17_arrivals :
    iter 186 355873353490 = 1 ∧ iter 205 3202860181409 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 355873353490 ↔ P 3202860181409 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 355873353490 ≠ iter k 3202860181409 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2356: u = 93347 + 2356*524288 = 1235315875, B = 711541944082, arrivals 149/149. -/
theorem cell18_arrivals :
    iter 149 711541944082 = 1 ∧ iter 149 6403877496737 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 711541944082 ↔ P 6403877496737 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 113, value 11954. -/
theorem cell18_meet : iter 113 711541944082 = iter 113 6403877496737 := by
  decide +kernel
/-- Cell 28 at j = 2356: u = 409824419 + 2356*452984832 = 1067642088611, B = 614961843040018, arrivals 238/417. -/
theorem cell28_arrivals :
    iter 238 614961843040018 = 1 ∧ iter 417 5534656587360161 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 614961843040018 ↔ P 5534656587360161 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 614961843040018 ≠ iter k 5534656587360161 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 2356: [0, 1, 3, 4, 5, 6, 9, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2714194 ≠ iter k 24427745 ∧
    iter k 5428882 ≠ iter k 48859937 ∧
    iter k 21719314 ≠ iter k 195473825 ∧
    iter k 43436818 ≠ iter k 390931361 ∧
    iter k 86853394 ≠ iter k 781680545 ∧
    iter k 173760274 ≠ iter k 1563842465 ∧
    iter k 1390014226 ≠ iter k 12510128033 ∧
    iter k 11121225490 ≠ iter k 100091029409 ∧
    iter k 355873353490 ≠ iter k 3202860181409 ∧
    iter k 614961843040018 ≠ iter k 5534656587360161 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2356
