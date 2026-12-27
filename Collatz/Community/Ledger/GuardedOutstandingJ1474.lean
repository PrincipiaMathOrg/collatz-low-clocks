set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1474.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1474, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1474 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1474.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1474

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










/-- Cell 0 at j = 1474: u = 0 + 1474*2 = 2948, B = 1698130, arrivals 89/105. -/
theorem cell0_arrivals :
    iter 89 1698130 = 1 ∧ iter 105 15283169 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1698130 ↔ P 15283169 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 104, value 2. -/
theorem cell0_meet : iter 104 1698130 = iter 104 15283169 := by
  decide +kernel
/-- Cell 1 at j = 1474: u = 1 + 1474*4 = 5897, B = 3396754, arrivals 60/60. -/
theorem cell1_arrivals :
    iter 60 3396754 = 1 ∧ iter 60 30570785 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3396754 ↔ P 30570785 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 17, value 170030. -/
theorem cell1_meet : iter 17 3396754 = iter 17 30570785 := by
  decide +kernel
/-- Cell 2 at j = 1474: u = 7 + 1474*8 = 11799, B = 6796306, arrivals 99/126. -/
theorem cell2_arrivals :
    iter 99 6796306 = 1 ∧ iter 126 61166753 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6796306 ↔ P 61166753 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6796306 ≠ iter k 61166753 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1474: u = 11 + 1474*16 = 23595, B = 13590802, arrivals 138/138. -/
theorem cell3_arrivals :
    iter 138 13590802 = 1 ∧ iter 138 122317217 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13590802 ↔ P 122317217 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 27, value 1452962. -/
theorem cell3_meet : iter 27 13590802 = iter 27 122317217 := by
  decide +kernel
/-- Cell 4 at j = 1474: u = 19 + 1474*32 = 47187, B = 27179794, arrivals 120/139. -/
theorem cell4_arrivals :
    iter 120 27179794 = 1 ∧ iter 139 244618145 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27179794 ↔ P 244618145 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 27179794 ≠ iter k 244618145 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1474: u = 3 + 1474*64 = 94339, B = 54339346, arrivals 167/167. -/
theorem cell5_arrivals :
    iter 167 54339346 = 1 ∧ iter 167 489054113 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54339346 ↔ P 489054113 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 33, value 7352390. -/
theorem cell5_meet : iter 33 54339346 = iter 33 489054113 := by
  decide +kernel
/-- Cell 6 at j = 1474: u = 99 + 1474*128 = 188771, B = 108732178, arrivals 114/141. -/
theorem cell6_arrivals :
    iter 114 108732178 = 1 ∧ iter 141 978589601 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108732178 ↔ P 978589601 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 108732178 ≠ iter k 978589601 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1474: u = 35 + 1474*256 = 377379, B = 217370386, arrivals 150/66. -/
theorem cell7_arrivals :
    iter 150 217370386 = 1 ∧ iter 66 1956333473 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217370386 ↔ P 1956333473 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 149, value 2. -/
theorem cell7_meet : iter 149 217370386 = iter 149 1956333473 := by
  decide +kernel
/-- Cell 8 at j = 1474: u = 419 + 1474*512 = 755107, B = 434941714, arrivals 132/132. -/
theorem cell8_arrivals :
    iter 132 434941714 = 1 ∧ iter 132 3914475425 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 434941714 ↔ P 3914475425 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 105, value 209. -/
theorem cell8_meet : iter 105 434941714 = iter 105 3914475425 := by
  decide +kernel
/-- Cell 9 at j = 1474: u = 675 + 1474*1024 = 1510051, B = 869789458, arrivals 171/82. -/
theorem cell9_arrivals :
    iter 171 869789458 = 1 ∧ iter 82 7828105121 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 869789458 ↔ P 7828105121 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 869789458 ≠ iter k 7828105121 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1474: u = 163 + 1474*2048 = 3018915, B = 1738895122, arrivals 172/99. -/
theorem cell10_arrivals :
    iter 172 1738895122 = 1 ∧ iter 99 15650056097 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1738895122 ↔ P 15650056097 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1738895122 ≠ iter k 15650056097 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1474: u = 1187 + 1474*4096 = 6038691, B = 3478286098, arrivals 100/108. -/
theorem cell11_arrivals :
    iter 100 3478286098 = 1 ∧ iter 108 31304574881 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3478286098 ↔ P 31304574881 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 107, value 2. -/
theorem cell11_meet : iter 107 3478286098 = iter 107 31304574881 := by
  decide +kernel
/-- Cell 12 at j = 1474: u = 7331 + 1474*8192 = 12082339, B = 6959427346, arrivals 174/155. -/
theorem cell12_arrivals :
    iter 174 6959427346 = 1 ∧ iter 155 62634846113 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6959427346 ↔ P 62634846113 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6959427346 ≠ iter k 62634846113 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1474: u = 3235 + 1474*16384 = 24153251, B = 13912272658, arrivals 213/156. -/
theorem cell13_arrivals :
    iter 213 13912272658 = 1 ∧ iter 156 125210453921 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13912272658 ↔ P 125210453921 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 13912272658 ≠ iter k 125210453921 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1474: u = 11427 + 1474*32768 = 48311459, B = 27827400466, arrivals 149/157. -/
theorem cell14_arrivals :
    iter 149 27827400466 = 1 ∧ iter 157 250446604193 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27827400466 ↔ P 250446604193 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 156, value 2. -/
theorem cell14_meet : iter 156 27827400466 = iter 156 250446604193 := by
  decide +kernel
/-- Cell 16 at j = 1474: u = 27811 + 1474*131072 = 193227939, B = 111299292946, arrivals 186/186. -/
theorem cell16_arrivals :
    iter 186 111299292946 = 1 ∧ iter 186 1001693636513 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111299292946 ↔ P 1001693636513 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 40, value 13072358. -/
theorem cell16_meet : iter 40 111299292946 = iter 40 1001693636513 := by
  decide +kernel
/-- Cell 17 at j = 1474: u = 224419 + 1474*262144 = 386624675, B = 222695812882, arrivals 179/141. -/
theorem cell17_arrivals :
    iter 179 222695812882 = 1 ∧ iter 141 2004262315937 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222695812882 ↔ P 2004262315937 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 178, value 2. -/
theorem cell17_meet : iter 178 222695812882 = iter 178 2004262315937 := by
  decide +kernel
/-- Cell 18 at j = 1474: u = 93347 + 1474*524288 = 772893859, B = 445186862866, arrivals 199/226. -/
theorem cell18_arrivals :
    iter 199 445186862866 = 1 ∧ iter 226 4006681765793 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 445186862866 ↔ P 4006681765793 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 445186862866 ≠ iter k 4006681765793 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1474: u = 409824419 + 1474*452984832 = 668109466787, B = 384831052869394, arrivals 242/223. -/
theorem cell28_arrivals :
    iter 242 384831052869394 = 1 ∧ iter 223 3463479475824545 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 384831052869394 ↔ P 3463479475824545 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 384831052869394 ≠ iter k 3463479475824545 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1474: [2, 4, 6, 9, 10, 12, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6796306 ≠ iter k 61166753 ∧
    iter k 27179794 ≠ iter k 244618145 ∧
    iter k 108732178 ≠ iter k 978589601 ∧
    iter k 869789458 ≠ iter k 7828105121 ∧
    iter k 1738895122 ≠ iter k 15650056097 ∧
    iter k 6959427346 ≠ iter k 62634846113 ∧
    iter k 13912272658 ≠ iter k 125210453921 ∧
    iter k 445186862866 ≠ iter k 4006681765793 ∧
    iter k 384831052869394 ≠ iter k 3463479475824545 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1474
