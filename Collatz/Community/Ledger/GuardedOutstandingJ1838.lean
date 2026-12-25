set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1838.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1838, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1838 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1838.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1838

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










/-- Cell 0 at j = 1838: u = 0 + 1838*2 = 3676, B = 2117458, arrivals 99/99. -/
theorem cell0_arrivals :
    iter 99 2117458 = 1 ∧ iter 99 19057121 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2117458 ↔ P 19057121 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 25, value 905492. -/
theorem cell0_meet : iter 25 2117458 = iter 25 19057121 := by
  decide +kernel
/-- Cell 1 at j = 1838: u = 1 + 1838*4 = 7353, B = 4235410, arrivals 157/73. -/
theorem cell1_arrivals :
    iter 157 4235410 = 1 ∧ iter 73 38118689 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4235410 ↔ P 38118689 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 156, value 2. -/
theorem cell1_meet : iter 156 4235410 = iter 156 38118689 := by
  decide +kernel
/-- Cell 2 at j = 1838: u = 7 + 1838*8 = 14711, B = 8473618, arrivals 104/123. -/
theorem cell2_arrivals :
    iter 104 8473618 = 1 ∧ iter 123 76262561 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8473618 ↔ P 76262561 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8473618 ≠ iter k 76262561 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1838: u = 11 + 1838*16 = 29419, B = 16945426, arrivals 102/159. -/
theorem cell3_arrivals :
    iter 102 16945426 = 1 ∧ iter 159 152508833 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16945426 ↔ P 152508833 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16945426 ≠ iter k 152508833 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1838: u = 19 + 1838*32 = 58835, B = 33889042, arrivals 133/179. -/
theorem cell4_arrivals :
    iter 133 33889042 = 1 ∧ iter 179 305001377 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33889042 ↔ P 305001377 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 178, value 2. -/
theorem cell4_meet : iter 178 33889042 = iter 178 305001377 := by
  decide +kernel
/-- Cell 5 at j = 1838: u = 3 + 1838*64 = 117635, B = 67757842, arrivals 134/218. -/
theorem cell5_arrivals :
    iter 134 67757842 = 1 ∧ iter 218 609820577 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67757842 ↔ P 609820577 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 217, value 2. -/
theorem cell5_meet : iter 217 67757842 = iter 217 609820577 := by
  decide +kernel
/-- Cell 6 at j = 1838: u = 99 + 1838*128 = 235363, B = 135569170, arrivals 181/108. -/
theorem cell6_arrivals :
    iter 181 135569170 = 1 ∧ iter 108 1220122529 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135569170 ↔ P 1220122529 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 135569170 ≠ iter k 1220122529 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1838: u = 35 + 1838*256 = 470563, B = 271044370, arrivals 136/136. -/
theorem cell7_arrivals :
    iter 136 271044370 = 1 ∧ iter 136 2439399329 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271044370 ↔ P 2439399329 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 35, value 339572. -/
theorem cell7_meet : iter 35 271044370 = iter 35 2439399329 := by
  decide +kernel
/-- Cell 8 at j = 1838: u = 419 + 1838*512 = 941475, B = 542289682, arrivals 183/183. -/
theorem cell8_arrivals :
    iter 183 542289682 = 1 ∧ iter 183 4880607137 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 542289682 ↔ P 4880607137 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 61076477. -/
theorem cell8_meet : iter 19 542289682 = iter 19 4880607137 := by
  decide +kernel
/-- Cell 9 at j = 1838: u = 675 + 1838*1024 = 1882787, B = 1084485394, arrivals 230/230. -/
theorem cell9_arrivals :
    iter 230 1084485394 = 1 ∧ iter 230 9760368545 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1084485394 ↔ P 9760368545 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 31, value 21738719. -/
theorem cell9_meet : iter 31 1084485394 = iter 31 9760368545 := by
  decide +kernel
/-- Cell 10 at j = 1838: u = 163 + 1838*2048 = 3764387, B = 2168286994, arrivals 128/166. -/
theorem cell10_arrivals :
    iter 128 2168286994 = 1 ∧ iter 166 19514582945 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2168286994 ↔ P 19514582945 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 165, value 2. -/
theorem cell10_meet : iter 165 2168286994 = iter 165 19514582945 := by
  decide +kernel
/-- Cell 11 at j = 1838: u = 1187 + 1838*4096 = 7529635, B = 4337069842, arrivals 113/113. -/
theorem cell11_arrivals :
    iter 113 4337069842 = 1 ∧ iter 113 39033628577 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4337069842 ↔ P 39033628577 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 84, value 911. -/
theorem cell11_meet : iter 84 4337069842 = iter 84 39033628577 := by
  decide +kernel
/-- Cell 12 at j = 1838: u = 7331 + 1838*8192 = 15064227, B = 8676994834, arrivals 225/103. -/
theorem cell12_arrivals :
    iter 225 8676994834 = 1 ∧ iter 103 78092953505 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8676994834 ↔ P 78092953505 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 224, value 2. -/
theorem cell12_meet : iter 224 8676994834 = iter 224 78092953505 := by
  decide +kernel
/-- Cell 13 at j = 1838: u = 3235 + 1838*16384 = 30117027, B = 17347407634, arrivals 169/169. -/
theorem cell13_arrivals :
    iter 169 17347407634 = 1 ∧ iter 169 156126668705 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17347407634 ↔ P 156126668705 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 60, value 3097937. -/
theorem cell13_meet : iter 60 17347407634 = iter 60 156126668705 := by
  decide +kernel
/-- Cell 14 at j = 1838: u = 11427 + 1838*32768 = 60239011, B = 34697670418, arrivals 116/170. -/
theorem cell14_arrivals :
    iter 116 34697670418 = 1 ∧ iter 170 312279033761 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34697670418 ↔ P 312279033761 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 169, value 2. -/
theorem cell14_meet : iter 169 34697670418 = iter 169 312279033761 := by
  decide +kernel
/-- Cell 16 at j = 1838: u = 27811 + 1838*131072 = 240938147, B = 138780372754, arrivals 229/191. -/
theorem cell16_arrivals :
    iter 229 138780372754 = 1 ∧ iter 191 1249023354785 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138780372754 ↔ P 1249023354785 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 228, value 2. -/
theorem cell16_meet : iter 228 138780372754 = iter 228 1249023354785 := by
  decide +kernel
/-- Cell 17 at j = 1838: u = 224419 + 1838*262144 = 482045091, B = 277657972498, arrivals 146/165. -/
theorem cell17_arrivals :
    iter 146 277657972498 = 1 ∧ iter 165 2498921752481 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277657972498 ↔ P 2498921752481 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 277657972498 ≠ iter k 2498921752481 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1838: u = 93347 + 1838*524288 = 963734691, B = 555111182098, arrivals 136/250. -/
theorem cell18_arrivals :
    iter 136 555111182098 = 1 ∧ iter 250 4996000638881 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 555111182098 ↔ P 4996000638881 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 249, value 2. -/
theorem cell18_meet : iter 249 555111182098 = iter 249 4996000638881 := by
  decide +kernel
/-- Cell 28 at j = 1838: u = 409824419 + 1838*452984832 = 832995945635, B = 479805664685842, arrivals 206/206. -/
theorem cell28_arrivals :
    iter 206 479805664685842 = 1 ∧ iter 206 4318250982172577 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 479805664685842 ↔ P 4318250982172577 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 171, value 641. -/
theorem cell28_meet : iter 171 479805664685842 = iter 171 4318250982172577 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1838: [2, 3, 6, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8473618 ≠ iter k 76262561 ∧
    iter k 16945426 ≠ iter k 152508833 ∧
    iter k 135569170 ≠ iter k 1220122529 ∧
    iter k 277657972498 ≠ iter k 2498921752481 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1838
