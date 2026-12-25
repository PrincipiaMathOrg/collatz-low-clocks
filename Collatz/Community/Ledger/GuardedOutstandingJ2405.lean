set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2405.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2405, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2405 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2405.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2405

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










/-- Cell 0 at j = 2405: u = 0 + 2405*2 = 4810, B = 2770642, arrivals 131/104. -/
theorem cell0_arrivals :
    iter 131 2770642 = 1 ∧ iter 104 24935777 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2770642 ↔ P 24935777 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2770642 ≠ iter k 24935777 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2405: u = 1 + 2405*4 = 9621, B = 5541778, arrivals 132/124. -/
theorem cell1_arrivals :
    iter 132 5541778 = 1 ∧ iter 124 49876001 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5541778 ↔ P 49876001 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 131, value 2. -/
theorem cell1_meet : iter 131 5541778 = iter 131 49876001 := by
  decide +kernel
/-- Cell 2 at j = 2405: u = 7 + 2405*8 = 19247, B = 11086354, arrivals 109/106. -/
theorem cell2_arrivals :
    iter 109 11086354 = 1 ∧ iter 106 99777185 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11086354 ↔ P 99777185 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11086354 ≠ iter k 99777185 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2405: u = 11 + 2405*16 = 38491, B = 22170898, arrivals 110/110. -/
theorem cell3_arrivals :
    iter 110 22170898 = 1 ∧ iter 110 199538081 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22170898 ↔ P 199538081 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 19, value 2497043. -/
theorem cell3_meet : iter 19 22170898 = iter 19 199538081 := by
  decide +kernel
/-- Cell 4 at j = 2405: u = 19 + 2405*32 = 76979, B = 44339986, arrivals 62/284. -/
theorem cell4_arrivals :
    iter 62 44339986 = 1 ∧ iter 284 399059873 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44339986 ↔ P 399059873 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 283, value 2. -/
theorem cell4_meet : iter 283 44339986 = iter 283 399059873 := by
  decide +kernel
/-- Cell 5 at j = 2405: u = 3 + 2405*64 = 153923, B = 88659730, arrivals 212/285. -/
theorem cell5_arrivals :
    iter 212 88659730 = 1 ∧ iter 285 797937569 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88659730 ↔ P 797937569 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 88659730 ≠ iter k 797937569 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2405: u = 99 + 2405*128 = 307939, B = 177372946, arrivals 113/137. -/
theorem cell6_arrivals :
    iter 113 177372946 = 1 ∧ iter 137 1596356513 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177372946 ↔ P 1596356513 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 136, value 2. -/
theorem cell6_meet : iter 136 177372946 = iter 136 1596356513 := by
  decide +kernel
/-- Cell 7 at j = 2405: u = 35 + 2405*256 = 615715, B = 354651922, arrivals 114/111. -/
theorem cell7_arrivals :
    iter 114 354651922 = 1 ∧ iter 111 3191867297 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 354651922 ↔ P 3191867297 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 354651922 ≠ iter k 3191867297 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2405: u = 419 + 2405*512 = 1231779, B = 709504786, arrivals 204/231. -/
theorem cell8_arrivals :
    iter 204 709504786 = 1 ∧ iter 231 6385543073 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 709504786 ↔ P 6385543073 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 709504786 ≠ iter k 6385543073 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2405: u = 675 + 2405*1024 = 2463395, B = 1418915602, arrivals 186/200. -/
theorem cell9_arrivals :
    iter 186 1418915602 = 1 ∧ iter 200 12770240417 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1418915602 ↔ P 12770240417 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 199, value 2. -/
theorem cell9_meet : iter 199 1418915602 = iter 199 12770240417 := by
  decide +kernel
/-- Cell 10 at j = 2405: u = 163 + 2405*2048 = 4925603, B = 2837147410, arrivals 168/309. -/
theorem cell10_arrivals :
    iter 168 2837147410 = 1 ∧ iter 309 25534326689 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2837147410 ↔ P 25534326689 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2837147410 ≠ iter k 25534326689 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2405: u = 1187 + 2405*4096 = 9852067, B = 5674790674, arrivals 150/150. -/
theorem cell11_arrivals :
    iter 150 5674790674 = 1 ∧ iter 150 51073116065 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5674790674 ↔ P 51073116065 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 76, value 2739314. -/
theorem cell11_meet : iter 76 5674790674 = iter 76 51073116065 := by
  decide +kernel
/-- Cell 12 at j = 2405: u = 7331 + 2405*8192 = 19709091, B = 11352436498, arrivals 119/208. -/
theorem cell12_arrivals :
    iter 119 11352436498 = 1 ∧ iter 208 102171928481 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11352436498 ↔ P 102171928481 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11352436498 ≠ iter k 102171928481 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2405: u = 3235 + 2405*16384 = 39406755, B = 22698290962, arrivals 117/209. -/
theorem cell13_arrivals :
    iter 117 22698290962 = 1 ∧ iter 209 204284618657 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22698290962 ↔ P 204284618657 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 208, value 2. -/
theorem cell13_meet : iter 208 22698290962 = iter 208 204284618657 := by
  decide +kernel
/-- Cell 14 at j = 2405: u = 11427 + 2405*32768 = 78818467, B = 45399437074, arrivals 210/210. -/
theorem cell14_arrivals :
    iter 210 45399437074 = 1 ∧ iter 210 408594933665 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45399437074 ↔ P 408594933665 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 144, value 47. -/
theorem cell14_meet : iter 144 45399437074 = iter 144 408594933665 := by
  decide +kernel
/-- Cell 16 at j = 2405: u = 27811 + 2405*131072 = 315255971, B = 181587439378, arrivals 212/123. -/
theorem cell16_arrivals :
    iter 212 181587439378 = 1 ∧ iter 123 1634286954401 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181587439378 ↔ P 1634286954401 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 181587439378 ≠ iter k 1634286954401 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2405: u = 224419 + 2405*262144 = 630680739, B = 363272105746, arrivals 124/240. -/
theorem cell17_arrivals :
    iter 124 363272105746 = 1 ∧ iter 240 3269448951713 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 363272105746 ↔ P 3269448951713 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 239, value 2. -/
theorem cell17_meet : iter 239 363272105746 = iter 239 3269448951713 := by
  decide +kernel
/-- Cell 18 at j = 2405: u = 93347 + 2405*524288 = 1261005987, B = 726339448594, arrivals 141/160. -/
theorem cell18_arrivals :
    iter 141 726339448594 = 1 ∧ iter 160 6537055037345 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 726339448594 ↔ P 6537055037345 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 726339448594 ≠ iter k 6537055037345 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2405: u = 409824419 + 2405*452984832 = 1089838345379, B = 627746886938386, arrivals 238/303. -/
theorem cell28_arrivals :
    iter 238 627746886938386 = 1 ∧ iter 303 5649721982445473 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 627746886938386 ↔ P 5649721982445473 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 627746886938386 ≠ iter k 5649721982445473 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 2405: [0, 2, 5, 7, 8, 10, 12, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2770642 ≠ iter k 24935777 ∧
    iter k 11086354 ≠ iter k 99777185 ∧
    iter k 88659730 ≠ iter k 797937569 ∧
    iter k 354651922 ≠ iter k 3191867297 ∧
    iter k 709504786 ≠ iter k 6385543073 ∧
    iter k 2837147410 ≠ iter k 25534326689 ∧
    iter k 11352436498 ≠ iter k 102171928481 ∧
    iter k 181587439378 ≠ iter k 1634286954401 ∧
    iter k 726339448594 ≠ iter k 6537055037345 ∧
    iter k 627746886938386 ≠ iter k 5649721982445473 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2405
