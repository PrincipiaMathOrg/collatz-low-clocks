set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 388.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 388, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 388 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 388.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ388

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










/-- Cell 0 at j = 388: u = 0 + 388*2 = 776, B = 447058, arrivals 65/92. -/
theorem cell0_arrivals :
    iter 65 447058 = 1 ∧ iter 92 4023521 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 447058 ↔ P 4023521 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 447058 ≠ iter k 4023521 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 388: u = 1 + 388*4 = 1553, B = 894610, arrivals 112/177. -/
theorem cell1_arrivals :
    iter 112 894610 = 1 ∧ iter 177 8051489 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 894610 ↔ P 8051489 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 894610 ≠ iter k 8051489 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 388: u = 7 + 388*8 = 3111, B = 1792018, arrivals 94/170. -/
theorem cell2_arrivals :
    iter 94 1792018 = 1 ∧ iter 170 16128161 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1792018 ↔ P 16128161 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 169, value 2. -/
theorem cell2_meet : iter 169 1792018 = iter 169 16128161 := by
  decide +kernel
/-- Cell 3 at j = 388: u = 11 + 388*16 = 6219, B = 3582226, arrivals 171/98. -/
theorem cell3_arrivals :
    iter 171 3582226 = 1 ∧ iter 98 32240033 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3582226 ↔ P 32240033 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3582226 ≠ iter k 32240033 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 388: u = 19 + 388*32 = 12435, B = 7162642, arrivals 134/69. -/
theorem cell4_arrivals :
    iter 134 7162642 = 1 ∧ iter 69 64463777 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7162642 ↔ P 64463777 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 7162642 ≠ iter k 64463777 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 388: u = 3 + 388*64 = 24835, B = 14305042, arrivals 100/100. -/
theorem cell5_arrivals :
    iter 100 14305042 = 1 ∧ iter 100 128745377 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14305042 ↔ P 128745377 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 32, value 3871091. -/
theorem cell5_meet : iter 32 14305042 = iter 32 128745377 := by
  decide +kernel
/-- Cell 6 at j = 388: u = 99 + 388*128 = 49763, B = 28663570, arrivals 174/98. -/
theorem cell6_arrivals :
    iter 174 28663570 = 1 ∧ iter 98 257972129 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28663570 ↔ P 257972129 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 173, value 2. -/
theorem cell6_meet : iter 173 28663570 = iter 173 257972129 := by
  decide +kernel
/-- Cell 7 at j = 388: u = 35 + 388*256 = 99363, B = 57233170, arrivals 156/156. -/
theorem cell7_arrivals :
    iter 156 57233170 = 1 ∧ iter 156 515098529 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57233170 ↔ P 515098529 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 5729780. -/
theorem cell7_meet : iter 16 57233170 = iter 16 515098529 := by
  decide +kernel
/-- Cell 8 at j = 388: u = 419 + 388*512 = 199075, B = 114667282, arrivals 73/100. -/
theorem cell8_arrivals :
    iter 73 114667282 = 1 ∧ iter 100 1032005537 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114667282 ↔ P 1032005537 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 114667282 ≠ iter k 1032005537 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 388: u = 675 + 388*1024 = 397987, B = 229240594, arrivals 77/139. -/
theorem cell9_arrivals :
    iter 77 229240594 = 1 ∧ iter 139 2063165345 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229240594 ↔ P 2063165345 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 138, value 2. -/
theorem cell9_meet : iter 138 229240594 = iter 138 2063165345 := by
  decide +kernel
/-- Cell 10 at j = 388: u = 163 + 388*2048 = 794787, B = 457797394, arrivals 102/124. -/
theorem cell10_arrivals :
    iter 102 457797394 = 1 ∧ iter 124 4120176545 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 457797394 ↔ P 4120176545 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 123, value 2. -/
theorem cell10_meet : iter 123 457797394 = iter 123 4120176545 := by
  decide +kernel
/-- Cell 11 at j = 388: u = 1187 + 388*4096 = 1590435, B = 916090642, arrivals 106/106. -/
theorem cell11_arrivals :
    iter 106 916090642 = 1 ∧ iter 106 8244815777 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 916090642 ↔ P 8244815777 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 48968570. -/
theorem cell11_meet : iter 28 916090642 = iter 28 8244815777 := by
  decide +kernel
/-- Cell 12 at j = 388: u = 7331 + 388*8192 = 3185827, B = 1835036434, arrivals 180/107. -/
theorem cell12_arrivals :
    iter 180 1835036434 = 1 ∧ iter 107 16515327905 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1835036434 ↔ P 16515327905 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1835036434 ≠ iter k 16515327905 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 388: u = 3235 + 388*16384 = 6360227, B = 3663490834, arrivals 189/219. -/
theorem cell13_arrivals :
    iter 189 3663490834 = 1 ∧ iter 219 32971417505 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3663490834 ↔ P 32971417505 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 218, value 2. -/
theorem cell13_meet : iter 218 3663490834 = iter 218 32971417505 := by
  decide +kernel
/-- Cell 14 at j = 388: u = 11427 + 388*32768 = 12725411, B = 7329836818, arrivals 182/182. -/
theorem cell14_arrivals :
    iter 182 7329836818 = 1 ∧ iter 182 65968531361 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7329836818 ↔ P 65968531361 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 60, value 1308980. -/
theorem cell14_meet : iter 60 7329836818 = iter 60 65968531361 := by
  decide +kernel
/-- Cell 16 at j = 388: u = 27811 + 388*131072 = 50883747, B = 29309038354, arrivals 184/165. -/
theorem cell16_arrivals :
    iter 184 29309038354 = 1 ∧ iter 165 263781345185 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29309038354 ↔ P 263781345185 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 29309038354 ≠ iter k 263781345185 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 388: u = 224419 + 388*262144 = 101936291, B = 58715303698, arrivals 177/177. -/
theorem cell17_arrivals :
    iter 177 58715303698 = 1 ∧ iter 177 528437733281 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58715303698 ↔ P 528437733281 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 84, value 996428. -/
theorem cell17_meet : iter 84 58715303698 = iter 84 528437733281 := by
  decide +kernel
/-- Cell 18 at j = 388: u = 93347 + 388*524288 = 203517091, B = 117225844498, arrivals 251/178. -/
theorem cell18_arrivals :
    iter 251 117225844498 = 1 ∧ iter 178 1055032600481 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117225844498 ↔ P 1055032600481 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 117225844498 ≠ iter k 1055032600481 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 388: u = 409824419 + 388*452984832 = 176167939235, B = 101472732999442, arrivals 256/256. -/
theorem cell28_arrivals :
    iter 256 101472732999442 = 1 ∧ iter 256 913254596994977 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101472732999442 ↔ P 913254596994977 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 90, value 2179459082. -/
theorem cell28_meet : iter 90 101472732999442 = iter 90 913254596994977 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 388: [0, 1, 3, 4, 8, 12, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 447058 ≠ iter k 4023521 ∧
    iter k 894610 ≠ iter k 8051489 ∧
    iter k 3582226 ≠ iter k 32240033 ∧
    iter k 7162642 ≠ iter k 64463777 ∧
    iter k 114667282 ≠ iter k 1032005537 ∧
    iter k 1835036434 ≠ iter k 16515327905 ∧
    iter k 29309038354 ≠ iter k 263781345185 ∧
    iter k 117225844498 ≠ iter k 1055032600481 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ388
