set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 68.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 68, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 68 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 68.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ68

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










/-- Cell 0 at j = 68: u = 0 + 68*2 = 136, B = 78418, arrivals 72/102. -/
theorem cell0_arrivals :
    iter 72 78418 = 1 ∧ iter 102 705761 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78418 ↔ P 705761 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 101, value 2. -/
theorem cell0_meet : iter 101 78418 = iter 101 705761 := by
  decide +kernel
/-- Cell 1 at j = 68: u = 1 + 68*4 = 273, B = 157330, arrivals 38/100. -/
theorem cell1_arrivals :
    iter 38 157330 = 1 ∧ iter 100 1415969 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157330 ↔ P 1415969 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 99, value 2. -/
theorem cell1_meet : iter 99 157330 = iter 99 1415969 := by
  decide +kernel
/-- Cell 2 at j = 68: u = 7 + 68*8 = 551, B = 317458, arrivals 101/55. -/
theorem cell2_arrivals :
    iter 101 317458 = 1 ∧ iter 55 2857121 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 317458 ↔ P 2857121 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 100, value 2. -/
theorem cell2_meet : iter 100 317458 = iter 100 2857121 := by
  decide +kernel
/-- Cell 3 at j = 68: u = 11 + 68*16 = 1099, B = 633106, arrivals 94/86. -/
theorem cell3_arrivals :
    iter 94 633106 = 1 ∧ iter 86 5697953 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 633106 ↔ P 5697953 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 93, value 2. -/
theorem cell3_meet : iter 93 633106 = iter 93 5697953 := by
  decide +kernel
/-- Cell 4 at j = 68: u = 19 + 68*32 = 2195, B = 1264402, arrivals 71/71. -/
theorem cell4_arrivals :
    iter 71 1264402 = 1 ∧ iter 71 11379617 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1264402 ↔ P 11379617 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 43, value 1505. -/
theorem cell4_meet : iter 43 1264402 = iter 43 11379617 := by
  decide +kernel
/-- Cell 5 at j = 68: u = 3 + 68*64 = 4355, B = 2508562, arrivals 161/77. -/
theorem cell5_arrivals :
    iter 161 2508562 = 1 ∧ iter 77 22577057 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2508562 ↔ P 22577057 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 160, value 2. -/
theorem cell5_meet : iter 160 2508562 = iter 160 22577057 := by
  decide +kernel
/-- Cell 6 at j = 68: u = 99 + 68*128 = 8803, B = 5070610, arrivals 105/73. -/
theorem cell6_arrivals :
    iter 105 5070610 = 1 ∧ iter 73 45635489 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5070610 ↔ P 45635489 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 104, value 2. -/
theorem cell6_meet : iter 104 5070610 = iter 104 45635489 := by
  decide +kernel
/-- Cell 7 at j = 68: u = 35 + 68*256 = 17443, B = 10047250, arrivals 79/79. -/
theorem cell7_arrivals :
    iter 79 10047250 = 1 ∧ iter 79 90425249 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10047250 ↔ P 90425249 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 1005860. -/
theorem cell7_meet : iter 16 10047250 = iter 16 90425249 := by
  decide +kernel
/-- Cell 8 at j = 68: u = 419 + 68*512 = 35235, B = 20295442, arrivals 107/145. -/
theorem cell8_arrivals :
    iter 107 20295442 = 1 ∧ iter 145 182658977 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20295442 ↔ P 182658977 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 144, value 2. -/
theorem cell8_meet : iter 144 20295442 = iter 144 182658977 := by
  decide +kernel
/-- Cell 9 at j = 68: u = 675 + 68*1024 = 70307, B = 40496914, arrivals 165/176. -/
theorem cell9_arrivals :
    iter 165 40496914 = 1 ∧ iter 176 364472225 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40496914 ↔ P 364472225 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 40496914 ≠ iter k 364472225 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 68: u = 163 + 68*2048 = 139427, B = 80310034, arrivals 185/177. -/
theorem cell10_arrivals :
    iter 185 80310034 = 1 ∧ iter 177 722790305 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80310034 ↔ P 722790305 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 184, value 2. -/
theorem cell10_meet : iter 184 80310034 = iter 184 722790305 := by
  decide +kernel
/-- Cell 11 at j = 68: u = 1187 + 68*4096 = 279715, B = 161115922, arrivals 83/83. -/
theorem cell11_arrivals :
    iter 83 161115922 = 1 ∧ iter 83 1450043297 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161115922 ↔ P 1450043297 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 3827675. -/
theorem cell11_meet : iter 26 161115922 = iter 26 1450043297 := by
  decide +kernel
/-- Cell 12 at j = 68: u = 7331 + 68*8192 = 564387, B = 325086994, arrivals 111/271. -/
theorem cell12_arrivals :
    iter 111 325086994 = 1 ∧ iter 271 2925782945 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 325086994 ↔ P 2925782945 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 270, value 2. -/
theorem cell12_meet : iter 270 325086994 = iter 270 2925782945 := by
  decide +kernel
/-- Cell 13 at j = 68: u = 3235 + 68*16384 = 1117347, B = 643591954, arrivals 169/188. -/
theorem cell13_arrivals :
    iter 169 643591954 = 1 ∧ iter 188 5792327585 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 643591954 ↔ P 5792327585 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 643591954 ≠ iter k 5792327585 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 68: u = 11427 + 68*32768 = 2239651, B = 1290039058, arrivals 181/181. -/
theorem cell14_arrivals :
    iter 181 1290039058 = 1 ∧ iter 181 11610351521 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1290039058 ↔ P 11610351521 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 100, value 532595. -/
theorem cell14_meet : iter 100 1290039058 = iter 100 11610351521 := by
  decide +kernel
/-- Cell 16 at j = 68: u = 27811 + 68*131072 = 8940707, B = 5149847314, arrivals 164/191. -/
theorem cell16_arrivals :
    iter 164 5149847314 = 1 ∧ iter 191 46348625825 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5149847314 ↔ P 46348625825 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 5149847314 ≠ iter k 46348625825 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 68: u = 224419 + 68*262144 = 18050211, B = 10396921618, arrivals 154/154. -/
theorem cell17_arrivals :
    iter 154 10396921618 = 1 ∧ iter 154 93572294561 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10396921618 ↔ P 93572294561 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 77, value 278822. -/
theorem cell17_meet : iter 77 10396921618 = iter 77 93572294561 := by
  decide +kernel
/-- Cell 18 at j = 68: u = 93347 + 68*524288 = 35744931, B = 20589080338, arrivals 193/258. -/
theorem cell18_arrivals :
    iter 193 20589080338 = 1 ∧ iter 258 185301723041 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20589080338 ↔ P 185301723041 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 20589080338 ≠ iter k 185301723041 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 68: u = 409824419 + 68*452984832 = 31212792995, B = 17978568765202, arrivals 366/160. -/
theorem cell28_arrivals :
    iter 366 17978568765202 = 1 ∧ iter 160 161807118886817 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17978568765202 ↔ P 161807118886817 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 365, value 2. -/
theorem cell28_meet : iter 365 17978568765202 = iter 365 161807118886817 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 68: [9, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 40496914 ≠ iter k 364472225 ∧
    iter k 643591954 ≠ iter k 5792327585 ∧
    iter k 5149847314 ≠ iter k 46348625825 ∧
    iter k 20589080338 ≠ iter k 185301723041 :=
  ⟨cell9_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ68
