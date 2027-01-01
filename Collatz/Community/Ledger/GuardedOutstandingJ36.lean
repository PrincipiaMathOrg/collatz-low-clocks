set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 36.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 36, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 36 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 36.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ36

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










/-- Cell 0 at j = 36: u = 0 + 36*2 = 72, B = 41554, arrivals 52/74. -/
theorem cell0_arrivals :
    iter 52 41554 = 1 ∧ iter 74 373985 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41554 ↔ P 373985 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 73, value 2. -/
theorem cell0_meet : iter 73 41554 = iter 73 373985 := by
  decide +kernel
/-- Cell 1 at j = 36: u = 1 + 36*4 = 145, B = 83602, arrivals 72/99. -/
theorem cell1_arrivals :
    iter 72 83602 = 1 ∧ iter 99 752417 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83602 ↔ P 752417 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 83602 ≠ iter k 752417 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 36: u = 7 + 36*8 = 295, B = 170002, arrivals 146/92. -/
theorem cell2_arrivals :
    iter 146 170002 = 1 ∧ iter 92 1530017 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170002 ↔ P 1530017 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 145, value 2. -/
theorem cell2_meet : iter 145 170002 = iter 145 1530017 := by
  decide +kernel
/-- Cell 3 at j = 36: u = 11 + 36*16 = 587, B = 338194, arrivals 109/185. -/
theorem cell3_arrivals :
    iter 109 338194 = 1 ∧ iter 185 3043745 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 338194 ↔ P 3043745 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 184, value 2. -/
theorem cell3_meet : iter 184 338194 = iter 184 3043745 := by
  decide +kernel
/-- Cell 4 at j = 36: u = 19 + 36*32 = 1171, B = 674578, arrivals 121/121. -/
theorem cell4_arrivals :
    iter 121 674578 = 1 ∧ iter 121 6071201 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 674578 ↔ P 6071201 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 22, value 85475. -/
theorem cell4_meet : iter 22 674578 = iter 22 6071201 := by
  decide +kernel
/-- Cell 5 at j = 36: u = 3 + 36*64 = 2307, B = 1328914, arrivals 141/65. -/
theorem cell5_arrivals :
    iter 141 1328914 = 1 ∧ iter 65 11960225 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1328914 ↔ P 11960225 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 140, value 2. -/
theorem cell5_meet : iter 140 1328914 = iter 140 11960225 := by
  decide +kernel
/-- Cell 6 at j = 36: u = 99 + 36*128 = 4707, B = 2711314, arrivals 85/85. -/
theorem cell6_arrivals :
    iter 85 2711314 = 1 ∧ iter 85 24401825 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2711314 ↔ P 24401825 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 45, value 7256. -/
theorem cell6_meet : iter 45 2711314 = iter 45 24401825 := by
  decide +kernel
/-- Cell 7 at j = 36: u = 35 + 36*256 = 9251, B = 5328658, arrivals 81/81. -/
theorem cell7_arrivals :
    iter 81 5328658 = 1 ∧ iter 81 47957921 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5328658 ↔ P 47957921 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 533468. -/
theorem cell7_meet : iter 16 5328658 = iter 16 47957921 := by
  decide +kernel
/-- Cell 8 at j = 36: u = 419 + 36*512 = 18851, B = 10858258, arrivals 114/152. -/
theorem cell8_arrivals :
    iter 114 10858258 = 1 ∧ iter 152 97724321 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10858258 ↔ P 97724321 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 151, value 2. -/
theorem cell8_meet : iter 151 10858258 = iter 151 97724321 := by
  decide +kernel
/-- Cell 9 at j = 36: u = 675 + 36*1024 = 37539, B = 21622546, arrivals 153/134. -/
theorem cell9_arrivals :
    iter 153 21622546 = 1 ∧ iter 134 194602913 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21622546 ↔ P 194602913 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 21622546 ≠ iter k 194602913 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 36: u = 163 + 36*2048 = 73891, B = 42561298, arrivals 62/84. -/
theorem cell10_arrivals :
    iter 62 42561298 = 1 ∧ iter 84 383051681 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42561298 ↔ P 383051681 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 83, value 2. -/
theorem cell10_meet : iter 83 42561298 = iter 83 383051681 := by
  decide +kernel
/-- Cell 11 at j = 36: u = 1187 + 36*4096 = 148643, B = 85618450, arrivals 101/101. -/
theorem cell11_arrivals :
    iter 101 85618450 = 1 ∧ iter 101 770566049 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85618450 ↔ P 770566049 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 1356041. -/
theorem cell11_meet : iter 25 85618450 = iter 25 770566049 := by
  decide +kernel
/-- Cell 12 at j = 36: u = 7331 + 36*8192 = 302243, B = 174092050, arrivals 80/137. -/
theorem cell12_arrivals :
    iter 80 174092050 = 1 ∧ iter 137 1566828449 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174092050 ↔ P 1566828449 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 174092050 ≠ iter k 1566828449 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 36: u = 3235 + 36*16384 = 593059, B = 341602066, arrivals 111/176. -/
theorem cell13_arrivals :
    iter 111 341602066 = 1 ∧ iter 176 3074418593 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 341602066 ↔ P 3074418593 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 341602066 ≠ iter k 3074418593 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 36: u = 11427 + 36*32768 = 1191075, B = 686059282, arrivals 158/158. -/
theorem cell14_arrivals :
    iter 158 686059282 = 1 ∧ iter 158 6174533537 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 686059282 ↔ P 6174533537 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 101, value 47207. -/
theorem cell14_meet : iter 101 686059282 = iter 101 6174533537 := by
  decide +kernel
/-- Cell 16 at j = 36: u = 27811 + 36*131072 = 4746403, B = 2733928210, arrivals 179/179. -/
theorem cell16_arrivals :
    iter 179 2733928210 = 1 ∧ iter 179 24605353889 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2733928210 ↔ P 24605353889 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 79, value 6113. -/
theorem cell16_meet : iter 79 2733928210 = iter 79 24605353889 := by
  decide +kernel
/-- Cell 17 at j = 36: u = 224419 + 36*262144 = 9661603, B = 5565083410, arrivals 161/207. -/
theorem cell17_arrivals :
    iter 161 5565083410 = 1 ∧ iter 207 50085750689 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5565083410 ↔ P 50085750689 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 206, value 2. -/
theorem cell17_meet : iter 206 5565083410 = iter 206 50085750689 := by
  decide +kernel
/-- Cell 18 at j = 36: u = 93347 + 36*524288 = 18967715, B = 10925403922, arrivals 92/181. -/
theorem cell18_arrivals :
    iter 92 10925403922 = 1 ∧ iter 181 98328635297 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10925403922 ↔ P 98328635297 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 10925403922 ≠ iter k 98328635297 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 36: u = 409824419 + 36*452984832 = 16717278371, B = 9629152341778, arrivals 148/148. -/
theorem cell28_arrivals :
    iter 148 9629152341778 = 1 ∧ iter 148 86662371076001 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9629152341778 ↔ P 86662371076001 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 44, value 5725515539. -/
theorem cell28_meet : iter 44 9629152341778 = iter 44 86662371076001 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 36: [1, 9, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 83602 ≠ iter k 752417 ∧
    iter k 21622546 ≠ iter k 194602913 ∧
    iter k 174092050 ≠ iter k 1566828449 ∧
    iter k 341602066 ≠ iter k 3074418593 ∧
    iter k 10925403922 ≠ iter k 98328635297 :=
  ⟨cell1_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ36
