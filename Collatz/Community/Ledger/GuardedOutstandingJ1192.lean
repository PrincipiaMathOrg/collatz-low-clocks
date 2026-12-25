set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1192.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1192, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1192 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1192.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1192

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










/-- Cell 0 at j = 1192: u = 0 + 1192*2 = 2384, B = 1373266, arrivals 73/157. -/
theorem cell0_arrivals :
    iter 73 1373266 = 1 ∧ iter 157 12359393 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1373266 ↔ P 12359393 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 156, value 2. -/
theorem cell0_meet : iter 156 1373266 = iter 156 12359393 := by
  decide +kernel
/-- Cell 1 at j = 1192: u = 1 + 1192*4 = 4769, B = 2747026, arrivals 77/169. -/
theorem cell1_arrivals :
    iter 77 2747026 = 1 ∧ iter 169 24723233 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2747026 ↔ P 24723233 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 168, value 2. -/
theorem cell1_meet : iter 168 2747026 = iter 168 24723233 := by
  decide +kernel
/-- Cell 2 at j = 1192: u = 7 + 1192*8 = 9543, B = 5496850, arrivals 67/113. -/
theorem cell2_arrivals :
    iter 67 5496850 = 1 ∧ iter 113 49471649 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5496850 ↔ P 49471649 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 112, value 2. -/
theorem cell2_meet : iter 112 5496850 = iter 112 49471649 := by
  decide +kernel
/-- Cell 3 at j = 1192: u = 11 + 1192*16 = 19083, B = 10991890, arrivals 141/114. -/
theorem cell3_arrivals :
    iter 141 10991890 = 1 ∧ iter 114 98927009 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10991890 ↔ P 98927009 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10991890 ≠ iter k 98927009 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1192: u = 19 + 1192*32 = 38163, B = 21981970, arrivals 115/115. -/
theorem cell4_arrivals :
    iter 115 21981970 = 1 ∧ iter 115 197837729 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21981970 ↔ P 197837729 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 54, value 83747. -/
theorem cell4_meet : iter 54 21981970 = iter 54 197837729 := by
  decide +kernel
/-- Cell 5 at j = 1192: u = 3 + 1192*64 = 76291, B = 43943698, arrivals 143/135. -/
theorem cell5_arrivals :
    iter 143 43943698 = 1 ∧ iter 135 395493281 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43943698 ↔ P 395493281 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 142, value 2. -/
theorem cell5_meet : iter 142 43943698 = iter 142 395493281 := by
  decide +kernel
/-- Cell 6 at j = 1192: u = 99 + 1192*128 = 152675, B = 87940882, arrivals 79/220. -/
theorem cell6_arrivals :
    iter 79 87940882 = 1 ∧ iter 220 791467937 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87940882 ↔ P 791467937 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 87940882 ≠ iter k 791467937 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1192: u = 35 + 1192*256 = 305187, B = 175787794, arrivals 175/175. -/
theorem cell7_arrivals :
    iter 175 175787794 = 1 ∧ iter 175 1582090145 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175787794 ↔ P 1582090145 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 17598629. -/
theorem cell7_meet : iter 16 175787794 = iter 16 1582090145 := by
  decide +kernel
/-- Cell 8 at j = 1192: u = 419 + 1192*512 = 610723, B = 351776530, arrivals 222/222. -/
theorem cell8_arrivals :
    iter 222 351776530 = 1 ∧ iter 222 3165988769 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 351776530 ↔ P 3165988769 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 26413031. -/
theorem cell8_meet : iter 18 351776530 = iter 18 3165988769 := by
  decide +kernel
/-- Cell 9 at j = 1192: u = 675 + 1192*1024 = 1221283, B = 703459090, arrivals 104/120. -/
theorem cell9_arrivals :
    iter 104 703459090 = 1 ∧ iter 120 6331131809 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 703459090 ↔ P 6331131809 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 119, value 2. -/
theorem cell9_meet : iter 119 703459090 = iter 119 6331131809 := by
  decide +kernel
/-- Cell 10 at j = 1192: u = 163 + 1192*2048 = 2441379, B = 1406234386, arrivals 83/224. -/
theorem cell10_arrivals :
    iter 83 1406234386 = 1 ∧ iter 224 12656109473 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1406234386 ↔ P 12656109473 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1406234386 ≠ iter k 12656109473 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1192: u = 1187 + 1192*4096 = 4883619, B = 2812964626, arrivals 106/106. -/
theorem cell11_arrivals :
    iter 106 2812964626 = 1 ∧ iter 106 25316681633 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2812964626 ↔ P 25316681633 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 48, value 8467517. -/
theorem cell11_meet : iter 48 2812964626 = iter 48 25316681633 := by
  decide +kernel
/-- Cell 12 at j = 1192: u = 7331 + 1192*8192 = 9772195, B = 5628784402, arrivals 77/123. -/
theorem cell12_arrivals :
    iter 77 5628784402 = 1 ∧ iter 123 50659059617 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5628784402 ↔ P 50659059617 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 122, value 2. -/
theorem cell12_meet : iter 122 5628784402 = iter 122 50659059617 := by
  decide +kernel
/-- Cell 13 at j = 1192: u = 3235 + 1192*16384 = 19532963, B = 11250986770, arrivals 189/105. -/
theorem cell13_arrivals :
    iter 189 11250986770 = 1 ∧ iter 105 101258880929 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11250986770 ↔ P 101258880929 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 188, value 2. -/
theorem cell13_meet : iter 188 11250986770 = iter 188 101258880929 := by
  decide +kernel
/-- Cell 14 at j = 1192: u = 11427 + 1192*32768 = 39070883, B = 22504828690, arrivals 152/152. -/
theorem cell14_arrivals :
    iter 152 22504828690 = 1 ∧ iter 152 202543458209 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22504828690 ↔ P 202543458209 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 71, value 52985. -/
theorem cell14_meet : iter 71 22504828690 = iter 71 202543458209 := by
  decide +kernel
/-- Cell 16 at j = 1192: u = 27811 + 1192*131072 = 156265635, B = 90009005842, arrivals 157/173. -/
theorem cell16_arrivals :
    iter 157 90009005842 = 1 ∧ iter 173 810081052577 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90009005842 ↔ P 810081052577 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 172, value 2. -/
theorem cell16_meet : iter 172 90009005842 = iter 172 810081052577 := by
  decide +kernel
/-- Cell 17 at j = 1192: u = 224419 + 1192*262144 = 312700067, B = 180115238674, arrivals 166/193. -/
theorem cell17_arrivals :
    iter 166 180115238674 = 1 ∧ iter 193 1621037148065 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180115238674 ↔ P 1621037148065 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 180115238674 ≠ iter k 1621037148065 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1192: u = 93347 + 1192*524288 = 625044643, B = 360025714450, arrivals 205/129. -/
theorem cell18_arrivals :
    iter 205 360025714450 = 1 ∧ iter 129 3240231430049 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 360025714450 ↔ P 3240231430049 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 204, value 2. -/
theorem cell18_meet : iter 204 360025714450 = iter 204 3240231430049 := by
  decide +kernel
/-- Cell 28 at j = 1192: u = 409824419 + 1192*452984832 = 540367744163, B = 311251820637970, arrivals 134/134. -/
theorem cell28_arrivals :
    iter 134 311251820637970 = 1 ∧ iter 134 2801266385741729 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 311251820637970 ↔ P 2801266385741729 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 83, value 536717. -/
theorem cell28_meet : iter 83 311251820637970 = iter 83 2801266385741729 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1192: [3, 6, 10, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10991890 ≠ iter k 98927009 ∧
    iter k 87940882 ≠ iter k 791467937 ∧
    iter k 1406234386 ≠ iter k 12656109473 ∧
    iter k 180115238674 ≠ iter k 1621037148065 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell10_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1192
