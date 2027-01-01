set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1607.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1607, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1607 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1607.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1607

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










/-- Cell 0 at j = 1607: u = 0 + 1607*2 = 3214, B = 1851346, arrivals 40/124. -/
theorem cell0_arrivals :
    iter 40 1851346 = 1 ∧ iter 124 16662113 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1851346 ↔ P 16662113 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 123, value 2. -/
theorem cell0_meet : iter 123 1851346 = iter 123 16662113 := by
  decide +kernel
/-- Cell 1 at j = 1607: u = 1 + 1607*4 = 6429, B = 3703186, arrivals 114/125. -/
theorem cell1_arrivals :
    iter 114 3703186 = 1 ∧ iter 125 33328673 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3703186 ↔ P 33328673 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3703186 ≠ iter k 33328673 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1607: u = 7 + 1607*8 = 12863, B = 7409170, arrivals 80/142. -/
theorem cell2_arrivals :
    iter 80 7409170 = 1 ∧ iter 142 66682529 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7409170 ↔ P 66682529 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 141, value 2. -/
theorem cell2_meet : iter 141 7409170 = iter 141 66682529 := by
  decide +kernel
/-- Cell 3 at j = 1607: u = 11 + 1607*16 = 25723, B = 14816530, arrivals 78/108. -/
theorem cell3_arrivals :
    iter 78 14816530 = 1 ∧ iter 108 133348769 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14816530 ↔ P 133348769 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 107, value 2. -/
theorem cell3_meet : iter 107 14816530 = iter 107 133348769 := by
  decide +kernel
/-- Cell 4 at j = 1607: u = 19 + 1607*32 = 51443, B = 29631250, arrivals 98/98. -/
theorem cell4_arrivals :
    iter 98 29631250 = 1 ∧ iter 98 266681249 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29631250 ↔ P 266681249 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 41, value 140951. -/
theorem cell4_meet : iter 41 29631250 = iter 41 266681249 := by
  decide +kernel
/-- Cell 5 at j = 1607: u = 3 + 1607*64 = 102851, B = 59242258, arrivals 145/221. -/
theorem cell5_arrivals :
    iter 145 59242258 = 1 ∧ iter 221 533180321 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59242258 ↔ P 533180321 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 220, value 2. -/
theorem cell5_meet : iter 220 59242258 = iter 220 533180321 := by
  decide +kernel
/-- Cell 6 at j = 1607: u = 99 + 1607*128 = 205795, B = 118538002, arrivals 114/157. -/
theorem cell6_arrivals :
    iter 114 118538002 = 1 ∧ iter 157 1066842017 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118538002 ↔ P 1066842017 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 118538002 ≠ iter k 1066842017 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1607: u = 35 + 1607*256 = 411427, B = 236982034, arrivals 101/82. -/
theorem cell7_arrivals :
    iter 101 236982034 = 1 ∧ iter 82 2132838305 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236982034 ↔ P 2132838305 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 236982034 ≠ iter k 2132838305 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1607: u = 419 + 1607*512 = 823203, B = 474165010, arrivals 216/216. -/
theorem cell8_arrivals :
    iter 216 474165010 = 1 ∧ iter 216 4267485089 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 474165010 ↔ P 4267485089 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 3754955. -/
theorem cell8_meet : iter 26 474165010 = iter 26 4267485089 := by
  decide +kernel
/-- Cell 9 at j = 1607: u = 675 + 1607*1024 = 1646243, B = 948236050, arrivals 149/206. -/
theorem cell9_arrivals :
    iter 149 948236050 = 1 ∧ iter 206 8534124449 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 948236050 ↔ P 8534124449 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 948236050 ≠ iter k 8534124449 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1607: u = 163 + 1607*2048 = 3291299, B = 1895788306, arrivals 118/207. -/
theorem cell10_arrivals :
    iter 118 1895788306 = 1 ∧ iter 207 17062094753 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1895788306 ↔ P 17062094753 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1895788306 ≠ iter k 17062094753 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1607: u = 1187 + 1607*4096 = 6583459, B = 3792072466, arrivals 143/135. -/
theorem cell11_arrivals :
    iter 143 3792072466 = 1 ∧ iter 135 34128652193 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3792072466 ↔ P 34128652193 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 142, value 2. -/
theorem cell11_meet : iter 142 3792072466 = iter 142 34128652193 := by
  decide +kernel
/-- Cell 12 at j = 1607: u = 7331 + 1607*8192 = 13171875, B = 7587000082, arrivals 163/171. -/
theorem cell12_arrivals :
    iter 163 7587000082 = 1 ∧ iter 171 68283000737 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7587000082 ↔ P 68283000737 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 170, value 2. -/
theorem cell12_meet : iter 170 7587000082 = iter 170 68283000737 := by
  decide +kernel
/-- Cell 13 at j = 1607: u = 3235 + 1607*16384 = 26332323, B = 15167418130, arrivals 107/107. -/
theorem cell13_arrivals :
    iter 107 15167418130 = 1 ∧ iter 107 136506763169 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15167418130 ↔ P 136506763169 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 40, value 48099098. -/
theorem cell13_meet : iter 40 15167418130 = iter 40 136506763169 := by
  decide +kernel
/-- Cell 14 at j = 1607: u = 11427 + 1607*32768 = 52669603, B = 30337691410, arrivals 211/138. -/
theorem cell14_arrivals :
    iter 211 30337691410 = 1 ∧ iter 138 273039222689 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30337691410 ↔ P 273039222689 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 30337691410 ≠ iter k 273039222689 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1607: u = 27811 + 1607*131072 = 210660515, B = 121340456722, arrivals 156/156. -/
theorem cell16_arrivals :
    iter 156 121340456722 = 1 ∧ iter 156 1092064110497 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121340456722 ↔ P 1092064110497 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 608073176. -/
theorem cell16_meet : iter 33 121340456722 = iter 33 1092064110497 := by
  decide +kernel
/-- Cell 17 at j = 1607: u = 224419 + 1607*262144 = 421489827, B = 242778140434, arrivals 111/141. -/
theorem cell17_arrivals :
    iter 111 242778140434 = 1 ∧ iter 141 2185003263905 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242778140434 ↔ P 2185003263905 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 140, value 2. -/
theorem cell17_meet : iter 140 242778140434 = iter 140 2185003263905 := by
  decide +kernel
/-- Cell 18 at j = 1607: u = 93347 + 1607*524288 = 842624163, B = 485351517970, arrivals 196/158. -/
theorem cell18_arrivals :
    iter 196 485351517970 = 1 ∧ iter 158 4368163661729 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 485351517970 ↔ P 4368163661729 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 195, value 2. -/
theorem cell18_meet : iter 195 485351517970 = iter 195 4368163661729 := by
  decide +kernel
/-- Cell 28 at j = 1607: u = 409824419 + 1607*452984832 = 728356449443, B = 419533314879250, arrivals 163/228. -/
theorem cell28_arrivals :
    iter 163 419533314879250 = 1 ∧ iter 228 3775799833913249 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 419533314879250 ↔ P 3775799833913249 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 419533314879250 ≠ iter k 3775799833913249 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1607: [1, 6, 7, 9, 10, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3703186 ≠ iter k 33328673 ∧
    iter k 118538002 ≠ iter k 1066842017 ∧
    iter k 236982034 ≠ iter k 2132838305 ∧
    iter k 948236050 ≠ iter k 8534124449 ∧
    iter k 1895788306 ≠ iter k 17062094753 ∧
    iter k 30337691410 ≠ iter k 273039222689 ∧
    iter k 419533314879250 ≠ iter k 3775799833913249 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1607
