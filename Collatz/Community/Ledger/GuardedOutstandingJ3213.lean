set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3213.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3213, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3213 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3213.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3213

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










/-- Cell 0 at j = 3213: u = 0 + 3213*2 = 6426, B = 3701458, arrivals 133/76. -/
theorem cell0_arrivals :
    iter 133 3701458 = 1 ∧ iter 76 33313121 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3701458 ↔ P 33313121 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3701458 ≠ iter k 33313121 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3213: u = 1 + 3213*4 = 12853, B = 7403410, arrivals 134/110. -/
theorem cell1_arrivals :
    iter 134 7403410 = 1 ∧ iter 110 66630689 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7403410 ↔ P 66630689 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 133, value 2. -/
theorem cell1_meet : iter 133 7403410 = iter 133 66630689 := by
  decide +kernel
/-- Cell 2 at j = 3213: u = 7 + 3213*8 = 25711, B = 14809618, arrivals 111/200. -/
theorem cell2_arrivals :
    iter 111 14809618 = 1 ∧ iter 200 133286561 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14809618 ↔ P 133286561 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14809618 ≠ iter k 133286561 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3213: u = 11 + 3213*16 = 51419, B = 29617426, arrivals 79/112. -/
theorem cell3_arrivals :
    iter 79 29617426 = 1 ∧ iter 112 266556833 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29617426 ↔ P 266556833 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29617426 ≠ iter k 266556833 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3213: u = 19 + 3213*32 = 102835, B = 59233042, arrivals 305/305. -/
theorem cell4_arrivals :
    iter 305 59233042 = 1 ∧ iter 305 533097377 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59233042 ↔ P 533097377 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 51, value 5415923. -/
theorem cell4_meet : iter 51 59233042 = iter 51 533097377 := by
  decide +kernel
/-- Cell 5 at j = 3213: u = 3 + 3213*64 = 205635, B = 118445842, arrivals 146/146. -/
theorem cell5_arrivals :
    iter 146 118445842 = 1 ∧ iter 146 1066012577 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118445842 ↔ P 1066012577 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 108, value 1721. -/
theorem cell5_meet : iter 108 118445842 = iter 108 1066012577 := by
  decide +kernel
/-- Cell 6 at j = 3213: u = 99 + 3213*128 = 411363, B = 236945170, arrivals 177/101. -/
theorem cell6_arrivals :
    iter 177 236945170 = 1 ∧ iter 101 2132506529 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236945170 ↔ P 2132506529 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 176, value 2. -/
theorem cell6_meet : iter 176 236945170 = iter 176 2132506529 := by
  decide +kernel
/-- Cell 7 at j = 3213: u = 35 + 3213*256 = 822563, B = 473796370, arrivals 140/140. -/
theorem cell7_arrivals :
    iter 140 473796370 = 1 ∧ iter 140 4264167329 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 473796370 ↔ P 4264167329 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 74, value 47. -/
theorem cell7_meet : iter 74 473796370 = iter 74 4264167329 := by
  decide +kernel
/-- Cell 8 at j = 3213: u = 419 + 3213*512 = 1645475, B = 947793682, arrivals 117/214. -/
theorem cell8_arrivals :
    iter 117 947793682 = 1 ∧ iter 214 8530143137 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 947793682 ↔ P 8530143137 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 947793682 ≠ iter k 8530143137 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3213: u = 675 + 3213*1024 = 3290787, B = 1895493394, arrivals 118/118. -/
theorem cell9_arrivals :
    iter 118 1895493394 = 1 ∧ iter 118 17059440545 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1895493394 ↔ P 17059440545 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 62, value 84626. -/
theorem cell9_meet : iter 62 1895493394 = iter 62 17059440545 := by
  decide +kernel
/-- Cell 10 at j = 3213: u = 163 + 3213*2048 = 6580387, B = 3790302994, arrivals 151/105. -/
theorem cell10_arrivals :
    iter 151 3790302994 = 1 ∧ iter 105 34112726945 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3790302994 ↔ P 34112726945 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 150, value 2. -/
theorem cell10_meet : iter 150 3790302994 = iter 150 34112726945 := by
  decide +kernel
/-- Cell 11 at j = 3213: u = 1187 + 3213*4096 = 13161635, B = 7581101842, arrivals 171/152. -/
theorem cell11_arrivals :
    iter 171 7581101842 = 1 ∧ iter 152 68229916577 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7581101842 ↔ P 68229916577 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7581101842 ≠ iter k 68229916577 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3213: u = 7331 + 3213*8192 = 26328227, B = 15165058834, arrivals 183/229. -/
theorem cell12_arrivals :
    iter 183 15165058834 = 1 ∧ iter 229 136485529505 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15165058834 ↔ P 136485529505 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 228, value 2. -/
theorem cell12_meet : iter 228 15165058834 = iter 228 136485529505 := by
  decide +kernel
/-- Cell 13 at j = 3213: u = 3235 + 3213*16384 = 52645027, B = 30323535634, arrivals 154/173. -/
theorem cell13_arrivals :
    iter 154 30323535634 = 1 ∧ iter 173 272911820705 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30323535634 ↔ P 272911820705 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 30323535634 ≠ iter k 272911820705 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3213: u = 11427 + 3213*32768 = 105295011, B = 60649926418, arrivals 90/139. -/
theorem cell14_arrivals :
    iter 90 60649926418 = 1 ∧ iter 139 545849337761 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60649926418 ↔ P 545849337761 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 60649926418 ≠ iter k 545849337761 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3213: u = 27811 + 3213*131072 = 421162147, B = 242589396754, arrivals 157/195. -/
theorem cell16_arrivals :
    iter 157 242589396754 = 1 ∧ iter 195 2183304570785 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242589396754 ↔ P 2183304570785 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 194, value 2. -/
theorem cell16_meet : iter 194 242589396754 = iter 194 2183304570785 := by
  decide +kernel
/-- Cell 17 at j = 3213: u = 224419 + 3213*262144 = 842493091, B = 485276020498, arrivals 112/112. -/
theorem cell17_arrivals :
    iter 112 485276020498 = 1 ∧ iter 112 4367484184481 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 485276020498 ↔ P 4367484184481 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 58, value 1426529. -/
theorem cell17_meet : iter 58 485276020498 = iter 58 4367484184481 := by
  decide +kernel
/-- Cell 18 at j = 3213: u = 93347 + 3213*524288 = 1684630691, B = 970347278098, arrivals 143/189. -/
theorem cell18_arrivals :
    iter 143 970347278098 = 1 ∧ iter 189 8733125502881 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 970347278098 ↔ P 8733125502881 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 188, value 2. -/
theorem cell18_meet : iter 188 970347278098 = iter 188 8733125502881 := by
  decide +kernel
/-- Cell 28 at j = 3213: u = 409824419 + 3213*452984832 = 1455850089635, B = 838569651629842, arrivals 240/240. -/
theorem cell28_arrivals :
    iter 240 838569651629842 = 1 ∧ iter 240 7547126864668577 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 838569651629842 ↔ P 7547126864668577 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 171, value 125. -/
theorem cell28_meet : iter 171 838569651629842 = iter 171 7547126864668577 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3213: [0, 2, 3, 8, 11, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3701458 ≠ iter k 33313121 ∧
    iter k 14809618 ≠ iter k 133286561 ∧
    iter k 29617426 ≠ iter k 266556833 ∧
    iter k 947793682 ≠ iter k 8530143137 ∧
    iter k 7581101842 ≠ iter k 68229916577 ∧
    iter k 30323535634 ≠ iter k 272911820705 ∧
    iter k 60649926418 ≠ iter k 545849337761 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3213
