set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3450.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3450, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3450 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3450.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3450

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










/-- Cell 0 at j = 3450: u = 0 + 3450*2 = 6900, B = 3974482, arrivals 65/122. -/
theorem cell0_arrivals :
    iter 65 3974482 = 1 ∧ iter 122 35770337 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3974482 ↔ P 35770337 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3974482 ≠ iter k 35770337 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3450: u = 1 + 3450*4 = 13801, B = 7949458, arrivals 96/85. -/
theorem cell1_arrivals :
    iter 96 7949458 = 1 ∧ iter 85 71545121 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7949458 ↔ P 71545121 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7949458 ≠ iter k 71545121 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3450: u = 7 + 3450*8 = 27607, B = 15901714, arrivals 151/273. -/
theorem cell2_arrivals :
    iter 151 15901714 = 1 ∧ iter 273 143115425 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15901714 ↔ P 143115425 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 272, value 2. -/
theorem cell2_meet : iter 272 15901714 = iter 272 143115425 := by
  decide +kernel
/-- Cell 3 at j = 3450: u = 11 + 3450*16 = 55211, B = 31801618, arrivals 228/125. -/
theorem cell3_arrivals :
    iter 228 31801618 = 1 ∧ iter 125 286214561 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31801618 ↔ P 286214561 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31801618 ≠ iter k 286214561 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3450: u = 19 + 3450*32 = 110419, B = 63601426, arrivals 88/172. -/
theorem cell4_arrivals :
    iter 88 63601426 = 1 ∧ iter 172 572412833 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63601426 ↔ P 572412833 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 171, value 2. -/
theorem cell4_meet : iter 171 63601426 = iter 171 572412833 := by
  decide +kernel
/-- Cell 5 at j = 3450: u = 3 + 3450*64 = 220803, B = 127182610, arrivals 70/119. -/
theorem cell5_arrivals :
    iter 70 127182610 = 1 ∧ iter 119 1144643489 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127182610 ↔ P 1144643489 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 127182610 ≠ iter k 1144643489 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3450: u = 99 + 3450*128 = 441699, B = 254418706, arrivals 193/231. -/
theorem cell6_arrivals :
    iter 193 254418706 = 1 ∧ iter 231 2289768353 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254418706 ↔ P 2289768353 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 230, value 2. -/
theorem cell6_meet : iter 230 254418706 = iter 230 2289768353 := by
  decide +kernel
/-- Cell 7 at j = 3450: u = 35 + 3450*256 = 883235, B = 508743442, arrivals 91/91. -/
theorem cell7_arrivals :
    iter 91 508743442 = 1 ∧ iter 91 4578690977 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 508743442 ↔ P 4578690977 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 36, value 2868149. -/
theorem cell7_meet : iter 36 508743442 = iter 36 4578690977 := by
  decide +kernel
/-- Cell 8 at j = 3450: u = 419 + 3450*512 = 1766819, B = 1017687826, arrivals 168/168. -/
theorem cell8_arrivals :
    iter 168 1017687826 = 1 ∧ iter 168 9159190433 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1017687826 ↔ P 9159190433 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 386839658. -/
theorem cell8_meet : iter 22 1017687826 = iter 22 9159190433 := by
  decide +kernel
/-- Cell 9 at j = 3450: u = 675 + 3450*1024 = 3533475, B = 2035281682, arrivals 93/93. -/
theorem cell9_arrivals :
    iter 93 2035281682 = 1 ∧ iter 93 18317535137 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2035281682 ↔ P 18317535137 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 30, value 81595223. -/
theorem cell9_meet : iter 30 2035281682 = iter 30 18317535137 := by
  decide +kernel
/-- Cell 10 at j = 3450: u = 163 + 3450*2048 = 7065763, B = 4069879570, arrivals 281/178. -/
theorem cell10_arrivals :
    iter 281 4069879570 = 1 ∧ iter 178 36628916129 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4069879570 ↔ P 36628916129 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4069879570 ≠ iter k 36628916129 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3450: u = 1187 + 3450*4096 = 14132387, B = 8140254994, arrivals 98/160. -/
theorem cell11_arrivals :
    iter 98 8140254994 = 1 ∧ iter 160 73262294945 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8140254994 ↔ P 73262294945 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 159, value 2. -/
theorem cell11_meet : iter 159 8140254994 = iter 159 73262294945 := by
  decide +kernel
/-- Cell 12 at j = 3450: u = 7331 + 3450*8192 = 28269731, B = 16283365138, arrivals 199/199. -/
theorem cell12_arrivals :
    iter 199 16283365138 = 1 ∧ iter 199 146550286241 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16283365138 ↔ P 146550286241 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 52, value 27571367. -/
theorem cell12_meet : iter 52 16283365138 = iter 52 146550286241 := by
  decide +kernel
/-- Cell 13 at j = 3450: u = 3235 + 3450*16384 = 56528035, B = 32560148242, arrivals 162/303. -/
theorem cell13_arrivals :
    iter 162 32560148242 = 1 ∧ iter 303 293041334177 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32560148242 ↔ P 293041334177 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32560148242 ≠ iter k 293041334177 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3450: u = 11427 + 3450*32768 = 113061027, B = 65123151634, arrivals 163/163. -/
theorem cell14_arrivals :
    iter 163 65123151634 = 1 ∧ iter 163 586108364705 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65123151634 ↔ P 586108364705 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 127, value 1316. -/
theorem cell14_meet : iter 127 65123151634 = iter 127 586108364705 := by
  decide +kernel
/-- Cell 16 at j = 3450: u = 27811 + 3450*131072 = 452226211, B = 260482297618, arrivals 138/149. -/
theorem cell16_arrivals :
    iter 138 260482297618 = 1 ∧ iter 149 2344340678561 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260482297618 ↔ P 2344340678561 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 260482297618 ≠ iter k 2344340678561 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3450: u = 224419 + 3450*262144 = 904621219, B = 521061822226, arrivals 166/177. -/
theorem cell17_arrivals :
    iter 166 521061822226 = 1 ∧ iter 177 4689556400033 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 521061822226 ↔ P 4689556400033 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 521061822226 ≠ iter k 4689556400033 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3450: u = 93347 + 3450*524288 = 1808886947, B = 1041918881554, arrivals 105/178. -/
theorem cell18_arrivals :
    iter 105 1041918881554 = 1 ∧ iter 178 9377269933985 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1041918881554 ↔ P 9377269933985 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1041918881554 ≠ iter k 9377269933985 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3450: u = 409824419 + 3450*452984832 = 1563207494819, B = 900407517015826, arrivals 294/294. -/
theorem cell28_arrivals :
    iter 294 900407517015826 = 1 ∧ iter 294 8103667653142433 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 900407517015826 ↔ P 8103667653142433 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 77, value 72440199002. -/
theorem cell28_meet : iter 77 900407517015826 = iter 77 8103667653142433 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3450: [0, 1, 3, 5, 10, 13, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3974482 ≠ iter k 35770337 ∧
    iter k 7949458 ≠ iter k 71545121 ∧
    iter k 31801618 ≠ iter k 286214561 ∧
    iter k 127182610 ≠ iter k 1144643489 ∧
    iter k 4069879570 ≠ iter k 36628916129 ∧
    iter k 32560148242 ≠ iter k 293041334177 ∧
    iter k 260482297618 ≠ iter k 2344340678561 ∧
    iter k 521061822226 ≠ iter k 4689556400033 ∧
    iter k 1041918881554 ≠ iter k 9377269933985 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3450
