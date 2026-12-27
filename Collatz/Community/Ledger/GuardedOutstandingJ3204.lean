set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3204.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3204, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3204 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3204.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3204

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










/-- Cell 0 at j = 3204: u = 0 + 3204*2 = 6408, B = 3691090, arrivals 152/133. -/
theorem cell0_arrivals :
    iter 152 3691090 = 1 ∧ iter 133 33219809 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3691090 ↔ P 33219809 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3691090 ≠ iter k 33219809 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3204: u = 1 + 3204*4 = 12817, B = 7382674, arrivals 107/88. -/
theorem cell1_arrivals :
    iter 107 7382674 = 1 ∧ iter 88 66444065 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7382674 ↔ P 66444065 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7382674 ≠ iter k 66444065 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3204: u = 7 + 3204*8 = 25639, B = 14768146, arrivals 62/127. -/
theorem cell2_arrivals :
    iter 62 14768146 = 1 ∧ iter 127 132913313 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14768146 ↔ P 132913313 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14768146 ≠ iter k 132913313 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3204: u = 11 + 3204*16 = 51275, B = 29534482, arrivals 112/128. -/
theorem cell3_arrivals :
    iter 112 29534482 = 1 ∧ iter 128 265810337 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29534482 ↔ P 265810337 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 127, value 2. -/
theorem cell3_meet : iter 127 29534482 = iter 127 265810337 := by
  decide +kernel
/-- Cell 4 at j = 3204: u = 19 + 3204*32 = 102547, B = 59067154, arrivals 118/175. -/
theorem cell4_arrivals :
    iter 118 59067154 = 1 ∧ iter 175 531604385 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59067154 ↔ P 531604385 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 59067154 ≠ iter k 531604385 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3204: u = 3 + 3204*64 = 205059, B = 118114066, arrivals 114/92. -/
theorem cell5_arrivals :
    iter 114 118114066 = 1 ∧ iter 92 1063026593 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118114066 ↔ P 1063026593 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 113, value 2. -/
theorem cell5_meet : iter 113 118114066 = iter 113 1063026593 := by
  decide +kernel
/-- Cell 6 at j = 3204: u = 99 + 3204*128 = 410211, B = 236281618, arrivals 115/115. -/
theorem cell6_arrivals :
    iter 115 236281618 = 1 ∧ iter 115 2126534561 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236281618 ↔ P 2126534561 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 33, value 10656704. -/
theorem cell6_meet : iter 33 236281618 = iter 33 2126534561 := by
  decide +kernel
/-- Cell 7 at j = 3204: u = 35 + 3204*256 = 820259, B = 472469266, arrivals 94/94. -/
theorem cell7_arrivals :
    iter 94 472469266 = 1 ∧ iter 94 4252223393 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 472469266 ↔ P 4252223393 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 47300276. -/
theorem cell7_meet : iter 16 472469266 = iter 16 4252223393 := by
  decide +kernel
/-- Cell 8 at j = 3204: u = 419 + 3204*512 = 1640867, B = 945139474, arrivals 187/133. -/
theorem cell8_arrivals :
    iter 187 945139474 = 1 ∧ iter 133 8506255265 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 945139474 ↔ P 8506255265 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 186, value 2. -/
theorem cell8_meet : iter 186 945139474 = iter 186 8506255265 := by
  decide +kernel
/-- Cell 9 at j = 3204: u = 675 + 3204*1024 = 3281571, B = 1890184978, arrivals 118/118. -/
theorem cell9_arrivals :
    iter 118 1890184978 = 1 ∧ iter 118 17011664801 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1890184978 ↔ P 17011664801 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 90, value 1505. -/
theorem cell9_meet : iter 90 1890184978 = iter 90 17011664801 := by
  decide +kernel
/-- Cell 10 at j = 3204: u = 163 + 3204*2048 = 6561955, B = 3779686162, arrivals 70/227. -/
theorem cell10_arrivals :
    iter 70 3779686162 = 1 ∧ iter 227 34017175457 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3779686162 ↔ P 34017175457 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3779686162 ≠ iter k 34017175457 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3204: u = 1187 + 3204*4096 = 13124771, B = 7559868178, arrivals 182/182. -/
theorem cell11_arrivals :
    iter 182 7559868178 = 1 ∧ iter 182 68038813601 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7559868178 ↔ P 68038813601 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 112, value 2288. -/
theorem cell11_meet : iter 112 7559868178 = iter 112 68038813601 := by
  decide +kernel
/-- Cell 12 at j = 3204: u = 7331 + 3204*8192 = 26254499, B = 15122591506, arrivals 121/164. -/
theorem cell12_arrivals :
    iter 121 15122591506 = 1 ∧ iter 164 136103323553 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15122591506 ↔ P 136103323553 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15122591506 ≠ iter k 136103323553 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3204: u = 3235 + 3204*16384 = 52497571, B = 30238600978, arrivals 322/211. -/
theorem cell13_arrivals :
    iter 322 30238600978 = 1 ∧ iter 211 272147408801 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30238600978 ↔ P 272147408801 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 30238600978 ≠ iter k 272147408801 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3204: u = 11427 + 3204*32768 = 105000099, B = 60480057106, arrivals 185/207. -/
theorem cell14_arrivals :
    iter 185 60480057106 = 1 ∧ iter 207 544320513953 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60480057106 ↔ P 544320513953 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 206, value 2. -/
theorem cell14_meet : iter 206 60480057106 = iter 206 544320513953 := by
  decide +kernel
/-- Cell 16 at j = 3204: u = 27811 + 3204*131072 = 419982499, B = 241909919506, arrivals 103/103. -/
theorem cell16_arrivals :
    iter 103 241909919506 = 1 ∧ iter 103 2177189275553 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241909919506 ↔ P 2177189275553 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 2045727002. -/
theorem cell16_meet : iter 37 241909919506 = iter 37 2177189275553 := by
  decide +kernel
/-- Cell 17 at j = 3204: u = 224419 + 3204*262144 = 840133795, B = 483917066002, arrivals 126/196. -/
theorem cell17_arrivals :
    iter 126 483917066002 = 1 ∧ iter 196 4355253594017 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 483917066002 ↔ P 4355253594017 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 195, value 2. -/
theorem cell17_meet : iter 195 483917066002 = iter 195 4355253594017 := by
  decide +kernel
/-- Cell 18 at j = 3204: u = 93347 + 3204*524288 = 1679912099, B = 967629369106, arrivals 211/211. -/
theorem cell18_arrivals :
    iter 211 967629369106 = 1 ∧ iter 211 8708664321953 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 967629369106 ↔ P 8708664321953 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 105, value 4161314. -/
theorem cell18_meet : iter 105 967629369106 = iter 105 8708664321953 := by
  decide +kernel
/-- Cell 28 at j = 3204: u = 409824419 + 3204*452984832 = 1451773226147, B = 836221378260754, arrivals 305/194. -/
theorem cell28_arrivals :
    iter 305 836221378260754 = 1 ∧ iter 194 7525992404346785 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 836221378260754 ↔ P 7525992404346785 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 836221378260754 ≠ iter k 7525992404346785 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3204: [0, 1, 2, 4, 10, 12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3691090 ≠ iter k 33219809 ∧
    iter k 7382674 ≠ iter k 66444065 ∧
    iter k 14768146 ≠ iter k 132913313 ∧
    iter k 59067154 ≠ iter k 531604385 ∧
    iter k 3779686162 ≠ iter k 34017175457 ∧
    iter k 15122591506 ≠ iter k 136103323553 ∧
    iter k 30238600978 ≠ iter k 272147408801 ∧
    iter k 836221378260754 ≠ iter k 7525992404346785 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3204
