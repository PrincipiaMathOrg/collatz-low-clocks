set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3447.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3447, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3447 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3447.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3447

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










/-- Cell 0 at j = 3447: u = 0 + 3447*2 = 6894, B = 3971026, arrivals 187/84. -/
theorem cell0_arrivals :
    iter 187 3971026 = 1 ∧ iter 84 35739233 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3971026 ↔ P 35739233 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3971026 ≠ iter k 35739233 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3447: u = 1 + 3447*4 = 13789, B = 7942546, arrivals 85/207. -/
theorem cell1_arrivals :
    iter 85 7942546 = 1 ∧ iter 207 71482913 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7942546 ↔ P 71482913 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 206, value 2. -/
theorem cell1_meet : iter 206 7942546 = iter 206 71482913 := by
  decide +kernel
/-- Cell 2 at j = 3447: u = 7 + 3447*8 = 27583, B = 15887890, arrivals 86/170. -/
theorem cell2_arrivals :
    iter 86 15887890 = 1 ∧ iter 170 142991009 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15887890 ↔ P 142991009 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 169, value 2. -/
theorem cell2_meet : iter 169 15887890 = iter 169 142991009 := by
  decide +kernel
/-- Cell 3 at j = 3447: u = 11 + 3447*16 = 55163, B = 31773970, arrivals 98/117. -/
theorem cell3_arrivals :
    iter 98 31773970 = 1 ∧ iter 117 285965729 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31773970 ↔ P 285965729 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31773970 ≠ iter k 285965729 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3447: u = 19 + 3447*32 = 110323, B = 63546130, arrivals 88/126. -/
theorem cell4_arrivals :
    iter 88 63546130 = 1 ∧ iter 126 571915169 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63546130 ↔ P 571915169 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 125, value 2. -/
theorem cell4_meet : iter 125 63546130 = iter 125 571915169 := by
  decide +kernel
/-- Cell 5 at j = 3447: u = 3 + 3447*64 = 220611, B = 127072018, arrivals 192/89. -/
theorem cell5_arrivals :
    iter 192 127072018 = 1 ∧ iter 89 1143648161 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127072018 ↔ P 1143648161 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 127072018 ≠ iter k 1143648161 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3447: u = 99 + 3447*128 = 441315, B = 254197522, arrivals 166/193. -/
theorem cell6_arrivals :
    iter 166 254197522 = 1 ∧ iter 193 2287777697 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254197522 ↔ P 2287777697 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 254197522 ≠ iter k 2287777697 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3447: u = 35 + 3447*256 = 882467, B = 508301074, arrivals 194/175. -/
theorem cell7_arrivals :
    iter 194 508301074 = 1 ∧ iter 175 4574709665 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 508301074 ↔ P 4574709665 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 508301074 ≠ iter k 4574709665 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3447: u = 419 + 3447*512 = 1765283, B = 1016803090, arrivals 92/92. -/
theorem cell8_arrivals :
    iter 92 1016803090 = 1 ∧ iter 92 9151227809 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1016803090 ↔ P 9151227809 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 21472409. -/
theorem cell8_meet : iter 23 1016803090 = iter 23 9151227809 := by
  decide +kernel
/-- Cell 9 at j = 3447: u = 675 + 3447*1024 = 3530403, B = 2033512210, arrivals 93/93. -/
theorem cell9_arrivals :
    iter 93 2033512210 = 1 ∧ iter 93 18301609889 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2033512210 ↔ P 18301609889 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 48310688. -/
theorem cell9_meet : iter 26 2033512210 = iter 26 18301609889 := by
  decide +kernel
/-- Cell 10 at j = 3447: u = 163 + 3447*2048 = 7059619, B = 4066340626, arrivals 197/94. -/
theorem cell10_arrivals :
    iter 197 4066340626 = 1 ∧ iter 94 36597065633 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4066340626 ↔ P 36597065633 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4066340626 ≠ iter k 36597065633 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3447: u = 1187 + 3447*4096 = 14120099, B = 8133177106, arrivals 95/95. -/
theorem cell11_arrivals :
    iter 95 8133177106 = 1 ∧ iter 95 73198593953 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8133177106 ↔ P 73198593953 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 72458264. -/
theorem cell11_meet : iter 29 8133177106 = iter 29 73198593953 := by
  decide +kernel
/-- Cell 12 at j = 3447: u = 7331 + 3447*8192 = 28245155, B = 16269209362, arrivals 237/96. -/
theorem cell12_arrivals :
    iter 237 16269209362 = 1 ∧ iter 96 146422884257 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16269209362 ↔ P 146422884257 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16269209362 ≠ iter k 146422884257 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3447: u = 3235 + 3447*16384 = 56478883, B = 32531836690, arrivals 181/181. -/
theorem cell13_arrivals :
    iter 181 32531836690 = 1 ∧ iter 181 292786530209 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32531836690 ↔ P 292786530209 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 39, value 206330699. -/
theorem cell13_meet : iter 39 32531836690 = iter 39 292786530209 := by
  decide +kernel
/-- Cell 14 at j = 3447: u = 11427 + 3447*32768 = 112962723, B = 65066528530, arrivals 239/128. -/
theorem cell14_arrivals :
    iter 239 65066528530 = 1 ∧ iter 128 585598756769 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65066528530 ↔ P 585598756769 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 65066528530 ≠ iter k 585598756769 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3447: u = 27811 + 3447*131072 = 451832995, B = 260255805202, arrivals 127/203. -/
theorem cell16_arrivals :
    iter 127 260255805202 = 1 ∧ iter 203 2342302246817 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260255805202 ↔ P 2342302246817 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 202, value 2. -/
theorem cell16_meet : iter 202 260255805202 = iter 202 2342302246817 := by
  decide +kernel
/-- Cell 17 at j = 3447: u = 224419 + 3447*262144 = 903834787, B = 520608837394, arrivals 242/147. -/
theorem cell17_arrivals :
    iter 242 520608837394 = 1 ∧ iter 147 4685479536545 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 520608837394 ↔ P 4685479536545 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 520608837394 ≠ iter k 4685479536545 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3447: u = 93347 + 3447*524288 = 1807314083, B = 1041012911890, arrivals 129/102. -/
theorem cell18_arrivals :
    iter 129 1041012911890 = 1 ∧ iter 102 9369116207009 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1041012911890 ↔ P 9369116207009 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1041012911890 ≠ iter k 9369116207009 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3447: u = 409824419 + 3447*452984832 = 1561848540323, B = 899624759226130, arrivals 191/286. -/
theorem cell28_arrivals :
    iter 191 899624759226130 = 1 ∧ iter 286 8096622833035169 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 899624759226130 ↔ P 8096622833035169 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 899624759226130 ≠ iter k 8096622833035169 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 3447: [0, 3, 5, 6, 7, 10, 12, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3971026 ≠ iter k 35739233 ∧
    iter k 31773970 ≠ iter k 285965729 ∧
    iter k 127072018 ≠ iter k 1143648161 ∧
    iter k 254197522 ≠ iter k 2287777697 ∧
    iter k 508301074 ≠ iter k 4574709665 ∧
    iter k 4066340626 ≠ iter k 36597065633 ∧
    iter k 16269209362 ≠ iter k 146422884257 ∧
    iter k 65066528530 ≠ iter k 585598756769 ∧
    iter k 520608837394 ≠ iter k 4685479536545 ∧
    iter k 1041012911890 ≠ iter k 9369116207009 ∧
    iter k 899624759226130 ≠ iter k 8096622833035169 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3447
