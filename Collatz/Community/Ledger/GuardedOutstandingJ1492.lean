set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1492.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1492, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1492 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1492.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1492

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










/-- Cell 0 at j = 1492: u = 0 + 1492*2 = 2984, B = 1718866, arrivals 86/86. -/
theorem cell0_arrivals :
    iter 86 1718866 = 1 ∧ iter 86 15469793 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1718866 ↔ P 15469793 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 36, value 29072. -/
theorem cell0_meet : iter 36 1718866 = iter 36 15469793 := by
  decide +kernel
/-- Cell 1 at j = 1492: u = 1 + 1492*4 = 5969, B = 3438226, arrivals 71/87. -/
theorem cell1_arrivals :
    iter 71 3438226 = 1 ∧ iter 87 30944033 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3438226 ↔ P 30944033 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 86, value 2. -/
theorem cell1_meet : iter 86 3438226 = iter 86 30944033 := by
  decide +kernel
/-- Cell 2 at j = 1492: u = 7 + 1492*8 = 11943, B = 6879250, arrivals 145/61. -/
theorem cell2_arrivals :
    iter 145 6879250 = 1 ∧ iter 61 61913249 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6879250 ↔ P 61913249 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 144, value 2. -/
theorem cell2_meet : iter 144 6879250 = iter 144 61913249 := by
  decide +kernel
/-- Cell 3 at j = 1492: u = 11 + 1492*16 = 23883, B = 13756690, arrivals 127/146. -/
theorem cell3_arrivals :
    iter 127 13756690 = 1 ∧ iter 146 123810209 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13756690 ↔ P 123810209 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13756690 ≠ iter k 123810209 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1492: u = 19 + 1492*32 = 47763, B = 27511570, arrivals 147/128. -/
theorem cell4_arrivals :
    iter 147 27511570 = 1 ∧ iter 128 247604129 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27511570 ↔ P 247604129 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 27511570 ≠ iter k 247604129 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1492: u = 3 + 1492*64 = 95491, B = 55002898, arrivals 140/110. -/
theorem cell5_arrivals :
    iter 140 55002898 = 1 ∧ iter 110 495026081 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55002898 ↔ P 495026081 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 139, value 2. -/
theorem cell5_meet : iter 139 55002898 = iter 139 495026081 := by
  decide +kernel
/-- Cell 6 at j = 1492: u = 99 + 1492*128 = 191075, B = 110059282, arrivals 149/92. -/
theorem cell6_arrivals :
    iter 149 110059282 = 1 ∧ iter 92 990533537 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110059282 ↔ P 990533537 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 110059282 ≠ iter k 990533537 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1492: u = 35 + 1492*256 = 381987, B = 220024594, arrivals 150/150. -/
theorem cell7_arrivals :
    iter 150 220024594 = 1 ∧ iter 150 1980221345 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220024594 ↔ P 1980221345 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 22027304. -/
theorem cell7_meet : iter 16 220024594 = iter 16 1980221345 := by
  decide +kernel
/-- Cell 8 at j = 1492: u = 419 + 1492*512 = 764323, B = 440250130, arrivals 151/124. -/
theorem cell8_arrivals :
    iter 151 440250130 = 1 ∧ iter 124 3962251169 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 440250130 ↔ P 3962251169 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 440250130 ≠ iter k 3962251169 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1492: u = 675 + 1492*1024 = 1528483, B = 880406290, arrivals 152/209. -/
theorem cell9_arrivals :
    iter 152 880406290 = 1 ∧ iter 209 7923656609 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 880406290 ↔ P 7923656609 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 880406290 ≠ iter k 7923656609 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1492: u = 163 + 1492*2048 = 3055779, B = 1760128786, arrivals 153/115. -/
theorem cell10_arrivals :
    iter 153 1760128786 = 1 ∧ iter 115 15841159073 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1760128786 ↔ P 15841159073 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 152, value 2. -/
theorem cell10_meet : iter 152 1760128786 = iter 152 15841159073 := by
  decide +kernel
/-- Cell 11 at j = 1492: u = 1187 + 1492*4096 = 6112419, B = 3520753426, arrivals 146/135. -/
theorem cell11_arrivals :
    iter 146 3520753426 = 1 ∧ iter 135 31686780833 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3520753426 ↔ P 31686780833 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3520753426 ≠ iter k 31686780833 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1492: u = 7331 + 1492*8192 = 12229795, B = 7044362002, arrivals 101/163. -/
theorem cell12_arrivals :
    iter 101 7044362002 = 1 ∧ iter 163 63399258017 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7044362002 ↔ P 63399258017 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 162, value 2. -/
theorem cell12_meet : iter 162 7044362002 = iter 162 63399258017 := by
  decide +kernel
/-- Cell 13 at j = 1492: u = 3235 + 1492*16384 = 24448163, B = 14082141970, arrivals 148/175. -/
theorem cell13_arrivals :
    iter 148 14082141970 = 1 ∧ iter 175 126739277729 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14082141970 ↔ P 126739277729 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 14082141970 ≠ iter k 126739277729 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1492: u = 11427 + 1492*32768 = 48901283, B = 28167139090, arrivals 138/138. -/
theorem cell14_arrivals :
    iter 138 28167139090 = 1 ∧ iter 138 253504251809 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28167139090 ↔ P 253504251809 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 80, value 31475. -/
theorem cell14_meet : iter 80 28167139090 = iter 80 253504251809 := by
  decide +kernel
/-- Cell 16 at j = 1492: u = 27811 + 1492*131072 = 195587235, B = 112658247442, arrivals 140/140. -/
theorem cell16_arrivals :
    iter 140 112658247442 = 1 ∧ iter 140 1013924226977 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112658247442 ↔ P 1013924226977 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 60, value 6706253. -/
theorem cell16_meet : iter 60 112658247442 = iter 60 1013924226977 := by
  decide +kernel
/-- Cell 17 at j = 1492: u = 224419 + 1492*262144 = 391343267, B = 225413721874, arrivals 160/217. -/
theorem cell17_arrivals :
    iter 160 225413721874 = 1 ∧ iter 217 2028723496865 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225413721874 ↔ P 2028723496865 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 225413721874 ≠ iter k 2028723496865 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1492: u = 93347 + 1492*524288 = 782331043, B = 450622680850, arrivals 199/199. -/
theorem cell18_arrivals :
    iter 199 450622680850 = 1 ∧ iter 199 4055604127649 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 450622680850 ↔ P 4055604127649 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 54, value 7064858. -/
theorem cell18_meet : iter 54 450622680850 = iter 54 4055604127649 := by
  decide +kernel
/-- Cell 28 at j = 1492: u = 409824419 + 1492*452984832 = 676263193763, B = 389527599607570, arrivals 185/147. -/
theorem cell28_arrivals :
    iter 185 389527599607570 = 1 ∧ iter 147 3505748396468129 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 389527599607570 ↔ P 3505748396468129 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 184, value 2. -/
theorem cell28_meet : iter 184 389527599607570 = iter 184 3505748396468129 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1492: [3, 4, 6, 8, 9, 11, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13756690 ≠ iter k 123810209 ∧
    iter k 27511570 ≠ iter k 247604129 ∧
    iter k 110059282 ≠ iter k 990533537 ∧
    iter k 440250130 ≠ iter k 3962251169 ∧
    iter k 880406290 ≠ iter k 7923656609 ∧
    iter k 3520753426 ≠ iter k 31686780833 ∧
    iter k 14082141970 ≠ iter k 126739277729 ∧
    iter k 225413721874 ≠ iter k 2028723496865 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1492
