set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3572.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3572, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3572 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3572.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3572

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










/-- Cell 0 at j = 3572: u = 0 + 3572*2 = 7144, B = 4115026, arrivals 157/168. -/
theorem cell0_arrivals :
    iter 157 4115026 = 1 ∧ iter 168 37035233 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4115026 ↔ P 37035233 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4115026 ≠ iter k 37035233 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3572: u = 1 + 3572*4 = 14289, B = 8230546, arrivals 77/93. -/
theorem cell1_arrivals :
    iter 77 8230546 = 1 ∧ iter 93 74074913 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8230546 ↔ P 74074913 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 92, value 2. -/
theorem cell1_meet : iter 92 8230546 = iter 92 74074913 := by
  decide +kernel
/-- Cell 2 at j = 3572: u = 7 + 3572*8 = 28583, B = 16463890, arrivals 94/94. -/
theorem cell2_arrivals :
    iter 94 16463890 = 1 ∧ iter 94 148175009 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16463890 ↔ P 148175009 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 30, value 220016. -/
theorem cell2_meet : iter 30 16463890 = iter 30 148175009 := by
  decide +kernel
/-- Cell 3 at j = 3572: u = 11 + 3572*16 = 57163, B = 32925970, arrivals 217/141. -/
theorem cell3_arrivals :
    iter 217 32925970 = 1 ∧ iter 141 296333729 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32925970 ↔ P 296333729 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 216, value 2. -/
theorem cell3_meet : iter 216 32925970 = iter 216 296333729 := by
  decide +kernel
/-- Cell 4 at j = 3572: u = 19 + 3572*32 = 114323, B = 65850130, arrivals 96/96. -/
theorem cell4_arrivals :
    iter 96 65850130 = 1 ∧ iter 96 592651169 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65850130 ↔ P 592651169 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 32, value 659990. -/
theorem cell4_meet : iter 32 65850130 = iter 32 592651169 := by
  decide +kernel
/-- Cell 5 at j = 3572: u = 3 + 3572*64 = 228611, B = 131680018, arrivals 146/173. -/
theorem cell5_arrivals :
    iter 146 131680018 = 1 ∧ iter 173 1185120161 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131680018 ↔ P 1185120161 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 131680018 ≠ iter k 1185120161 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3572: u = 99 + 3572*128 = 457315, B = 263413522, arrivals 136/155. -/
theorem cell6_arrivals :
    iter 136 263413522 = 1 ∧ iter 155 2370721697 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263413522 ↔ P 2370721697 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 263413522 ≠ iter k 2370721697 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3572: u = 35 + 3572*256 = 914467, B = 526733074, arrivals 240/240. -/
theorem cell7_arrivals :
    iter 240 526733074 = 1 ∧ iter 240 4740597665 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 526733074 ↔ P 4740597665 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 52732784. -/
theorem cell7_meet : iter 16 526733074 = iter 16 4740597665 := by
  decide +kernel
/-- Cell 8 at j = 3572: u = 419 + 3572*512 = 1829283, B = 1053667090, arrivals 149/100. -/
theorem cell8_arrivals :
    iter 149 1053667090 = 1 ∧ iter 100 9483003809 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1053667090 ↔ P 9483003809 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1053667090 ≠ iter k 9483003809 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3572: u = 675 + 3572*1024 = 3658403, B = 2107240210, arrivals 166/101. -/
theorem cell9_arrivals :
    iter 166 2107240210 = 1 ∧ iter 101 18965161889 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2107240210 ↔ P 18965161889 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2107240210 ≠ iter k 18965161889 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3572: u = 163 + 3572*2048 = 7315619, B = 4213796626, arrivals 140/167. -/
theorem cell10_arrivals :
    iter 140 4213796626 = 1 ∧ iter 167 37924169633 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4213796626 ↔ P 37924169633 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4213796626 ≠ iter k 37924169633 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3572: u = 1187 + 3572*4096 = 14632099, B = 8428089106, arrivals 160/160. -/
theorem cell11_arrivals :
    iter 160 8428089106 = 1 ∧ iter 160 75852801953 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8428089106 ↔ P 75852801953 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 88990373. -/
theorem cell11_meet : iter 24 8428089106 = iter 24 75852801953 := by
  decide +kernel
/-- Cell 12 at j = 3572: u = 7331 + 3572*8192 = 29269155, B = 16859033362, arrivals 142/123. -/
theorem cell12_arrivals :
    iter 142 16859033362 = 1 ∧ iter 123 151731300257 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16859033362 ↔ P 151731300257 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16859033362 ≠ iter k 151731300257 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3572: u = 3235 + 3572*16384 = 58526883, B = 33711484690, arrivals 154/170. -/
theorem cell13_arrivals :
    iter 154 33711484690 = 1 ∧ iter 170 303403362209 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33711484690 ↔ P 303403362209 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 169, value 2. -/
theorem cell13_meet : iter 169 33711484690 = iter 169 303403362209 := by
  decide +kernel
/-- Cell 14 at j = 3572: u = 11427 + 3572*32768 = 117058723, B = 67425824530, arrivals 171/163. -/
theorem cell14_arrivals :
    iter 171 67425824530 = 1 ∧ iter 163 606832420769 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67425824530 ↔ P 606832420769 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 170, value 2. -/
theorem cell14_meet : iter 170 67425824530 = iter 170 606832420769 := by
  decide +kernel
/-- Cell 16 at j = 3572: u = 27811 + 3572*131072 = 468216995, B = 269692989202, arrivals 127/173. -/
theorem cell16_arrivals :
    iter 127 269692989202 = 1 ∧ iter 173 2427236902817 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269692989202 ↔ P 2427236902817 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 172, value 2. -/
theorem cell16_meet : iter 172 269692989202 = iter 172 2427236902817 := by
  decide +kernel
/-- Cell 17 at j = 3572: u = 224419 + 3572*262144 = 936602787, B = 539483205394, arrivals 231/128. -/
theorem cell17_arrivals :
    iter 231 539483205394 = 1 ∧ iter 128 4855348848545 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 539483205394 ↔ P 4855348848545 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 539483205394 ≠ iter k 4855348848545 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3572: u = 93347 + 3572*524288 = 1872850083, B = 1078761647890, arrivals 156/175. -/
theorem cell18_arrivals :
    iter 156 1078761647890 = 1 ∧ iter 175 9708854831009 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1078761647890 ↔ P 9708854831009 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1078761647890 ≠ iter k 9708854831009 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3572: u = 409824419 + 3572*452984832 = 1618471644323, B = 932239667130130, arrivals 148/321. -/
theorem cell28_arrivals :
    iter 148 932239667130130 = 1 ∧ iter 321 8390157004171169 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 932239667130130 ↔ P 8390157004171169 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 932239667130130 ≠ iter k 8390157004171169 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 3572: [0, 5, 6, 8, 9, 10, 12, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4115026 ≠ iter k 37035233 ∧
    iter k 131680018 ≠ iter k 1185120161 ∧
    iter k 263413522 ≠ iter k 2370721697 ∧
    iter k 1053667090 ≠ iter k 9483003809 ∧
    iter k 2107240210 ≠ iter k 18965161889 ∧
    iter k 4213796626 ≠ iter k 37924169633 ∧
    iter k 16859033362 ≠ iter k 151731300257 ∧
    iter k 539483205394 ≠ iter k 4855348848545 ∧
    iter k 1078761647890 ≠ iter k 9708854831009 ∧
    iter k 932239667130130 ≠ iter k 8390157004171169 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3572
