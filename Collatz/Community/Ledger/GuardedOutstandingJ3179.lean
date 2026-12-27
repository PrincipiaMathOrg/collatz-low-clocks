set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3179.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3179, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3179 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3179.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3179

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










/-- Cell 0 at j = 3179: u = 0 + 3179*2 = 6358, B = 3662290, arrivals 133/171. -/
theorem cell0_arrivals :
    iter 133 3662290 = 1 ∧ iter 171 32960609 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3662290 ↔ P 32960609 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 170, value 2. -/
theorem cell0_meet : iter 170 3662290 = iter 170 32960609 := by
  decide +kernel
/-- Cell 1 at j = 3179: u = 1 + 3179*4 = 12717, B = 7325074, arrivals 115/218. -/
theorem cell1_arrivals :
    iter 115 7325074 = 1 ∧ iter 218 65925665 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7325074 ↔ P 65925665 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7325074 ≠ iter k 65925665 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3179: u = 7 + 3179*8 = 25439, B = 14652946, arrivals 135/143. -/
theorem cell2_arrivals :
    iter 135 14652946 = 1 ∧ iter 143 131876513 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14652946 ↔ P 131876513 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 142, value 2. -/
theorem cell2_meet : iter 142 14652946 = iter 142 131876513 := by
  decide +kernel
/-- Cell 3 at j = 3179: u = 11 + 3179*16 = 50875, B = 29304082, arrivals 144/174. -/
theorem cell3_arrivals :
    iter 144 29304082 = 1 ∧ iter 174 263736737 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29304082 ↔ P 263736737 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 173, value 2. -/
theorem cell3_meet : iter 173 29304082 = iter 173 263736737 := by
  decide +kernel
/-- Cell 4 at j = 3179: u = 19 + 3179*32 = 101747, B = 58606354, arrivals 102/175. -/
theorem cell4_arrivals :
    iter 102 58606354 = 1 ∧ iter 175 527457185 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58606354 ↔ P 527457185 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 58606354 ≠ iter k 527457185 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3179: u = 3 + 3179*64 = 203459, B = 117192466, arrivals 222/222. -/
theorem cell5_arrivals :
    iter 222 117192466 = 1 ∧ iter 222 1054732193 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117192466 ↔ P 1054732193 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 45, value 76198259. -/
theorem cell5_meet : iter 45 117192466 = iter 45 1054732193 := by
  decide +kernel
/-- Cell 6 at j = 3179: u = 99 + 3179*128 = 407011, B = 234438418, arrivals 139/204. -/
theorem cell6_arrivals :
    iter 139 234438418 = 1 ∧ iter 204 2109945761 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234438418 ↔ P 2109945761 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 234438418 ≠ iter k 2109945761 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3179: u = 35 + 3179*256 = 813859, B = 468782866, arrivals 86/86. -/
theorem cell7_arrivals :
    iter 86 468782866 = 1 ∧ iter 86 4219045793 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 468782866 ↔ P 4219045793 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 237589301. -/
theorem cell7_meet : iter 20 468782866 = iter 20 4219045793 := by
  decide +kernel
/-- Cell 8 at j = 3179: u = 419 + 3179*512 = 1628067, B = 937766674, arrivals 160/106. -/
theorem cell8_arrivals :
    iter 160 937766674 = 1 ∧ iter 106 8439900065 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 937766674 ↔ P 8439900065 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 159, value 2. -/
theorem cell8_meet : iter 159 937766674 = iter 159 8439900065 := by
  decide +kernel
/-- Cell 9 at j = 3179: u = 675 + 3179*1024 = 3255971, B = 1875439378, arrivals 150/123. -/
theorem cell9_arrivals :
    iter 150 1875439378 = 1 ∧ iter 123 16878954401 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1875439378 ↔ P 16878954401 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1875439378 ≠ iter k 16878954401 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3179: u = 163 + 3179*2048 = 6510755, B = 3750194962, arrivals 154/154. -/
theorem cell10_arrivals :
    iter 154 3750194962 = 1 ∧ iter 154 33751754657 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3750194962 ↔ P 33751754657 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 48, value 11288747. -/
theorem cell10_meet : iter 48 3750194962 = iter 48 33751754657 := by
  decide +kernel
/-- Cell 11 at j = 3179: u = 1187 + 3179*4096 = 13022371, B = 7500885778, arrivals 228/171. -/
theorem cell11_arrivals :
    iter 228 7500885778 = 1 ∧ iter 171 67507972001 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7500885778 ↔ P 67507972001 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7500885778 ≠ iter k 67507972001 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3179: u = 7331 + 3179*8192 = 26049699, B = 15004626706, arrivals 145/267. -/
theorem cell12_arrivals :
    iter 145 15004626706 = 1 ∧ iter 267 135041640353 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15004626706 ↔ P 135041640353 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 266, value 2. -/
theorem cell12_meet : iter 266 15004626706 = iter 266 135041640353 := by
  decide +kernel
/-- Cell 13 at j = 3179: u = 3235 + 3179*16384 = 52087971, B = 30002671378, arrivals 154/295. -/
theorem cell13_arrivals :
    iter 154 30002671378 = 1 ∧ iter 295 270024042401 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30002671378 ↔ P 270024042401 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 30002671378 ≠ iter k 270024042401 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3179: u = 11427 + 3179*32768 = 104180899, B = 60008197906, arrivals 158/193. -/
theorem cell14_arrivals :
    iter 158 60008197906 = 1 ∧ iter 193 540073781153 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60008197906 ↔ P 540073781153 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 60008197906 ≠ iter k 540073781153 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3179: u = 27811 + 3179*131072 = 416705699, B = 240022482706, arrivals 233/233. -/
theorem cell16_arrivals :
    iter 233 240022482706 = 1 ∧ iter 233 2160202344353 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240022482706 ↔ P 2160202344353 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 81, value 134102. -/
theorem cell16_meet : iter 81 240022482706 = iter 81 2160202344353 := by
  decide +kernel
/-- Cell 17 at j = 3179: u = 224419 + 3179*262144 = 833580195, B = 480142192402, arrivals 291/158. -/
theorem cell17_arrivals :
    iter 291 480142192402 = 1 ∧ iter 158 4321279731617 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 480142192402 ↔ P 4321279731617 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 480142192402 ≠ iter k 4321279731617 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3179: u = 93347 + 3179*524288 = 1666804899, B = 960079621906, arrivals 162/113. -/
theorem cell18_arrivals :
    iter 162 960079621906 = 1 ∧ iter 113 8640716597153 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 960079621906 ↔ P 8640716597153 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 960079621906 ≠ iter k 8640716597153 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3179: u = 409824419 + 3179*452984832 = 1440448605347, B = 829698396679954, arrivals 202/202. -/
theorem cell28_arrivals :
    iter 202 829698396679954 = 1 ∧ iter 202 7467285570119585 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 829698396679954 ↔ P 7467285570119585 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 146174970071. -/
theorem cell28_meet : iter 41 829698396679954 = iter 41 7467285570119585 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3179: [1, 4, 6, 9, 11, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7325074 ≠ iter k 65925665 ∧
    iter k 58606354 ≠ iter k 527457185 ∧
    iter k 234438418 ≠ iter k 2109945761 ∧
    iter k 1875439378 ≠ iter k 16878954401 ∧
    iter k 7500885778 ≠ iter k 67507972001 ∧
    iter k 30002671378 ≠ iter k 270024042401 ∧
    iter k 60008197906 ≠ iter k 540073781153 ∧
    iter k 480142192402 ≠ iter k 4321279731617 ∧
    iter k 960079621906 ≠ iter k 8640716597153 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3179
