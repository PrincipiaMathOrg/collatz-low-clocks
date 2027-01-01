set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3422.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3422, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3422 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3422.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3422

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










/-- Cell 0 at j = 3422: u = 0 + 3422*2 = 6844, B = 3942226, arrivals 122/141. -/
theorem cell0_arrivals :
    iter 122 3942226 = 1 ∧ iter 141 35480033 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3942226 ↔ P 35480033 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3942226 ≠ iter k 35480033 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3422: u = 1 + 3422*4 = 13689, B = 7884946, arrivals 99/161. -/
theorem cell1_arrivals :
    iter 99 7884946 = 1 ∧ iter 161 70964513 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7884946 ↔ P 70964513 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 160, value 2. -/
theorem cell1_meet : iter 160 7884946 = iter 160 70964513 := by
  decide +kernel
/-- Cell 2 at j = 3422: u = 7 + 3422*8 = 27383, B = 15772690, arrivals 116/100. -/
theorem cell2_arrivals :
    iter 116 15772690 = 1 ∧ iter 100 141954209 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15772690 ↔ P 141954209 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 115, value 2. -/
theorem cell2_meet : iter 115 15772690 = iter 115 141954209 := by
  decide +kernel
/-- Cell 3 at j = 3422: u = 11 + 3422*16 = 54763, B = 31543570, arrivals 117/144. -/
theorem cell3_arrivals :
    iter 117 31543570 = 1 ∧ iter 144 283892129 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31543570 ↔ P 283892129 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31543570 ≠ iter k 283892129 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3422: u = 19 + 3422*32 = 109523, B = 63085330, arrivals 145/137. -/
theorem cell4_arrivals :
    iter 145 63085330 = 1 ∧ iter 137 567767969 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63085330 ↔ P 567767969 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 144, value 2. -/
theorem cell4_meet : iter 144 63085330 = iter 144 567767969 := by
  decide +kernel
/-- Cell 5 at j = 3422: u = 3 + 3422*64 = 219011, B = 126150418, arrivals 146/146. -/
theorem cell5_arrivals :
    iter 146 126150418 = 1 ∧ iter 146 1135353761 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126150418 ↔ P 1135353761 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 36, value 6400802. -/
theorem cell5_meet : iter 36 126150418 = iter 36 1135353761 := by
  decide +kernel
/-- Cell 6 at j = 3422: u = 99 + 3422*128 = 438115, B = 252354322, arrivals 120/120. -/
theorem cell6_arrivals :
    iter 120 252354322 = 1 ∧ iter 120 2271188897 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252354322 ↔ P 2271188897 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 35, value 8536205. -/
theorem cell6_meet : iter 35 252354322 = iter 35 2271188897 := by
  decide +kernel
/-- Cell 7 at j = 3422: u = 35 + 3422*256 = 876067, B = 504614674, arrivals 175/121. -/
theorem cell7_arrivals :
    iter 175 504614674 = 1 ∧ iter 121 4541532065 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 504614674 ↔ P 4541532065 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 174, value 2. -/
theorem cell7_meet : iter 174 504614674 = iter 174 4541532065 := by
  decide +kernel
/-- Cell 8 at j = 3422: u = 419 + 3422*512 = 1752483, B = 1009430290, arrivals 149/149. -/
theorem cell8_arrivals :
    iter 149 1009430290 = 1 ∧ iter 149 9084872609 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1009430290 ↔ P 9084872609 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 113689136. -/
theorem cell8_meet : iter 19 1009430290 = iter 19 9084872609 := by
  decide +kernel
/-- Cell 9 at j = 3422: u = 675 + 3422*1024 = 3504803, B = 2018766610, arrivals 142/123. -/
theorem cell9_arrivals :
    iter 142 2018766610 = 1 ∧ iter 123 18168899489 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2018766610 ↔ P 18168899489 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2018766610 ≠ iter k 18168899489 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3422: u = 163 + 3422*2048 = 7008419, B = 4036849426, arrivals 178/108. -/
theorem cell10_arrivals :
    iter 178 4036849426 = 1 ∧ iter 108 36331644833 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4036849426 ↔ P 36331644833 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 177, value 2. -/
theorem cell10_meet : iter 177 4036849426 = iter 177 36331644833 := by
  decide +kernel
/-- Cell 11 at j = 3422: u = 1187 + 3422*4096 = 14017699, B = 8074194706, arrivals 109/109. -/
theorem cell11_arrivals :
    iter 109 8074194706 = 1 ∧ iter 109 72667752353 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8074194706 ↔ P 72667752353 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 63940259. -/
theorem cell11_meet : iter 26 8074194706 = iter 26 72667752353 := by
  decide +kernel
/-- Cell 12 at j = 3422: u = 7331 + 3422*8192 = 28040355, B = 16151244562, arrivals 145/180. -/
theorem cell12_arrivals :
    iter 145 16151244562 = 1 ∧ iter 180 145361201057 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16151244562 ↔ P 145361201057 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16151244562 ≠ iter k 145361201057 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3422: u = 3235 + 3422*16384 = 56069283, B = 32295907090, arrivals 127/219. -/
theorem cell13_arrivals :
    iter 127 32295907090 = 1 ∧ iter 219 290663163809 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32295907090 ↔ P 290663163809 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 218, value 2. -/
theorem cell13_meet : iter 218 32295907090 = iter 218 290663163809 := by
  decide +kernel
/-- Cell 14 at j = 3422: u = 11427 + 3422*32768 = 112143523, B = 64594669330, arrivals 163/144. -/
theorem cell14_arrivals :
    iter 163 64594669330 = 1 ∧ iter 144 581352023969 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64594669330 ↔ P 581352023969 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 64594669330 ≠ iter k 581352023969 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3422: u = 27811 + 3422*131072 = 448556195, B = 258368368402, arrivals 146/165. -/
theorem cell16_arrivals :
    iter 146 258368368402 = 1 ∧ iter 165 2325315315617 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258368368402 ↔ P 2325315315617 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 258368368402 ≠ iter k 2325315315617 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3422: u = 224419 + 3422*262144 = 897281187, B = 516833963794, arrivals 185/147. -/
theorem cell17_arrivals :
    iter 185 516833963794 = 1 ∧ iter 147 4651505674145 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 516833963794 ↔ P 4651505674145 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 184, value 2. -/
theorem cell17_meet : iter 184 516833963794 = iter 184 4651505674145 := by
  decide +kernel
/-- Cell 18 at j = 3422: u = 93347 + 3422*524288 = 1794206883, B = 1033463164690, arrivals 116/327. -/
theorem cell18_arrivals :
    iter 116 1033463164690 = 1 ∧ iter 327 9301168482209 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1033463164690 ↔ P 9301168482209 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1033463164690 ≠ iter k 9301168482209 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3422: u = 409824419 + 3422*452984832 = 1550523919523, B = 893101777645330, arrivals 332/237. -/
theorem cell28_arrivals :
    iter 332 893101777645330 = 1 ∧ iter 237 8037915998807969 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 893101777645330 ↔ P 8037915998807969 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 893101777645330 ≠ iter k 8037915998807969 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3422: [0, 3, 9, 12, 14, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3942226 ≠ iter k 35480033 ∧
    iter k 31543570 ≠ iter k 283892129 ∧
    iter k 2018766610 ≠ iter k 18168899489 ∧
    iter k 16151244562 ≠ iter k 145361201057 ∧
    iter k 64594669330 ≠ iter k 581352023969 ∧
    iter k 258368368402 ≠ iter k 2325315315617 ∧
    iter k 1033463164690 ≠ iter k 9301168482209 ∧
    iter k 893101777645330 ≠ iter k 8037915998807969 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3422
