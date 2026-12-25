set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 992.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 992, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 992 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 992.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ992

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










/-- Cell 0 at j = 992: u = 0 + 992*2 = 1984, B = 1142866, arrivals 87/152. -/
theorem cell0_arrivals :
    iter 87 1142866 = 1 ∧ iter 152 10285793 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1142866 ↔ P 10285793 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1142866 ≠ iter k 10285793 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 992: u = 1 + 992*4 = 3969, B = 2286226, arrivals 56/88. -/
theorem cell1_arrivals :
    iter 56 2286226 = 1 ∧ iter 88 20576033 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2286226 ↔ P 20576033 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 87, value 2. -/
theorem cell1_meet : iter 87 2286226 = iter 87 20576033 := by
  decide +kernel
/-- Cell 2 at j = 992: u = 7 + 992*8 = 7943, B = 4575250, arrivals 81/138. -/
theorem cell2_arrivals :
    iter 81 4575250 = 1 ∧ iter 138 41177249 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4575250 ↔ P 41177249 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4575250 ≠ iter k 41177249 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 992: u = 11 + 992*16 = 15883, B = 9148690, arrivals 58/128. -/
theorem cell3_arrivals :
    iter 58 9148690 = 1 ∧ iter 128 82338209 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9148690 ↔ P 82338209 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 127, value 2. -/
theorem cell3_meet : iter 127 9148690 = iter 127 82338209 := by
  decide +kernel
/-- Cell 4 at j = 992: u = 19 + 992*32 = 31763, B = 18295570, arrivals 129/148. -/
theorem cell4_arrivals :
    iter 129 18295570 = 1 ∧ iter 148 164660129 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18295570 ↔ P 164660129 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 18295570 ≠ iter k 164660129 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 992: u = 3 + 992*64 = 63491, B = 36570898, arrivals 149/130. -/
theorem cell5_arrivals :
    iter 149 36570898 = 1 ∧ iter 130 329138081 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36570898 ↔ P 329138081 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 36570898 ≠ iter k 329138081 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 992: u = 99 + 992*128 = 127075, B = 73195282, arrivals 131/142. -/
theorem cell6_arrivals :
    iter 131 73195282 = 1 ∧ iter 142 658757537 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73195282 ↔ P 658757537 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 73195282 ≠ iter k 658757537 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 992: u = 35 + 992*256 = 253987, B = 146296594, arrivals 67/67. -/
theorem cell7_arrivals :
    iter 67 146296594 = 1 ∧ iter 67 1316669345 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146296594 ↔ P 1316669345 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 14646179. -/
theorem cell7_meet : iter 16 146296594 = iter 16 1316669345 := by
  decide +kernel
/-- Cell 8 at j = 992: u = 419 + 992*512 = 508323, B = 292794130, arrivals 95/95. -/
theorem cell8_arrivals :
    iter 95 292794130 = 1 ∧ iter 95 2635147169 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292794130 ↔ P 2635147169 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 21984356. -/
theorem cell8_meet : iter 18 292794130 = iter 18 2635147169 := by
  decide +kernel
/-- Cell 9 at j = 992: u = 675 + 992*1024 = 1016483, B = 585494290, arrivals 118/134. -/
theorem cell9_arrivals :
    iter 118 585494290 = 1 ∧ iter 134 5269448609 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 585494290 ↔ P 5269448609 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 133, value 2. -/
theorem cell9_meet : iter 133 585494290 = iter 133 5269448609 := by
  decide +kernel
/-- Cell 10 at j = 992: u = 163 + 992*2048 = 2031779, B = 1170304786, arrivals 154/181. -/
theorem cell10_arrivals :
    iter 154 1170304786 = 1 ∧ iter 181 10532743073 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1170304786 ↔ P 10532743073 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1170304786 ≠ iter k 10532743073 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 992: u = 1187 + 992*4096 = 4064419, B = 2341105426, arrivals 182/182. -/
theorem cell11_arrivals :
    iter 182 2341105426 = 1 ∧ iter 182 21069948833 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2341105426 ↔ P 21069948833 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 33, value 11731979. -/
theorem cell11_meet : iter 33 2341105426 = iter 33 21069948833 := by
  decide +kernel
/-- Cell 12 at j = 992: u = 7331 + 992*8192 = 8133795, B = 4685066002, arrivals 240/240. -/
theorem cell12_arrivals :
    iter 240 4685066002 = 1 ∧ iter 240 42165594017 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4685066002 ↔ P 42165594017 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 112, value 38252. -/
theorem cell12_meet : iter 112 4685066002 = iter 112 42165594017 := by
  decide +kernel
/-- Cell 13 at j = 992: u = 3235 + 992*16384 = 16256163, B = 9363549970, arrivals 157/222. -/
theorem cell13_arrivals :
    iter 157 9363549970 = 1 ∧ iter 222 84271949729 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9363549970 ↔ P 84271949729 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 9363549970 ≠ iter k 84271949729 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 992: u = 11427 + 992*32768 = 32517283, B = 18729955090, arrivals 104/104. -/
theorem cell14_arrivals :
    iter 104 18729955090 = 1 ∧ iter 104 168569595809 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18729955090 ↔ P 168569595809 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 80, value 6977. -/
theorem cell14_meet : iter 80 18729955090 = iter 80 168569595809 := by
  decide +kernel
/-- Cell 16 at j = 992: u = 27811 + 992*131072 = 130051235, B = 74909511442, arrivals 141/160. -/
theorem cell16_arrivals :
    iter 141 74909511442 = 1 ∧ iter 160 674185602977 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74909511442 ↔ P 674185602977 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 74909511442 ≠ iter k 674185602977 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 992: u = 224419 + 992*262144 = 260271267, B = 149916249874, arrivals 245/142. -/
theorem cell17_arrivals :
    iter 245 149916249874 = 1 ∧ iter 142 1349246248865 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149916249874 ↔ P 1349246248865 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 149916249874 ≠ iter k 1349246248865 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 992: u = 93347 + 992*524288 = 520187043, B = 299627736850, arrivals 200/200. -/
theorem cell18_arrivals :
    iter 200 299627736850 = 1 ∧ iter 200 2696649631649 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299627736850 ↔ P 2696649631649 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 39, value 211151792. -/
theorem cell18_meet : iter 39 299627736850 = iter 39 2696649631649 := by
  decide +kernel
/-- Cell 28 at j = 992: u = 409824419 + 992*452984832 = 449770777763, B = 259067967991570, arrivals 194/205. -/
theorem cell28_arrivals :
    iter 194 259067967991570 = 1 ∧ iter 205 2331611711924129 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259067967991570 ↔ P 2331611711924129 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 259067967991570 ≠ iter k 2331611711924129 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 992: [0, 2, 4, 5, 6, 10, 13, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1142866 ≠ iter k 10285793 ∧
    iter k 4575250 ≠ iter k 41177249 ∧
    iter k 18295570 ≠ iter k 164660129 ∧
    iter k 36570898 ≠ iter k 329138081 ∧
    iter k 73195282 ≠ iter k 658757537 ∧
    iter k 1170304786 ≠ iter k 10532743073 ∧
    iter k 9363549970 ≠ iter k 84271949729 ∧
    iter k 74909511442 ≠ iter k 674185602977 ∧
    iter k 149916249874 ≠ iter k 1349246248865 ∧
    iter k 259067967991570 ≠ iter k 2331611711924129 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ992
