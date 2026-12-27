set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2236.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2236, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2236 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2236.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2236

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










/-- Cell 0 at j = 2236: u = 0 + 2236*2 = 4472, B = 2575954, arrivals 104/169. -/
theorem cell0_arrivals :
    iter 104 2575954 = 1 ∧ iter 169 23183585 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2575954 ↔ P 23183585 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2575954 ≠ iter k 23183585 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2236: u = 1 + 2236*4 = 8945, B = 5152402, arrivals 105/162. -/
theorem cell1_arrivals :
    iter 105 5152402 = 1 ∧ iter 162 46371617 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5152402 ↔ P 46371617 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5152402 ≠ iter k 46371617 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2236: u = 7 + 2236*8 = 17895, B = 10307602, arrivals 125/55. -/
theorem cell2_arrivals :
    iter 125 10307602 = 1 ∧ iter 55 92768417 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10307602 ↔ P 92768417 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 124, value 2. -/
theorem cell2_meet : iter 124 10307602 = iter 124 92768417 := by
  decide +kernel
/-- Cell 3 at j = 2236: u = 11 + 2236*16 = 35787, B = 20613394, arrivals 210/229. -/
theorem cell3_arrivals :
    iter 210 20613394 = 1 ∧ iter 229 185520545 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20613394 ↔ P 185520545 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20613394 ≠ iter k 185520545 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2236: u = 19 + 2236*32 = 71571, B = 41224978, arrivals 62/127. -/
theorem cell4_arrivals :
    iter 62 41224978 = 1 ∧ iter 127 371024801 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41224978 ↔ P 371024801 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 41224978 ≠ iter k 371024801 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2236: u = 3 + 2236*64 = 143107, B = 82429714, arrivals 82/90. -/
theorem cell5_arrivals :
    iter 82 82429714 = 1 ∧ iter 90 741867425 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82429714 ↔ P 741867425 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 89, value 2. -/
theorem cell5_meet : iter 89 82429714 = iter 89 741867425 := by
  decide +kernel
/-- Cell 6 at j = 2236: u = 99 + 2236*128 = 286307, B = 164912914, arrivals 59/59. -/
theorem cell6_arrivals :
    iter 59 164912914 = 1 ∧ iter 59 1484216225 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164912914 ↔ P 1484216225 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 6965120. -/
theorem cell6_meet : iter 22 164912914 = iter 22 1484216225 := by
  decide +kernel
/-- Cell 7 at j = 2236: u = 35 + 2236*256 = 572451, B = 329731858, arrivals 130/130. -/
theorem cell7_arrivals :
    iter 130 329731858 = 1 ∧ iter 130 2967586721 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 329731858 ↔ P 2967586721 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 33010418. -/
theorem cell7_meet : iter 16 329731858 = iter 16 2967586721 := by
  decide +kernel
/-- Cell 8 at j = 2236: u = 419 + 2236*512 = 1145251, B = 659664658, arrivals 131/131. -/
theorem cell8_arrivals :
    iter 131 659664658 = 1 ∧ iter 131 5936981921 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 659664658 ↔ P 5936981921 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 10447886. -/
theorem cell8_meet : iter 25 659664658 = iter 25 5936981921 := by
  decide +kernel
/-- Cell 9 at j = 2236: u = 675 + 2236*1024 = 2290339, B = 1319235346, arrivals 94/151. -/
theorem cell9_arrivals :
    iter 94 1319235346 = 1 ∧ iter 151 11873118113 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1319235346 ↔ P 11873118113 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1319235346 ≠ iter k 11873118113 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2236: u = 163 + 2236*2048 = 4579491, B = 2637786898, arrivals 114/179. -/
theorem cell10_arrivals :
    iter 114 2637786898 = 1 ∧ iter 179 23740082081 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2637786898 ↔ P 23740082081 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2637786898 ≠ iter k 23740082081 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2236: u = 1187 + 2236*4096 = 9159843, B = 5276069650, arrivals 153/115. -/
theorem cell11_arrivals :
    iter 153 5276069650 = 1 ∧ iter 115 47484626849 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5276069650 ↔ P 47484626849 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 152, value 2. -/
theorem cell11_meet : iter 152 5276069650 = iter 152 47484626849 := by
  decide +kernel
/-- Cell 12 at j = 2236: u = 7331 + 2236*8192 = 18324643, B = 10554994450, arrivals 135/165. -/
theorem cell12_arrivals :
    iter 135 10554994450 = 1 ∧ iter 165 94994950049 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10554994450 ↔ P 94994950049 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 164, value 2. -/
theorem cell12_meet : iter 164 10554994450 = iter 164 94994950049 := by
  decide +kernel
/-- Cell 13 at j = 2236: u = 3235 + 2236*16384 = 36637859, B = 21103406866, arrivals 174/239. -/
theorem cell13_arrivals :
    iter 174 21103406866 = 1 ∧ iter 239 189930661793 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21103406866 ↔ P 189930661793 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 21103406866 ≠ iter k 189930661793 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2236: u = 11427 + 2236*32768 = 73280675, B = 42209668882, arrivals 137/137. -/
theorem cell14_arrivals :
    iter 137 42209668882 = 1 ∧ iter 137 379887019937 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42209668882 ↔ P 379887019937 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 30, value 188022422. -/
theorem cell14_meet : iter 30 42209668882 = iter 30 379887019937 := by
  decide +kernel
/-- Cell 16 at j = 2236: u = 27811 + 2236*131072 = 293104803, B = 168828366610, arrivals 242/242. -/
theorem cell16_arrivals :
    iter 242 168828366610 = 1 ∧ iter 242 1519455299489 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168828366610 ↔ P 1519455299489 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 376021883. -/
theorem cell16_meet : iter 31 168828366610 = iter 31 1519455299489 := by
  decide +kernel
/-- Cell 17 at j = 2236: u = 224419 + 2236*262144 = 586378403, B = 337753960210, arrivals 121/140. -/
theorem cell17_arrivals :
    iter 121 337753960210 = 1 ∧ iter 140 3039785641889 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 337753960210 ↔ P 3039785641889 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 337753960210 ≠ iter k 3039785641889 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2236: u = 93347 + 2236*524288 = 1172401315, B = 675303157522, arrivals 141/244. -/
theorem cell18_arrivals :
    iter 141 675303157522 = 1 ∧ iter 244 6077728417697 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 675303157522 ↔ P 6077728417697 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 675303157522 ≠ iter k 6077728417697 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2236: u = 409824419 + 2236*452984832 = 1013283908771, B = 583651531452178, arrivals 192/268. -/
theorem cell28_arrivals :
    iter 192 583651531452178 = 1 ∧ iter 268 5252863783069601 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 583651531452178 ↔ P 5252863783069601 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 267, value 2. -/
theorem cell28_meet : iter 267 583651531452178 = iter 267 5252863783069601 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2236: [0, 1, 3, 4, 9, 10, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2575954 ≠ iter k 23183585 ∧
    iter k 5152402 ≠ iter k 46371617 ∧
    iter k 20613394 ≠ iter k 185520545 ∧
    iter k 41224978 ≠ iter k 371024801 ∧
    iter k 1319235346 ≠ iter k 11873118113 ∧
    iter k 2637786898 ≠ iter k 23740082081 ∧
    iter k 21103406866 ≠ iter k 189930661793 ∧
    iter k 337753960210 ≠ iter k 3039785641889 ∧
    iter k 675303157522 ≠ iter k 6077728417697 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2236
