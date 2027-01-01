set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3106.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3106, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3106 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3106.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3106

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










/-- Cell 0 at j = 3106: u = 0 + 3106*2 = 6212, B = 3578194, arrivals 179/171. -/
theorem cell0_arrivals :
    iter 179 3578194 = 1 ∧ iter 171 32203745 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3578194 ↔ P 32203745 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 178, value 2. -/
theorem cell0_meet : iter 178 3578194 = iter 178 32203745 := by
  decide +kernel
/-- Cell 1 at j = 3106: u = 1 + 3106*4 = 12425, B = 7156882, arrivals 69/180. -/
theorem cell1_arrivals :
    iter 69 7156882 = 1 ∧ iter 180 64411937 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7156882 ↔ P 64411937 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7156882 ≠ iter k 64411937 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3106: u = 7 + 3106*8 = 24855, B = 14316562, arrivals 127/181. -/
theorem cell2_arrivals :
    iter 127 14316562 = 1 ∧ iter 181 128849057 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14316562 ↔ P 128849057 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 180, value 2. -/
theorem cell2_meet : iter 180 14316562 = iter 180 128849057 := by
  decide +kernel
/-- Cell 3 at j = 3106: u = 11 + 3106*16 = 49707, B = 28631314, arrivals 98/128. -/
theorem cell3_arrivals :
    iter 98 28631314 = 1 ∧ iter 128 257681825 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28631314 ↔ P 257681825 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 127, value 2. -/
theorem cell3_meet : iter 127 28631314 = iter 127 257681825 := by
  decide +kernel
/-- Cell 4 at j = 3106: u = 19 + 3106*32 = 99411, B = 57260818, arrivals 72/102. -/
theorem cell4_arrivals :
    iter 72 57260818 = 1 ∧ iter 102 515347361 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57260818 ↔ P 515347361 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 101, value 2. -/
theorem cell4_meet : iter 101 57260818 = iter 101 515347361 := by
  decide +kernel
/-- Cell 5 at j = 3106: u = 3 + 3106*64 = 198787, B = 114501394, arrivals 149/149. -/
theorem cell5_arrivals :
    iter 149 114501394 = 1 ∧ iter 149 1030512545 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114501394 ↔ P 1030512545 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 54, value 16157. -/
theorem cell5_meet : iter 54 114501394 = iter 54 1030512545 := by
  decide +kernel
/-- Cell 6 at j = 3106: u = 99 + 3106*128 = 397667, B = 229056274, arrivals 177/150. -/
theorem cell6_arrivals :
    iter 177 229056274 = 1 ∧ iter 150 2061506465 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229056274 ↔ P 2061506465 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 229056274 ≠ iter k 2061506465 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3106: u = 35 + 3106*256 = 795171, B = 458018578, arrivals 124/186. -/
theorem cell7_arrivals :
    iter 124 458018578 = 1 ∧ iter 186 4122167201 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 458018578 ↔ P 4122167201 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 185, value 2. -/
theorem cell7_meet : iter 185 458018578 = iter 185 4122167201 := by
  decide +kernel
/-- Cell 8 at j = 3106: u = 419 + 3106*512 = 1590691, B = 916238098, arrivals 152/179. -/
theorem cell8_arrivals :
    iter 152 916238098 = 1 ∧ iter 179 8246142881 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 916238098 ↔ P 8246142881 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 916238098 ≠ iter k 8246142881 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3106: u = 675 + 3106*1024 = 3181219, B = 1832382226, arrivals 180/153. -/
theorem cell9_arrivals :
    iter 180 1832382226 = 1 ∧ iter 153 16491440033 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1832382226 ↔ P 16491440033 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1832382226 ≠ iter k 16491440033 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3106: u = 163 + 3106*2048 = 6361251, B = 3664080658, arrivals 78/189. -/
theorem cell10_arrivals :
    iter 78 3664080658 = 1 ∧ iter 189 32976725921 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3664080658 ↔ P 32976725921 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3664080658 ≠ iter k 32976725921 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3106: u = 1187 + 3106*4096 = 12723363, B = 7328657170, arrivals 109/109. -/
theorem cell11_arrivals :
    iter 109 7328657170 = 1 ∧ iter 109 65957914529 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7328657170 ↔ P 65957914529 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 52, value 1378784. -/
theorem cell11_meet : iter 52 7328657170 = iter 52 65957914529 := by
  decide +kernel
/-- Cell 12 at j = 3106: u = 7331 + 3106*8192 = 25451683, B = 14660169490, arrivals 191/202. -/
theorem cell12_arrivals :
    iter 191 14660169490 = 1 ∧ iter 202 131941525409 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14660169490 ↔ P 131941525409 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14660169490 ≠ iter k 131941525409 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3106: u = 3235 + 3106*16384 = 50891939, B = 29313756946, arrivals 127/127. -/
theorem cell13_arrivals :
    iter 127 29313756946 = 1 ∧ iter 127 263823812513 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29313756946 ↔ P 263823812513 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 56, value 27919532. -/
theorem cell13_meet : iter 56 29313756946 = iter 56 263823812513 := by
  decide +kernel
/-- Cell 14 at j = 3106: u = 11427 + 3106*32768 = 101788835, B = 58630369042, arrivals 193/112. -/
theorem cell14_arrivals :
    iter 193 58630369042 = 1 ∧ iter 112 527673321377 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58630369042 ↔ P 527673321377 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 58630369042 ≠ iter k 527673321377 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3106: u = 27811 + 3106*131072 = 407137443, B = 234511167250, arrivals 206/271. -/
theorem cell16_arrivals :
    iter 206 234511167250 = 1 ∧ iter 271 2110600505249 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234511167250 ↔ P 2110600505249 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 234511167250 ≠ iter k 2110600505249 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3106: u = 224419 + 3106*262144 = 814443683, B = 469119561490, arrivals 161/188. -/
theorem cell17_arrivals :
    iter 161 469119561490 = 1 ∧ iter 188 4222076053409 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 469119561490 ↔ P 4222076053409 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 469119561490 ≠ iter k 4222076053409 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3106: u = 93347 + 3106*524288 = 1628531875, B = 938034360082, arrivals 132/132. -/
theorem cell18_arrivals :
    iter 132 938034360082 = 1 ∧ iter 132 8442309240737 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 938034360082 ↔ P 8442309240737 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 61, value 83758070. -/
theorem cell18_meet : iter 61 938034360082 = iter 61 8442309240737 := by
  decide +kernel
/-- Cell 28 at j = 3106: u = 409824419 + 3106*452984832 = 1407380712611, B = 810651290464018, arrivals 232/186. -/
theorem cell28_arrivals :
    iter 232 810651290464018 = 1 ∧ iter 186 7295861614176161 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 810651290464018 ↔ P 7295861614176161 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 231, value 2. -/
theorem cell28_meet : iter 231 810651290464018 = iter 231 7295861614176161 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3106: [1, 6, 8, 9, 10, 12, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7156882 ≠ iter k 64411937 ∧
    iter k 229056274 ≠ iter k 2061506465 ∧
    iter k 916238098 ≠ iter k 8246142881 ∧
    iter k 1832382226 ≠ iter k 16491440033 ∧
    iter k 3664080658 ≠ iter k 32976725921 ∧
    iter k 14660169490 ≠ iter k 131941525409 ∧
    iter k 58630369042 ≠ iter k 527673321377 ∧
    iter k 234511167250 ≠ iter k 2110600505249 ∧
    iter k 469119561490 ≠ iter k 4222076053409 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3106
