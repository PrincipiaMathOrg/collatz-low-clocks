set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3793.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3793, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3793 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3793.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3793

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










/-- Cell 0 at j = 3793: u = 0 + 3793*2 = 7586, B = 4369618, arrivals 138/146. -/
theorem cell0_arrivals :
    iter 138 4369618 = 1 ∧ iter 146 39326561 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4369618 ↔ P 39326561 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 145, value 2. -/
theorem cell0_meet : iter 145 4369618 = iter 145 39326561 := by
  decide +kernel
/-- Cell 1 at j = 3793: u = 1 + 3793*4 = 15173, B = 8739730, arrivals 115/115. -/
theorem cell1_arrivals :
    iter 115 8739730 = 1 ∧ iter 115 78657569 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8739730 ↔ P 78657569 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 101, value 602. -/
theorem cell1_meet : iter 101 8739730 = iter 101 78657569 := by
  decide +kernel
/-- Cell 2 at j = 3793: u = 7 + 3793*8 = 30351, B = 17482258, arrivals 121/140. -/
theorem cell2_arrivals :
    iter 121 17482258 = 1 ∧ iter 140 157340321 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17482258 ↔ P 157340321 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17482258 ≠ iter k 157340321 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3793: u = 11 + 3793*16 = 60699, B = 34962706, arrivals 117/141. -/
theorem cell3_arrivals :
    iter 117 34962706 = 1 ∧ iter 141 314664353 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34962706 ↔ P 314664353 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 140, value 2. -/
theorem cell3_meet : iter 140 34962706 = iter 140 314664353 := by
  decide +kernel
/-- Cell 4 at j = 3793: u = 19 + 3793*32 = 121395, B = 69923602, arrivals 118/104. -/
theorem cell4_arrivals :
    iter 118 69923602 = 1 ∧ iter 104 629312417 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69923602 ↔ P 629312417 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 117, value 2. -/
theorem cell4_meet : iter 117 69923602 = iter 117 629312417 := by
  decide +kernel
/-- Cell 5 at j = 3793: u = 3 + 3793*64 = 242755, B = 139826962, arrivals 119/143. -/
theorem cell5_arrivals :
    iter 119 139826962 = 1 ∧ iter 143 1258442657 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139826962 ↔ P 1258442657 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 142, value 2. -/
theorem cell5_meet : iter 142 139826962 = iter 142 1258442657 := by
  decide +kernel
/-- Cell 6 at j = 3793: u = 99 + 3793*128 = 485603, B = 279707410, arrivals 220/125. -/
theorem cell6_arrivals :
    iter 220 279707410 = 1 ∧ iter 125 2517366689 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279707410 ↔ P 2517366689 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 279707410 ≠ iter k 2517366689 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3793: u = 35 + 3793*256 = 971043, B = 559320850, arrivals 191/191. -/
theorem cell7_arrivals :
    iter 191 559320850 = 1 ∧ iter 191 5033887649 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 559320850 ↔ P 5033887649 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 83992862. -/
theorem cell7_meet : iter 17 559320850 = iter 17 5033887649 := by
  decide +kernel
/-- Cell 8 at j = 3793: u = 419 + 3793*512 = 1942435, B = 1118842642, arrivals 211/146. -/
theorem cell8_arrivals :
    iter 211 1118842642 = 1 ∧ iter 146 10069583777 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1118842642 ↔ P 10069583777 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1118842642 ≠ iter k 10069583777 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3793: u = 675 + 3793*1024 = 3884707, B = 2237591314, arrivals 109/109. -/
theorem cell9_arrivals :
    iter 109 2237591314 = 1 ∧ iter 109 20138321825 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2237591314 ↔ P 20138321825 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 41, value 1182647. -/
theorem cell9_meet : iter 41 2237591314 = iter 41 20138321825 := by
  decide +kernel
/-- Cell 10 at j = 3793: u = 163 + 3793*2048 = 7768227, B = 4474498834, arrivals 194/140. -/
theorem cell10_arrivals :
    iter 194 4474498834 = 1 ∧ iter 140 40270489505 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4474498834 ↔ P 40270489505 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 193, value 2. -/
theorem cell10_meet : iter 193 4474498834 = iter 193 40270489505 := by
  decide +kernel
/-- Cell 11 at j = 3793: u = 1187 + 3793*4096 = 15537315, B = 8949493522, arrivals 206/149. -/
theorem cell11_arrivals :
    iter 206 8949493522 = 1 ∧ iter 149 80545441697 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8949493522 ↔ P 80545441697 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8949493522 ≠ iter k 80545441697 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3793: u = 7331 + 3793*8192 = 31079587, B = 17901842194, arrivals 169/310. -/
theorem cell12_arrivals :
    iter 169 17901842194 = 1 ∧ iter 310 161116579745 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17901842194 ↔ P 161116579745 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17901842194 ≠ iter k 161116579745 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3793: u = 3235 + 3793*16384 = 62147747, B = 35797102354, arrivals 143/127. -/
theorem cell13_arrivals :
    iter 143 35797102354 = 1 ∧ iter 127 322173921185 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35797102354 ↔ P 322173921185 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 142, value 2. -/
theorem cell13_meet : iter 142 35797102354 = iter 142 322173921185 := by
  decide +kernel
/-- Cell 14 at j = 3793: u = 11427 + 3793*32768 = 124300451, B = 71597059858, arrivals 152/209. -/
theorem cell14_arrivals :
    iter 152 71597059858 = 1 ∧ iter 209 644373538721 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71597059858 ↔ P 644373538721 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 71597059858 ≠ iter k 644373538721 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3793: u = 27811 + 3793*131072 = 497183907, B = 286377930514, arrivals 154/211. -/
theorem cell16_arrivals :
    iter 154 286377930514 = 1 ∧ iter 211 2577401374625 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286377930514 ↔ P 2577401374625 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 286377930514 ≠ iter k 2577401374625 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3793: u = 224419 + 3793*262144 = 994536611, B = 572853088018, arrivals 117/193. -/
theorem cell17_arrivals :
    iter 117 572853088018 = 1 ∧ iter 193 5155677792161 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 572853088018 ↔ P 5155677792161 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 192, value 2. -/
theorem cell17_meet : iter 192 572853088018 = iter 192 5155677792161 := by
  decide +kernel
/-- Cell 18 at j = 3793: u = 93347 + 3793*524288 = 1988717731, B = 1145501413138, arrivals 132/251. -/
theorem cell18_arrivals :
    iter 132 1145501413138 = 1 ∧ iter 251 10309512718241 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1145501413138 ↔ P 10309512718241 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1145501413138 ≠ iter k 10309512718241 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3793: u = 409824419 + 3793*452984832 = 1718581292195, B = 989902824304402, arrivals 218/237. -/
theorem cell28_arrivals :
    iter 218 989902824304402 = 1 ∧ iter 237 8909125418739617 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 989902824304402 ↔ P 8909125418739617 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 989902824304402 ≠ iter k 8909125418739617 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3793: [2, 6, 8, 11, 12, 14, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17482258 ≠ iter k 157340321 ∧
    iter k 279707410 ≠ iter k 2517366689 ∧
    iter k 1118842642 ≠ iter k 10069583777 ∧
    iter k 8949493522 ≠ iter k 80545441697 ∧
    iter k 17901842194 ≠ iter k 161116579745 ∧
    iter k 71597059858 ≠ iter k 644373538721 ∧
    iter k 286377930514 ≠ iter k 2577401374625 ∧
    iter k 1145501413138 ≠ iter k 10309512718241 ∧
    iter k 989902824304402 ≠ iter k 8909125418739617 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3793
