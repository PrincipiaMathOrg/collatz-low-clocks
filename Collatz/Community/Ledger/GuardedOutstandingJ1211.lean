set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1211.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1211, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1211 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1211.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1211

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










/-- Cell 0 at j = 1211: u = 0 + 1211*2 = 2422, B = 1395154, arrivals 95/103. -/
theorem cell0_arrivals :
    iter 95 1395154 = 1 ∧ iter 103 12556385 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1395154 ↔ P 12556385 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 102, value 2. -/
theorem cell0_meet : iter 102 1395154 = iter 102 12556385 := by
  decide +kernel
/-- Cell 1 at j = 1211: u = 1 + 1211*4 = 4845, B = 2790802, arrivals 112/123. -/
theorem cell1_arrivals :
    iter 112 2790802 = 1 ∧ iter 123 25117217 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2790802 ↔ P 25117217 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2790802 ≠ iter k 25117217 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1211: u = 7 + 1211*8 = 9695, B = 5584402, arrivals 170/121. -/
theorem cell2_arrivals :
    iter 170 5584402 = 1 ∧ iter 121 50259617 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5584402 ↔ P 50259617 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5584402 ≠ iter k 50259617 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1211: u = 11 + 1211*16 = 19387, B = 11166994, arrivals 60/76. -/
theorem cell3_arrivals :
    iter 60 11166994 = 1 ∧ iter 76 100502945 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11166994 ↔ P 100502945 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 75, value 2. -/
theorem cell3_meet : iter 75 11166994 = iter 75 100502945 := by
  decide +kernel
/-- Cell 4 at j = 1211: u = 19 + 1211*32 = 38771, B = 22332178, arrivals 107/77. -/
theorem cell4_arrivals :
    iter 107 22332178 = 1 ∧ iter 77 200989601 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22332178 ↔ P 200989601 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 106, value 2. -/
theorem cell4_meet : iter 106 22332178 = iter 106 200989601 := by
  decide +kernel
/-- Cell 5 at j = 1211: u = 3 + 1211*64 = 77507, B = 44644114, arrivals 108/181. -/
theorem cell5_arrivals :
    iter 108 44644114 = 1 ∧ iter 181 401797025 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44644114 ↔ P 401797025 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 44644114 ≠ iter k 401797025 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1211: u = 99 + 1211*128 = 155107, B = 89341714, arrivals 98/155. -/
theorem cell6_arrivals :
    iter 98 89341714 = 1 ∧ iter 155 804075425 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89341714 ↔ P 804075425 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 89341714 ≠ iter k 804075425 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1211: u = 35 + 1211*256 = 310051, B = 178589458, arrivals 102/102. -/
theorem cell7_arrivals :
    iter 102 178589458 = 1 ∧ iter 102 1607305121 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178589458 ↔ P 1607305121 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 31, value 32218742. -/
theorem cell7_meet : iter 31 178589458 = iter 31 1607305121 := by
  decide +kernel
/-- Cell 8 at j = 1211: u = 419 + 1211*512 = 620451, B = 357379858, arrivals 100/138. -/
theorem cell8_arrivals :
    iter 100 357379858 = 1 ∧ iter 138 3216418721 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 357379858 ↔ P 3216418721 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 137, value 2. -/
theorem cell8_meet : iter 137 357379858 = iter 137 3216418721 := by
  decide +kernel
/-- Cell 9 at j = 1211: u = 675 + 1211*1024 = 1240739, B = 714665746, arrivals 101/166. -/
theorem cell9_arrivals :
    iter 101 714665746 = 1 ∧ iter 166 6431991713 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 714665746 ↔ P 6431991713 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 714665746 ≠ iter k 6431991713 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1211: u = 163 + 1211*2048 = 2480291, B = 1428647698, arrivals 113/113. -/
theorem cell10_arrivals :
    iter 113 1428647698 = 1 ∧ iter 113 12857829281 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1428647698 ↔ P 12857829281 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 40, value 1510184. -/
theorem cell10_meet : iter 40 1428647698 = iter 40 12857829281 := by
  decide +kernel
/-- Cell 11 at j = 1211: u = 1187 + 1211*4096 = 4961443, B = 2857791250, arrivals 133/133. -/
theorem cell11_arrivals :
    iter 133 2857791250 = 1 ∧ iter 133 25720121249 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2857791250 ↔ P 25720121249 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 84, value 145496. -/
theorem cell11_meet : iter 84 2857791250 = iter 84 25720121249 := by
  decide +kernel
/-- Cell 12 at j = 1211: u = 7331 + 1211*8192 = 9927843, B = 5718437650, arrivals 107/153. -/
theorem cell12_arrivals :
    iter 107 5718437650 = 1 ∧ iter 153 51465938849 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5718437650 ↔ P 51465938849 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 152, value 2. -/
theorem cell12_meet : iter 152 5718437650 = iter 152 51465938849 := by
  decide +kernel
/-- Cell 13 at j = 1211: u = 3235 + 1211*16384 = 19844259, B = 11430293266, arrivals 143/170. -/
theorem cell13_arrivals :
    iter 143 11430293266 = 1 ∧ iter 170 102872639393 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11430293266 ↔ P 102872639393 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 11430293266 ≠ iter k 102872639393 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1211: u = 11427 + 1211*32768 = 39693475, B = 22863441682, arrivals 106/255. -/
theorem cell14_arrivals :
    iter 106 22863441682 = 1 ∧ iter 255 205770975137 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22863441682 ↔ P 205770975137 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 22863441682 ≠ iter k 205770975137 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1211: u = 27811 + 1211*131072 = 158756003, B = 91443457810, arrivals 108/108. -/
theorem cell16_arrivals :
    iter 108 91443457810 = 1 ∧ iter 108 822991120289 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91443457810 ↔ P 822991120289 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 181037198. -/
theorem cell16_meet : iter 28 91443457810 = iter 28 822991120289 := by
  decide +kernel
/-- Cell 17 at j = 1211: u = 224419 + 1211*262144 = 317680803, B = 182984142610, arrivals 185/147. -/
theorem cell17_arrivals :
    iter 185 182984142610 = 1 ∧ iter 147 1646857283489 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182984142610 ↔ P 1646857283489 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 184, value 2. -/
theorem cell17_meet : iter 184 182984142610 = iter 184 1646857283489 := by
  decide +kernel
/-- Cell 18 at j = 1211: u = 93347 + 1211*524288 = 635006115, B = 365763522322, arrivals 110/251. -/
theorem cell18_arrivals :
    iter 110 365763522322 = 1 ∧ iter 251 3291871700897 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 365763522322 ↔ P 3291871700897 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 365763522322 ≠ iter k 3291871700897 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1211: u = 409824419 + 1211*452984832 = 548974455971, B = 316209286639378, arrivals 180/180. -/
theorem cell28_arrivals :
    iter 180 316209286639378 = 1 ∧ iter 180 2845883579754401 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316209286639378 ↔ P 2845883579754401 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 144, value 1316. -/
theorem cell28_meet : iter 144 316209286639378 = iter 144 2845883579754401 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1211: [1, 2, 5, 6, 9, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2790802 ≠ iter k 25117217 ∧
    iter k 5584402 ≠ iter k 50259617 ∧
    iter k 44644114 ≠ iter k 401797025 ∧
    iter k 89341714 ≠ iter k 804075425 ∧
    iter k 714665746 ≠ iter k 6431991713 ∧
    iter k 11430293266 ≠ iter k 102872639393 ∧
    iter k 22863441682 ≠ iter k 205770975137 ∧
    iter k 365763522322 ≠ iter k 3291871700897 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1211
