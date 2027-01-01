set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 551.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 551, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 551 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 551.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ551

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










/-- Cell 0 at j = 551: u = 0 + 551*2 = 1102, B = 634834, arrivals 102/113. -/
theorem cell0_arrivals :
    iter 102 634834 = 1 ∧ iter 113 5713505 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 634834 ↔ P 5713505 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 634834 ≠ iter k 5713505 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 551: u = 1 + 551*4 = 2205, B = 1270162, arrivals 84/179. -/
theorem cell1_arrivals :
    iter 84 1270162 = 1 ∧ iter 179 11431457 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1270162 ↔ P 11431457 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1270162 ≠ iter k 11431457 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 551: u = 7 + 551*8 = 4415, B = 2543122, arrivals 88/104. -/
theorem cell2_arrivals :
    iter 88 2543122 = 1 ∧ iter 104 22888097 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2543122 ↔ P 22888097 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 103, value 2. -/
theorem cell2_meet : iter 103 2543122 = iter 103 22888097 := by
  decide +kernel
/-- Cell 3 at j = 551: u = 11 + 551*16 = 8827, B = 5084434, arrivals 105/162. -/
theorem cell3_arrivals :
    iter 105 5084434 = 1 ∧ iter 162 45759905 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5084434 ↔ P 45759905 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5084434 ≠ iter k 45759905 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 551: u = 19 + 551*32 = 17651, B = 10167058, arrivals 144/144. -/
theorem cell4_arrivals :
    iter 144 10167058 = 1 ∧ iter 144 91503521 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10167058 ↔ P 91503521 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 116, value 1262. -/
theorem cell4_meet : iter 116 10167058 = iter 116 91503521 := by
  decide +kernel
/-- Cell 5 at j = 551: u = 3 + 551*64 = 35267, B = 20313874, arrivals 156/99. -/
theorem cell5_arrivals :
    iter 156 20313874 = 1 ∧ iter 99 182824865 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20313874 ↔ P 182824865 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 20313874 ≠ iter k 182824865 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 551: u = 99 + 551*128 = 70627, B = 40681234, arrivals 127/108. -/
theorem cell6_arrivals :
    iter 127 40681234 = 1 ∧ iter 108 366131105 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40681234 ↔ P 366131105 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 40681234 ≠ iter k 366131105 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 551: u = 35 + 551*256 = 141091, B = 81268498, arrivals 109/93. -/
theorem cell7_arrivals :
    iter 109 81268498 = 1 ∧ iter 93 731416481 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81268498 ↔ P 731416481 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 108, value 2. -/
theorem cell7_meet : iter 108 81268498 = iter 108 731416481 := by
  decide +kernel
/-- Cell 8 at j = 551: u = 419 + 551*512 = 282531, B = 162737938, arrivals 64/167. -/
theorem cell8_arrivals :
    iter 64 162737938 = 1 ∧ iter 167 1464641441 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162737938 ↔ P 1464641441 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 162737938 ≠ iter k 1464641441 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 551: u = 675 + 551*1024 = 564899, B = 325381906, arrivals 111/168. -/
theorem cell9_arrivals :
    iter 111 325381906 = 1 ∧ iter 168 2928437153 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 325381906 ↔ P 2928437153 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 325381906 ≠ iter k 2928437153 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 551: u = 163 + 551*2048 = 1128611, B = 650080018, arrivals 188/150. -/
theorem cell10_arrivals :
    iter 188 650080018 = 1 ∧ iter 150 5850720161 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 650080018 ↔ P 5850720161 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 187, value 2. -/
theorem cell10_meet : iter 187 650080018 = iter 187 5850720161 := by
  decide +kernel
/-- Cell 11 at j = 551: u = 1187 + 551*4096 = 2258083, B = 1300655890, arrivals 105/105. -/
theorem cell11_arrivals :
    iter 105 1300655890 = 1 ∧ iter 105 11705903009 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1300655890 ↔ P 11705903009 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 34, value 9776963. -/
theorem cell11_meet : iter 34 1300655890 = iter 34 11705903009 := by
  decide +kernel
/-- Cell 12 at j = 551: u = 7331 + 551*8192 = 4521123, B = 2604166930, arrivals 98/144. -/
theorem cell12_arrivals :
    iter 98 2604166930 = 1 ∧ iter 144 23437502369 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2604166930 ↔ P 23437502369 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 143, value 2. -/
theorem cell12_meet : iter 143 2604166930 = iter 143 23437502369 := by
  decide +kernel
/-- Cell 13 at j = 551: u = 3235 + 551*16384 = 9030819, B = 5201751826, arrivals 153/237. -/
theorem cell13_arrivals :
    iter 153 5201751826 = 1 ∧ iter 237 46815766433 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5201751826 ↔ P 46815766433 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 236, value 2. -/
theorem cell13_meet : iter 236 5201751826 = iter 236 46815766433 := by
  decide +kernel
/-- Cell 14 at j = 551: u = 11427 + 551*32768 = 18066595, B = 10406358802, arrivals 276/181. -/
theorem cell14_arrivals :
    iter 276 10406358802 = 1 ∧ iter 181 93657229217 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10406358802 ↔ P 93657229217 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 10406358802 ≠ iter k 93657229217 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 551: u = 27811 + 551*131072 = 72248483, B = 41615126290, arrivals 194/194. -/
theorem cell16_arrivals :
    iter 194 41615126290 = 1 ∧ iter 194 374536136609 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41615126290 ↔ P 374536136609 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 61791347. -/
theorem cell16_meet : iter 30 41615126290 = iter 30 374536136609 := by
  decide +kernel
/-- Cell 17 at j = 551: u = 224419 + 551*262144 = 144665763, B = 83327479570, arrivals 176/157. -/
theorem cell17_arrivals :
    iter 176 83327479570 = 1 ∧ iter 157 749947316129 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83327479570 ↔ P 749947316129 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 83327479570 ≠ iter k 749947316129 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 551: u = 93347 + 551*524288 = 288976035, B = 166450196242, arrivals 120/142. -/
theorem cell18_arrivals :
    iter 120 166450196242 = 1 ∧ iter 142 1498051766177 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166450196242 ↔ P 1498051766177 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 141, value 2. -/
theorem cell18_meet : iter 141 166450196242 = iter 141 1498051766177 := by
  decide +kernel
/-- Cell 28 at j = 551: u = 409824419 + 551*452984832 = 250004466851, B = 144002572906258, arrivals 166/228. -/
theorem cell28_arrivals :
    iter 166 144002572906258 = 1 ∧ iter 228 1296023156156321 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144002572906258 ↔ P 1296023156156321 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 227, value 2. -/
theorem cell28_meet : iter 227 144002572906258 = iter 227 1296023156156321 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 551: [0, 1, 3, 5, 6, 8, 9, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 634834 ≠ iter k 5713505 ∧
    iter k 1270162 ≠ iter k 11431457 ∧
    iter k 5084434 ≠ iter k 45759905 ∧
    iter k 20313874 ≠ iter k 182824865 ∧
    iter k 40681234 ≠ iter k 366131105 ∧
    iter k 162737938 ≠ iter k 1464641441 ∧
    iter k 325381906 ≠ iter k 2928437153 ∧
    iter k 10406358802 ≠ iter k 93657229217 ∧
    iter k 83327479570 ≠ iter k 749947316129 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ551
