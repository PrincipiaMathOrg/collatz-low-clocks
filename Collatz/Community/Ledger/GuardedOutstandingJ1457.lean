set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1457.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1457, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1457 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1457.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1457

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










/-- Cell 0 at j = 1457: u = 0 + 1457*2 = 2914, B = 1678546, arrivals 162/143. -/
theorem cell0_arrivals :
    iter 162 1678546 = 1 ∧ iter 143 15106913 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1678546 ↔ P 15106913 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1678546 ≠ iter k 15106913 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1457: u = 1 + 1457*4 = 5829, B = 3357586, arrivals 79/79. -/
theorem cell1_arrivals :
    iter 79 3357586 = 1 ∧ iter 79 30218273 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3357586 ↔ P 30218273 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 64, value 38. -/
theorem cell1_meet : iter 64 3357586 = iter 64 30218273 := by
  decide +kernel
/-- Cell 2 at j = 1457: u = 7 + 1457*8 = 11663, B = 6717970, arrivals 137/110. -/
theorem cell2_arrivals :
    iter 137 6717970 = 1 ∧ iter 110 60461729 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6717970 ↔ P 60461729 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6717970 ≠ iter k 60461729 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1457: u = 11 + 1457*16 = 23323, B = 13434130, arrivals 108/160. -/
theorem cell3_arrivals :
    iter 108 13434130 = 1 ∧ iter 160 120907169 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13434130 ↔ P 120907169 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 159, value 2. -/
theorem cell3_meet : iter 159 13434130 = iter 159 120907169 := by
  decide +kernel
/-- Cell 4 at j = 1457: u = 19 + 1457*32 = 46643, B = 26866450, arrivals 147/147. -/
theorem cell4_arrivals :
    iter 147 26866450 = 1 ∧ iter 147 241798049 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26866450 ↔ P 241798049 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 102, value 2774. -/
theorem cell4_meet : iter 102 26866450 = iter 102 241798049 := by
  decide +kernel
/-- Cell 5 at j = 1457: u = 3 + 1457*64 = 93251, B = 53712658, arrivals 83/83. -/
theorem cell5_arrivals :
    iter 83 53712658 = 1 ∧ iter 83 483413921 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53712658 ↔ P 483413921 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 6805685. -/
theorem cell5_meet : iter 22 53712658 = iter 22 483413921 := by
  decide +kernel
/-- Cell 6 at j = 1457: u = 99 + 1457*128 = 186595, B = 107478802, arrivals 111/168. -/
theorem cell6_arrivals :
    iter 111 107478802 = 1 ∧ iter 168 967309217 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107478802 ↔ P 967309217 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 107478802 ≠ iter k 967309217 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1457: u = 35 + 1457*256 = 373027, B = 214863634, arrivals 142/142. -/
theorem cell7_arrivals :
    iter 142 214863634 = 1 ∧ iter 142 1933772705 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214863634 ↔ P 1933772705 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 32265938. -/
theorem cell7_meet : iter 17 214863634 = iter 17 1933772705 := by
  decide +kernel
/-- Cell 8 at j = 1457: u = 419 + 1457*512 = 746403, B = 429928210, arrivals 143/143. -/
theorem cell8_arrivals :
    iter 143 429928210 = 1 ∧ iter 143 3869353889 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 429928210 ↔ P 3869353889 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 36316154. -/
theorem cell8_meet : iter 21 429928210 = iter 21 3869353889 := by
  decide +kernel
/-- Cell 9 at j = 1457: u = 675 + 1457*1024 = 1492643, B = 859762450, arrivals 114/114. -/
theorem cell9_arrivals :
    iter 114 859762450 = 1 ∧ iter 114 7737862049 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 859762450 ↔ P 7737862049 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 36312185. -/
theorem cell9_meet : iter 22 859762450 = iter 22 7737862049 := by
  decide +kernel
/-- Cell 10 at j = 1457: u = 163 + 1457*2048 = 2984099, B = 1718841106, arrivals 172/172. -/
theorem cell10_arrivals :
    iter 172 1718841106 = 1 ∧ iter 172 15469569953 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1718841106 ↔ P 15469569953 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 43, value 2044055. -/
theorem cell10_meet : iter 43 1718841106 = iter 43 15469569953 := by
  decide +kernel
/-- Cell 11 at j = 1457: u = 1187 + 1457*4096 = 5969059, B = 3438178066, arrivals 135/154. -/
theorem cell11_arrivals :
    iter 135 3438178066 = 1 ∧ iter 154 30943602593 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3438178066 ↔ P 30943602593 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3438178066 ≠ iter k 30943602593 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1457: u = 7331 + 1457*8192 = 11943075, B = 6879211282, arrivals 120/174. -/
theorem cell12_arrivals :
    iter 120 6879211282 = 1 ∧ iter 174 61912901537 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6879211282 ↔ P 61912901537 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 173, value 2. -/
theorem cell12_meet : iter 173 6879211282 = iter 173 61912901537 := by
  decide +kernel
/-- Cell 13 at j = 1457: u = 3235 + 1457*16384 = 23874723, B = 13751840530, arrivals 156/194. -/
theorem cell13_arrivals :
    iter 156 13751840530 = 1 ∧ iter 194 123766564769 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13751840530 ↔ P 123766564769 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 193, value 2. -/
theorem cell13_meet : iter 193 13751840530 = iter 193 123766564769 := by
  decide +kernel
/-- Cell 14 at j = 1457: u = 11427 + 1457*32768 = 47754403, B = 27506536210, arrivals 157/149. -/
theorem cell14_arrivals :
    iter 157 27506536210 = 1 ∧ iter 149 247558825889 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27506536210 ↔ P 247558825889 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 156, value 2. -/
theorem cell14_meet : iter 156 27506536210 = iter 156 247558825889 := by
  decide +kernel
/-- Cell 16 at j = 1457: u = 27811 + 1457*131072 = 190999715, B = 110015835922, arrivals 113/243. -/
theorem cell16_arrivals :
    iter 113 110015835922 = 1 ∧ iter 243 990142523297 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110015835922 ↔ P 990142523297 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 242, value 2. -/
theorem cell16_meet : iter 242 110015835922 = iter 242 990142523297 := by
  decide +kernel
/-- Cell 17 at j = 1457: u = 224419 + 1457*262144 = 382168227, B = 220128898834, arrivals 198/198. -/
theorem cell17_arrivals :
    iter 198 220128898834 = 1 ∧ iter 198 1981160089505 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220128898834 ↔ P 1981160089505 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 41, value 12927323. -/
theorem cell17_meet : iter 41 220128898834 = iter 41 1981160089505 := by
  decide +kernel
/-- Cell 18 at j = 1457: u = 93347 + 1457*524288 = 763980963, B = 440053034770, arrivals 161/199. -/
theorem cell18_arrivals :
    iter 161 440053034770 = 1 ∧ iter 199 3960477312929 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 440053034770 ↔ P 3960477312929 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 198, value 2. -/
theorem cell18_meet : iter 198 440053034770 = iter 198 3960477312929 := by
  decide +kernel
/-- Cell 28 at j = 1457: u = 409824419 + 1457*452984832 = 660408724643, B = 380395425394450, arrivals 204/204. -/
theorem cell28_arrivals :
    iter 204 380395425394450 = 1 ∧ iter 204 3423558828550049 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 380395425394450 ↔ P 3423558828550049 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 81, value 7871357. -/
theorem cell28_meet : iter 81 380395425394450 = iter 81 3423558828550049 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1457: [0, 2, 6, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1678546 ≠ iter k 15106913 ∧
    iter k 6717970 ≠ iter k 60461729 ∧
    iter k 107478802 ≠ iter k 967309217 ∧
    iter k 3438178066 ≠ iter k 30943602593 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell6_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ1457
