set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4179.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4179, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4179 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4179.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4179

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










/-- Cell 0 at j = 4179: u = 0 + 4179*2 = 8358, B = 4814290, arrivals 81/81. -/
theorem cell0_arrivals :
    iter 81 4814290 = 1 ∧ iter 81 43328609 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4814290 ↔ P 43328609 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 35, value 6032. -/
theorem cell0_meet : iter 35 4814290 = iter 35 43328609 := by
  decide +kernel
/-- Cell 1 at j = 4179: u = 1 + 4179*4 = 16717, B = 9629074, arrivals 66/182. -/
theorem cell1_arrivals :
    iter 66 9629074 = 1 ∧ iter 182 86661665 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9629074 ↔ P 86661665 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 181, value 2. -/
theorem cell1_meet : iter 181 9629074 = iter 181 86661665 := by
  decide +kernel
/-- Cell 2 at j = 4179: u = 7 + 4179*8 = 33439, B = 19260946, arrivals 72/167. -/
theorem cell2_arrivals :
    iter 72 19260946 = 1 ∧ iter 167 173348513 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19260946 ↔ P 173348513 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 19260946 ≠ iter k 173348513 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4179: u = 11 + 4179*16 = 66875, B = 38520082, arrivals 73/68. -/
theorem cell3_arrivals :
    iter 73 38520082 = 1 ∧ iter 68 346680737 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38520082 ↔ P 346680737 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 38520082 ≠ iter k 346680737 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4179: u = 19 + 4179*32 = 133747, B = 77038354, arrivals 69/69. -/
theorem cell4_arrivals :
    iter 69 77038354 = 1 ∧ iter 69 693345185 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77038354 ↔ P 693345185 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 33, value 3474560. -/
theorem cell4_meet : iter 33 77038354 = iter 33 693345185 := by
  decide +kernel
/-- Cell 5 at j = 4179: u = 3 + 4179*64 = 267459, B = 154056466, arrivals 178/178. -/
theorem cell5_arrivals :
    iter 178 154056466 = 1 ∧ iter 178 1386508193 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154056466 ↔ P 1386508193 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 172, value 20. -/
theorem cell5_meet : iter 172 154056466 = iter 172 1386508193 := by
  decide +kernel
/-- Cell 6 at j = 4179: u = 99 + 4179*128 = 535011, B = 308166418, arrivals 160/160. -/
theorem cell6_arrivals :
    iter 160 308166418 = 1 ∧ iter 160 2773497761 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308166418 ↔ P 2773497761 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 45, value 7421078. -/
theorem cell6_meet : iter 45 308166418 = iter 45 2773497761 := by
  decide +kernel
/-- Cell 7 at j = 4179: u = 35 + 4179*256 = 1069859, B = 616238866, arrivals 180/180. -/
theorem cell7_arrivals :
    iter 180 616238866 = 1 ∧ iter 180 5546149793 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 616238866 ↔ P 5546149793 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 208215461. -/
theorem cell7_meet : iter 19 616238866 = iter 19 5546149793 := by
  decide +kernel
/-- Cell 8 at j = 4179: u = 419 + 4179*512 = 2140067, B = 1232678674, arrivals 173/200. -/
theorem cell8_arrivals :
    iter 173 1232678674 = 1 ∧ iter 200 11094108065 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1232678674 ↔ P 11094108065 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1232678674 ≠ iter k 11094108065 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4179: u = 675 + 4179*1024 = 4279971, B = 2465263378, arrivals 79/201. -/
theorem cell9_arrivals :
    iter 79 2465263378 = 1 ∧ iter 201 22187370401 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2465263378 ↔ P 22187370401 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 200, value 2. -/
theorem cell9_meet : iter 200 2465263378 = iter 200 22187370401 := by
  decide +kernel
/-- Cell 10 at j = 4179: u = 163 + 4179*2048 = 8558755, B = 4929842962, arrivals 164/164. -/
theorem cell10_arrivals :
    iter 164 4929842962 = 1 ∧ iter 164 44368586657 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4929842962 ↔ P 44368586657 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 98, value 47. -/
theorem cell10_meet : iter 98 4929842962 = iter 98 44368586657 := by
  decide +kernel
/-- Cell 11 at j = 4179: u = 1187 + 4179*4096 = 17118371, B = 9860181778, arrivals 138/184. -/
theorem cell11_arrivals :
    iter 138 9860181778 = 1 ∧ iter 184 88741636001 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9860181778 ↔ P 88741636001 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 183, value 2. -/
theorem cell11_meet : iter 183 9860181778 = iter 183 88741636001 := by
  decide +kernel
/-- Cell 12 at j = 4179: u = 7331 + 4179*8192 = 34241699, B = 19723218706, arrivals 231/185. -/
theorem cell12_arrivals :
    iter 231 19723218706 = 1 ∧ iter 185 177508968353 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19723218706 ↔ P 177508968353 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 230, value 2. -/
theorem cell12_meet : iter 230 19723218706 = iter 230 177508968353 := by
  decide +kernel
/-- Cell 13 at j = 4179: u = 3235 + 4179*16384 = 68471971, B = 39439855378, arrivals 186/148. -/
theorem cell13_arrivals :
    iter 186 39439855378 = 1 ∧ iter 148 354958698401 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39439855378 ↔ P 354958698401 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 185, value 2. -/
theorem cell13_meet : iter 185 39439855378 = iter 185 354958698401 := by
  decide +kernel
/-- Cell 14 at j = 4179: u = 11427 + 4179*32768 = 136948899, B = 78882565906, arrivals 141/195. -/
theorem cell14_arrivals :
    iter 141 78882565906 = 1 ∧ iter 195 709943093153 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78882565906 ↔ P 709943093153 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 194, value 2. -/
theorem cell14_meet : iter 194 78882565906 = iter 194 709943093153 := by
  decide +kernel
/-- Cell 16 at j = 4179: u = 27811 + 4179*131072 = 547777699, B = 315519954706, arrivals 189/189. -/
theorem cell16_arrivals :
    iter 189 315519954706 = 1 ∧ iter 189 2839679592353 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315519954706 ↔ P 2839679592353 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 1405479539. -/
theorem cell16_meet : iter 30 315519954706 = iter 30 2839679592353 := by
  decide +kernel
/-- Cell 17 at j = 4179: u = 224419 + 4179*262144 = 1095724195, B = 631137136402, arrivals 171/198. -/
theorem cell17_arrivals :
    iter 171 631137136402 = 1 ∧ iter 198 5680234227617 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 631137136402 ↔ P 5680234227617 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 631137136402 ≠ iter k 5680234227617 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4179: u = 93347 + 4179*524288 = 2191092899, B = 1262069509906, arrivals 83/199. -/
theorem cell18_arrivals :
    iter 83 1262069509906 = 1 ∧ iter 199 11358625589153 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1262069509906 ↔ P 11358625589153 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 198, value 2. -/
theorem cell18_meet : iter 198 1262069509906 = iter 198 11358625589153 := by
  decide +kernel
/-- Cell 28 at j = 4179: u = 409824419 + 4179*452984832 = 1893433437347, B = 1090617659911954, arrivals 242/204. -/
theorem cell28_arrivals :
    iter 242 1090617659911954 = 1 ∧ iter 204 9815558939207585 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1090617659911954 ↔ P 9815558939207585 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 241, value 2. -/
theorem cell28_meet : iter 241 1090617659911954 = iter 241 9815558939207585 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 4179: [2, 3, 8, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 19260946 ≠ iter k 173348513 ∧
    iter k 38520082 ≠ iter k 346680737 ∧
    iter k 1232678674 ≠ iter k 11094108065 ∧
    iter k 631137136402 ≠ iter k 5680234227617 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ4179
