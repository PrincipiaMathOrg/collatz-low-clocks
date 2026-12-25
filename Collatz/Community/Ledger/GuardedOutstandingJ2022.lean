set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2022.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2022, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2022 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2022.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2022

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










/-- Cell 0 at j = 2022: u = 0 + 2022*2 = 4044, B = 2329426, arrivals 118/88. -/
theorem cell0_arrivals :
    iter 118 2329426 = 1 ∧ iter 88 20964833 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2329426 ↔ P 20964833 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 117, value 2. -/
theorem cell0_meet : iter 117 2329426 = iter 117 20964833 := by
  decide +kernel
/-- Cell 1 at j = 2022: u = 1 + 2022*4 = 8089, B = 4659346, arrivals 100/119. -/
theorem cell1_arrivals :
    iter 100 4659346 = 1 ∧ iter 119 41934113 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4659346 ↔ P 41934113 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4659346 ≠ iter k 41934113 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2022: u = 7 + 2022*8 = 16183, B = 9321490, arrivals 193/231. -/
theorem cell2_arrivals :
    iter 193 9321490 = 1 ∧ iter 231 83893409 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9321490 ↔ P 83893409 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 230, value 2. -/
theorem cell2_meet : iter 230 9321490 = iter 230 83893409 := by
  decide +kernel
/-- Cell 3 at j = 2022: u = 11 + 2022*16 = 32363, B = 18641170, arrivals 140/213. -/
theorem cell3_arrivals :
    iter 140 18641170 = 1 ∧ iter 213 167770529 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18641170 ↔ P 167770529 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18641170 ≠ iter k 167770529 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2022: u = 19 + 2022*32 = 64723, B = 37280530, arrivals 195/122. -/
theorem cell4_arrivals :
    iter 195 37280530 = 1 ∧ iter 122 335524769 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37280530 ↔ P 335524769 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 37280530 ≠ iter k 335524769 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2022: u = 3 + 2022*64 = 129411, B = 74540818, arrivals 93/93. -/
theorem cell5_arrivals :
    iter 93 74540818 = 1 ∧ iter 93 670867361 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74540818 ↔ P 670867361 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 4197656. -/
theorem cell5_meet : iter 20 74540818 = iter 20 670867361 := by
  decide +kernel
/-- Cell 6 at j = 2022: u = 99 + 2022*128 = 258915, B = 149135122, arrivals 94/197. -/
theorem cell6_arrivals :
    iter 94 149135122 = 1 ∧ iter 197 1342216097 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149135122 ↔ P 1342216097 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 149135122 ≠ iter k 1342216097 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2022: u = 35 + 2022*256 = 517667, B = 298176274, arrivals 125/125. -/
theorem cell7_arrivals :
    iter 125 298176274 = 1 ∧ iter 125 2683586465 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298176274 ↔ P 2683586465 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 56, value 31556. -/
theorem cell7_meet : iter 56 298176274 = iter 56 2683586465 := by
  decide +kernel
/-- Cell 8 at j = 2022: u = 419 + 2022*512 = 1035683, B = 596553490, arrivals 218/96. -/
theorem cell8_arrivals :
    iter 218 596553490 = 1 ∧ iter 96 5368981409 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 596553490 ↔ P 5368981409 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 217, value 2. -/
theorem cell8_meet : iter 217 596553490 = iter 217 5368981409 := by
  decide +kernel
/-- Cell 9 at j = 2022: u = 675 + 2022*1024 = 2071203, B = 1193013010, arrivals 135/127. -/
theorem cell9_arrivals :
    iter 135 1193013010 = 1 ∧ iter 127 10737117089 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1193013010 ↔ P 10737117089 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 134, value 2. -/
theorem cell9_meet : iter 134 1193013010 = iter 134 10737117089 := by
  decide +kernel
/-- Cell 10 at j = 2022: u = 163 + 2022*2048 = 4141219, B = 2385342226, arrivals 98/147. -/
theorem cell10_arrivals :
    iter 98 2385342226 = 1 ∧ iter 147 21468080033 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2385342226 ↔ P 21468080033 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2385342226 ≠ iter k 21468080033 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2022: u = 1187 + 2022*4096 = 8283299, B = 4771180306, arrivals 202/156. -/
theorem cell11_arrivals :
    iter 202 4771180306 = 1 ∧ iter 156 42940622753 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4771180306 ↔ P 42940622753 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 201, value 2. -/
theorem cell11_meet : iter 201 4771180306 = iter 201 42940622753 := by
  decide +kernel
/-- Cell 12 at j = 2022: u = 7331 + 2022*8192 = 16571555, B = 9545215762, arrivals 176/241. -/
theorem cell12_arrivals :
    iter 176 9545215762 = 1 ∧ iter 241 85906941857 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9545215762 ↔ P 85906941857 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9545215762 ≠ iter k 85906941857 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2022: u = 3235 + 2022*16384 = 33131683, B = 19083849490, arrivals 185/185. -/
theorem cell13_arrivals :
    iter 185 19083849490 = 1 ∧ iter 185 171754645409 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19083849490 ↔ P 171754645409 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 145, value 7028. -/
theorem cell13_meet : iter 145 19083849490 = iter 145 171754645409 := by
  decide +kernel
/-- Cell 14 at j = 2022: u = 11427 + 2022*32768 = 66268323, B = 38170554130, arrivals 205/205. -/
theorem cell14_arrivals :
    iter 205 38170554130 = 1 ∧ iter 205 343534987169 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38170554130 ↔ P 343534987169 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 37, value 107597261. -/
theorem cell14_meet : iter 37 38170554130 = iter 37 343534987169 := by
  decide +kernel
/-- Cell 16 at j = 2022: u = 27811 + 2022*131072 = 265055395, B = 152671907602, arrivals 272/264. -/
theorem cell16_arrivals :
    iter 272 152671907602 = 1 ∧ iter 264 1374047168417 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152671907602 ↔ P 1374047168417 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 271, value 2. -/
theorem cell16_meet : iter 271 152671907602 = iter 271 1374047168417 := by
  decide +kernel
/-- Cell 17 at j = 2022: u = 224419 + 2022*262144 = 530279587, B = 305441042194, arrivals 151/235. -/
theorem cell17_arrivals :
    iter 151 305441042194 = 1 ∧ iter 235 2748969379745 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305441042194 ↔ P 2748969379745 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 234, value 2. -/
theorem cell17_meet : iter 234 305441042194 = iter 234 2748969379745 := by
  decide +kernel
/-- Cell 18 at j = 2022: u = 93347 + 2022*524288 = 1060203683, B = 610677321490, arrivals 209/209. -/
theorem cell18_arrivals :
    iter 209 610677321490 = 1 ∧ iter 209 5496095893409 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 610677321490 ↔ P 5496095893409 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 75, value 269579. -/
theorem cell18_meet : iter 75 610677321490 = iter 75 5496095893409 := by
  decide +kernel
/-- Cell 28 at j = 2022: u = 409824419 + 2022*452984832 = 916345154723, B = 527814809120530, arrivals 293/160. -/
theorem cell28_arrivals :
    iter 293 527814809120530 = 1 ∧ iter 160 4750333282084769 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 527814809120530 ↔ P 4750333282084769 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 527814809120530 ≠ iter k 4750333282084769 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2022: [1, 3, 4, 6, 10, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4659346 ≠ iter k 41934113 ∧
    iter k 18641170 ≠ iter k 167770529 ∧
    iter k 37280530 ≠ iter k 335524769 ∧
    iter k 149135122 ≠ iter k 1342216097 ∧
    iter k 2385342226 ≠ iter k 21468080033 ∧
    iter k 9545215762 ≠ iter k 85906941857 ∧
    iter k 527814809120530 ≠ iter k 4750333282084769 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2022
