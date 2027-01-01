set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 343.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 343, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 343 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 343.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ343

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










/-- Cell 0 at j = 343: u = 0 + 343*2 = 686, B = 395218, arrivals 68/68. -/
theorem cell0_arrivals :
    iter 68 395218 = 1 ∧ iter 68 3556961 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 395218 ↔ P 3556961 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 29, value 31691. -/
theorem cell0_meet : iter 29 395218 = iter 29 3556961 := by
  decide +kernel
/-- Cell 1 at j = 343: u = 1 + 343*4 = 1373, B = 790930, arrivals 83/69. -/
theorem cell1_arrivals :
    iter 83 790930 = 1 ∧ iter 69 7118369 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 790930 ↔ P 7118369 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 82, value 2. -/
theorem cell1_meet : iter 82 790930 = iter 82 7118369 := by
  decide +kernel
/-- Cell 2 at j = 343: u = 7 + 343*8 = 2751, B = 1584658, arrivals 138/70. -/
theorem cell2_arrivals :
    iter 138 1584658 = 1 ∧ iter 70 14261921 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1584658 ↔ P 14261921 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 137, value 2. -/
theorem cell2_meet : iter 137 1584658 = iter 137 14261921 := by
  decide +kernel
/-- Cell 3 at j = 343: u = 11 + 343*16 = 5499, B = 3167506, arrivals 101/174. -/
theorem cell3_arrivals :
    iter 101 3167506 = 1 ∧ iter 174 28507553 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3167506 ↔ P 28507553 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3167506 ≠ iter k 28507553 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 343: u = 19 + 343*32 = 10995, B = 6333202, arrivals 118/148. -/
theorem cell4_arrivals :
    iter 118 6333202 = 1 ∧ iter 148 56998817 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6333202 ↔ P 56998817 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 147, value 2. -/
theorem cell4_meet : iter 147 6333202 = iter 147 56998817 := by
  decide +kernel
/-- Cell 5 at j = 343: u = 3 + 343*64 = 21955, B = 12646162, arrivals 87/87. -/
theorem cell5_arrivals :
    iter 87 12646162 = 1 ∧ iter 87 113815457 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12646162 ↔ P 113815457 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 33, value 1711091. -/
theorem cell5_meet : iter 33 12646162 = iter 33 113815457 := by
  decide +kernel
/-- Cell 6 at j = 343: u = 99 + 343*128 = 44003, B = 25345810, arrivals 158/131. -/
theorem cell6_arrivals :
    iter 158 25345810 = 1 ∧ iter 131 228112289 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25345810 ↔ P 228112289 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 25345810 ≠ iter k 228112289 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 343: u = 35 + 343*256 = 87843, B = 50597650, arrivals 205/75. -/
theorem cell7_arrivals :
    iter 205 50597650 = 1 ∧ iter 75 455378849 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50597650 ↔ P 455378849 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 204, value 2. -/
theorem cell7_meet : iter 204 50597650 = iter 204 455378849 := by
  decide +kernel
/-- Cell 8 at j = 343: u = 419 + 343*512 = 176035, B = 101396242, arrivals 198/198. -/
theorem cell8_arrivals :
    iter 198 101396242 = 1 ∧ iter 198 912566177 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101396242 ↔ P 912566177 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 54, value 1158887. -/
theorem cell8_meet : iter 54 101396242 = iter 54 912566177 := by
  decide +kernel
/-- Cell 9 at j = 343: u = 675 + 343*1024 = 351907, B = 202698514, arrivals 180/180. -/
theorem cell9_arrivals :
    iter 180 202698514 = 1 ∧ iter 180 1824286625 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202698514 ↔ P 1824286625 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 1605188. -/
theorem cell9_meet : iter 26 202698514 = iter 26 1824286625 := by
  decide +kernel
/-- Cell 10 at j = 343: u = 163 + 343*2048 = 702627, B = 404713234, arrivals 78/146. -/
theorem cell10_arrivals :
    iter 78 404713234 = 1 ∧ iter 146 3642419105 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 404713234 ↔ P 3642419105 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 145, value 2. -/
theorem cell10_meet : iter 145 404713234 = iter 145 3642419105 := by
  decide +kernel
/-- Cell 11 at j = 343: u = 1187 + 343*4096 = 1406115, B = 809922322, arrivals 79/79. -/
theorem cell11_arrivals :
    iter 79 809922322 = 1 ∧ iter 79 7289300897 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 809922322 ↔ P 7289300897 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 39, value 570764. -/
theorem cell11_meet : iter 39 809922322 = iter 39 7289300897 := by
  decide +kernel
/-- Cell 12 at j = 343: u = 7331 + 343*8192 = 2817187, B = 1622699794, arrivals 148/110. -/
theorem cell12_arrivals :
    iter 148 1622699794 = 1 ∧ iter 110 14604298145 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1622699794 ↔ P 14604298145 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 147, value 2. -/
theorem cell12_meet : iter 147 1622699794 = iter 147 14604298145 := by
  decide +kernel
/-- Cell 13 at j = 343: u = 3235 + 343*16384 = 5622947, B = 3238817554, arrivals 84/127. -/
theorem cell13_arrivals :
    iter 84 3238817554 = 1 ∧ iter 127 29149357985 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3238817554 ↔ P 29149357985 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 3238817554 ≠ iter k 29149357985 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 343: u = 11427 + 343*32768 = 11250851, B = 6480490258, arrivals 147/147. -/
theorem cell14_arrivals :
    iter 147 6480490258 = 1 ∧ iter 147 58324412321 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6480490258 ↔ P 58324412321 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 87, value 4583. -/
theorem cell14_meet : iter 87 6480490258 = iter 87 58324412321 := by
  decide +kernel
/-- Cell 16 at j = 343: u = 27811 + 343*131072 = 44985507, B = 25911652114, arrivals 152/214. -/
theorem cell16_arrivals :
    iter 152 25911652114 = 1 ∧ iter 214 233204869025 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25911652114 ↔ P 233204869025 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 213, value 2. -/
theorem cell16_meet : iter 213 25911652114 = iter 213 233204869025 := by
  decide +kernel
/-- Cell 17 at j = 343: u = 224419 + 343*262144 = 90139811, B = 51920531218, arrivals 142/188. -/
theorem cell17_arrivals :
    iter 142 51920531218 = 1 ∧ iter 188 467284780961 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51920531218 ↔ P 467284780961 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 187, value 2. -/
theorem cell17_meet : iter 187 51920531218 = iter 187 467284780961 := by
  decide +kernel
/-- Cell 18 at j = 343: u = 93347 + 343*524288 = 179924131, B = 103636299538, arrivals 189/189. -/
theorem cell18_arrivals :
    iter 189 103636299538 = 1 ∧ iter 189 932726695841 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103636299538 ↔ P 932726695841 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 102, value 1631. -/
theorem cell18_meet : iter 102 103636299538 = iter 102 932726695841 := by
  decide +kernel
/-- Cell 28 at j = 343: u = 409824419 + 343*452984832 = 155783621795, B = 89731366154002, arrivals 175/202. -/
theorem cell28_arrivals :
    iter 175 89731366154002 = 1 ∧ iter 202 807582295386017 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89731366154002 ↔ P 807582295386017 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 89731366154002 ≠ iter k 807582295386017 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 343: [3, 6, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3167506 ≠ iter k 28507553 ∧
    iter k 25345810 ≠ iter k 228112289 ∧
    iter k 3238817554 ≠ iter k 29149357985 ∧
    iter k 89731366154002 ≠ iter k 807582295386017 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ343
