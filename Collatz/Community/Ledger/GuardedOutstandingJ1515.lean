set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1515.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1515, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1515 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1515.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1515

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










/-- Cell 0 at j = 1515: u = 0 + 1515*2 = 3030, B = 1745362, arrivals 143/70. -/
theorem cell0_arrivals :
    iter 143 1745362 = 1 ∧ iter 70 15708257 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1745362 ↔ P 15708257 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1745362 ≠ iter k 15708257 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1515: u = 1 + 1515*4 = 6061, B = 3491218, arrivals 36/106. -/
theorem cell1_arrivals :
    iter 36 3491218 = 1 ∧ iter 106 31420961 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3491218 ↔ P 31420961 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 105, value 2. -/
theorem cell1_meet : iter 105 3491218 = iter 105 31420961 := by
  decide +kernel
/-- Cell 2 at j = 1515: u = 7 + 1515*8 = 12127, B = 6985234, arrivals 172/72. -/
theorem cell2_arrivals :
    iter 172 6985234 = 1 ∧ iter 72 62867105 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6985234 ↔ P 62867105 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 171, value 2. -/
theorem cell2_meet : iter 171 6985234 = iter 171 62867105 := by
  decide +kernel
/-- Cell 3 at j = 1515: u = 11 + 1515*16 = 24251, B = 13968658, arrivals 89/89. -/
theorem cell3_arrivals :
    iter 89 13968658 = 1 ∧ iter 89 125717921 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13968658 ↔ P 125717921 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 29, value 373340. -/
theorem cell3_meet : iter 29 13968658 = iter 29 125717921 := by
  decide +kernel
/-- Cell 4 at j = 1515: u = 19 + 1515*32 = 48499, B = 27935506, arrivals 128/90. -/
theorem cell4_arrivals :
    iter 128 27935506 = 1 ∧ iter 90 251419553 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27935506 ↔ P 251419553 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 127, value 2. -/
theorem cell4_meet : iter 127 27935506 = iter 127 251419553 := by
  decide +kernel
/-- Cell 5 at j = 1515: u = 3 + 1515*64 = 96963, B = 55850770, arrivals 137/137. -/
theorem cell5_arrivals :
    iter 137 55850770 = 1 ∧ iter 137 502656929 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55850770 ↔ P 502656929 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 35, value 5667671. -/
theorem cell5_meet : iter 35 55850770 = iter 35 502656929 := by
  decide +kernel
/-- Cell 6 at j = 1515: u = 99 + 1515*128 = 194019, B = 111755026, arrivals 271/168. -/
theorem cell6_arrivals :
    iter 271 111755026 = 1 ∧ iter 168 1005795233 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111755026 ↔ P 1005795233 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 111755026 ≠ iter k 1005795233 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1515: u = 35 + 1515*256 = 387875, B = 223416082, arrivals 139/139. -/
theorem cell7_arrivals :
    iter 139 223416082 = 1 ∧ iter 139 2010744737 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223416082 ↔ P 2010744737 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 113232107. -/
theorem cell7_meet : iter 20 223416082 = iter 20 2010744737 := by
  decide +kernel
/-- Cell 8 at j = 1515: u = 419 + 1515*512 = 776099, B = 447033106, arrivals 140/170. -/
theorem cell8_arrivals :
    iter 140 447033106 = 1 ∧ iter 170 4023297953 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 447033106 ↔ P 4023297953 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 169, value 2. -/
theorem cell8_meet : iter 169 447033106 = iter 169 4023297953 := by
  decide +kernel
/-- Cell 9 at j = 1515: u = 675 + 1515*1024 = 1552035, B = 893972242, arrivals 217/193. -/
theorem cell9_arrivals :
    iter 217 893972242 = 1 ∧ iter 193 8045750177 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 893972242 ↔ P 8045750177 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 216, value 2. -/
theorem cell9_meet : iter 216 893972242 = iter 216 8045750177 := by
  decide +kernel
/-- Cell 10 at j = 1515: u = 163 + 1515*2048 = 3102883, B = 1787260690, arrivals 142/153. -/
theorem cell10_arrivals :
    iter 142 1787260690 = 1 ∧ iter 153 16085346209 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1787260690 ↔ P 16085346209 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1787260690 ≠ iter k 16085346209 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1515: u = 1187 + 1515*4096 = 6206627, B = 3575017234, arrivals 81/146. -/
theorem cell11_arrivals :
    iter 81 3575017234 = 1 ∧ iter 146 32175155105 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3575017234 ↔ P 32175155105 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3575017234 ≠ iter k 32175155105 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1515: u = 7331 + 1515*8192 = 12418211, B = 7152889618, arrivals 147/182. -/
theorem cell12_arrivals :
    iter 147 7152889618 = 1 ∧ iter 182 64376006561 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7152889618 ↔ P 64376006561 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7152889618 ≠ iter k 64376006561 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1515: u = 3235 + 1515*16384 = 24824995, B = 14299197202, arrivals 194/221. -/
theorem cell13_arrivals :
    iter 194 14299197202 = 1 ∧ iter 221 128692774817 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14299197202 ↔ P 128692774817 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 14299197202 ≠ iter k 128692774817 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1515: u = 11427 + 1515*32768 = 49654947, B = 28601249554, arrivals 203/176. -/
theorem cell14_arrivals :
    iter 203 28601249554 = 1 ∧ iter 176 257411245985 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28601249554 ↔ P 257411245985 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 28601249554 ≠ iter k 257411245985 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1515: u = 27811 + 1515*131072 = 198601891, B = 114394689298, arrivals 151/140. -/
theorem cell16_arrivals :
    iter 151 114394689298 = 1 ∧ iter 140 1029552203681 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114394689298 ↔ P 1029552203681 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 114394689298 ≠ iter k 1029552203681 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1515: u = 224419 + 1515*262144 = 397372579, B = 228886605586, arrivals 206/206. -/
theorem cell17_arrivals :
    iter 206 228886605586 = 1 ∧ iter 206 2059979450273 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228886605586 ↔ P 2059979450273 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 82, value 1726364. -/
theorem cell17_meet : iter 82 228886605586 = iter 82 2059979450273 := by
  decide +kernel
/-- Cell 18 at j = 1515: u = 93347 + 1515*524288 = 794389667, B = 457568448274, arrivals 226/226. -/
theorem cell18_arrivals :
    iter 226 457568448274 = 1 ∧ iter 226 4118116034465 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 457568448274 ↔ P 4118116034465 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 87, value 323549. -/
theorem cell18_meet : iter 87 457568448274 = iter 87 4118116034465 := by
  decide +kernel
/-- Cell 28 at j = 1515: u = 409824419 + 1515*452984832 = 686681844899, B = 395528742661906, arrivals 193/193. -/
theorem cell28_arrivals :
    iter 193 395528742661906 = 1 ∧ iter 193 3559758683957153 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 395528742661906 ↔ P 3559758683957153 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 158, value 659. -/
theorem cell28_meet : iter 158 395528742661906 = iter 158 3559758683957153 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1515: [0, 6, 10, 11, 12, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1745362 ≠ iter k 15708257 ∧
    iter k 111755026 ≠ iter k 1005795233 ∧
    iter k 1787260690 ≠ iter k 16085346209 ∧
    iter k 3575017234 ≠ iter k 32175155105 ∧
    iter k 7152889618 ≠ iter k 64376006561 ∧
    iter k 14299197202 ≠ iter k 128692774817 ∧
    iter k 28601249554 ≠ iter k 257411245985 ∧
    iter k 114394689298 ≠ iter k 1029552203681 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1515
