set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1464.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1464, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1464 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1464.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1464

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










/-- Cell 0 at j = 1464: u = 0 + 1464*2 = 2928, B = 1686610, arrivals 89/89. -/
theorem cell0_arrivals :
    iter 89 1686610 = 1 ∧ iter 89 15179489 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1686610 ↔ P 15179489 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 83, value 20. -/
theorem cell0_meet : iter 83 1686610 = iter 83 15179489 := by
  decide +kernel
/-- Cell 1 at j = 1464: u = 1 + 1464*4 = 5857, B = 3373714, arrivals 90/90. -/
theorem cell1_arrivals :
    iter 90 3373714 = 1 ∧ iter 90 30363425 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3373714 ↔ P 30363425 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 22, value 142490. -/
theorem cell1_meet : iter 22 3373714 = iter 22 30363425 := by
  decide +kernel
/-- Cell 2 at j = 1464: u = 7 + 1464*8 = 11719, B = 6750226, arrivals 164/164. -/
theorem cell2_arrivals :
    iter 164 6750226 = 1 ∧ iter 164 60752033 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6750226 ↔ P 60752033 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 98, value 47. -/
theorem cell2_meet : iter 98 6750226 = iter 98 60752033 := by
  decide +kernel
/-- Cell 3 at j = 1464: u = 11 + 1464*16 = 23435, B = 13498642, arrivals 184/184. -/
theorem cell3_arrivals :
    iter 184 13498642 = 1 ∧ iter 184 121487777 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13498642 ↔ P 121487777 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 89, value 140906. -/
theorem cell3_meet : iter 89 13498642 = iter 89 121487777 := by
  decide +kernel
/-- Cell 4 at j = 1464: u = 19 + 1464*32 = 46867, B = 26995474, arrivals 77/112. -/
theorem cell4_arrivals :
    iter 77 26995474 = 1 ∧ iter 112 242959265 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26995474 ↔ P 242959265 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 26995474 ≠ iter k 242959265 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1464: u = 3 + 1464*64 = 93699, B = 53970706, arrivals 110/140. -/
theorem cell5_arrivals :
    iter 110 53970706 = 1 ∧ iter 140 485736353 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53970706 ↔ P 485736353 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 139, value 2. -/
theorem cell5_meet : iter 139 53970706 = iter 139 485736353 := by
  decide +kernel
/-- Cell 6 at j = 1464: u = 99 + 1464*128 = 187491, B = 107994898, arrivals 168/168. -/
theorem cell6_arrivals :
    iter 168 107994898 = 1 ∧ iter 168 971954081 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107994898 ↔ P 971954081 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 7696991. -/
theorem cell6_meet : iter 26 107994898 = iter 26 971954081 := by
  decide +kernel
/-- Cell 7 at j = 1464: u = 35 + 1464*256 = 374819, B = 215895826, arrivals 85/85. -/
theorem cell7_arrivals :
    iter 85 215895826 = 1 ∧ iter 85 1943062433 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215895826 ↔ P 1943062433 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 21613961. -/
theorem cell7_meet : iter 16 215895826 = iter 16 1943062433 := by
  decide +kernel
/-- Cell 8 at j = 1464: u = 419 + 1464*512 = 749987, B = 431992594, arrivals 113/113. -/
theorem cell8_arrivals :
    iter 113 431992594 = 1 ∧ iter 113 3887933345 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 431992594 ↔ P 3887933345 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 32436029. -/
theorem cell8_meet : iter 18 431992594 = iter 18 3887933345 := by
  decide +kernel
/-- Cell 9 at j = 1464: u = 675 + 1464*1024 = 1499811, B = 863891218, arrivals 171/133. -/
theorem cell9_arrivals :
    iter 171 863891218 = 1 ∧ iter 133 7775020961 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 863891218 ↔ P 7775020961 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 170, value 2. -/
theorem cell9_meet : iter 170 863891218 = iter 170 7775020961 := by
  decide +kernel
/-- Cell 10 at j = 1464: u = 163 + 1464*2048 = 2998435, B = 1727098642, arrivals 191/115. -/
theorem cell10_arrivals :
    iter 191 1727098642 = 1 ∧ iter 115 15543887777 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1727098642 ↔ P 15543887777 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 190, value 2. -/
theorem cell10_meet : iter 190 1727098642 = iter 190 15543887777 := by
  decide +kernel
/-- Cell 11 at j = 1464: u = 1187 + 1464*4096 = 5997731, B = 3454693138, arrivals 173/192. -/
theorem cell11_arrivals :
    iter 173 3454693138 = 1 ∧ iter 192 31092238241 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3454693138 ↔ P 31092238241 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3454693138 ≠ iter k 31092238241 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1464: u = 7331 + 1464*8192 = 12000419, B = 6912241426, arrivals 174/174. -/
theorem cell12_arrivals :
    iter 174 6912241426 = 1 ∧ iter 174 62210172833 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6912241426 ↔ P 62210172833 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 51, value 866963. -/
theorem cell12_meet : iter 51 6912241426 = iter 51 62210172833 := by
  decide +kernel
/-- Cell 13 at j = 1464: u = 3235 + 1464*16384 = 23989411, B = 13817900818, arrivals 156/175. -/
theorem cell13_arrivals :
    iter 156 13817900818 = 1 ∧ iter 175 124361107361 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13817900818 ↔ P 124361107361 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 13817900818 ≠ iter k 124361107361 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1464: u = 11427 + 1464*32768 = 47983779, B = 27638656786, arrivals 214/138. -/
theorem cell14_arrivals :
    iter 214 27638656786 = 1 ∧ iter 138 248747911073 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27638656786 ↔ P 248747911073 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 213, value 2. -/
theorem cell14_meet : iter 213 27638656786 = iter 213 248747911073 := by
  decide +kernel
/-- Cell 16 at j = 1464: u = 27811 + 1464*131072 = 191917219, B = 110544318226, arrivals 159/159. -/
theorem cell16_arrivals :
    iter 159 110544318226 = 1 ∧ iter 159 994898864033 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110544318226 ↔ P 994898864033 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 38, value 51934736. -/
theorem cell16_meet : iter 38 110544318226 = iter 38 994898864033 := by
  decide +kernel
/-- Cell 17 at j = 1464: u = 224419 + 1464*262144 = 384003235, B = 221185863442, arrivals 206/190. -/
theorem cell17_arrivals :
    iter 206 221185863442 = 1 ∧ iter 190 1990672770977 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221185863442 ↔ P 1990672770977 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 205, value 2. -/
theorem cell17_meet : iter 205 221185863442 = iter 205 1990672770977 := by
  decide +kernel
/-- Cell 18 at j = 1464: u = 93347 + 1464*524288 = 767650979, B = 442166963986, arrivals 199/175. -/
theorem cell18_arrivals :
    iter 199 442166963986 = 1 ∧ iter 175 3979502675873 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 442166963986 ↔ P 3979502675873 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 198, value 2. -/
theorem cell18_meet : iter 198 442166963986 = iter 198 3979502675873 := by
  decide +kernel
/-- Cell 28 at j = 1464: u = 409824419 + 1464*452984832 = 663579618467, B = 382221860237074, arrivals 196/180. -/
theorem cell28_arrivals :
    iter 196 382221860237074 = 1 ∧ iter 180 3439996742133665 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 382221860237074 ↔ P 3439996742133665 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 195, value 2. -/
theorem cell28_meet : iter 195 382221860237074 = iter 195 3439996742133665 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 1464: [4, 11, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 26995474 ≠ iter k 242959265 ∧
    iter k 3454693138 ≠ iter k 31092238241 ∧
    iter k 13817900818 ≠ iter k 124361107361 :=
  ⟨cell4_never_meet k, cell11_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1464
