set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2929.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2929, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2929 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2929.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2929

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










/-- Cell 0 at j = 2929: u = 0 + 2929*2 = 5858, B = 3374290, arrivals 74/182. -/
theorem cell0_arrivals :
    iter 74 3374290 = 1 ∧ iter 182 30368609 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3374290 ↔ P 30368609 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 181, value 2. -/
theorem cell0_meet : iter 181 3374290 = iter 181 30368609 := by
  decide +kernel
/-- Cell 1 at j = 2929: u = 1 + 2929*4 = 11717, B = 6749074, arrivals 91/164. -/
theorem cell1_arrivals :
    iter 91 6749074 = 1 ∧ iter 164 60741665 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6749074 ↔ P 60741665 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6749074 ≠ iter k 60741665 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2929: u = 7 + 2929*8 = 23439, B = 13500946, arrivals 76/165. -/
theorem cell2_arrivals :
    iter 76 13500946 = 1 ∧ iter 165 121508513 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13500946 ↔ P 121508513 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13500946 ≠ iter k 121508513 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2929: u = 11 + 2929*16 = 46875, B = 27000082, arrivals 77/109. -/
theorem cell3_arrivals :
    iter 77 27000082 = 1 ∧ iter 109 243000737 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27000082 ↔ P 243000737 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 108, value 2. -/
theorem cell3_meet : iter 108 27000082 = iter 108 243000737 := by
  decide +kernel
/-- Cell 4 at j = 2929: u = 19 + 2929*32 = 93747, B = 53998354, arrivals 167/94. -/
theorem cell4_arrivals :
    iter 167 53998354 = 1 ∧ iter 94 485985185 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53998354 ↔ P 485985185 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 53998354 ≠ iter k 485985185 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2929: u = 3 + 2929*64 = 187459, B = 107976466, arrivals 111/111. -/
theorem cell5_arrivals :
    iter 111 107976466 = 1 ∧ iter 111 971788193 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107976466 ↔ P 971788193 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 47, value 216686. -/
theorem cell5_meet : iter 47 107976466 = iter 47 971788193 := by
  decide +kernel
/-- Cell 6 at j = 2929: u = 99 + 2929*128 = 375011, B = 216006418, arrivals 96/180. -/
theorem cell6_arrivals :
    iter 96 216006418 = 1 ∧ iter 180 1944057761 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216006418 ↔ P 1944057761 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 179, value 2. -/
theorem cell6_meet : iter 179 216006418 = iter 179 1944057761 := by
  decide +kernel
/-- Cell 7 at j = 2929: u = 35 + 2929*256 = 749859, B = 431918866, arrivals 132/132. -/
theorem cell7_arrivals :
    iter 132 431918866 = 1 ∧ iter 132 3887269793 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 431918866 ↔ P 3887269793 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 64860986. -/
theorem cell7_meet : iter 17 431918866 = iter 17 3887269793 := by
  decide +kernel
/-- Cell 8 at j = 2929: u = 419 + 2929*512 = 1500067, B = 864038674, arrivals 182/182. -/
theorem cell8_arrivals :
    iter 182 864038674 = 1 ∧ iter 182 7776348065 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 864038674 ↔ P 7776348065 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 72985583. -/
theorem cell8_meet : iter 21 864038674 = iter 21 7776348065 := by
  decide +kernel
/-- Cell 9 at j = 2929: u = 675 + 2929*1024 = 2999971, B = 1727983378, arrivals 183/183. -/
theorem cell9_arrivals :
    iter 183 1727983378 = 1 ∧ iter 183 15551850401 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1727983378 ↔ P 15551850401 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 72981614. -/
theorem cell9_meet : iter 22 1727983378 = iter 22 15551850401 := by
  decide +kernel
/-- Cell 10 at j = 2929: u = 163 + 2929*2048 = 5998755, B = 3455282962, arrivals 116/154. -/
theorem cell10_arrivals :
    iter 116 3455282962 = 1 ∧ iter 154 31097546657 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3455282962 ↔ P 31097546657 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 153, value 2. -/
theorem cell10_meet : iter 153 3455282962 = iter 153 31097546657 := by
  decide +kernel
/-- Cell 11 at j = 2929: u = 1187 + 2929*4096 = 11998371, B = 6911061778, arrivals 169/174. -/
theorem cell11_arrivals :
    iter 169 6911061778 = 1 ∧ iter 174 62199556001 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6911061778 ↔ P 62199556001 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6911061778 ≠ iter k 62199556001 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2929: u = 7331 + 2929*8192 = 24001699, B = 13824978706, arrivals 202/186. -/
theorem cell12_arrivals :
    iter 202 13824978706 = 1 ∧ iter 186 124424808353 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13824978706 ↔ P 124424808353 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 201, value 2. -/
theorem cell12_meet : iter 201 13824978706 = iter 201 124424808353 := by
  decide +kernel
/-- Cell 13 at j = 2929: u = 3235 + 2929*16384 = 47991971, B = 27643375378, arrivals 138/268. -/
theorem cell13_arrivals :
    iter 138 27643375378 = 1 ∧ iter 268 248790378401 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27643375378 ↔ P 248790378401 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 267, value 2. -/
theorem cell13_meet : iter 267 27643375378 = iter 267 248790378401 := by
  decide +kernel
/-- Cell 14 at j = 2929: u = 11427 + 2929*32768 = 95988899, B = 55289605906, arrivals 204/188. -/
theorem cell14_arrivals :
    iter 204 55289605906 = 1 ∧ iter 188 497606453153 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55289605906 ↔ P 497606453153 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 203, value 2. -/
theorem cell14_meet : iter 203 55289605906 = iter 203 497606453153 := by
  decide +kernel
/-- Cell 16 at j = 2929: u = 27811 + 2929*131072 = 383937699, B = 221148114706, arrivals 174/271. -/
theorem cell16_arrivals :
    iter 174 221148114706 = 1 ∧ iter 271 1990333032353 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221148114706 ↔ P 1990333032353 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 221148114706 ≠ iter k 1990333032353 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2929: u = 224419 + 2929*262144 = 768044195, B = 442393456402, arrivals 264/264. -/
theorem cell17_arrivals :
    iter 264 442393456402 = 1 ∧ iter 264 3981541107617 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 442393456402 ↔ P 3981541107617 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 38, value 23093390. -/
theorem cell17_meet : iter 38 442393456402 = iter 38 3981541107617 := by
  decide +kernel
/-- Cell 18 at j = 2929: u = 93347 + 2929*524288 = 1535732899, B = 884582149906, arrivals 162/127. -/
theorem cell18_arrivals :
    iter 162 884582149906 = 1 ∧ iter 127 7961239349153 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 884582149906 ↔ P 7961239349153 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 884582149906 ≠ iter k 7961239349153 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2929: u = 409824419 + 2929*452984832 = 1327202397347, B = 764468580871954, arrivals 346/346. -/
theorem cell28_arrivals :
    iter 346 764468580871954 = 1 ∧ iter 346 6880217227847585 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 764468580871954 ↔ P 6880217227847585 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 119718118055. -/
theorem cell28_meet : iter 38 764468580871954 = iter 38 6880217227847585 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2929: [1, 2, 4, 11, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6749074 ≠ iter k 60741665 ∧
    iter k 13500946 ≠ iter k 121508513 ∧
    iter k 53998354 ≠ iter k 485985185 ∧
    iter k 6911061778 ≠ iter k 62199556001 ∧
    iter k 221148114706 ≠ iter k 1990333032353 ∧
    iter k 884582149906 ≠ iter k 7961239349153 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell11_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2929
