set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3775.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3775, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3775 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3775.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3775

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










/-- Cell 0 at j = 3775: u = 0 + 3775*2 = 7550, B = 4348882, arrivals 138/138. -/
theorem cell0_arrivals :
    iter 138 4348882 = 1 ∧ iter 138 39139937 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4348882 ↔ P 39139937 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 72, value 47. -/
theorem cell0_meet : iter 72 4348882 = iter 72 39139937 := by
  decide +kernel
/-- Cell 1 at j = 3775: u = 1 + 3775*4 = 15101, B = 8698258, arrivals 139/82. -/
theorem cell1_arrivals :
    iter 139 8698258 = 1 ∧ iter 82 78284321 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8698258 ↔ P 78284321 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8698258 ≠ iter k 78284321 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3775: u = 7 + 3775*8 = 30207, B = 17399314, arrivals 102/140. -/
theorem cell2_arrivals :
    iter 102 17399314 = 1 ∧ iter 140 156593825 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17399314 ↔ P 156593825 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 139, value 2. -/
theorem cell2_meet : iter 139 17399314 = iter 139 156593825 := by
  decide +kernel
/-- Cell 3 at j = 3775: u = 11 + 3775*16 = 60411, B = 34796818, arrivals 141/141. -/
theorem cell3_arrivals :
    iter 141 34796818 = 1 ∧ iter 141 313171361 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34796818 ↔ P 313171361 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 64, value 389. -/
theorem cell3_meet : iter 64 34796818 = iter 64 313171361 := by
  decide +kernel
/-- Cell 4 at j = 3775: u = 19 + 3775*32 = 120819, B = 69591826, arrivals 142/199. -/
theorem cell4_arrivals :
    iter 142 69591826 = 1 ∧ iter 199 626326433 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69591826 ↔ P 626326433 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 69591826 ≠ iter k 626326433 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3775: u = 3 + 3775*64 = 241603, B = 139163410, arrivals 181/124. -/
theorem cell5_arrivals :
    iter 181 139163410 = 1 ∧ iter 124 1252470689 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139163410 ↔ P 1252470689 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 139163410 ≠ iter k 1252470689 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3775: u = 99 + 3775*128 = 483299, B = 278380306, arrivals 125/144. -/
theorem cell6_arrivals :
    iter 125 278380306 = 1 ∧ iter 144 2505422753 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278380306 ↔ P 2505422753 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 278380306 ≠ iter k 2505422753 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3775: u = 35 + 3775*256 = 966435, B = 556666642, arrivals 229/229. -/
theorem cell7_arrivals :
    iter 229 556666642 = 1 ∧ iter 229 5009999777 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 556666642 ↔ P 5009999777 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 125391422. -/
theorem cell7_meet : iter 18 556666642 = iter 18 5009999777 := by
  decide +kernel
/-- Cell 8 at j = 3775: u = 419 + 3775*512 = 1933219, B = 1113534226, arrivals 230/127. -/
theorem cell8_arrivals :
    iter 230 1113534226 = 1 ∧ iter 127 10021808033 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1113534226 ↔ P 10021808033 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1113534226 ≠ iter k 10021808033 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3775: u = 675 + 3775*1024 = 3866275, B = 2226974482, arrivals 204/147. -/
theorem cell9_arrivals :
    iter 204 2226974482 = 1 ∧ iter 147 20042770337 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2226974482 ↔ P 20042770337 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2226974482 ≠ iter k 20042770337 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3775: u = 163 + 3775*2048 = 7731363, B = 4453265170, arrivals 110/213. -/
theorem cell10_arrivals :
    iter 110 4453265170 = 1 ∧ iter 213 40079386529 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4453265170 ↔ P 40079386529 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4453265170 ≠ iter k 40079386529 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3775: u = 1187 + 3775*4096 = 15463587, B = 8907026194, arrivals 111/206. -/
theorem cell11_arrivals :
    iter 111 8907026194 = 1 ∧ iter 206 80163235745 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8907026194 ↔ P 80163235745 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8907026194 ≠ iter k 80163235745 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3775: u = 7331 + 3775*8192 = 30932131, B = 17816907538, arrivals 123/234. -/
theorem cell12_arrivals :
    iter 123 17816907538 = 1 ∧ iter 234 160352167841 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17816907538 ↔ P 160352167841 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17816907538 ≠ iter k 160352167841 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3775: u = 3235 + 3775*16384 = 61852835, B = 35627233042, arrivals 132/235. -/
theorem cell13_arrivals :
    iter 132 35627233042 = 1 ∧ iter 235 320645097377 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35627233042 ↔ P 320645097377 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 35627233042 ≠ iter k 320645097377 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3775: u = 11427 + 3775*32768 = 123710627, B = 71257321234, arrivals 244/244. -/
theorem cell14_arrivals :
    iter 244 71257321234 = 1 ∧ iter 244 641315891105 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71257321234 ↔ P 641315891105 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 207, value 7688. -/
theorem cell14_meet : iter 207 71257321234 = iter 207 641315891105 := by
  decide +kernel
/-- Cell 16 at j = 3775: u = 27811 + 3775*131072 = 494824611, B = 285018976018, arrivals 192/135. -/
theorem cell16_arrivals :
    iter 192 285018976018 = 1 ∧ iter 135 2565170784161 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285018976018 ↔ P 2565170784161 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 285018976018 ≠ iter k 2565170784161 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3775: u = 224419 + 3775*262144 = 989818019, B = 570135179026, arrivals 136/136. -/
theorem cell17_arrivals :
    iter 136 570135179026 = 1 ∧ iter 136 5131216611233 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 570135179026 ↔ P 5131216611233 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 70, value 2684603. -/
theorem cell17_meet : iter 70 570135179026 = iter 70 5131216611233 := by
  decide +kernel
/-- Cell 18 at j = 3775: u = 93347 + 3775*524288 = 1979280547, B = 1140065595154, arrivals 194/194. -/
theorem cell18_arrivals :
    iter 194 1140065595154 = 1 ∧ iter 194 10260590356385 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1140065595154 ↔ P 10260590356385 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 114, value 9578. -/
theorem cell18_meet : iter 114 1140065595154 = iter 114 10260590356385 := by
  decide +kernel
/-- Cell 28 at j = 3775: u = 409824419 + 3775*452984832 = 1710427565219, B = 985206277566226, arrivals 245/245. -/
theorem cell28_arrivals :
    iter 245 985206277566226 = 1 ∧ iter 245 8866856498096033 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 985206277566226 ↔ P 8866856498096033 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 115714737398. -/
theorem cell28_meet : iter 40 985206277566226 = iter 40 8866856498096033 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 3775: [1, 4, 5, 6, 8, 9, 10, 11, 12, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8698258 ≠ iter k 78284321 ∧
    iter k 69591826 ≠ iter k 626326433 ∧
    iter k 139163410 ≠ iter k 1252470689 ∧
    iter k 278380306 ≠ iter k 2505422753 ∧
    iter k 1113534226 ≠ iter k 10021808033 ∧
    iter k 2226974482 ≠ iter k 20042770337 ∧
    iter k 4453265170 ≠ iter k 40079386529 ∧
    iter k 8907026194 ≠ iter k 80163235745 ∧
    iter k 17816907538 ≠ iter k 160352167841 ∧
    iter k 35627233042 ≠ iter k 320645097377 ∧
    iter k 285018976018 ≠ iter k 2565170784161 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3775
