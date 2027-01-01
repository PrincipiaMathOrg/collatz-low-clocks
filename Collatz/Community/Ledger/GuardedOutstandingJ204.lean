set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 204.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 204, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 204 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 204.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ204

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










/-- Cell 0 at j = 204: u = 0 + 204*2 = 408, B = 235090, arrivals 129/118. -/
theorem cell0_arrivals :
    iter 129 235090 = 1 ∧ iter 118 2115809 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235090 ↔ P 2115809 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 235090 ≠ iter k 2115809 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 204: u = 1 + 204*4 = 817, B = 470674, arrivals 84/130. -/
theorem cell1_arrivals :
    iter 84 470674 = 1 ∧ iter 130 4236065 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 470674 ↔ P 4236065 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 129, value 2. -/
theorem cell1_meet : iter 129 470674 = iter 129 4236065 := by
  decide +kernel
/-- Cell 2 at j = 204: u = 7 + 204*8 = 1639, B = 944146, arrivals 85/158. -/
theorem cell2_arrivals :
    iter 85 944146 = 1 ∧ iter 158 8497313 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 944146 ↔ P 8497313 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 944146 ≠ iter k 8497313 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 204: u = 11 + 204*16 = 3275, B = 1886482, arrivals 75/178. -/
theorem cell3_arrivals :
    iter 75 1886482 = 1 ∧ iter 178 16978337 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1886482 ↔ P 16978337 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1886482 ≠ iter k 16978337 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 204: u = 19 + 204*32 = 6547, B = 3771154, arrivals 87/87. -/
theorem cell4_arrivals :
    iter 87 3771154 = 1 ∧ iter 87 33940385 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3771154 ↔ P 33940385 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 21, value 106184. -/
theorem cell4_meet : iter 21 3771154 = iter 21 33940385 := by
  decide +kernel
/-- Cell 5 at j = 204: u = 3 + 204*64 = 13059, B = 7522066, arrivals 96/115. -/
theorem cell5_arrivals :
    iter 96 7522066 = 1 ∧ iter 115 67698593 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7522066 ↔ P 67698593 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 7522066 ≠ iter k 67698593 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 204: u = 99 + 204*128 = 26211, B = 15097618, arrivals 81/78. -/
theorem cell6_arrivals :
    iter 81 15097618 = 1 ∧ iter 78 135878561 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15097618 ↔ P 135878561 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 15097618 ≠ iter k 135878561 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 204: u = 35 + 204*256 = 52259, B = 30101266, arrivals 182/182. -/
theorem cell7_arrivals :
    iter 182 30101266 = 1 ∧ iter 182 270911393 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30101266 ↔ P 270911393 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 3013526. -/
theorem cell7_meet : iter 16 30101266 = iter 16 270911393 := by
  decide +kernel
/-- Cell 8 at j = 204: u = 419 + 204*512 = 104867, B = 60403474, arrivals 221/80. -/
theorem cell8_arrivals :
    iter 221 60403474 = 1 ∧ iter 80 543631265 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60403474 ↔ P 543631265 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 60403474 ≠ iter k 543631265 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 204: u = 675 + 204*1024 = 209571, B = 120712978, arrivals 157/157. -/
theorem cell9_arrivals :
    iter 157 120712978 = 1 ∧ iter 157 1086416801 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120712978 ↔ P 1086416801 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 34, value 302465. -/
theorem cell9_meet : iter 34 120712978 = iter 34 1086416801 := by
  decide +kernel
/-- Cell 10 at j = 204: u = 163 + 204*2048 = 417955, B = 240742162, arrivals 120/185. -/
theorem cell10_arrivals :
    iter 120 240742162 = 1 ∧ iter 185 2166679457 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240742162 ↔ P 2166679457 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 240742162 ≠ iter k 2166679457 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 204: u = 1187 + 204*4096 = 836771, B = 481980178, arrivals 83/186. -/
theorem cell11_arrivals :
    iter 83 481980178 = 1 ∧ iter 186 4337821601 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 481980178 ↔ P 4337821601 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 481980178 ≠ iter k 4337821601 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 204: u = 7331 + 204*8192 = 1678499, B = 966815506, arrivals 84/122. -/
theorem cell12_arrivals :
    iter 84 966815506 = 1 ∧ iter 122 8701339553 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 966815506 ↔ P 8701339553 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 121, value 2. -/
theorem cell12_meet : iter 121 966815506 = iter 121 8701339553 := by
  decide +kernel
/-- Cell 13 at j = 204: u = 3235 + 204*16384 = 3345571, B = 1927048978, arrivals 142/207. -/
theorem cell13_arrivals :
    iter 142 1927048978 = 1 ∧ iter 207 17343440801 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1927048978 ↔ P 17343440801 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1927048978 ≠ iter k 17343440801 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 204: u = 11427 + 204*32768 = 6696099, B = 3856953106, arrivals 197/197. -/
theorem cell14_arrivals :
    iter 197 3856953106 = 1 ∧ iter 197 34712577953 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3856953106 ↔ P 34712577953 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 174, value 344. -/
theorem cell14_meet : iter 174 3856953106 = iter 174 34712577953 := by
  decide +kernel
/-- Cell 16 at j = 204: u = 27811 + 204*131072 = 26766499, B = 15417503506, arrivals 134/145. -/
theorem cell16_arrivals :
    iter 134 15417503506 = 1 ∧ iter 145 138757531553 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15417503506 ↔ P 138757531553 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 15417503506 ≠ iter k 138757531553 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 204: u = 224419 + 204*262144 = 53701795, B = 30932234002, arrivals 89/238. -/
theorem cell17_arrivals :
    iter 89 30932234002 = 1 ∧ iter 238 278390106017 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30932234002 ↔ P 278390106017 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 30932234002 ≠ iter k 278390106017 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 204: u = 93347 + 204*524288 = 107048099, B = 61659705106, arrivals 136/155. -/
theorem cell18_arrivals :
    iter 136 61659705106 = 1 ∧ iter 155 554937345953 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61659705106 ↔ P 554937345953 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 61659705106 ≠ iter k 554937345953 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 204: u = 409824419 + 204*452984832 = 92818730147, B = 53463588564754, arrivals 152/198. -/
theorem cell28_arrivals :
    iter 152 53463588564754 = 1 ∧ iter 198 481172297082785 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53463588564754 ↔ P 481172297082785 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 197, value 2. -/
theorem cell28_meet : iter 197 53463588564754 = iter 197 481172297082785 := by
  decide +kernel
/-- The 12 opposite-parity cells at j = 204: [0, 2, 3, 5, 6, 8, 10, 11, 13, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 235090 ≠ iter k 2115809 ∧
    iter k 944146 ≠ iter k 8497313 ∧
    iter k 1886482 ≠ iter k 16978337 ∧
    iter k 7522066 ≠ iter k 67698593 ∧
    iter k 15097618 ≠ iter k 135878561 ∧
    iter k 60403474 ≠ iter k 543631265 ∧
    iter k 240742162 ≠ iter k 2166679457 ∧
    iter k 481980178 ≠ iter k 4337821601 ∧
    iter k 1927048978 ≠ iter k 17343440801 ∧
    iter k 15417503506 ≠ iter k 138757531553 ∧
    iter k 30932234002 ≠ iter k 278390106017 ∧
    iter k 61659705106 ≠ iter k 554937345953 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ204
