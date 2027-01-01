set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 937.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 937, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 937 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 937.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ937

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










/-- Cell 0 at j = 937: u = 0 + 937*2 = 1874, B = 1079506, arrivals 155/63. -/
theorem cell0_arrivals :
    iter 155 1079506 = 1 ∧ iter 63 9715553 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1079506 ↔ P 9715553 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 154, value 2. -/
theorem cell0_meet : iter 154 1079506 = iter 154 9715553 := by
  decide +kernel
/-- Cell 1 at j = 937: u = 1 + 937*4 = 3749, B = 2159506, arrivals 137/156. -/
theorem cell1_arrivals :
    iter 137 2159506 = 1 ∧ iter 156 19435553 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2159506 ↔ P 19435553 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2159506 ≠ iter k 19435553 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 937: u = 7 + 937*8 = 7503, B = 4321810, arrivals 73/138. -/
theorem cell2_arrivals :
    iter 73 4321810 = 1 ∧ iter 138 38896289 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4321810 ↔ P 38896289 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4321810 ≠ iter k 38896289 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 937: u = 11 + 937*16 = 15003, B = 8641810, arrivals 93/93. -/
theorem cell3_arrivals :
    iter 93 8641810 = 1 ∧ iter 93 77776289 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8641810 ↔ P 77776289 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 29, value 2078723. -/
theorem cell3_meet : iter 29 8641810 = iter 29 77776289 := by
  decide +kernel
/-- Cell 4 at j = 937: u = 19 + 937*32 = 30003, B = 17281810, arrivals 83/135. -/
theorem cell4_arrivals :
    iter 83 17281810 = 1 ∧ iter 135 155536289 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17281810 ↔ P 155536289 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 134, value 2. -/
theorem cell4_meet : iter 134 17281810 = iter 134 155536289 := by
  decide +kernel
/-- Cell 5 at j = 937: u = 3 + 937*64 = 59971, B = 34543378, arrivals 141/141. -/
theorem cell5_arrivals :
    iter 141 34543378 = 1 ∧ iter 141 310890401 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34543378 ↔ P 310890401 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 60, value 686. -/
theorem cell5_meet : iter 60 34543378 = iter 60 310890401 := by
  decide +kernel
/-- Cell 6 at j = 937: u = 99 + 937*128 = 120035, B = 69140242, arrivals 85/85. -/
theorem cell6_arrivals :
    iter 85 69140242 = 1 ∧ iter 85 622262177 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69140242 ↔ P 622262177 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 17520887. -/
theorem cell6_meet : iter 21 69140242 = iter 21 622262177 := by
  decide +kernel
/-- Cell 7 at j = 937: u = 35 + 937*256 = 239907, B = 138186514, arrivals 143/143. -/
theorem cell7_arrivals :
    iter 143 138186514 = 1 ∧ iter 143 1243678625 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138186514 ↔ P 1243678625 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 20751383. -/
theorem cell7_meet : iter 17 138186514 = iter 17 1243678625 := by
  decide +kernel
/-- Cell 8 at j = 937: u = 419 + 937*512 = 480163, B = 276573970, arrivals 136/136. -/
theorem cell8_arrivals :
    iter 136 276573970 = 1 ∧ iter 136 2489165729 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276573970 ↔ P 2489165729 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 15574853. -/
theorem cell8_meet : iter 20 276573970 = iter 20 2489165729 := by
  decide +kernel
/-- Cell 9 at j = 937: u = 675 + 937*1024 = 960163, B = 553053970, arrivals 140/140. -/
theorem cell9_arrivals :
    iter 140 553053970 = 1 ∧ iter 140 4977485729 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 553053970 ↔ P 4977485729 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 15572207. -/
theorem cell9_meet : iter 21 553053970 = iter 21 4977485729 := by
  decide +kernel
/-- Cell 10 at j = 937: u = 163 + 937*2048 = 1919139, B = 1105424146, arrivals 203/92. -/
theorem cell10_arrivals :
    iter 203 1105424146 = 1 ∧ iter 92 9948817313 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1105424146 ↔ P 9948817313 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1105424146 ≠ iter k 9948817313 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 937: u = 1187 + 937*4096 = 3839139, B = 2211344146, arrivals 74/74. -/
theorem cell11_arrivals :
    iter 74 2211344146 = 1 ∧ iter 74 19902097313 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2211344146 ↔ P 19902097313 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 26267744. -/
theorem cell11_meet : iter 27 2211344146 = iter 27 19902097313 := by
  decide +kernel
/-- Cell 12 at j = 937: u = 7331 + 937*8192 = 7683235, B = 4425543442, arrivals 159/129. -/
theorem cell12_arrivals :
    iter 159 4425543442 = 1 ∧ iter 129 39829890977 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4425543442 ↔ P 39829890977 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 158, value 2. -/
theorem cell12_meet : iter 158 4425543442 = iter 158 39829890977 := by
  decide +kernel
/-- Cell 13 at j = 937: u = 3235 + 937*16384 = 15355043, B = 8844504850, arrivals 187/187. -/
theorem cell13_arrivals :
    iter 187 8844504850 = 1 ∧ iter 187 79600543649 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8844504850 ↔ P 79600543649 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 33, value 14774150. -/
theorem cell13_meet : iter 33 8844504850 = iter 33 79600543649 := by
  decide +kernel
/-- Cell 14 at j = 937: u = 11427 + 937*32768 = 30715043, B = 17691864850, arrivals 188/253. -/
theorem cell14_arrivals :
    iter 188 17691864850 = 1 ∧ iter 253 159226783649 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17691864850 ↔ P 159226783649 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 17691864850 ≠ iter k 159226783649 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 937: u = 27811 + 937*131072 = 122842275, B = 70757150482, arrivals 144/217. -/
theorem cell16_arrivals :
    iter 144 70757150482 = 1 ∧ iter 217 636814354337 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70757150482 ↔ P 636814354337 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 70757150482 ≠ iter k 636814354337 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 937: u = 224419 + 937*262144 = 245853347, B = 141611527954, arrivals 145/183. -/
theorem cell17_arrivals :
    iter 145 141611527954 = 1 ∧ iter 183 1274503751585 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141611527954 ↔ P 1274503751585 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 182, value 2. -/
theorem cell17_meet : iter 182 141611527954 = iter 182 1274503751585 := by
  decide +kernel
/-- Cell 18 at j = 937: u = 93347 + 937*524288 = 491351203, B = 283018293010, arrivals 100/165. -/
theorem cell18_arrivals :
    iter 100 283018293010 = 1 ∧ iter 165 2547164637089 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283018293010 ↔ P 2547164637089 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 283018293010 ≠ iter k 2547164637089 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 937: u = 409824419 + 937*452984832 = 424856612003, B = 244717408513810, arrivals 238/238. -/
theorem cell28_arrivals :
    iter 238 244717408513810 = 1 ∧ iter 238 2202456676624289 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244717408513810 ↔ P 2202456676624289 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 76646989388. -/
theorem cell28_meet : iter 37 244717408513810 = iter 37 2202456676624289 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 937: [1, 2, 10, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2159506 ≠ iter k 19435553 ∧
    iter k 4321810 ≠ iter k 38896289 ∧
    iter k 1105424146 ≠ iter k 9948817313 ∧
    iter k 17691864850 ≠ iter k 159226783649 ∧
    iter k 70757150482 ≠ iter k 636814354337 ∧
    iter k 283018293010 ≠ iter k 2547164637089 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ937
