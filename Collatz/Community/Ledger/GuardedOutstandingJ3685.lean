set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3685.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3685, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3685 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3685.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3685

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










/-- Cell 0 at j = 3685: u = 0 + 3685*2 = 7370, B = 4245202, arrivals 138/73. -/
theorem cell0_arrivals :
    iter 138 4245202 = 1 ∧ iter 73 38206817 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4245202 ↔ P 38206817 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4245202 ≠ iter k 38206817 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3685: u = 1 + 3685*4 = 14741, B = 8490898, arrivals 77/77. -/
theorem cell1_arrivals :
    iter 77 8490898 = 1 ∧ iter 77 76418081 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8490898 ↔ P 76418081 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 61, value 6824. -/
theorem cell1_meet : iter 61 8490898 = iter 61 76418081 := by
  decide +kernel
/-- Cell 2 at j = 3685: u = 7 + 3685*8 = 29487, B = 16984594, arrivals 189/140. -/
theorem cell2_arrivals :
    iter 189 16984594 = 1 ∧ iter 140 152861345 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16984594 ↔ P 152861345 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16984594 ≠ iter k 152861345 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3685: u = 11 + 3685*16 = 58971, B = 33967378, arrivals 141/114. -/
theorem cell3_arrivals :
    iter 141 33967378 = 1 ∧ iter 114 305706401 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33967378 ↔ P 305706401 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33967378 ≠ iter k 305706401 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3685: u = 19 + 3685*32 = 117939, B = 67932946, arrivals 104/142. -/
theorem cell4_arrivals :
    iter 104 67932946 = 1 ∧ iter 142 611396513 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67932946 ↔ P 611396513 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 141, value 2. -/
theorem cell4_meet : iter 141 67932946 = iter 141 611396513 := by
  decide +kernel
/-- Cell 5 at j = 3685: u = 3 + 3685*64 = 235843, B = 135845650, arrivals 154/154. -/
theorem cell5_arrivals :
    iter 154 135845650 = 1 ∧ iter 154 1222610849 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135845650 ↔ P 1222610849 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 71, value 2879. -/
theorem cell5_meet : iter 71 135845650 = iter 71 1222610849 := by
  decide +kernel
/-- Cell 6 at j = 3685: u = 99 + 3685*128 = 471779, B = 271744786, arrivals 258/174. -/
theorem cell6_arrivals :
    iter 258 271744786 = 1 ∧ iter 174 2445703073 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271744786 ↔ P 2445703073 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 257, value 2. -/
theorem cell6_meet : iter 257 271744786 = iter 257 2445703073 := by
  decide +kernel
/-- Cell 7 at j = 3685: u = 35 + 3685*256 = 943395, B = 543395602, arrivals 145/145. -/
theorem cell7_arrivals :
    iter 145 543395602 = 1 ∧ iter 145 4890560417 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 543395602 ↔ P 4890560417 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 39, value 1148816. -/
theorem cell7_meet : iter 39 543395602 = iter 39 4890560417 := by
  decide +kernel
/-- Cell 8 at j = 3685: u = 419 + 3685*512 = 1887139, B = 1086992146, arrivals 108/108. -/
theorem cell8_arrivals :
    iter 108 1086992146 = 1 ∧ iter 108 9782929313 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1086992146 ↔ P 9782929313 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 48, value 121187. -/
theorem cell8_meet : iter 48 1086992146 = iter 48 9782929313 := by
  decide +kernel
/-- Cell 9 at j = 3685: u = 675 + 3685*1024 = 3774115, B = 2173890322, arrivals 231/147. -/
theorem cell9_arrivals :
    iter 231 2173890322 = 1 ∧ iter 147 19565012897 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2173890322 ↔ P 19565012897 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 230, value 2. -/
theorem cell9_meet : iter 230 2173890322 = iter 230 19565012897 := by
  decide +kernel
/-- Cell 10 at j = 3685: u = 163 + 3685*2048 = 7547043, B = 4347096850, arrivals 121/224. -/
theorem cell10_arrivals :
    iter 121 4347096850 = 1 ∧ iter 224 39123871649 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4347096850 ↔ P 39123871649 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4347096850 ≠ iter k 39123871649 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3685: u = 1187 + 3685*4096 = 15094947, B = 8694689554, arrivals 133/168. -/
theorem cell11_arrivals :
    iter 133 8694689554 = 1 ∧ iter 168 78252205985 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8694689554 ↔ P 78252205985 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8694689554 ≠ iter k 78252205985 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3685: u = 7331 + 3685*8192 = 30194851, B = 17392234258, arrivals 150/310. -/
theorem cell12_arrivals :
    iter 150 17392234258 = 1 ∧ iter 310 156530108321 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17392234258 ↔ P 156530108321 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 309, value 2. -/
theorem cell12_meet : iter 309 17392234258 = iter 309 156530108321 := by
  decide +kernel
/-- Cell 13 at j = 3685: u = 3235 + 3685*16384 = 60378275, B = 34777886482, arrivals 162/170. -/
theorem cell13_arrivals :
    iter 162 34777886482 = 1 ∧ iter 170 313000978337 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34777886482 ↔ P 313000978337 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 169, value 2. -/
theorem cell13_meet : iter 169 34777886482 = iter 169 313000978337 := by
  decide +kernel
/-- Cell 14 at j = 3685: u = 11427 + 3685*32768 = 120761507, B = 69558628114, arrivals 90/90. -/
theorem cell14_arrivals :
    iter 90 69558628114 = 1 ∧ iter 90 626027653025 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69558628114 ↔ P 626027653025 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 31, value 464772008. -/
theorem cell14_meet : iter 31 69558628114 = iter 31 626027653025 := by
  decide +kernel
/-- Cell 16 at j = 3685: u = 27811 + 3685*131072 = 483028131, B = 278224203538, arrivals 165/192. -/
theorem cell16_arrivals :
    iter 165 278224203538 = 1 ∧ iter 192 2504017831841 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278224203538 ↔ P 2504017831841 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 278224203538 ≠ iter k 2504017831841 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3685: u = 224419 + 3685*262144 = 966225059, B = 556545634066, arrivals 204/155. -/
theorem cell17_arrivals :
    iter 204 556545634066 = 1 ∧ iter 155 5008910706593 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 556545634066 ↔ P 5008910706593 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 556545634066 ≠ iter k 5008910706593 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3685: u = 93347 + 3685*524288 = 1932094627, B = 1112886505234, arrivals 175/175. -/
theorem cell18_arrivals :
    iter 175 1112886505234 = 1 ∧ iter 175 10015978547105 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1112886505234 ↔ P 10015978547105 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 150, value 1424. -/
theorem cell18_meet : iter 150 1112886505234 = iter 150 10015978547105 := by
  decide +kernel
/-- Cell 28 at j = 3685: u = 409824419 + 3685*452984832 = 1669658930339, B = 961723543875346, arrivals 180/218. -/
theorem cell28_arrivals :
    iter 180 961723543875346 = 1 ∧ iter 218 8655511894878113 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 961723543875346 ↔ P 8655511894878113 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 217, value 2. -/
theorem cell28_meet : iter 217 961723543875346 = iter 217 8655511894878113 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3685: [0, 2, 3, 10, 11, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4245202 ≠ iter k 38206817 ∧
    iter k 16984594 ≠ iter k 152861345 ∧
    iter k 33967378 ≠ iter k 305706401 ∧
    iter k 4347096850 ≠ iter k 39123871649 ∧
    iter k 8694689554 ≠ iter k 78252205985 ∧
    iter k 278224203538 ≠ iter k 2504017831841 ∧
    iter k 556545634066 ≠ iter k 5008910706593 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell10_never_meet k, cell11_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3685
