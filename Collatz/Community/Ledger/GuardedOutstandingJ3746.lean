set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3746.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3746, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3746 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3746.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3746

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










/-- Cell 0 at j = 3746: u = 0 + 3746*2 = 7492, B = 4315474, arrivals 157/203. -/
theorem cell0_arrivals :
    iter 157 4315474 = 1 ∧ iter 203 38839265 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4315474 ↔ P 38839265 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 202, value 2. -/
theorem cell0_meet : iter 202 4315474 = iter 202 38839265 := by
  decide +kernel
/-- Cell 1 at j = 3746: u = 1 + 3746*4 = 14985, B = 8631442, arrivals 112/82. -/
theorem cell1_arrivals :
    iter 112 8631442 = 1 ∧ iter 82 77682977 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8631442 ↔ P 77682977 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 111, value 2. -/
theorem cell1_meet : iter 111 8631442 = iter 111 77682977 := by
  decide +kernel
/-- Cell 2 at j = 3746: u = 7 + 3746*8 = 29975, B = 17265682, arrivals 113/135. -/
theorem cell2_arrivals :
    iter 113 17265682 = 1 ∧ iter 135 155391137 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17265682 ↔ P 155391137 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 134, value 2. -/
theorem cell2_meet : iter 134 17265682 = iter 134 155391137 := by
  decide +kernel
/-- Cell 3 at j = 3746: u = 11 + 3746*16 = 59947, B = 34529554, arrivals 271/76. -/
theorem cell3_arrivals :
    iter 271 34529554 = 1 ∧ iter 76 310765985 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34529554 ↔ P 310765985 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34529554 ≠ iter k 310765985 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3746: u = 19 + 3746*32 = 119891, B = 69057298, arrivals 180/134. -/
theorem cell4_arrivals :
    iter 180 69057298 = 1 ∧ iter 134 621515681 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69057298 ↔ P 621515681 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 179, value 2. -/
theorem cell4_meet : iter 179 69057298 = iter 179 621515681 := by
  decide +kernel
/-- Cell 5 at j = 3746: u = 3 + 3746*64 = 239747, B = 138094354, arrivals 181/162. -/
theorem cell5_arrivals :
    iter 181 138094354 = 1 ∧ iter 162 1242849185 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138094354 ↔ P 1242849185 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 138094354 ≠ iter k 1242849185 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3746: u = 99 + 3746*128 = 479587, B = 276242194, arrivals 228/228. -/
theorem cell6_arrivals :
    iter 228 276242194 = 1 ∧ iter 228 2486179745 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276242194 ↔ P 2486179745 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 37, value 189220880. -/
theorem cell6_meet : iter 37 276242194 = iter 37 2486179745 := by
  decide +kernel
/-- Cell 7 at j = 3746: u = 35 + 3746*256 = 959011, B = 552390418, arrivals 202/164. -/
theorem cell7_arrivals :
    iter 202 552390418 = 1 ∧ iter 164 4971513761 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 552390418 ↔ P 4971513761 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 201, value 2. -/
theorem cell7_meet : iter 201 552390418 = iter 201 4971513761 := by
  decide +kernel
/-- Cell 8 at j = 3746: u = 419 + 3746*512 = 1918371, B = 1104981778, arrivals 165/141. -/
theorem cell8_arrivals :
    iter 165 1104981778 = 1 ∧ iter 141 9944836001 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1104981778 ↔ P 9944836001 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 164, value 2. -/
theorem cell8_meet : iter 164 1104981778 = iter 164 9944836001 := by
  decide +kernel
/-- Cell 9 at j = 3746: u = 675 + 3746*1024 = 3836579, B = 2209869586, arrivals 142/93. -/
theorem cell9_arrivals :
    iter 142 2209869586 = 1 ∧ iter 93 19888826273 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2209869586 ↔ P 19888826273 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2209869586 ≠ iter k 19888826273 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3746: u = 163 + 3746*2048 = 7671971, B = 4419055378, arrivals 167/167. -/
theorem cell10_arrivals :
    iter 167 4419055378 = 1 ∧ iter 167 39771498401 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4419055378 ↔ P 39771498401 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 86, value 695. -/
theorem cell10_meet : iter 86 4419055378 = iter 86 39771498401 := by
  decide +kernel
/-- Cell 11 at j = 3746: u = 1187 + 3746*4096 = 15344803, B = 8838606610, arrivals 141/144. -/
theorem cell11_arrivals :
    iter 141 8838606610 = 1 ∧ iter 144 79547459489 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8838606610 ↔ P 79547459489 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8838606610 ≠ iter k 79547459489 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3746: u = 7331 + 3746*8192 = 30694563, B = 17680068370, arrivals 150/169. -/
theorem cell12_arrivals :
    iter 150 17680068370 = 1 ∧ iter 169 159120615329 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17680068370 ↔ P 159120615329 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17680068370 ≠ iter k 159120615329 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3746: u = 3235 + 3746*16384 = 61377699, B = 35353554706, arrivals 170/97. -/
theorem cell13_arrivals :
    iter 170 35353554706 = 1 ∧ iter 97 318181992353 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35353554706 ↔ P 318181992353 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 35353554706 ≠ iter k 318181992353 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3746: u = 11427 + 3746*32768 = 122760355, B = 70709964562, arrivals 171/125. -/
theorem cell14_arrivals :
    iter 171 70709964562 = 1 ∧ iter 125 636389681057 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70709964562 ↔ P 636389681057 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 170, value 2. -/
theorem cell14_meet : iter 170 70709964562 = iter 170 636389681057 := by
  decide +kernel
/-- Cell 16 at j = 3746: u = 27811 + 3746*131072 = 491023523, B = 282829549330, arrivals 181/181. -/
theorem cell16_arrivals :
    iter 181 282829549330 = 1 ∧ iter 181 2545465943969 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282829549330 ↔ P 2545465943969 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 1417343123. -/
theorem cell16_meet : iter 33 282829549330 = iter 33 2545465943969 := by
  decide +kernel
/-- Cell 17 at j = 3746: u = 224419 + 3746*262144 = 982215843, B = 565756325650, arrivals 150/185. -/
theorem cell17_arrivals :
    iter 150 565756325650 = 1 ∧ iter 185 5091806930849 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 565756325650 ↔ P 5091806930849 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 565756325650 ≠ iter k 5091806930849 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3746: u = 93347 + 3746*524288 = 1964076195, B = 1131307888402, arrivals 194/194. -/
theorem cell18_arrivals :
    iter 194 1131307888402 = 1 ∧ iter 194 10181770995617 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1131307888402 ↔ P 10181770995617 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 78, value 136525130. -/
theorem cell18_meet : iter 78 1131307888402 = iter 78 10181770995617 := by
  decide +kernel
/-- Cell 28 at j = 3746: u = 409824419 + 3746*452984832 = 1697291005091, B = 977639618932498, arrivals 272/240. -/
theorem cell28_arrivals :
    iter 272 977639618932498 = 1 ∧ iter 240 8798756570392481 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 977639618932498 ↔ P 8798756570392481 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 271, value 2. -/
theorem cell28_meet : iter 271 977639618932498 = iter 271 8798756570392481 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3746: [3, 5, 9, 11, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 34529554 ≠ iter k 310765985 ∧
    iter k 138094354 ≠ iter k 1242849185 ∧
    iter k 2209869586 ≠ iter k 19888826273 ∧
    iter k 8838606610 ≠ iter k 79547459489 ∧
    iter k 17680068370 ≠ iter k 159120615329 ∧
    iter k 35353554706 ≠ iter k 318181992353 ∧
    iter k 565756325650 ≠ iter k 5091806930849 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3746
