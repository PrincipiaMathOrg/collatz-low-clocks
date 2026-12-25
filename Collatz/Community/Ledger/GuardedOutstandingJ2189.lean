set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2189.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2189, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2189 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2189.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2189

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










/-- Cell 0 at j = 2189: u = 0 + 2189*2 = 4378, B = 2521810, arrivals 161/161. -/
theorem cell0_arrivals :
    iter 161 2521810 = 1 ∧ iter 161 22696289 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2521810 ↔ P 22696289 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 23, value 53255. -/
theorem cell0_meet : iter 23 2521810 = iter 23 22696289 := by
  decide +kernel
/-- Cell 1 at j = 2189: u = 1 + 2189*4 = 8757, B = 5044114, arrivals 135/108. -/
theorem cell1_arrivals :
    iter 135 5044114 = 1 ∧ iter 108 45397025 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5044114 ↔ P 45397025 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5044114 ≠ iter k 45397025 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2189: u = 7 + 2189*8 = 17519, B = 10091026, arrivals 90/182. -/
theorem cell2_arrivals :
    iter 90 10091026 = 1 ∧ iter 182 90819233 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10091026 ↔ P 90819233 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 181, value 2. -/
theorem cell2_meet : iter 181 10091026 = iter 181 90819233 := by
  decide +kernel
/-- Cell 3 at j = 2189: u = 11 + 2189*16 = 35035, B = 20180242, arrivals 164/164. -/
theorem cell3_arrivals :
    iter 164 20180242 = 1 ∧ iter 164 181622177 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20180242 ↔ P 181622177 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 26, value 1438283. -/
theorem cell3_meet : iter 26 20180242 = iter 26 181622177 := by
  decide +kernel
/-- Cell 4 at j = 2189: u = 19 + 2189*32 = 70067, B = 40358674, arrivals 108/111. -/
theorem cell4_arrivals :
    iter 108 40358674 = 1 ∧ iter 111 363228065 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40358674 ↔ P 363228065 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 40358674 ≠ iter k 363228065 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2189: u = 3 + 2189*64 = 140099, B = 80697106, arrivals 185/193. -/
theorem cell5_arrivals :
    iter 185 80697106 = 1 ∧ iter 193 726273953 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80697106 ↔ P 726273953 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 192, value 2. -/
theorem cell5_meet : iter 192 80697106 = iter 192 726273953 := by
  decide +kernel
/-- Cell 6 at j = 2189: u = 99 + 2189*128 = 280291, B = 161447698, arrivals 167/167. -/
theorem cell6_arrivals :
    iter 167 161447698 = 1 ∧ iter 167 1453029281 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161447698 ↔ P 1453029281 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 30, value 19417502. -/
theorem cell6_meet : iter 30 161447698 = iter 30 1453029281 := by
  decide +kernel
/-- Cell 7 at j = 2189: u = 35 + 2189*256 = 560419, B = 322801426, arrivals 103/122. -/
theorem cell7_arrivals :
    iter 103 322801426 = 1 ∧ iter 122 2905212833 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 322801426 ↔ P 2905212833 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 322801426 ≠ iter k 2905212833 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2189: u = 419 + 2189*512 = 1121187, B = 645803794, arrivals 112/164. -/
theorem cell8_arrivals :
    iter 112 645803794 = 1 ∧ iter 164 5812234145 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 645803794 ↔ P 5812234145 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 163, value 2. -/
theorem cell8_meet : iter 163 645803794 = iter 163 5812234145 := by
  decide +kernel
/-- Cell 9 at j = 2189: u = 675 + 2189*1024 = 2242211, B = 1291513618, arrivals 170/113. -/
theorem cell9_arrivals :
    iter 170 1291513618 = 1 ∧ iter 113 11623622561 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1291513618 ↔ P 11623622561 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1291513618 ≠ iter k 11623622561 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2189: u = 163 + 2189*2048 = 4483235, B = 2582343442, arrivals 117/198. -/
theorem cell10_arrivals :
    iter 117 2582343442 = 1 ∧ iter 198 23241090977 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2582343442 ↔ P 23241090977 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2582343442 ≠ iter k 23241090977 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2189: u = 1187 + 2189*4096 = 8967331, B = 5165182738, arrivals 172/172. -/
theorem cell11_arrivals :
    iter 172 5165182738 = 1 ∧ iter 172 46486644641 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5165182738 ↔ P 46486644641 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 43, value 18427376. -/
theorem cell11_meet : iter 43 5165182738 = iter 43 46486644641 := by
  decide +kernel
/-- Cell 12 at j = 2189: u = 7331 + 2189*8192 = 17939619, B = 10333220626, arrivals 89/119. -/
theorem cell12_arrivals :
    iter 89 10333220626 = 1 ∧ iter 119 92998985633 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10333220626 ↔ P 92998985633 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 118, value 2. -/
theorem cell12_meet : iter 118 10333220626 = iter 118 92998985633 := by
  decide +kernel
/-- Cell 13 at j = 2189: u = 3235 + 2189*16384 = 35867811, B = 20659859218, arrivals 174/193. -/
theorem cell13_arrivals :
    iter 174 20659859218 = 1 ∧ iter 193 185938732961 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20659859218 ↔ P 185938732961 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 20659859218 ≠ iter k 185938732961 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2189: u = 11427 + 2189*32768 = 71740579, B = 41322573586, arrivals 194/194. -/
theorem cell14_arrivals :
    iter 194 41322573586 = 1 ∧ iter 194 371903162273 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41322573586 ↔ P 371903162273 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 128, value 47. -/
theorem cell14_meet : iter 128 41322573586 = iter 128 371903162273 := by
  decide +kernel
/-- Cell 16 at j = 2189: u = 27811 + 2189*131072 = 286944419, B = 165279985426, arrivals 120/234. -/
theorem cell16_arrivals :
    iter 120 165279985426 = 1 ∧ iter 234 1487519868833 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165279985426 ↔ P 1487519868833 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 233, value 2. -/
theorem cell16_meet : iter 233 165279985426 = iter 233 1487519868833 := by
  decide +kernel
/-- Cell 17 at j = 2189: u = 224419 + 2189*262144 = 574057635, B = 330657197842, arrivals 216/205. -/
theorem cell17_arrivals :
    iter 216 330657197842 = 1 ∧ iter 205 2975914780577 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 330657197842 ↔ P 2975914780577 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 330657197842 ≠ iter k 2975914780577 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2189: u = 93347 + 2189*524288 = 1147759779, B = 661109632786, arrivals 198/258. -/
theorem cell18_arrivals :
    iter 198 661109632786 = 1 ∧ iter 258 5949986695073 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 661109632786 ↔ P 5949986695073 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 257, value 2. -/
theorem cell18_meet : iter 257 661109632786 = iter 257 5949986695073 := by
  decide +kernel
/-- Cell 28 at j = 2189: u = 409824419 + 2189*452984832 = 991993621667, B = 571388326080274, arrivals 203/203. -/
theorem cell28_arrivals :
    iter 203 571388326080274 = 1 ∧ iter 203 5142494934722465 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 571388326080274 ↔ P 5142494934722465 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 60, value 11337746843. -/
theorem cell28_meet : iter 60 571388326080274 = iter 60 5142494934722465 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2189: [1, 4, 7, 9, 10, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5044114 ≠ iter k 45397025 ∧
    iter k 40358674 ≠ iter k 363228065 ∧
    iter k 322801426 ≠ iter k 2905212833 ∧
    iter k 1291513618 ≠ iter k 11623622561 ∧
    iter k 2582343442 ≠ iter k 23241090977 ∧
    iter k 20659859218 ≠ iter k 185938732961 ∧
    iter k 330657197842 ≠ iter k 2975914780577 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2189
