set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4048.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4048, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4048 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4048.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4048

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










/-- Cell 0 at j = 4048: u = 0 + 4048*2 = 8096, B = 4663378, arrivals 70/230. -/
theorem cell0_arrivals :
    iter 70 4663378 = 1 ∧ iter 230 41970401 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4663378 ↔ P 41970401 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 229, value 2. -/
theorem cell0_meet : iter 229 4663378 = iter 229 41970401 := by
  decide +kernel
/-- Cell 1 at j = 4048: u = 1 + 4048*4 = 16193, B = 9327250, arrivals 90/82. -/
theorem cell1_arrivals :
    iter 90 9327250 = 1 ∧ iter 82 83945249 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9327250 ↔ P 83945249 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 89, value 2. -/
theorem cell1_meet : iter 89 9327250 = iter 89 83945249 := by
  decide +kernel
/-- Cell 2 at j = 4048: u = 7 + 4048*8 = 32391, B = 18657298, arrivals 83/83. -/
theorem cell2_arrivals :
    iter 83 18657298 = 1 ∧ iter 83 167915681 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18657298 ↔ P 167915681 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 61, value 1667. -/
theorem cell2_meet : iter 61 18657298 = iter 61 167915681 := by
  decide +kernel
/-- Cell 3 at j = 4048: u = 11 + 4048*16 = 64779, B = 37312786, arrivals 122/190. -/
theorem cell3_arrivals :
    iter 122 37312786 = 1 ∧ iter 190 335815073 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37312786 ↔ P 335815073 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 189, value 2. -/
theorem cell3_meet : iter 189 37312786 = iter 189 335815073 := by
  decide +kernel
/-- Cell 4 at j = 4048: u = 19 + 4048*32 = 129555, B = 74623762, arrivals 107/85. -/
theorem cell4_arrivals :
    iter 107 74623762 = 1 ∧ iter 85 671613857 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74623762 ↔ P 671613857 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 106, value 2. -/
theorem cell4_meet : iter 106 74623762 = iter 106 671613857 := by
  decide +kernel
/-- Cell 5 at j = 4048: u = 3 + 4048*64 = 259075, B = 149227282, arrivals 113/113. -/
theorem cell5_arrivals :
    iter 113 149227282 = 1 ∧ iter 113 1343045537 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149227282 ↔ P 1343045537 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 77, value 12008. -/
theorem cell5_meet : iter 77 149227282 = iter 77 1343045537 := by
  decide +kernel
/-- Cell 6 at j = 4048: u = 99 + 4048*128 = 518243, B = 298508050, arrivals 109/109. -/
theorem cell6_arrivals :
    iter 109 298508050 = 1 ∧ iter 109 2686572449 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298508050 ↔ P 2686572449 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 41, value 1419950. -/
theorem cell6_meet : iter 41 298508050 = iter 41 2686572449 := by
  decide +kernel
/-- Cell 7 at j = 4048: u = 35 + 4048*256 = 1036323, B = 596922130, arrivals 229/229. -/
theorem cell7_arrivals :
    iter 229 596922130 = 1 ∧ iter 229 5372299169 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 596922130 ↔ P 5372299169 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 59759615. -/
theorem cell7_meet : iter 16 596922130 = iter 16 5372299169 := by
  decide +kernel
/-- Cell 8 at j = 4048: u = 419 + 4048*512 = 2072995, B = 1194045202, arrivals 89/89. -/
theorem cell8_arrivals :
    iter 89 1194045202 = 1 ∧ iter 89 10746406817 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1194045202 ↔ P 10746406817 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 89654510. -/
theorem cell8_meet : iter 18 1194045202 = iter 18 10746406817 := by
  decide +kernel
/-- Cell 9 at j = 4048: u = 675 + 4048*1024 = 4145827, B = 2387996434, arrivals 201/201. -/
theorem cell9_arrivals :
    iter 201 2387996434 = 1 ∧ iter 201 21491967905 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2387996434 ↔ P 21491967905 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 14183066. -/
theorem cell9_meet : iter 28 2387996434 = iter 28 21491967905 := by
  decide +kernel
/-- Cell 10 at j = 4048: u = 163 + 4048*2048 = 8290467, B = 4775309074, arrivals 80/137. -/
theorem cell10_arrivals :
    iter 80 4775309074 = 1 ∧ iter 137 42977781665 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4775309074 ↔ P 42977781665 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4775309074 ≠ iter k 42977781665 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4048: u = 1187 + 4048*4096 = 16581795, B = 9551114002, arrivals 114/195. -/
theorem cell11_arrivals :
    iter 114 9551114002 = 1 ∧ iter 195 85960026017 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9551114002 ↔ P 85960026017 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9551114002 ≠ iter k 85960026017 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4048: u = 7331 + 4048*8192 = 33168547, B = 19105083154, arrivals 93/215. -/
theorem cell12_arrivals :
    iter 93 19105083154 = 1 ∧ iter 215 171945748385 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19105083154 ↔ P 171945748385 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 214, value 2. -/
theorem cell12_meet : iter 214 19105083154 = iter 214 171945748385 := by
  decide +kernel
/-- Cell 13 at j = 4048: u = 3235 + 4048*16384 = 66325667, B = 38203584274, arrivals 205/186. -/
theorem cell13_arrivals :
    iter 205 38203584274 = 1 ∧ iter 186 343832258465 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38203584274 ↔ P 343832258465 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38203584274 ≠ iter k 343832258465 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4048: u = 11427 + 4048*32768 = 132656291, B = 76410023698, arrivals 122/206. -/
theorem cell14_arrivals :
    iter 122 76410023698 = 1 ∧ iter 206 687690213281 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76410023698 ↔ P 687690213281 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 205, value 2. -/
theorem cell14_meet : iter 205 76410023698 = iter 205 687690213281 := by
  decide +kernel
/-- Cell 16 at j = 4048: u = 27811 + 4048*131072 = 530607267, B = 305629785874, arrivals 97/246. -/
theorem cell16_arrivals :
    iter 97 305629785874 = 1 ∧ iter 246 2750668072865 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305629785874 ↔ P 2750668072865 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 305629785874 ≠ iter k 2750668072865 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4048: u = 224419 + 4048*262144 = 1061383331, B = 611356798738, arrivals 136/293. -/
theorem cell17_arrivals :
    iter 136 611356798738 = 1 ∧ iter 293 5502211188641 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 611356798738 ↔ P 5502211188641 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 611356798738 ≠ iter k 5502211188641 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4048: u = 93347 + 4048*524288 = 2122411171, B = 1222508834578, arrivals 248/221. -/
theorem cell18_arrivals :
    iter 248 1222508834578 = 1 ∧ iter 221 11002579511201 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1222508834578 ↔ P 11002579511201 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1222508834578 ≠ iter k 11002579511201 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4048: u = 409824419 + 4048*452984832 = 1834092424355, B = 1056437236428562, arrivals 226/226. -/
theorem cell28_arrivals :
    iter 226 1056437236428562 = 1 ∧ iter 226 9507935127857057 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1056437236428562 ↔ P 9507935127857057 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 471119959253. -/
theorem cell28_meet : iter 46 1056437236428562 = iter 46 9507935127857057 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 4048: [10, 11, 13, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4775309074 ≠ iter k 42977781665 ∧
    iter k 9551114002 ≠ iter k 85960026017 ∧
    iter k 38203584274 ≠ iter k 343832258465 ∧
    iter k 305629785874 ≠ iter k 2750668072865 ∧
    iter k 611356798738 ≠ iter k 5502211188641 ∧
    iter k 1222508834578 ≠ iter k 11002579511201 :=
  ⟨cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4048
