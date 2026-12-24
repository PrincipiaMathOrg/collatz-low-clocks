set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1604.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1604, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1604 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1604.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1604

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










/-- Cell 0 at j = 1604: u = 0 + 1604*2 = 3208, B = 1847890, arrivals 56/197. -/
theorem cell0_arrivals :
    iter 56 1847890 = 1 ∧ iter 197 16631009 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1847890 ↔ P 16631009 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1847890 ≠ iter k 16631009 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1604: u = 1 + 1604*4 = 6417, B = 3696274, arrivals 57/125. -/
theorem cell1_arrivals :
    iter 57 3696274 = 1 ∧ iter 125 33266465 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3696274 ↔ P 33266465 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 124, value 2. -/
theorem cell1_meet : iter 124 3696274 = iter 124 33266465 := by
  decide +kernel
/-- Cell 2 at j = 1604: u = 7 + 1604*8 = 12839, B = 7395346, arrivals 96/61. -/
theorem cell2_arrivals :
    iter 96 7395346 = 1 ∧ iter 61 66558113 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7395346 ↔ P 66558113 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7395346 ≠ iter k 66558113 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1604: u = 11 + 1604*16 = 25675, B = 14788882, arrivals 97/97. -/
theorem cell3_arrivals :
    iter 97 14788882 = 1 ∧ iter 97 133099937 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14788882 ↔ P 133099937 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 72, value 4232. -/
theorem cell3_meet : iter 72 14788882 = iter 72 133099937 := by
  decide +kernel
/-- Cell 4 at j = 1604: u = 19 + 1604*32 = 51347, B = 29575954, arrivals 60/128. -/
theorem cell4_arrivals :
    iter 60 29575954 = 1 ∧ iter 128 266183585 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29575954 ↔ P 266183585 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 127, value 2. -/
theorem cell4_meet : iter 127 29575954 = iter 127 266183585 := by
  decide +kernel
/-- Cell 5 at j = 1604: u = 3 + 1604*64 = 102659, B = 59131666, arrivals 229/213. -/
theorem cell5_arrivals :
    iter 229 59131666 = 1 ∧ iter 213 532184993 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59131666 ↔ P 532184993 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 228, value 2. -/
theorem cell5_meet : iter 228 59131666 = iter 228 532184993 := by
  decide +kernel
/-- Cell 6 at j = 1604: u = 99 + 1604*128 = 205411, B = 118316818, arrivals 100/100. -/
theorem cell6_arrivals :
    iter 100 118316818 = 1 ∧ iter 100 1064851361 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118316818 ↔ P 1064851361 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 2498564. -/
theorem cell6_meet : iter 23 118316818 = iter 23 1064851361 := by
  decide +kernel
/-- Cell 7 at j = 1604: u = 35 + 1604*256 = 410659, B = 236539666, arrivals 131/131. -/
theorem cell7_arrivals :
    iter 131 236539666 = 1 ∧ iter 131 2128856993 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236539666 ↔ P 2128856993 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 23680676. -/
theorem cell7_meet : iter 16 236539666 = iter 16 2128856993 := by
  decide +kernel
/-- Cell 8 at j = 1604: u = 419 + 1604*512 = 821667, B = 473280274, arrivals 132/132. -/
theorem cell8_arrivals :
    iter 132 473280274 = 1 ∧ iter 132 4259522465 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 473280274 ↔ P 4259522465 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 31, value 3162332. -/
theorem cell8_meet : iter 31 473280274 = iter 31 4259522465 := by
  decide +kernel
/-- Cell 9 at j = 1604: u = 675 + 1604*1024 = 1643171, B = 946466578, arrivals 133/133. -/
theorem cell9_arrivals :
    iter 133 946466578 = 1 ∧ iter 133 8518199201 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 946466578 ↔ P 8518199201 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 35, value 3557270. -/
theorem cell9_meet : iter 35 946466578 = iter 35 8518199201 := by
  decide +kernel
/-- Cell 10 at j = 1604: u = 163 + 1604*2048 = 3285155, B = 1892249362, arrivals 134/134. -/
theorem cell10_arrivals :
    iter 134 1892249362 = 1 ∧ iter 134 17030244257 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1892249362 ↔ P 17030244257 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 105, value 911. -/
theorem cell10_meet : iter 105 1892249362 = iter 105 17030244257 := by
  decide +kernel
/-- Cell 11 at j = 1604: u = 1187 + 1604*4096 = 6571171, B = 3784994578, arrivals 135/135. -/
theorem cell11_arrivals :
    iter 135 3784994578 = 1 ∧ iter 135 34064951201 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3784994578 ↔ P 34064951201 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 89921117. -/
theorem cell11_meet : iter 26 3784994578 = iter 26 34064951201 := by
  decide +kernel
/-- Cell 12 at j = 1604: u = 7331 + 1604*8192 = 13147299, B = 7572844306, arrivals 109/106. -/
theorem cell12_arrivals :
    iter 109 7572844306 = 1 ∧ iter 106 68155598753 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7572844306 ↔ P 68155598753 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7572844306 ≠ iter k 68155598753 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1604: u = 3235 + 1604*16384 = 26283171, B = 15139106578, arrivals 275/275. -/
theorem cell13_arrivals :
    iter 275 15139106578 = 1 ∧ iter 275 136251959201 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15139106578 ↔ P 136251959201 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 118, value 1407881. -/
theorem cell13_meet : iter 118 15139106578 = iter 118 136251959201 := by
  decide +kernel
/-- Cell 14 at j = 1604: u = 11427 + 1604*32768 = 52571299, B = 30281068306, arrivals 184/173. -/
theorem cell14_arrivals :
    iter 184 30281068306 = 1 ∧ iter 173 272529614753 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30281068306 ↔ P 272529614753 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 30281068306 ≠ iter k 272529614753 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1604: u = 27811 + 1604*131072 = 210267299, B = 121113964306, arrivals 159/110. -/
theorem cell16_arrivals :
    iter 159 121113964306 = 1 ∧ iter 110 1090025678753 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121113964306 ↔ P 1090025678753 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 121113964306 ≠ iter k 1090025678753 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1604: u = 224419 + 1604*262144 = 420703395, B = 242325155602, arrivals 114/114. -/
theorem cell17_arrivals :
    iter 114 242325155602 = 1 ∧ iter 114 2180926400417 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242325155602 ↔ P 2180926400417 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 57, value 12822203. -/
theorem cell17_meet : iter 57 242325155602 = iter 57 2180926400417 := by
  decide +kernel
/-- Cell 18 at j = 1604: u = 93347 + 1604*524288 = 841051299, B = 484445548306, arrivals 131/177. -/
theorem cell18_arrivals :
    iter 131 484445548306 = 1 ∧ iter 177 4360009934753 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 484445548306 ↔ P 4360009934753 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 176, value 2. -/
theorem cell18_meet : iter 176 484445548306 = iter 176 4360009934753 := by
  decide +kernel
/-- Cell 28 at j = 1604: u = 409824419 + 1604*452984832 = 726997494947, B = 418750557089554, arrivals 201/304. -/
theorem cell28_arrivals :
    iter 201 418750557089554 = 1 ∧ iter 304 3768755013805985 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 418750557089554 ↔ P 3768755013805985 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 418750557089554 ≠ iter k 3768755013805985 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1604: [0, 2, 12, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1847890 ≠ iter k 16631009 ∧
    iter k 7395346 ≠ iter k 66558113 ∧
    iter k 7572844306 ≠ iter k 68155598753 ∧
    iter k 30281068306 ≠ iter k 272529614753 ∧
    iter k 121113964306 ≠ iter k 1090025678753 ∧
    iter k 418750557089554 ≠ iter k 3768755013805985 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1604
