set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 498.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 498, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 498 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 498.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ498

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










/-- Cell 0 at j = 498: u = 0 + 498*2 = 996, B = 573778, arrivals 124/124. -/
theorem cell0_arrivals :
    iter 124 573778 = 1 ∧ iter 124 5164001 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 573778 ↔ P 5164001 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 106, value 101. -/
theorem cell0_meet : iter 106 573778 = iter 106 5164001 := by
  decide +kernel
/-- Cell 1 at j = 498: u = 1 + 498*4 = 1993, B = 1148050, arrivals 125/117. -/
theorem cell1_arrivals :
    iter 125 1148050 = 1 ∧ iter 117 10332449 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1148050 ↔ P 10332449 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 124, value 2. -/
theorem cell1_meet : iter 124 1148050 = iter 124 10332449 := by
  decide +kernel
/-- Cell 2 at j = 498: u = 7 + 498*8 = 3991, B = 2298898, arrivals 145/145. -/
theorem cell2_arrivals :
    iter 145 2298898 = 1 ∧ iter 145 20690081 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2298898 ↔ P 20690081 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 54, value 974. -/
theorem cell2_meet : iter 54 2298898 = iter 54 20690081 := by
  decide +kernel
/-- Cell 3 at j = 498: u = 11 + 498*16 = 7979, B = 4595986, arrivals 108/108. -/
theorem cell3_arrivals :
    iter 108 4595986 = 1 ∧ iter 108 41363873 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4595986 ↔ P 41363873 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 24, value 1310258. -/
theorem cell3_meet : iter 24 4595986 = iter 24 41363873 := by
  decide +kernel
/-- Cell 4 at j = 498: u = 19 + 498*32 = 15955, B = 9190162, arrivals 109/128. -/
theorem cell4_arrivals :
    iter 109 9190162 = 1 ∧ iter 128 82711457 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9190162 ↔ P 82711457 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 9190162 ≠ iter k 82711457 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 498: u = 3 + 498*64 = 31875, B = 18360082, arrivals 75/75. -/
theorem cell5_arrivals :
    iter 75 18360082 = 1 ∧ iter 75 165240737 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18360082 ↔ P 165240737 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 1744742. -/
theorem cell5_meet : iter 24 18360082 = iter 24 165240737 := by
  decide +kernel
/-- Cell 6 at j = 498: u = 99 + 498*128 = 63843, B = 36773650, arrivals 214/214. -/
theorem cell6_arrivals :
    iter 214 36773650 = 1 ∧ iter 214 330962849 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36773650 ↔ P 330962849 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 37, value 2798813. -/
theorem cell6_meet : iter 37 36773650 = iter 37 330962849 := by
  decide +kernel
/-- Cell 7 at j = 498: u = 35 + 498*256 = 127523, B = 73453330, arrivals 96/96. -/
theorem cell7_arrivals :
    iter 96 73453330 = 1 ∧ iter 96 661079969 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73453330 ↔ P 661079969 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 41, value 1048214. -/
theorem cell7_meet : iter 41 73453330 = iter 41 661079969 := by
  decide +kernel
/-- Cell 8 at j = 498: u = 419 + 498*512 = 255395, B = 147107602, arrivals 124/124. -/
theorem cell8_arrivals :
    iter 124 147107602 = 1 ∧ iter 124 1323968417 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147107602 ↔ P 1323968417 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 24852440. -/
theorem cell8_meet : iter 20 147107602 = iter 20 1323968417 := by
  decide +kernel
/-- Cell 9 at j = 498: u = 675 + 498*1024 = 510627, B = 294121234, arrivals 125/87. -/
theorem cell9_arrivals :
    iter 125 294121234 = 1 ∧ iter 87 2647091105 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294121234 ↔ P 2647091105 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 124, value 2. -/
theorem cell9_meet : iter 124 294121234 = iter 124 2647091105 := by
  decide +kernel
/-- Cell 10 at j = 498: u = 163 + 498*2048 = 1020067, B = 587558674, arrivals 134/99. -/
theorem cell10_arrivals :
    iter 134 587558674 = 1 ∧ iter 99 5288028065 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 587558674 ↔ P 5288028065 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 587558674 ≠ iter k 5288028065 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 498: u = 1187 + 498*4096 = 2040995, B = 1175613202, arrivals 162/135. -/
theorem cell11_arrivals :
    iter 162 1175613202 = 1 ∧ iter 135 10580518817 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1175613202 ↔ P 10580518817 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1175613202 ≠ iter k 10580518817 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 498: u = 7331 + 498*8192 = 4086947, B = 2354081554, arrivals 128/215. -/
theorem cell12_arrivals :
    iter 128 2354081554 = 1 ∧ iter 215 21186733985 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2354081554 ↔ P 21186733985 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2354081554 ≠ iter k 21186733985 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 498: u = 3235 + 498*16384 = 8162467, B = 4701581074, arrivals 194/102. -/
theorem cell13_arrivals :
    iter 194 4701581074 = 1 ∧ iter 102 42314229665 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4701581074 ↔ P 42314229665 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 193, value 2. -/
theorem cell13_meet : iter 193 4701581074 = iter 193 42314229665 := by
  decide +kernel
/-- Cell 14 at j = 498: u = 11427 + 498*32768 = 16329891, B = 9406017298, arrivals 119/203. -/
theorem cell14_arrivals :
    iter 119 9406017298 = 1 ∧ iter 203 84654155681 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9406017298 ↔ P 84654155681 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 202, value 2. -/
theorem cell14_meet : iter 202 9406017298 = iter 202 84654155681 := by
  decide +kernel
/-- Cell 16 at j = 498: u = 27811 + 498*131072 = 65301667, B = 37613760274, arrivals 102/167. -/
theorem cell16_arrivals :
    iter 102 37613760274 = 1 ∧ iter 167 338523842465 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37613760274 ↔ P 338523842465 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 37613760274 ≠ iter k 338523842465 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 498: u = 224419 + 498*262144 = 130772131, B = 75324747538, arrivals 198/122. -/
theorem cell17_arrivals :
    iter 198 75324747538 = 1 ∧ iter 122 677922727841 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75324747538 ↔ P 677922727841 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 197, value 2. -/
theorem cell17_meet : iter 197 75324747538 = iter 197 677922727841 := by
  decide +kernel
/-- Cell 18 at j = 498: u = 93347 + 498*524288 = 261188771, B = 150444732178, arrivals 180/180. -/
theorem cell18_arrivals :
    iter 180 150444732178 = 1 ∧ iter 180 1354002589601 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150444732178 ↔ P 1354002589601 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 49, value 75477467. -/
theorem cell18_meet : iter 49 150444732178 = iter 49 1354002589601 := by
  decide +kernel
/-- Cell 28 at j = 498: u = 409824419 + 498*452984832 = 225996270755, B = 130173851954962, arrivals 174/310. -/
theorem cell28_arrivals :
    iter 174 130173851954962 = 1 ∧ iter 310 1171564667594657 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130173851954962 ↔ P 1171564667594657 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 309, value 2. -/
theorem cell28_meet : iter 309 130173851954962 = iter 309 1171564667594657 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 498: [4, 10, 11, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9190162 ≠ iter k 82711457 ∧
    iter k 587558674 ≠ iter k 5288028065 ∧
    iter k 1175613202 ≠ iter k 10580518817 ∧
    iter k 2354081554 ≠ iter k 21186733985 ∧
    iter k 37613760274 ≠ iter k 338523842465 :=
  ⟨cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ498
