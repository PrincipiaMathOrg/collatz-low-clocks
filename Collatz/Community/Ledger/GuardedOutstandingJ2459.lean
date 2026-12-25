set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2459.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2459, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2459 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2459.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2459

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










/-- Cell 0 at j = 2459: u = 0 + 2459*2 = 4918, B = 2832850, arrivals 158/131. -/
theorem cell0_arrivals :
    iter 158 2832850 = 1 ∧ iter 131 25495649 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2832850 ↔ P 25495649 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2832850 ≠ iter k 25495649 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2459: u = 1 + 2459*4 = 9837, B = 5666194, arrivals 40/159. -/
theorem cell1_arrivals :
    iter 40 5666194 = 1 ∧ iter 159 50995745 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5666194 ↔ P 50995745 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5666194 ≠ iter k 50995745 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2459: u = 7 + 2459*8 = 19679, B = 11335186, arrivals 76/106. -/
theorem cell2_arrivals :
    iter 76 11335186 = 1 ∧ iter 106 102016673 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11335186 ↔ P 102016673 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 105, value 2. -/
theorem cell2_meet : iter 105 11335186 = iter 105 102016673 := by
  decide +kernel
/-- Cell 3 at j = 2459: u = 11 + 2459*16 = 39355, B = 22668562, arrivals 142/96. -/
theorem cell3_arrivals :
    iter 142 22668562 = 1 ∧ iter 96 204017057 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22668562 ↔ P 204017057 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 141, value 2. -/
theorem cell3_meet : iter 141 22668562 = iter 141 204017057 := by
  decide +kernel
/-- Cell 4 at j = 2459: u = 19 + 2459*32 = 78707, B = 45335314, arrivals 124/135. -/
theorem cell4_arrivals :
    iter 124 45335314 = 1 ∧ iter 135 408017825 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45335314 ↔ P 408017825 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 45335314 ≠ iter k 408017825 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2459: u = 3 + 2459*64 = 157379, B = 90650386, arrivals 228/228. -/
theorem cell5_arrivals :
    iter 228 90650386 = 1 ∧ iter 228 815853473 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90650386 ↔ P 815853473 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 38, value 1149887. -/
theorem cell5_meet : iter 38 90650386 = iter 38 815853473 := by
  decide +kernel
/-- Cell 6 at j = 2459: u = 99 + 2459*128 = 314851, B = 181354258, arrivals 145/107. -/
theorem cell6_arrivals :
    iter 145 181354258 = 1 ∧ iter 107 1632188321 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181354258 ↔ P 1632188321 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 144, value 2. -/
theorem cell6_meet : iter 144 181354258 = iter 144 1632188321 := by
  decide +kernel
/-- Cell 7 at j = 2459: u = 35 + 2459*256 = 629539, B = 362614546, arrivals 160/160. -/
theorem cell7_arrivals :
    iter 160 362614546 = 1 ∧ iter 160 3263530913 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 362614546 ↔ P 3263530913 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 24, value 930390806. -/
theorem cell7_meet : iter 24 362614546 = iter 24 3263530913 := by
  decide +kernel
/-- Cell 8 at j = 2459: u = 419 + 2459*512 = 1259427, B = 725430034, arrivals 82/109. -/
theorem cell8_arrivals :
    iter 82 725430034 = 1 ∧ iter 109 6528870305 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 725430034 ↔ P 6528870305 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 725430034 ≠ iter k 6528870305 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2459: u = 675 + 2459*1024 = 2518691, B = 1450766098, arrivals 148/129. -/
theorem cell9_arrivals :
    iter 148 1450766098 = 1 ∧ iter 129 13056894881 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1450766098 ↔ P 13056894881 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1450766098 ≠ iter k 13056894881 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2459: u = 163 + 2459*2048 = 5036195, B = 2900848402, arrivals 141/141. -/
theorem cell10_arrivals :
    iter 141 2900848402 = 1 ∧ iter 141 26107635617 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2900848402 ↔ P 26107635617 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 113, value 11846. -/
theorem cell10_meet : iter 113 2900848402 = iter 113 26107635617 := by
  decide +kernel
/-- Cell 11 at j = 2459: u = 1187 + 2459*4096 = 10073251, B = 5802192658, arrivals 131/180. -/
theorem cell11_arrivals :
    iter 131 5802192658 = 1 ∧ iter 180 52219733921 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5802192658 ↔ P 52219733921 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5802192658 ≠ iter k 52219733921 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2459: u = 7331 + 2459*8192 = 20151459, B = 11607240466, arrivals 116/113. -/
theorem cell12_arrivals :
    iter 116 11607240466 = 1 ∧ iter 113 104465164193 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11607240466 ↔ P 104465164193 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11607240466 ≠ iter k 104465164193 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2459: u = 3235 + 2459*16384 = 40291491, B = 23207898898, arrivals 117/293. -/
theorem cell13_arrivals :
    iter 117 23207898898 = 1 ∧ iter 293 208871090081 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23207898898 ↔ P 208871090081 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 292, value 2. -/
theorem cell13_meet : iter 292 23207898898 = iter 292 208871090081 := by
  decide +kernel
/-- Cell 14 at j = 2459: u = 11427 + 2459*32768 = 80587939, B = 46418652946, arrivals 115/153. -/
theorem cell14_arrivals :
    iter 115 46418652946 = 1 ∧ iter 153 417767876513 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46418652946 ↔ P 417767876513 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 152, value 2. -/
theorem cell14_meet : iter 152 46418652946 = iter 152 417767876513 := by
  decide +kernel
/-- Cell 16 at j = 2459: u = 27811 + 2459*131072 = 322333859, B = 185664302866, arrivals 174/174. -/
theorem cell16_arrivals :
    iter 174 185664302866 = 1 ∧ iter 174 1670978725793 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185664302866 ↔ P 1670978725793 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 367572989. -/
theorem cell16_meet : iter 28 185664302866 = iter 28 1670978725793 := by
  decide +kernel
/-- Cell 17 at j = 2459: u = 224419 + 2459*262144 = 644836515, B = 371425832722, arrivals 148/194. -/
theorem cell17_arrivals :
    iter 148 371425832722 = 1 ∧ iter 194 3342832494497 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 371425832722 ↔ P 3342832494497 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 193, value 2. -/
theorem cell17_meet : iter 193 371425832722 = iter 193 3342832494497 := by
  decide +kernel
/-- Cell 18 at j = 2459: u = 93347 + 2459*524288 = 1289317539, B = 742646902546, arrivals 92/241. -/
theorem cell18_arrivals :
    iter 92 742646902546 = 1 ∧ iter 241 6683822122913 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 742646902546 ↔ P 6683822122913 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 742646902546 ≠ iter k 6683822122913 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2459: u = 409824419 + 2459*452984832 = 1114299526307, B = 641836527152914, arrivals 181/192. -/
theorem cell28_arrivals :
    iter 181 641836527152914 = 1 ∧ iter 192 5776528744376225 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 641836527152914 ↔ P 5776528744376225 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 641836527152914 ≠ iter k 5776528744376225 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2459: [0, 1, 4, 8, 9, 11, 12, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2832850 ≠ iter k 25495649 ∧
    iter k 5666194 ≠ iter k 50995745 ∧
    iter k 45335314 ≠ iter k 408017825 ∧
    iter k 725430034 ≠ iter k 6528870305 ∧
    iter k 1450766098 ≠ iter k 13056894881 ∧
    iter k 5802192658 ≠ iter k 52219733921 ∧
    iter k 11607240466 ≠ iter k 104465164193 ∧
    iter k 742646902546 ≠ iter k 6683822122913 ∧
    iter k 641836527152914 ≠ iter k 5776528744376225 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2459
