set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 24.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 24, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 24 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 24.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ24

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










/-- Cell 0 at j = 24: u = 0 + 24*2 = 48, B = 27730, arrivals 61/145. -/
theorem cell0_arrivals :
    iter 61 27730 = 1 ∧ iter 145 249569 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27730 ↔ P 249569 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 144, value 2. -/
theorem cell0_meet : iter 144 27730 = iter 144 249569 := by
  decide +kernel
/-- Cell 1 at j = 24: u = 1 + 24*4 = 97, B = 55954, arrivals 62/43. -/
theorem cell1_arrivals :
    iter 62 55954 = 1 ∧ iter 43 503585 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55954 ↔ P 503585 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 55954 ≠ iter k 503585 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 24: u = 7 + 24*8 = 199, B = 114706, arrivals 55/90. -/
theorem cell2_arrivals :
    iter 55 114706 = 1 ∧ iter 90 1032353 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114706 ↔ P 1032353 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 114706 ≠ iter k 1032353 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 24: u = 11 + 24*16 = 395, B = 227602, arrivals 167/167. -/
theorem cell3_arrivals :
    iter 167 227602 = 1 ∧ iter 167 2048417 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227602 ↔ P 2048417 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 52, value 10406. -/
theorem cell3_meet : iter 52 227602 = iter 52 2048417 := by
  decide +kernel
/-- Cell 4 at j = 24: u = 19 + 24*32 = 787, B = 453394, arrivals 76/76. -/
theorem cell4_arrivals :
    iter 76 453394 = 1 ∧ iter 76 4080545 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 453394 ↔ P 4080545 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 22, value 57449. -/
theorem cell4_meet : iter 22 453394 = iter 22 4080545 := by
  decide +kernel
/-- Cell 5 at j = 24: u = 3 + 24*64 = 1539, B = 886546, arrivals 80/80. -/
theorem cell5_arrivals :
    iter 80 886546 = 1 ∧ iter 80 7978913 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 886546 ↔ P 7978913 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 112331. -/
theorem cell5_meet : iter 22 886546 = iter 22 7978913 := by
  decide +kernel
/-- Cell 6 at j = 24: u = 99 + 24*128 = 3171, B = 1826578, arrivals 132/113. -/
theorem cell6_arrivals :
    iter 132 1826578 = 1 ∧ iter 113 16439201 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1826578 ↔ P 16439201 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 1826578 ≠ iter k 16439201 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 24: u = 35 + 24*256 = 6179, B = 3559186, arrivals 171/171. -/
theorem cell7_arrivals :
    iter 171 3559186 = 1 ∧ iter 171 32032673 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3559186 ↔ P 32032673 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 356321. -/
theorem cell7_meet : iter 16 3559186 = iter 16 32032673 := by
  decide +kernel
/-- Cell 8 at j = 24: u = 419 + 24*512 = 12707, B = 7319314, arrivals 77/77. -/
theorem cell8_arrivals :
    iter 77 7319314 = 1 ∧ iter 77 65873825 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7319314 ↔ P 65873825 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 549569. -/
theorem cell8_meet : iter 18 7319314 = iter 18 65873825 := by
  decide +kernel
/-- Cell 9 at j = 24: u = 675 + 24*1024 = 25251, B = 14544658, arrivals 78/78. -/
theorem cell9_arrivals :
    iter 78 14544658 = 1 ∧ iter 78 130901921 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14544658 ↔ P 130901921 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 55, value 344. -/
theorem cell9_meet : iter 55 14544658 = iter 55 130901921 := by
  decide +kernel
/-- Cell 10 at j = 24: u = 163 + 24*2048 = 49315, B = 28405522, arrivals 128/147. -/
theorem cell10_arrivals :
    iter 128 28405522 = 1 ∧ iter 147 255649697 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28405522 ↔ P 255649697 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 28405522 ≠ iter k 255649697 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 24: u = 1187 + 24*4096 = 99491, B = 57306898, arrivals 148/72. -/
theorem cell11_arrivals :
    iter 148 57306898 = 1 ∧ iter 72 515762081 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57306898 ↔ P 515762081 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 147, value 2. -/
theorem cell11_meet : iter 147 57306898 = iter 147 515762081 := by
  decide +kernel
/-- Cell 12 at j = 24: u = 7331 + 24*8192 = 203939, B = 117468946, arrivals 138/176. -/
theorem cell12_arrivals :
    iter 138 117468946 = 1 ∧ iter 176 1057220513 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117468946 ↔ P 1057220513 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 175, value 2. -/
theorem cell12_meet : iter 175 117468946 = iter 175 1057220513 := by
  decide +kernel
/-- Cell 13 at j = 24: u = 3235 + 24*16384 = 396451, B = 228355858, arrivals 120/150. -/
theorem cell13_arrivals :
    iter 120 228355858 = 1 ∧ iter 150 2055202721 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228355858 ↔ P 2055202721 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 149, value 2. -/
theorem cell13_meet : iter 149 228355858 = iter 149 2055202721 := by
  decide +kernel
/-- Cell 14 at j = 24: u = 11427 + 24*32768 = 797859, B = 459566866, arrivals 159/178. -/
theorem cell14_arrivals :
    iter 159 459566866 = 1 ∧ iter 178 4136101793 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 459566866 ↔ P 4136101793 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 459566866 ≠ iter k 4136101793 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 24: u = 27811 + 24*131072 = 3173539, B = 1827958546, arrivals 161/161. -/
theorem cell16_arrivals :
    iter 161 1827958546 = 1 ∧ iter 161 16451626913 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1827958546 ↔ P 16451626913 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 59, value 1958645. -/
theorem cell16_meet : iter 59 1827958546 = iter 59 16451626913 := by
  decide +kernel
/-- Cell 17 at j = 24: u = 224419 + 24*262144 = 6515875, B = 3753144082, arrivals 124/86. -/
theorem cell17_arrivals :
    iter 124 3753144082 = 1 ∧ iter 86 33778296737 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3753144082 ↔ P 33778296737 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 123, value 2. -/
theorem cell17_meet : iter 123 3753144082 = iter 123 33778296737 := by
  decide +kernel
/-- Cell 18 at j = 24: u = 93347 + 24*524288 = 12676259, B = 7301525266, arrivals 109/109. -/
theorem cell18_arrivals :
    iter 109 7301525266 = 1 ∧ iter 109 65713727393 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7301525266 ↔ P 65713727393 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 60, value 48296. -/
theorem cell18_meet : iter 60 7301525266 = iter 60 65713727393 := by
  decide +kernel
/-- Cell 28 at j = 24: u = 409824419 + 24*452984832 = 11281460387, B = 6498121182994, arrivals 271/195. -/
theorem cell28_arrivals :
    iter 271 6498121182994 = 1 ∧ iter 195 58483090646945 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6498121182994 ↔ P 58483090646945 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 270, value 2. -/
theorem cell28_meet : iter 270 6498121182994 = iter 270 58483090646945 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 24: [1, 2, 6, 10, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 55954 ≠ iter k 503585 ∧
    iter k 114706 ≠ iter k 1032353 ∧
    iter k 1826578 ≠ iter k 16439201 ∧
    iter k 28405522 ≠ iter k 255649697 ∧
    iter k 459566866 ≠ iter k 4136101793 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell10_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ24
