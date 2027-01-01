set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1221.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1221, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1221 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1221.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1221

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










/-- Cell 0 at j = 1221: u = 0 + 1221*2 = 2442, B = 1406674, arrivals 103/87. -/
theorem cell0_arrivals :
    iter 103 1406674 = 1 ∧ iter 87 12660065 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1406674 ↔ P 12660065 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 102, value 2. -/
theorem cell0_meet : iter 102 1406674 = iter 102 12660065 := by
  decide +kernel
/-- Cell 1 at j = 1221: u = 1 + 1221*4 = 4885, B = 2813842, arrivals 120/120. -/
theorem cell1_arrivals :
    iter 120 2813842 = 1 ∧ iter 120 25324577 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2813842 ↔ P 25324577 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 41, value 120467. -/
theorem cell1_meet : iter 41 2813842 = iter 41 25324577 := by
  decide +kernel
/-- Cell 2 at j = 1221: u = 7 + 1221*8 = 9775, B = 5630482, arrivals 105/89. -/
theorem cell2_arrivals :
    iter 105 5630482 = 1 ∧ iter 89 50674337 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5630482 ↔ P 50674337 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 104, value 2. -/
theorem cell2_meet : iter 104 5630482 = iter 104 50674337 := by
  decide +kernel
/-- Cell 3 at j = 1221: u = 11 + 1221*16 = 19547, B = 11259154, arrivals 90/122. -/
theorem cell3_arrivals :
    iter 90 11259154 = 1 ∧ iter 122 101332385 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11259154 ↔ P 101332385 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 121, value 2. -/
theorem cell3_meet : iter 121 11259154 = iter 121 101332385 := by
  decide +kernel
/-- Cell 4 at j = 1221: u = 19 + 1221*32 = 39091, B = 22516498, arrivals 91/91. -/
theorem cell4_arrivals :
    iter 91 22516498 = 1 ∧ iter 91 202648481 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22516498 ↔ P 202648481 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 35, value 2284949. -/
theorem cell4_meet : iter 35 22516498 = iter 35 202648481 := by
  decide +kernel
/-- Cell 5 at j = 1221: u = 3 + 1221*64 = 78147, B = 45012754, arrivals 208/189. -/
theorem cell5_arrivals :
    iter 208 45012754 = 1 ∧ iter 189 405114785 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45012754 ↔ P 405114785 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 45012754 ≠ iter k 405114785 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1221: u = 99 + 1221*128 = 156387, B = 90078994, arrivals 209/93. -/
theorem cell6_arrivals :
    iter 209 90078994 = 1 ∧ iter 93 810710945 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90078994 ↔ P 810710945 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 208, value 2. -/
theorem cell6_meet : iter 208 90078994 = iter 208 810710945 := by
  decide +kernel
/-- Cell 7 at j = 1221: u = 35 + 1221*256 = 312611, B = 180064018, arrivals 145/94. -/
theorem cell7_arrivals :
    iter 145 180064018 = 1 ∧ iter 94 1620576161 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180064018 ↔ P 1620576161 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 180064018 ≠ iter k 1620576161 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1221: u = 419 + 1221*512 = 625571, B = 360328978, arrivals 203/192. -/
theorem cell8_arrivals :
    iter 203 360328978 = 1 ∧ iter 192 3242960801 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 360328978 ↔ P 3242960801 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 360328978 ≠ iter k 3242960801 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1221: u = 675 + 1221*1024 = 1250979, B = 720563986, arrivals 96/204. -/
theorem cell9_arrivals :
    iter 96 720563986 = 1 ∧ iter 204 6485075873 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 720563986 ↔ P 6485075873 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 203, value 2. -/
theorem cell9_meet : iter 203 720563986 = iter 203 6485075873 := by
  decide +kernel
/-- Cell 10 at j = 1221: u = 163 + 1221*2048 = 2500771, B = 1440444178, arrivals 148/148. -/
theorem cell10_arrivals :
    iter 148 1440444178 = 1 ∧ iter 148 12963997601 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1440444178 ↔ P 12963997601 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 126, value 524. -/
theorem cell10_meet : iter 126 1440444178 = iter 126 12963997601 := by
  decide +kernel
/-- Cell 11 at j = 1221: u = 1187 + 1221*4096 = 5002403, B = 2881384210, arrivals 149/130. -/
theorem cell11_arrivals :
    iter 149 2881384210 = 1 ∧ iter 130 25932457889 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2881384210 ↔ P 25932457889 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2881384210 ≠ iter k 25932457889 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1221: u = 7331 + 1221*8192 = 10009763, B = 5765623570, arrivals 188/199. -/
theorem cell12_arrivals :
    iter 188 5765623570 = 1 ∧ iter 199 51890612129 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5765623570 ↔ P 51890612129 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5765623570 ≠ iter k 51890612129 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1221: u = 3235 + 1221*16384 = 20008099, B = 11524665106, arrivals 197/154. -/
theorem cell13_arrivals :
    iter 197 11524665106 = 1 ∧ iter 154 103721985953 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11524665106 ↔ P 103721985953 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 11524665106 ≠ iter k 103721985953 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1221: u = 11427 + 1221*32768 = 40021155, B = 23052185362, arrivals 190/101. -/
theorem cell14_arrivals :
    iter 190 23052185362 = 1 ∧ iter 101 207469668257 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23052185362 ↔ P 207469668257 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 23052185362 ≠ iter k 207469668257 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1221: u = 27811 + 1221*131072 = 160066723, B = 92198432530, arrivals 192/154. -/
theorem cell16_arrivals :
    iter 192 92198432530 = 1 ∧ iter 154 829785892769 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92198432530 ↔ P 829785892769 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 191, value 2. -/
theorem cell16_meet : iter 191 92198432530 = iter 191 829785892769 := by
  decide +kernel
/-- Cell 17 at j = 1221: u = 224419 + 1221*262144 = 320302243, B = 184494092050, arrivals 104/136. -/
theorem cell17_arrivals :
    iter 104 184494092050 = 1 ∧ iter 136 1660446828449 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184494092050 ↔ P 1660446828449 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 135, value 2. -/
theorem cell17_meet : iter 135 184494092050 = iter 135 1660446828449 := by
  decide +kernel
/-- Cell 18 at j = 1221: u = 93347 + 1221*524288 = 640248995, B = 368783421202, arrivals 194/240. -/
theorem cell18_arrivals :
    iter 194 368783421202 = 1 ∧ iter 240 3319050790817 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 368783421202 ↔ P 3319050790817 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 239, value 2. -/
theorem cell18_meet : iter 239 368783421202 = iter 239 3319050790817 := by
  decide +kernel
/-- Cell 28 at j = 1221: u = 409824419 + 1221*452984832 = 553504304291, B = 318818479271698, arrivals 161/161. -/
theorem cell28_arrivals :
    iter 161 318818479271698 = 1 ∧ iter 161 2869366313445281 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 318818479271698 ↔ P 2869366313445281 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 60, value 702904574. -/
theorem cell28_meet : iter 60 318818479271698 = iter 60 2869366313445281 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1221: [5, 7, 8, 11, 12, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 45012754 ≠ iter k 405114785 ∧
    iter k 180064018 ≠ iter k 1620576161 ∧
    iter k 360328978 ≠ iter k 3242960801 ∧
    iter k 2881384210 ≠ iter k 25932457889 ∧
    iter k 5765623570 ≠ iter k 51890612129 ∧
    iter k 11524665106 ≠ iter k 103721985953 ∧
    iter k 23052185362 ≠ iter k 207469668257 :=
  ⟨cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1221
