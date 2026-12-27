set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 258.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 258, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 258 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 258.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ258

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










/-- Cell 0 at j = 258: u = 0 + 258*2 = 516, B = 297298, arrivals 93/112. -/
theorem cell0_arrivals :
    iter 93 297298 = 1 ∧ iter 112 2675681 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297298 ↔ P 2675681 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 297298 ≠ iter k 2675681 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 258: u = 1 + 258*4 = 1033, B = 595090, arrivals 105/105. -/
theorem cell1_arrivals :
    iter 105 595090 = 1 ∧ iter 105 5355809 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 595090 ↔ P 5355809 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 24, value 6284. -/
theorem cell1_meet : iter 24 595090 = iter 24 5355809 := by
  decide +kernel
/-- Cell 2 at j = 258: u = 7 + 258*8 = 2071, B = 1192978, arrivals 68/144. -/
theorem cell2_arrivals :
    iter 68 1192978 = 1 ∧ iter 144 10736801 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1192978 ↔ P 10736801 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 143, value 2. -/
theorem cell2_meet : iter 143 1192978 = iter 143 10736801 := by
  decide +kernel
/-- Cell 3 at j = 258: u = 11 + 258*16 = 4139, B = 2384146, arrivals 153/96. -/
theorem cell3_arrivals :
    iter 153 2384146 = 1 ∧ iter 96 21457313 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2384146 ↔ P 21457313 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2384146 ≠ iter k 21457313 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 258: u = 19 + 258*32 = 8275, B = 4766482, arrivals 54/119. -/
theorem cell4_arrivals :
    iter 54 4766482 = 1 ∧ iter 119 42898337 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4766482 ↔ P 42898337 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 4766482 ≠ iter k 42898337 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 258: u = 3 + 258*64 = 16515, B = 9512722, arrivals 85/101. -/
theorem cell5_arrivals :
    iter 85 9512722 = 1 ∧ iter 101 85614497 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9512722 ↔ P 85614497 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 100, value 2. -/
theorem cell5_meet : iter 100 9512722 = iter 100 85614497 := by
  decide +kernel
/-- Cell 6 at j = 258: u = 99 + 258*128 = 33123, B = 19078930, arrivals 175/156. -/
theorem cell6_arrivals :
    iter 175 19078930 = 1 ∧ iter 156 171710369 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19078930 ↔ P 171710369 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 19078930 ≠ iter k 171710369 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 258: u = 35 + 258*256 = 66083, B = 38063890, arrivals 138/111. -/
theorem cell7_arrivals :
    iter 138 38063890 = 1 ∧ iter 111 342575009 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38063890 ↔ P 342575009 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 38063890 ≠ iter k 342575009 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 258: u = 419 + 258*512 = 132515, B = 76328722, arrivals 158/177. -/
theorem cell8_arrivals :
    iter 158 76328722 = 1 ∧ iter 177 686958497 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76328722 ↔ P 686958497 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 76328722 ≠ iter k 686958497 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 258: u = 675 + 258*1024 = 264867, B = 152563474, arrivals 159/89. -/
theorem cell9_arrivals :
    iter 159 152563474 = 1 ∧ iter 89 1373071265 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152563474 ↔ P 1373071265 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 158, value 2. -/
theorem cell9_meet : iter 158 152563474 = iter 158 1373071265 := by
  decide +kernel
/-- Cell 10 at j = 258: u = 163 + 258*2048 = 528547, B = 304443154, arrivals 114/179. -/
theorem cell10_arrivals :
    iter 114 304443154 = 1 ∧ iter 179 2739988385 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304443154 ↔ P 2739988385 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 304443154 ≠ iter k 2739988385 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 258: u = 1187 + 258*4096 = 1057955, B = 609382162, arrivals 123/161. -/
theorem cell11_arrivals :
    iter 123 609382162 = 1 ∧ iter 161 5484439457 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 609382162 ↔ P 5484439457 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 160, value 2. -/
theorem cell11_meet : iter 160 609382162 = iter 160 5484439457 := by
  decide +kernel
/-- Cell 12 at j = 258: u = 7331 + 258*8192 = 2120867, B = 1221619474, arrivals 154/162. -/
theorem cell12_arrivals :
    iter 154 1221619474 = 1 ∧ iter 162 10994575265 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1221619474 ↔ P 10994575265 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 161, value 2. -/
theorem cell12_meet : iter 161 1221619474 = iter 161 10994575265 := by
  decide +kernel
/-- Cell 13 at j = 258: u = 3235 + 258*16384 = 4230307, B = 2436656914, arrivals 144/125. -/
theorem cell13_arrivals :
    iter 144 2436656914 = 1 ∧ iter 125 21929912225 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2436656914 ↔ P 21929912225 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2436656914 ≠ iter k 21929912225 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 258: u = 11427 + 258*32768 = 8465571, B = 4876168978, arrivals 183/126. -/
theorem cell14_arrivals :
    iter 183 4876168978 = 1 ∧ iter 126 43885520801 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4876168978 ↔ P 43885520801 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 4876168978 ≠ iter k 43885520801 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 258: u = 27811 + 258*131072 = 33844387, B = 19494366994, arrivals 109/109. -/
theorem cell16_arrivals :
    iter 109 19494366994 = 1 ∧ iter 109 175449302945 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19494366994 ↔ P 175449302945 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 28945802. -/
theorem cell16_meet : iter 30 19494366994 = iter 30 175449302945 := by
  decide +kernel
/-- Cell 17 at j = 258: u = 224419 + 258*262144 = 67857571, B = 39085960978, arrivals 113/194. -/
theorem cell17_arrivals :
    iter 113 39085960978 = 1 ∧ iter 194 351773648801 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39085960978 ↔ P 351773648801 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 39085960978 ≠ iter k 351773648801 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 258: u = 93347 + 258*524288 = 135359651, B = 77967159058, arrivals 168/187. -/
theorem cell18_arrivals :
    iter 168 77967159058 = 1 ∧ iter 187 701704431521 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77967159058 ↔ P 701704431521 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 77967159058 ≠ iter k 701704431521 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 258: u = 409824419 + 258*452984832 = 117279911075, B = 67553228779282, arrivals 276/135. -/
theorem cell28_arrivals :
    iter 276 67553228779282 = 1 ∧ iter 135 607979059013537 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67553228779282 ↔ P 607979059013537 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 67553228779282 ≠ iter k 607979059013537 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 12 opposite-parity cells at j = 258: [0, 3, 4, 6, 7, 8, 10, 13, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 297298 ≠ iter k 2675681 ∧
    iter k 2384146 ≠ iter k 21457313 ∧
    iter k 4766482 ≠ iter k 42898337 ∧
    iter k 19078930 ≠ iter k 171710369 ∧
    iter k 38063890 ≠ iter k 342575009 ∧
    iter k 76328722 ≠ iter k 686958497 ∧
    iter k 304443154 ≠ iter k 2739988385 ∧
    iter k 2436656914 ≠ iter k 21929912225 ∧
    iter k 4876168978 ≠ iter k 43885520801 ∧
    iter k 39085960978 ≠ iter k 351773648801 ∧
    iter k 77967159058 ≠ iter k 701704431521 ∧
    iter k 67553228779282 ≠ iter k 607979059013537 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ258
