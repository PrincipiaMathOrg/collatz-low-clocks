set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1085.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1085, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1085 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1085.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1085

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










/-- Cell 0 at j = 1085: u = 0 + 1085*2 = 2170, B = 1250002, arrivals 114/217. -/
theorem cell0_arrivals :
    iter 114 1250002 = 1 ∧ iter 217 11250017 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1250002 ↔ P 11250017 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1250002 ≠ iter k 11250017 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1085: u = 1 + 1085*4 = 4341, B = 2500498, arrivals 161/161. -/
theorem cell1_arrivals :
    iter 161 2500498 = 1 ∧ iter 161 22504481 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2500498 ↔ P 22504481 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 103, value 31358. -/
theorem cell1_meet : iter 103 2500498 = iter 103 22504481 := by
  decide +kernel
/-- Cell 2 at j = 1085: u = 7 + 1085*8 = 8687, B = 5003794, arrivals 78/92. -/
theorem cell2_arrivals :
    iter 78 5003794 = 1 ∧ iter 92 45034145 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5003794 ↔ P 45034145 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 91, value 2. -/
theorem cell2_meet : iter 91 5003794 = iter 91 45034145 := by
  decide +kernel
/-- Cell 3 at j = 1085: u = 11 + 1085*16 = 17371, B = 10005778, arrivals 117/79. -/
theorem cell3_arrivals :
    iter 117 10005778 = 1 ∧ iter 79 90052001 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10005778 ↔ P 90052001 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 116, value 2. -/
theorem cell3_meet : iter 116 10005778 = iter 116 90052001 := by
  decide +kernel
/-- Cell 4 at j = 1085: u = 19 + 1085*32 = 34739, B = 20009746, arrivals 183/156. -/
theorem cell4_arrivals :
    iter 183 20009746 = 1 ∧ iter 156 180087713 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20009746 ↔ P 180087713 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 20009746 ≠ iter k 180087713 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1085: u = 3 + 1085*64 = 69443, B = 39999250, arrivals 184/184. -/
theorem cell5_arrivals :
    iter 184 39999250 = 1 ∧ iter 184 359993249 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39999250 ↔ P 359993249 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 118, value 47. -/
theorem cell5_meet : iter 118 39999250 = iter 118 359993249 := by
  decide +kernel
/-- Cell 6 at j = 1085: u = 99 + 1085*128 = 138979, B = 80051986, arrivals 112/112. -/
theorem cell6_arrivals :
    iter 112 80051986 = 1 ∧ iter 112 720467873 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80051986 ↔ P 720467873 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 4279088. -/
theorem cell6_meet : iter 28 80051986 = iter 28 720467873 := by
  decide +kernel
/-- Cell 7 at j = 1085: u = 35 + 1085*256 = 277795, B = 160010002, arrivals 186/113. -/
theorem cell7_arrivals :
    iter 186 160010002 = 1 ∧ iter 113 1440090017 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160010002 ↔ P 1440090017 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 160010002 ≠ iter k 1440090017 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1085: u = 419 + 1085*512 = 555939, B = 320220946, arrivals 84/214. -/
theorem cell8_arrivals :
    iter 84 320220946 = 1 ∧ iter 214 2881988513 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 320220946 ↔ P 2881988513 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 213, value 2. -/
theorem cell8_meet : iter 213 320220946 = iter 213 2881988513 := by
  decide +kernel
/-- Cell 9 at j = 1085: u = 675 + 1085*1024 = 1111715, B = 640347922, arrivals 85/115. -/
theorem cell9_arrivals :
    iter 85 640347922 = 1 ∧ iter 115 5763131297 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 640347922 ↔ P 5763131297 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 114, value 2. -/
theorem cell9_meet : iter 114 640347922 = iter 114 5763131297 := by
  decide +kernel
/-- Cell 10 at j = 1085: u = 163 + 1085*2048 = 2222243, B = 1280012050, arrivals 86/181. -/
theorem cell10_arrivals :
    iter 86 1280012050 = 1 ∧ iter 181 11520108449 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1280012050 ↔ P 11520108449 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1280012050 ≠ iter k 11520108449 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1085: u = 1187 + 1085*4096 = 4445347, B = 2560519954, arrivals 133/152. -/
theorem cell11_arrivals :
    iter 133 2560519954 = 1 ∧ iter 152 23044679585 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2560519954 ↔ P 23044679585 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2560519954 ≠ iter k 23044679585 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1085: u = 7331 + 1085*8192 = 8895651, B = 5123895058, arrivals 191/199. -/
theorem cell12_arrivals :
    iter 191 5123895058 = 1 ∧ iter 199 46115055521 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5123895058 ↔ P 46115055521 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 198, value 2. -/
theorem cell12_meet : iter 198 5123895058 = iter 198 46115055521 := by
  decide +kernel
/-- Cell 13 at j = 1085: u = 3235 + 1085*16384 = 17779875, B = 10241208082, arrivals 192/154. -/
theorem cell13_arrivals :
    iter 192 10241208082 = 1 ∧ iter 154 92170872737 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10241208082 ↔ P 92170872737 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 191, value 2. -/
theorem cell13_meet : iter 191 10241208082 = iter 191 92170872737 := by
  decide +kernel
/-- Cell 14 at j = 1085: u = 11427 + 1085*32768 = 35564707, B = 20485271314, arrivals 139/139. -/
theorem cell14_arrivals :
    iter 139 20485271314 = 1 ∧ iter 139 184367441825 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20485271314 ↔ P 184367441825 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 72, value 1953299. -/
theorem cell14_meet : iter 72 20485271314 = iter 72 184367441825 := by
  decide +kernel
/-- Cell 16 at j = 1085: u = 27811 + 1085*131072 = 142240931, B = 81930776338, arrivals 157/233. -/
theorem cell16_arrivals :
    iter 157 81930776338 = 1 ∧ iter 233 737376987041 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81930776338 ↔ P 737376987041 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 232, value 2. -/
theorem cell16_meet : iter 232 81930776338 = iter 232 737376987041 := by
  decide +kernel
/-- Cell 17 at j = 1085: u = 224419 + 1085*262144 = 284650659, B = 163958779666, arrivals 93/223. -/
theorem cell17_arrivals :
    iter 93 163958779666 = 1 ∧ iter 223 1475629016993 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163958779666 ↔ P 1475629016993 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 222, value 2. -/
theorem cell17_meet : iter 222 163958779666 = iter 222 1475629016993 := by
  decide +kernel
/-- Cell 18 at j = 1085: u = 93347 + 1085*524288 = 568945827, B = 327712796434, arrivals 224/124. -/
theorem cell18_arrivals :
    iter 224 327712796434 = 1 ∧ iter 124 2949415167905 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 327712796434 ↔ P 2949415167905 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 223, value 2. -/
theorem cell18_meet : iter 223 327712796434 = iter 223 2949415167905 := by
  decide +kernel
/-- Cell 28 at j = 1085: u = 409824419 + 1085*452984832 = 491898367139, B = 283333459472146, arrivals 229/183. -/
theorem cell28_arrivals :
    iter 229 283333459472146 = 1 ∧ iter 183 2550001135249313 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283333459472146 ↔ P 2550001135249313 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 228, value 2. -/
theorem cell28_meet : iter 228 283333459472146 = iter 228 2550001135249313 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1085: [0, 4, 7, 10, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1250002 ≠ iter k 11250017 ∧
    iter k 20009746 ≠ iter k 180087713 ∧
    iter k 160010002 ≠ iter k 1440090017 ∧
    iter k 1280012050 ≠ iter k 11520108449 ∧
    iter k 2560519954 ≠ iter k 23044679585 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ1085
