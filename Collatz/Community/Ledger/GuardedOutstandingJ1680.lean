set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1680.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1680, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1680 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1680.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1680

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










/-- Cell 0 at j = 1680: u = 0 + 1680*2 = 3360, B = 1935442, arrivals 121/121. -/
theorem cell0_arrivals :
    iter 121 1935442 = 1 ∧ iter 121 17418977 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1935442 ↔ P 17418977 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 45, value 139826. -/
theorem cell0_meet : iter 45 1935442 = iter 45 17418977 := by
  decide +kernel
/-- Cell 1 at j = 1680: u = 1 + 1680*4 = 6721, B = 3871378, arrivals 87/122. -/
theorem cell1_arrivals :
    iter 87 3871378 = 1 ∧ iter 122 34842401 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3871378 ↔ P 34842401 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3871378 ≠ iter k 34842401 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1680: u = 7 + 1680*8 = 13447, B = 7745554, arrivals 226/123. -/
theorem cell2_arrivals :
    iter 226 7745554 = 1 ∧ iter 123 69709985 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7745554 ↔ P 69709985 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7745554 ≠ iter k 69709985 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1680: u = 11 + 1680*16 = 26891, B = 15489298, arrivals 86/86. -/
theorem cell3_arrivals :
    iter 86 15489298 = 1 ∧ iter 86 139403681 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15489298 ↔ P 139403681 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 24, value 1471934. -/
theorem cell3_meet : iter 24 15489298 = iter 24 139403681 := by
  decide +kernel
/-- Cell 4 at j = 1680: u = 19 + 1680*32 = 53779, B = 30976786, arrivals 125/87. -/
theorem cell4_arrivals :
    iter 125 30976786 = 1 ∧ iter 87 278791073 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30976786 ↔ P 278791073 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 124, value 2. -/
theorem cell4_meet : iter 124 30976786 = iter 124 278791073 := by
  decide +kernel
/-- Cell 5 at j = 1680: u = 3 + 1680*64 = 107523, B = 61933330, arrivals 164/164. -/
theorem cell5_arrivals :
    iter 164 61933330 = 1 ∧ iter 164 557399969 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61933330 ↔ P 557399969 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 78, value 2492. -/
theorem cell5_meet : iter 78 61933330 = iter 78 557399969 := by
  decide +kernel
/-- Cell 6 at j = 1680: u = 99 + 1680*128 = 215139, B = 123920146, arrivals 154/165. -/
theorem cell6_arrivals :
    iter 154 123920146 = 1 ∧ iter 165 1115281313 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123920146 ↔ P 1115281313 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 123920146 ≠ iter k 1115281313 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1680: u = 35 + 1680*256 = 430115, B = 247746322, arrivals 166/166. -/
theorem cell7_arrivals :
    iter 166 247746322 = 1 ∧ iter 166 2229716897 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247746322 ↔ P 2229716897 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 24802607. -/
theorem cell7_meet : iter 16 247746322 = iter 16 2229716897 := by
  decide +kernel
/-- Cell 8 at j = 1680: u = 419 + 1680*512 = 860579, B = 495693586, arrivals 186/186. -/
theorem cell8_arrivals :
    iter 186 495693586 = 1 ∧ iter 186 4461242273 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 495693586 ↔ P 4461242273 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 37218998. -/
theorem cell8_meet : iter 18 495693586 = iter 18 4461242273 := by
  decide +kernel
/-- Cell 9 at j = 1680: u = 675 + 1680*1024 = 1720995, B = 991293202, arrivals 168/141. -/
theorem cell9_arrivals :
    iter 168 991293202 = 1 ∧ iter 141 8921638817 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 991293202 ↔ P 8921638817 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 991293202 ≠ iter k 8921638817 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1680: u = 163 + 1680*2048 = 3440803, B = 1981902610, arrivals 93/272. -/
theorem cell10_arrivals :
    iter 93 1981902610 = 1 ∧ iter 272 17837123489 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1981902610 ↔ P 17837123489 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1981902610 ≠ iter k 17837123489 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1680: u = 1187 + 1680*4096 = 6882467, B = 3964301074, arrivals 94/132. -/
theorem cell11_arrivals :
    iter 94 3964301074 = 1 ∧ iter 132 35678709665 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3964301074 ↔ P 35678709665 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 131, value 2. -/
theorem cell11_meet : iter 131 3964301074 = iter 131 35678709665 := by
  decide +kernel
/-- Cell 12 at j = 1680: u = 7331 + 1680*8192 = 13769891, B = 7931457298, arrivals 236/236. -/
theorem cell12_arrivals :
    iter 236 7931457298 = 1 ∧ iter 236 71383115681 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7931457298 ↔ P 71383115681 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 71, value 1512551. -/
theorem cell12_meet : iter 71 7931457298 = iter 71 71383115681 := by
  decide +kernel
/-- Cell 13 at j = 1680: u = 3235 + 1680*16384 = 27528355, B = 15856332562, arrivals 237/237. -/
theorem cell13_arrivals :
    iter 237 15856332562 = 1 ∧ iter 237 142706993057 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15856332562 ↔ P 142706993057 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 144, value 1298. -/
theorem cell13_meet : iter 144 15856332562 = iter 144 142706993057 := by
  decide +kernel
/-- Cell 14 at j = 1680: u = 11427 + 1680*32768 = 55061667, B = 31715520274, arrivals 135/100. -/
theorem cell14_arrivals :
    iter 135 31715520274 = 1 ∧ iter 100 285439682465 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31715520274 ↔ P 285439682465 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 31715520274 ≠ iter k 285439682465 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1680: u = 27811 + 1680*131072 = 220228771, B = 126851772178, arrivals 286/286. -/
theorem cell16_arrivals :
    iter 286 126851772178 = 1 ∧ iter 286 1141665949601 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126851772178 ↔ P 1141665949601 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 100, value 5818952. -/
theorem cell16_meet : iter 100 126851772178 = iter 100 1141665949601 := by
  decide +kernel
/-- Cell 17 at j = 1680: u = 224419 + 1680*262144 = 440626339, B = 253800771346, arrivals 103/222. -/
theorem cell17_arrivals :
    iter 103 253800771346 = 1 ∧ iter 222 2284206942113 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253800771346 ↔ P 2284206942113 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 253800771346 ≠ iter k 2284206942113 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1680: u = 93347 + 1680*524288 = 880897187, B = 507396779794, arrivals 139/242. -/
theorem cell18_arrivals :
    iter 139 507396779794 = 1 ∧ iter 242 4566571018145 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 507396779794 ↔ P 4566571018145 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 507396779794 ≠ iter k 4566571018145 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1680: u = 409824419 + 1680*452984832 = 761424342179, B = 438580421095186, arrivals 228/209. -/
theorem cell28_arrivals :
    iter 228 438580421095186 = 1 ∧ iter 209 3947223789856673 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 438580421095186 ↔ P 3947223789856673 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 438580421095186 ≠ iter k 3947223789856673 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1680: [1, 2, 6, 9, 10, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3871378 ≠ iter k 34842401 ∧
    iter k 7745554 ≠ iter k 69709985 ∧
    iter k 123920146 ≠ iter k 1115281313 ∧
    iter k 991293202 ≠ iter k 8921638817 ∧
    iter k 1981902610 ≠ iter k 17837123489 ∧
    iter k 31715520274 ≠ iter k 285439682465 ∧
    iter k 253800771346 ≠ iter k 2284206942113 ∧
    iter k 507396779794 ≠ iter k 4566571018145 ∧
    iter k 438580421095186 ≠ iter k 3947223789856673 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1680
