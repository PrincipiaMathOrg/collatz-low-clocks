set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1905.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1905, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1905 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1905.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1905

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










/-- Cell 0 at j = 1905: u = 0 + 1905*2 = 3810, B = 2194642, arrivals 129/129. -/
theorem cell0_arrivals :
    iter 129 2194642 = 1 ∧ iter 129 19751777 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2194642 ↔ P 19751777 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 57, value 9407. -/
theorem cell0_meet : iter 57 2194642 = iter 57 19751777 := by
  decide +kernel
/-- Cell 1 at j = 1905: u = 1 + 1905*4 = 7621, B = 4389778, arrivals 119/65. -/
theorem cell1_arrivals :
    iter 119 4389778 = 1 ∧ iter 65 39508001 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4389778 ↔ P 39508001 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 118, value 2. -/
theorem cell1_meet : iter 118 4389778 = iter 118 39508001 := by
  decide +kernel
/-- Cell 2 at j = 1905: u = 7 + 1905*8 = 15247, B = 8782354, arrivals 131/85. -/
theorem cell2_arrivals :
    iter 131 8782354 = 1 ∧ iter 85 79041185 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8782354 ↔ P 79041185 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 130, value 2. -/
theorem cell2_meet : iter 130 8782354 = iter 130 79041185 := by
  decide +kernel
/-- Cell 3 at j = 1905: u = 11 + 1905*16 = 30491, B = 17562898, arrivals 86/216. -/
theorem cell3_arrivals :
    iter 86 17562898 = 1 ∧ iter 216 158066081 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17562898 ↔ P 158066081 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 215, value 2. -/
theorem cell3_meet : iter 215 17562898 = iter 215 158066081 := by
  decide +kernel
/-- Cell 4 at j = 1905: u = 19 + 1905*32 = 60979, B = 35123986, arrivals 225/84. -/
theorem cell4_arrivals :
    iter 225 35123986 = 1 ∧ iter 84 316115873 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35123986 ↔ P 316115873 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 35123986 ≠ iter k 316115873 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1905: u = 3 + 1905*64 = 121923, B = 70227730, arrivals 188/134. -/
theorem cell5_arrivals :
    iter 188 70227730 = 1 ∧ iter 134 632049569 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70227730 ↔ P 632049569 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 187, value 2. -/
theorem cell5_meet : iter 187 70227730 = iter 187 632049569 := by
  decide +kernel
/-- Cell 6 at j = 1905: u = 99 + 1905*128 = 243939, B = 140508946, arrivals 86/86. -/
theorem cell6_arrivals :
    iter 86 140508946 = 1 ∧ iter 86 1264580513 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140508946 ↔ P 1264580513 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 7510745. -/
theorem cell6_meet : iter 28 140508946 = iter 28 1264580513 := by
  decide +kernel
/-- Cell 7 at j = 1905: u = 35 + 1905*256 = 487715, B = 280923922, arrivals 190/190. -/
theorem cell7_arrivals :
    iter 190 280923922 = 1 ∧ iter 190 2528315297 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280923922 ↔ P 2528315297 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 42186170. -/
theorem cell7_meet : iter 17 280923922 = iter 17 2528315297 := by
  decide +kernel
/-- Cell 8 at j = 1905: u = 419 + 1905*512 = 975779, B = 562048786, arrivals 137/137. -/
theorem cell8_arrivals :
    iter 137 562048786 = 1 ∧ iter 137 5058439073 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 562048786 ↔ P 5058439073 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 47476415. -/
theorem cell8_meet : iter 21 562048786 = iter 21 5058439073 := by
  decide +kernel
/-- Cell 9 at j = 1905: u = 675 + 1905*1024 = 1951395, B = 1124003602, arrivals 184/184. -/
theorem cell9_arrivals :
    iter 184 1124003602 = 1 ∧ iter 184 10116032417 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1124003602 ↔ P 10116032417 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 47472446. -/
theorem cell9_meet : iter 22 1124003602 = iter 22 10116032417 := by
  decide +kernel
/-- Cell 10 at j = 1905: u = 163 + 1905*2048 = 3901603, B = 2247323410, arrivals 139/296. -/
theorem cell10_arrivals :
    iter 139 2247323410 = 1 ∧ iter 296 20225910689 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2247323410 ↔ P 20225910689 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2247323410 ≠ iter k 20225910689 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1905: u = 1187 + 1905*4096 = 7804067, B = 4495142674, arrivals 213/110. -/
theorem cell11_arrivals :
    iter 213 4495142674 = 1 ∧ iter 110 40456284065 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4495142674 ↔ P 40456284065 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4495142674 ≠ iter k 40456284065 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1905: u = 7331 + 1905*8192 = 15613091, B = 8993140498, arrivals 141/222. -/
theorem cell12_arrivals :
    iter 141 8993140498 = 1 ∧ iter 222 80938264481 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8993140498 ↔ P 80938264481 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8993140498 ≠ iter k 80938264481 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1905: u = 3235 + 1905*16384 = 31214755, B = 17979698962, arrivals 112/131. -/
theorem cell13_arrivals :
    iter 112 17979698962 = 1 ∧ iter 131 161817290657 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17979698962 ↔ P 161817290657 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17979698962 ≠ iter k 161817290657 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1905: u = 11427 + 1905*32768 = 62434467, B = 35962253074, arrivals 216/216. -/
theorem cell14_arrivals :
    iter 216 35962253074 = 1 ∧ iter 216 323660277665 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35962253074 ↔ P 323660277665 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 125, value 26129. -/
theorem cell14_meet : iter 125 35962253074 = iter 125 323660277665 := by
  decide +kernel
/-- Cell 16 at j = 1905: u = 27811 + 1905*131072 = 249719971, B = 143838703378, arrivals 145/161. -/
theorem cell16_arrivals :
    iter 145 143838703378 = 1 ∧ iter 161 1294548330401 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143838703378 ↔ P 1294548330401 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 160, value 2. -/
theorem cell16_meet : iter 160 143838703378 = iter 160 1294548330401 := by
  decide +kernel
/-- Cell 17 at j = 1905: u = 224419 + 1905*262144 = 499608739, B = 287774633746, arrivals 100/173. -/
theorem cell17_arrivals :
    iter 100 287774633746 = 1 ∧ iter 173 2589971703713 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287774633746 ↔ P 2589971703713 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 287774633746 ≠ iter k 2589971703713 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1905: u = 93347 + 1905*524288 = 998861987, B = 575344504594, arrivals 147/258. -/
theorem cell18_arrivals :
    iter 147 575344504594 = 1 ∧ iter 258 5178100541345 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 575344504594 ↔ P 5178100541345 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 575344504594 ≠ iter k 5178100541345 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1905: u = 409824419 + 1905*452984832 = 863345929379, B = 497287255322386, arrivals 136/136. -/
theorem cell28_arrivals :
    iter 136 497287255322386 = 1 ∧ iter 136 4475585297901473 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 497287255322386 ↔ P 4475585297901473 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 77876705243. -/
theorem cell28_meet : iter 38 497287255322386 = iter 38 4475585297901473 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1905: [4, 10, 11, 12, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 35123986 ≠ iter k 316115873 ∧
    iter k 2247323410 ≠ iter k 20225910689 ∧
    iter k 4495142674 ≠ iter k 40456284065 ∧
    iter k 8993140498 ≠ iter k 80938264481 ∧
    iter k 17979698962 ≠ iter k 161817290657 ∧
    iter k 287774633746 ≠ iter k 2589971703713 ∧
    iter k 575344504594 ≠ iter k 5178100541345 :=
  ⟨cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1905
