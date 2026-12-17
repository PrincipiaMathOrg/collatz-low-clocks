set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 363.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 363, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 363 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 363.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ363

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










/-- Cell 0 at j = 363: u = 0 + 363*2 = 726, B = 418258, arrivals 76/133. -/
theorem cell0_arrivals :
    iter 76 418258 = 1 ∧ iter 133 3764321 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 418258 ↔ P 3764321 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 418258 ≠ iter k 3764321 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 363: u = 1 + 363*4 = 1453, B = 837010, arrivals 77/107. -/
theorem cell1_arrivals :
    iter 77 837010 = 1 ∧ iter 107 7533089 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 837010 ↔ P 7533089 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 106, value 2. -/
theorem cell1_meet : iter 106 837010 = iter 106 7533089 := by
  decide +kernel
/-- Cell 2 at j = 363: u = 7 + 363*8 = 2911, B = 1676818, arrivals 78/78. -/
theorem cell2_arrivals :
    iter 78 1676818 = 1 ∧ iter 78 15091361 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1676818 ↔ P 15091361 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 36, value 28361. -/
theorem cell2_meet : iter 36 1676818 = iter 36 15091361 := by
  decide +kernel
/-- Cell 3 at j = 363: u = 11 + 363*16 = 5819, B = 3351826, arrivals 79/82. -/
theorem cell3_arrivals :
    iter 79 3351826 = 1 ∧ iter 82 30166433 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3351826 ↔ P 30166433 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3351826 ≠ iter k 30166433 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 363: u = 19 + 363*32 = 11635, B = 6701842, arrivals 191/80. -/
theorem cell4_arrivals :
    iter 191 6701842 = 1 ∧ iter 80 60316577 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6701842 ↔ P 60316577 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 6701842 ≠ iter k 60316577 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 363: u = 3 + 363*64 = 23235, B = 13383442, arrivals 176/138. -/
theorem cell5_arrivals :
    iter 176 13383442 = 1 ∧ iter 138 120450977 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13383442 ↔ P 120450977 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 175, value 2. -/
theorem cell5_meet : iter 175 13383442 = iter 175 120450977 := by
  decide +kernel
/-- Cell 6 at j = 363: u = 99 + 363*128 = 46563, B = 26820370, arrivals 85/85. -/
theorem cell6_arrivals :
    iter 85 26820370 = 1 ∧ iter 85 241383329 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26820370 ↔ P 241383329 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 4300958. -/
theorem cell6_meet : iter 28 26820370 = iter 28 241383329 := by
  decide +kernel
/-- Cell 7 at j = 363: u = 35 + 363*256 = 92963, B = 53546770, arrivals 167/167. -/
theorem cell7_arrivals :
    iter 167 53546770 = 1 ∧ iter 167 481920929 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53546770 ↔ P 481920929 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 27138665. -/
theorem cell7_meet : iter 20 53546770 = iter 20 481920929 := by
  decide +kernel
/-- Cell 8 at j = 363: u = 419 + 363*512 = 186275, B = 107294482, arrivals 84/141. -/
theorem cell8_arrivals :
    iter 84 107294482 = 1 ∧ iter 141 965650337 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107294482 ↔ P 965650337 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 107294482 ≠ iter k 965650337 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 363: u = 675 + 363*1024 = 372387, B = 214494994, arrivals 112/161. -/
theorem cell9_arrivals :
    iter 112 214494994 = 1 ∧ iter 161 1930454945 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214494994 ↔ P 1930454945 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 214494994 ≠ iter k 1930454945 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 363: u = 163 + 363*2048 = 743587, B = 428306194, arrivals 70/143. -/
theorem cell10_arrivals :
    iter 70 428306194 = 1 ∧ iter 143 3854755745 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 428306194 ↔ P 3854755745 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 428306194 ≠ iter k 3854755745 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 363: u = 1187 + 363*4096 = 1488035, B = 857108242, arrivals 190/174. -/
theorem cell11_arrivals :
    iter 190 857108242 = 1 ∧ iter 174 7713974177 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 857108242 ↔ P 7713974177 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 189, value 2. -/
theorem cell11_meet : iter 189 857108242 = iter 189 7713974177 := by
  decide +kernel
/-- Cell 12 at j = 363: u = 7331 + 363*8192 = 2981027, B = 1717071634, arrivals 191/153. -/
theorem cell12_arrivals :
    iter 191 1717071634 = 1 ∧ iter 153 15453644705 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1717071634 ↔ P 15453644705 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 190, value 2. -/
theorem cell12_meet : iter 190 1717071634 = iter 190 15453644705 := by
  decide +kernel
/-- Cell 13 at j = 363: u = 3235 + 363*16384 = 5950627, B = 3427561234, arrivals 116/249. -/
theorem cell13_arrivals :
    iter 116 3427561234 = 1 ∧ iter 249 30848051105 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3427561234 ↔ P 30848051105 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 3427561234 ≠ iter k 30848051105 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 363: u = 11427 + 363*32768 = 11906211, B = 6857977618, arrivals 128/212. -/
theorem cell14_arrivals :
    iter 128 6857977618 = 1 ∧ iter 212 61721798561 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6857977618 ↔ P 61721798561 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 211, value 2. -/
theorem cell14_meet : iter 211 6857977618 = iter 211 61721798561 := by
  decide +kernel
/-- Cell 16 at j = 363: u = 27811 + 363*131072 = 47606947, B = 27421601554, arrivals 195/92. -/
theorem cell16_arrivals :
    iter 195 27421601554 = 1 ∧ iter 92 246794413985 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27421601554 ↔ P 246794413985 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 27421601554 ≠ iter k 246794413985 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 363: u = 224419 + 363*262144 = 95382691, B = 54940430098, arrivals 169/169. -/
theorem cell17_arrivals :
    iter 169 54940430098 = 1 ∧ iter 169 494463870881 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54940430098 ↔ P 494463870881 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 106, value 1460. -/
theorem cell17_meet : iter 106 54940430098 = iter 106 494463870881 := by
  decide +kernel
/-- Cell 18 at j = 363: u = 93347 + 363*524288 = 190409891, B = 109676097298, arrivals 151/151. -/
theorem cell18_arrivals :
    iter 151 109676097298 = 1 ∧ iter 151 987084875681 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109676097298 ↔ P 987084875681 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 59, value 17912. -/
theorem cell18_meet : iter 59 109676097298 = iter 59 987084875681 := by
  decide +kernel
/-- Cell 28 at j = 363: u = 409824419 + 363*452984832 = 164843318435, B = 94949751418642, arrivals 164/294. -/
theorem cell28_arrivals :
    iter 164 94949751418642 = 1 ∧ iter 294 854547762767777 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94949751418642 ↔ P 854547762767777 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 293, value 2. -/
theorem cell28_meet : iter 293 94949751418642 = iter 293 854547762767777 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 363: [0, 3, 4, 8, 9, 10, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 418258 ≠ iter k 3764321 ∧
    iter k 3351826 ≠ iter k 30166433 ∧
    iter k 6701842 ≠ iter k 60316577 ∧
    iter k 107294482 ≠ iter k 965650337 ∧
    iter k 214494994 ≠ iter k 1930454945 ∧
    iter k 428306194 ≠ iter k 3854755745 ∧
    iter k 3427561234 ≠ iter k 30848051105 ∧
    iter k 27421601554 ≠ iter k 246794413985 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ363
