set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2613.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2613, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2613 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2613.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2613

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










/-- Cell 0 at j = 2613: u = 0 + 2613*2 = 5226, B = 3010258, arrivals 101/101. -/
theorem cell0_arrivals :
    iter 101 3010258 = 1 ∧ iter 101 27092321 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3010258 ↔ P 27092321 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 56, value 25805. -/
theorem cell0_meet : iter 56 3010258 = iter 56 27092321 := by
  decide +kernel
/-- Cell 1 at j = 2613: u = 1 + 2613*4 = 10453, B = 6021010, arrivals 64/78. -/
theorem cell1_arrivals :
    iter 64 6021010 = 1 ∧ iter 78 54189089 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6021010 ↔ P 54189089 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 77, value 2. -/
theorem cell1_meet : iter 77 6021010 = iter 77 54189089 := by
  decide +kernel
/-- Cell 2 at j = 2613: u = 7 + 2613*8 = 20911, B = 12044818, arrivals 111/160. -/
theorem cell2_arrivals :
    iter 111 12044818 = 1 ∧ iter 160 108403361 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12044818 ↔ P 108403361 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12044818 ≠ iter k 108403361 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2613: u = 11 + 2613*16 = 41819, B = 24087826, arrivals 123/131. -/
theorem cell3_arrivals :
    iter 123 24087826 = 1 ∧ iter 131 216790433 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24087826 ↔ P 216790433 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 130, value 2. -/
theorem cell3_meet : iter 130 24087826 = iter 130 216790433 := by
  decide +kernel
/-- Cell 4 at j = 2613: u = 19 + 2613*32 = 83635, B = 48173842, arrivals 170/197. -/
theorem cell4_arrivals :
    iter 170 48173842 = 1 ∧ iter 197 433564577 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48173842 ↔ P 433564577 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 48173842 ≠ iter k 433564577 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2613: u = 3 + 2613*64 = 167235, B = 96327442, arrivals 171/106. -/
theorem cell5_arrivals :
    iter 171 96327442 = 1 ∧ iter 106 866946977 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96327442 ↔ P 866946977 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 96327442 ≠ iter k 866946977 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2613: u = 99 + 2613*128 = 334563, B = 192708370, arrivals 134/153. -/
theorem cell6_arrivals :
    iter 134 192708370 = 1 ∧ iter 153 1734375329 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192708370 ↔ P 1734375329 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 192708370 ≠ iter k 1734375329 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2613: u = 35 + 2613*256 = 668963, B = 385322770, arrivals 168/116. -/
theorem cell7_arrivals :
    iter 168 385322770 = 1 ∧ iter 116 3467904929 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 385322770 ↔ P 3467904929 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 167, value 2. -/
theorem cell7_meet : iter 167 385322770 = iter 167 3467904929 := by
  decide +kernel
/-- Cell 8 at j = 2613: u = 419 + 2613*512 = 1338275, B = 770846482, arrivals 155/182. -/
theorem cell8_arrivals :
    iter 155 770846482 = 1 ∧ iter 182 6937618337 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 770846482 ↔ P 6937618337 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 770846482 ≠ iter k 6937618337 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2613: u = 675 + 2613*1024 = 2676387, B = 1541598994, arrivals 175/137. -/
theorem cell9_arrivals :
    iter 175 1541598994 = 1 ∧ iter 137 13874390945 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1541598994 ↔ P 13874390945 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 174, value 2. -/
theorem cell9_meet : iter 174 1541598994 = iter 174 13874390945 := by
  decide +kernel
/-- Cell 10 at j = 2613: u = 163 + 2613*2048 = 5351587, B = 3082514194, arrivals 241/157. -/
theorem cell10_arrivals :
    iter 241 3082514194 = 1 ∧ iter 157 27742627745 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3082514194 ↔ P 27742627745 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 240, value 2. -/
theorem cell10_meet : iter 240 3082514194 = iter 240 27742627745 := by
  decide +kernel
/-- Cell 11 at j = 2613: u = 1187 + 2613*4096 = 10704035, B = 6165524242, arrivals 177/196. -/
theorem cell11_arrivals :
    iter 177 6165524242 = 1 ∧ iter 196 55489718177 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6165524242 ↔ P 55489718177 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6165524242 ≠ iter k 55489718177 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2613: u = 7331 + 2613*8192 = 21413027, B = 12333903634, arrivals 121/159. -/
theorem cell12_arrivals :
    iter 121 12333903634 = 1 ∧ iter 159 111005132705 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12333903634 ↔ P 111005132705 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 158, value 2. -/
theorem cell12_meet : iter 158 12333903634 = iter 158 111005132705 := by
  decide +kernel
/-- Cell 13 at j = 2613: u = 3235 + 2613*16384 = 42814627, B = 24661225234, arrivals 160/198. -/
theorem cell13_arrivals :
    iter 160 24661225234 = 1 ∧ iter 198 221951027105 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24661225234 ↔ P 221951027105 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 197, value 2. -/
theorem cell13_meet : iter 197 24661225234 = iter 197 221951027105 := by
  decide +kernel
/-- Cell 14 at j = 2613: u = 11427 + 2613*32768 = 85634211, B = 49325305618, arrivals 199/272. -/
theorem cell14_arrivals :
    iter 199 49325305618 = 1 ∧ iter 272 443927750561 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49325305618 ↔ P 443927750561 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 49325305618 ≠ iter k 443927750561 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2613: u = 27811 + 2613*131072 = 342518947, B = 197290913554, arrivals 201/247. -/
theorem cell16_arrivals :
    iter 201 197290913554 = 1 ∧ iter 247 1775618221985 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197290913554 ↔ P 1775618221985 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 246, value 2. -/
theorem cell16_meet : iter 246 197290913554 = iter 246 1775618221985 := by
  decide +kernel
/-- Cell 17 at j = 2613: u = 224419 + 2613*262144 = 685206691, B = 394679054098, arrivals 126/164. -/
theorem cell17_arrivals :
    iter 126 394679054098 = 1 ∧ iter 164 3552111486881 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 394679054098 ↔ P 3552111486881 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 163, value 2. -/
theorem cell17_meet : iter 163 394679054098 = iter 163 3552111486881 := by
  decide +kernel
/-- Cell 18 at j = 2613: u = 93347 + 2613*524288 = 1370057891, B = 789153345298, arrivals 184/211. -/
theorem cell18_arrivals :
    iter 184 789153345298 = 1 ∧ iter 211 7102380107681 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 789153345298 ↔ P 7102380107681 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 789153345298 ≠ iter k 7102380107681 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2613: u = 409824419 + 2613*452984832 = 1184059190435, B = 682018093690642, arrivals 254/254. -/
theorem cell28_arrivals :
    iter 254 682018093690642 = 1 ∧ iter 254 6138162843215777 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 682018093690642 ↔ P 6138162843215777 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 80104589678. -/
theorem cell28_meet : iter 40 682018093690642 = iter 40 6138162843215777 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2613: [2, 4, 5, 6, 8, 11, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12044818 ≠ iter k 108403361 ∧
    iter k 48173842 ≠ iter k 433564577 ∧
    iter k 96327442 ≠ iter k 866946977 ∧
    iter k 192708370 ≠ iter k 1734375329 ∧
    iter k 770846482 ≠ iter k 6937618337 ∧
    iter k 6165524242 ≠ iter k 55489718177 ∧
    iter k 49325305618 ≠ iter k 443927750561 ∧
    iter k 789153345298 ≠ iter k 7102380107681 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell11_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2613
